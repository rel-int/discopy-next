"""
The differential test of the Lean models of :mod:`discopy.egraph` and of the
context semantics of :mod:`discopy.interaction` against the Python:
Hypothesis draws the cases of each seed, the ``oracle`` binary that
``lake build`` makes answers them in one run, and each answer is compared.
The oracle knows nothing of diagrams: a box is the number of its first
occurrence in a history, whether it is deterministic and how many outputs it
has, and an e-graph its boxes on their wires with the class of each spider. A
context goes to it with the top of each stack first, the Python has it last.

It is skipped when the binary is not built. ``ORACLE_EXAMPLES`` is the number
of cases per seed, 2,000 by default, and ``ORACLE_SEEDS`` the seeds separated
by commas, ``0`` by default.
"""

import json
import os
import pathlib
import subprocess
from collections.abc import Callable

import pytest
from hypothesis import HealthCheck, Phase, given, seed, settings
from hypothesis import strategies as st

from benchmark.test_egraph import EMPTY, TRACES, load
from discopy import compact, hypergraph
from discopy.egraph import EGraph, History, Markov, partition
from discopy.interaction import Agent, Context, kind, lift

ORACLE = pathlib.Path(__file__).parent / ".lake" / "build" / "bin" / "oracle"
EXAMPLES = int(os.environ.get("ORACLE_EXAMPLES", "2000"))
SEEDS = tuple(map(int, os.environ.get("ORACLE_SEEDS", "0").split(",")))


def drawn(strategy: st.SearchStrategy, random_seed: int) -> list:
    """ The cases Hypothesis generates from a strategy under a seed. """
    cases = []

    @seed(random_seed)
    @settings(max_examples=EXAMPLES, database=None, deadline=None,
              phases=(Phase.generate, ),
              suppress_health_check=(HealthCheck.too_slow, ))
    @given(strategy)
    def collect(case):
        cases.append(case)

    collect()  # pylint: disable=no-value-for-parameter
    return cases


def answers(cases: list[dict]) -> list[dict]:
    """ What the Lean model gives for each case, in one run. """
    if not ORACLE.exists():
        pytest.skip(f"{ORACLE} is not built: run `lake build` in discolean/")
    result = subprocess.run(
        [ORACLE], input="".join(json.dumps(case) + "\n" for case in cases),
        capture_output=True, text=True, check=True)
    return list(map(json.loads, result.stdout.splitlines()))


@st.composite
def partitions(draw) -> dict:
    """ Up to twelve spiders and pairs of them. """
    n = draw(st.integers(0, 12))
    spider = st.integers(0, n - 1) if n else st.nothing()
    return {"spiders": n, "pairs": draw(st.lists(
        st.tuples(spider, spider), max_size=2 * n))}


def encoding(history: History) -> tuple[dict, Callable[..., dict]]:
    """ A history as a case of the oracle, and what the oracle gives for an
    e-graph and the outputs of each ``add``, with the boxes numbered by their
    first occurrence. """
    heads: dict = {}

    def nodes(graph: EGraph) -> list:
        return [
            [heads.setdefault(box, len(heads)), box.is_deterministic,
             list(inputs), list(outputs)]
            for box, (inputs, outputs) in zip(
                graph.graph.boxes, graph.graph.box_wires)]

    def operation(name, *args) -> list:
        if name != "add":
            return [name, *args]
        box, inputs = args
        return [name, heads.setdefault(box, len(heads)),
                box.is_deterministic, len(box.cod), list(inputs)]

    def result(graph: EGraph, outputs=()) -> dict:
        return {"classes": list(graph.classes), "nodes": nodes(graph),
                "outputs": list(map(list, outputs))}

    start = history.graph
    case = result(start) | {
        "spiders": start.graph.n_spiders,
        "operations": [operation(*step) for step in history.operations]}
    del case["outputs"]
    return case, result


def folded(history: History) -> tuple[EGraph, list]:
    """ The fold of a history with the outputs each ``add`` gave. """
    graph, outputs = history.graph, []
    for name, *args in history.operations:
        graph = getattr(graph, name)(*args)
        if name == "add":
            graph, added = graph
            outputs.append(added)
    return graph, outputs


def built(history: History) -> tuple[EGraph, list]:
    """ What the builder of a history freezes into with the outputs each
    ``add`` gave. """
    builder, outputs = history.graph.builder(), []
    for name, *args in history.operations:
        added = getattr(builder, name)(*args)
        if name == "add":
            outputs.append(added)
    return builder.freeze(), outputs


#: The auxiliary ports of each agent of ``lamping``.
ARITY = {"λ": 2, "@": 2, "δ": 2, "croissant": 1, "bracket": 1, "ε": 0}


def agent(name: str, level: int) -> Agent:
    """ An agent of ``lamping``, an eraser having no level. """
    wire = compact.Ty(hypergraph.Wire("x"))
    return Agent(name, wire ** ARITY[name], wire,
                 data=None if name == "ε" else level)


def stacks(levels) -> st.SearchStrategy:
    """ A level: marks of nodes and pairs of ``levels``, as a bracket packs
    them. A pair comes on its own as often as not, else a bracket would have
    little to unpack. """
    pair = st.tuples(levels, levels)
    node = st.tuples(st.sampled_from("λδ"), st.integers(0, 1))
    return st.one_of(
        st.lists(st.one_of(node, pair), max_size=3).map(tuple),
        pair.map(lambda mark: (mark, )))


LEVEL = st.recursive(st.just(()), stacks, max_leaves=6)


@st.composite
def interactions(draw) -> dict:
    """ An agent with an operation, and a context for ``push`` and ``pop``. """
    op = draw(st.sampled_from(("push", "pop", "lift")))
    ports = {"push": [name for name, n in ARITY.items() if n]}
    name = draw(st.sampled_from(ports.get(op, list(ARITY))))
    case = {"interaction": op, "shape": name, "level": draw(st.integers(0, 5))}
    if op == "lift":
        return case | {"above": draw(st.integers(0, 6))}
    case["context"] = context = draw(st.lists(LEVEL, max_size=5))
    if op == "pop" and name in ("λ", "@", "δ") and draw(st.booleans()):
        # Half the nodes meet their mark on top, else few would let through.
        level = case["level"]
        context += (level + 1 - len(context)) * [()]
        mark = ("δ" if name == "δ" else "λ", draw(st.integers(0, 1)))
        context[level] = (mark, ) + context[level]
    if op == "push":
        case["port"] = draw(st.integers(0, ARITY[name] - 1))
    return case


def reverse(level) -> tuple:
    """ A level with the top of each stack at the other end. """
    return tuple(
        mark if isinstance(mark[0], str) else tuple(map(reverse, mark))
        for mark in map(tuple, reversed(level)))


def interact(case: dict) -> dict | None:
    """ What the Python gives for a case of :func:`interactions`, in the
    format of the oracle. """
    name, level = case["shape"], case["level"]
    if case["interaction"] == "lift":
        above = agent("δ", case["above"])
        return {"level": lift(above, agent(name, level)).data}
    context = Context(levels=[reverse(stack) for stack in case["context"]])
    key = kind(agent(name, level))

    def encode(result: Context) -> list:
        return json.loads(json.dumps(list(map(reverse, result.levels))))

    if case["interaction"] == "push":
        return {"context": encode(context.push(key, case["port"]))}
    popped = context.pop(key)
    return popped and {"port": popped[0], "context": encode(popped[1])}


def trimmed(answer: dict | None) -> dict | None:
    """ An answer without the empty levels beyond the last. """
    if answer is None or "context" not in answer:
        return answer
    levels = list(answer["context"])
    while levels and not levels[-1]:
        levels.pop()
    return answer | {"context": levels}


@pytest.mark.parametrize("random_seed", SEEDS)
def test_interaction(random_seed):
    cases = drawn(interactions(), random_seed)
    results = answers(cases)
    for case, result in zip(cases, results, strict=True):
        assert trimmed(result) == interact(case), case
    popped = sum(
        case["interaction"] == "pop" and result is not None
        for case, result in zip(cases, results))
    print(f"interaction: {len(cases)} cases agree under seed {random_seed}, "
          f"{len(set(map(json.dumps, cases)))} distinct, "
          f"{popped} tokens popped")


@pytest.mark.parametrize("random_seed", SEEDS)
def test_partition(random_seed):
    cases = drawn(partitions(), random_seed)
    for case, result in zip(cases, answers(cases), strict=True):
        assert tuple(result["partition"]) == partition(
            case["spiders"], case["pairs"]), case
    print(f"partition: {len(cases)} cases agree under seed {random_seed}, "
          f"{len(set(map(json.dumps, cases)))} distinct")


@pytest.mark.parametrize("random_seed", SEEDS)
def test_history(random_seed):
    histories = drawn(History[Markov].strategy(), random_seed)
    cases, results = zip(*map(encoding, histories))
    for history, case, result, answer in zip(
            histories, cases, results, answers(cases), strict=True):
        graph, outputs = folded(history)
        assert result(history.fold(), outputs) == result(graph, outputs), case
        assert answer["fold"] == result(graph, outputs), case
        graph, outputs = built(history)
        assert result(history.build(), outputs) == result(graph, outputs), case
        assert answer["build"] == result(graph, outputs), case
    print(f"history: {len(cases)} cases agree under seed {random_seed}, "
          f"{len(set(map(json.dumps, cases)))} distinct, "
          f"{sum(len(case['operations']) for case in cases)} operations")


def replayed(trace, twice: bool) -> History:
    """ The history of a trace of ``benchmark/data/egraph-traces`` through a
    builder, each e-node added then related to the class recorded for it,
    and ``twice`` on base classes of its own, related then rebuilt. """
    builder, operations = EMPTY.builder(), []

    def replay(boxes) -> list:
        classes = []
        for head, out, *args in trace.rows:
            inputs = tuple(classes[i] for i in args)
            operations.append(("add", boxes[head], inputs))
            spider, = builder.add(boxes[head], inputs)
            if out == len(classes):
                classes.append(spider)
                continue
            operations.append(("merge", spider, classes[out]))
            builder.union(spider, classes[out])
        return classes

    classes = replay(trace.boxes)
    if twice:
        others = replay(trace.others)
        operations.extend(
            ("merge", *pair) for pair in zip(classes[:trace.bases], others))
        operations.append(("rebuild", ))
    return History[Markov](EMPTY, operations)


@pytest.mark.parametrize("twice", (False, True))
def test_traces(twice):
    index = json.loads((TRACES / "index.json").read_text())["traces"]
    histories = [
        replayed(load(chosen, n + 1), twice)
        for chosen in ("random", "largest")
        for n in range(sum(item["chosen"] == chosen for item in index))]
    cases, results = zip(*map(encoding, histories))
    cases = [case | {"run": ["build"]} for case in cases]
    for history, result, answer in zip(
            histories, results, answers(cases), strict=True):
        graph, outputs = built(history)
        assert result(history.build(), outputs) == result(graph, outputs)
        assert answer["build"] == result(graph, outputs)
    print(f"traces: {len(cases)} agree, twice is {twice}, "
          f"{sum(len(case['operations']) for case in cases)} operations")
