"""Plan a search of the law × category matrix in worker-seconds."""

from collections import defaultdict
from hashlib import sha256
from itertools import cycle
from random import Random

from proptest.report import CHECKED, DEFERRED, SKIPPED, XFAILED


def stream(root, node):
    return int.from_bytes(sha256(f"{root}\0{node}".encode()).digest()[:16])


def rounds(nodes, axis, rng):
    """Deal one random member of each group before a second of any."""
    groups = defaultdict(list)
    for node in nodes:
        groups[axis(node)].append(node)
    for group in groups.values():
        rng.shuffle(group)
    active = list(groups.values())
    while active:
        rng.shuffle(active)
        for group in active:
            yield group.pop()
        active = [group for group in active if group]


def sample(nodes, changed, history, rng):
    """Interleave independent permutations. Never weight by inverse cost."""
    uniform = sorted(nodes)
    rng.shuffle(uniform)
    previous = history.get("inventory", {})
    seen = history.get("seen", {})

    def priority(node):
        return (bool(previous) and previous.get(node) != DEFERRED,
                node in changed, -seen.get(node, 0))

    def pair(node):
        return node.split("[", 1)[1][:-1].rsplit(".", 1)

    lanes = [rounds(sorted(nodes), lambda n: pair(n)[1], rng),
             rounds(sorted(nodes), lambda n: pair(n)[0], rng),
             iter(sorted(uniform, key=priority, reverse=True)),
             iter(sorted(uniform, key=lambda n: seen.get(n, 0))),
             iter(uniform)]
    remaining = set(nodes)
    for lane in cycle(lanes):
        if not remaining:
            break
        node = next(n for n in lane if n in remaining)
        remaining.remove(node)
        yield node


def plan(root, inventory, changed, history, seconds, workers):
    """Inventory maps node ids to static outcomes, or None off matrix."""
    examples = 50 if seconds >= 3600 else 20
    failures = history.get("failures", {})
    missing = {n for n in failures if inventory.get(n, SKIPPED) == SKIPPED}
    if missing:
        raise ValueError(f"Cannot replay counterexamples: {sorted(missing)}")
    mandatory = {n for n, status in inventory.items()
                 if status in (None, XFAILED) or n in failures}
    candidates = {n for n, status in inventory.items()
                  if status != SKIPPED and n not in mandatory}
    if DEFERRED not in inventory.values():
        raise ValueError("No live cells: check collection and profile")

    def cost(node):
        default = {None: .2, XFAILED: .3}.get(inventory[node], 1.)
        estimate = history.get("costs", {}).get(node, default)
        return max(.01, estimate)

    # Leave room for setup, collection, worker imbalance and shrinking.
    budget = (seconds - 45) * workers * .85
    spent = sum(cost(n) for n in sorted(mandatory))
    draws = dict.fromkeys(mandatory, 20)
    # A slow cell gets a shorter search, not a permanent veto on entry.
    allowance = (budget - spent) / 5
    for node in sample(candidates, changed, history, Random(root)):
        count = min(examples, max(1, int(20 * allowance / cost(node))))
        charge = cost(node) * count / 20
        if spent + charge <= budget:
            draws[node] = count
            spent += charge
    sampled = len(draws) - len(mandatory)
    if not sampled:
        print("WARNING: mandatory checks exhaust the search budget")
    print(f"{len(mandatory)} mandatory, {sampled} sampled, "
          f"{spent:.1f} of {budget:.1f} worker-seconds")
    previous = history.get("inventory", {})
    removed = sorted(n for n, status in previous.items()
                     if status and n not in inventory)
    stopped = sorted(n for n, status in inventory.items()
                     if status in (SKIPPED, XFAILED)
                     and previous.get(n) == DEFERRED)
    return dict(root=root, inventory=inventory, failures=failures,
                removed=removed, stopped=stopped,
                seen=sorted(history.get("seen", {})),
                estimated=round(spent, 3), budget=budget,
                seeds={n: stream(root, n) for n in sorted(draws)},
                examples=draws)


def coverage(frozen, outcomes):
    """Passing live cells now and over the window, against today's matrix."""
    live = {n for n, status in frozen["inventory"].items()
            if status == DEFERRED}
    passed = {n for n in live if outcomes.get(n) in CHECKED}
    return dict(live=len(live), checked=len(passed),
                rolling=len(passed | (live & set(frozen["seen"]))),
                deferred=len(live - frozen["seeds"].keys()),
                removed=len(frozen["removed"]), stopped=len(frozen["stopped"]))


def history_of(runs):
    """Oldest first. Only completed green runs pay off coverage debt."""
    costs, seen, failures, inventory = {}, {}, {}, {}
    for index, (success, run) in enumerate(runs, 1):
        for node, blobs in run["failures"].items():
            failures[node] = sorted(set(failures.get(node, [])) | set(blobs))
        if not success:
            continue
        inventory = run["inventory"]
        costs.update(run["costs"])
        for node, outcome in run["outcomes"].items():
            if outcome in CHECKED and inventory[node] is not None:
                seen[node] = index
    return dict(inventory=inventory, costs=costs, seen=seen, failures=failures)
