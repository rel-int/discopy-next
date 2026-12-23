"""Each law is drawn once, on the page of the abc class that states it."""

import importlib.util
import re
from itertools import combinations
from pathlib import Path

import pytest

from discopy import abc, balanced, cat, messages, monoidal, symmetric
from discopy.drawing import string
from discopy.quantum import channel
from discopy.testable import Axiom


@pytest.fixture
def axioms(monkeypatch):
    pytest.importorskip("sphinx")
    path = Path(__file__).parents[1] / "docs" / "_ext" / "axioms.py"
    monkeypatch.syspath_prepend(path.parent)
    spec = importlib.util.spec_from_file_location("axioms", path)
    axioms = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(axioms)
    return axioms


def test_every_law_has_terms(axioms):
    undrawn = {
        owner.__name__ for owner in vars(abc).values()
        if isinstance(owner, type) and owner.__module__ == abc.__name__
        for law in vars(owner).values()
        if isinstance(law, Axiom) and law.applicable
        and axioms.canonical(owner, law) is None}
    assert undrawn == {
        "ColouredMonoid", "Groupoid", "RigCategory", "GoISituation"}


def test_every_law_has_a_page():
    pages = re.findall(r"^    (\w+)$", abc.__doc__, re.M)
    assert not [
        owner.__name__ for owner in vars(abc).values()
        if isinstance(owner, type) and owner.__module__ == abc.__name__
        and any(isinstance(law, Axiom) for law in vars(owner).values())
        and owner.__name__ not in pages]


def test_alias_is_not_drawn_again(axioms, tmp_path):
    for owner in (abc.RibbonCategory, abc.PivotalCategory):
        law = owner.yanking
        assert not list(axioms.illustrate(owner, "yanking", law, tmp_path))
    owner = abc.BalancedTracedCategory
    lines = list(axioms.illustrate(owner, "yanking", owner.yanking, tmp_path))
    name = "discopy.abc.BalancedTracedCategory.yanking.svg"
    assert f".. image:: /_api/{name}" in lines and (tmp_path / name).exists()


def test_tuple_law(axioms, tmp_path):
    owner, name = abc.DataflowCategory, "head_monoidality"
    lines = list(axioms.illustrate(
        owner, name, owner.head_monoidality, tmp_path))
    assert sum(line.startswith("``Equation(") for line in lines) == 2
    assert len(list(tmp_path.glob("*.svg"))) == 3


def test_wide_law_is_stacked(axioms, tmp_path):
    owner, name = abc.RigidCategory, "caps_coherence"
    lines = list(axioms.illustrate(
        owner, name, owner.caps_coherence, tmp_path))
    assert lines.count(".. centered:: =") == 1
    assert len(list(tmp_path.glob("*.svg"))) == 2


@pytest.mark.parametrize("owner, name, statement, frames", [
    ("Category", "associativity",
     "``(f >> g) >> h`` = ``f >> (g >> h)``", [1, 1]),
    ("Category", "unitality",
     "``id(A) >> f`` = ``f`` = ``f >> id(B)``", [1, 0, 1]),
    ("BraidedCategory", "hexagon_left", "``braid(X, Y @ Z)`` = "
     "``braid(X, Y) @ Z >> Y @ braid(X, Z)``", [1, 2])])
def test_equal_sides_are_framed(
        axioms, tmp_path, owner, name, statement, frames):
    owner = getattr(abc, owner)
    law = getattr(owner, name)
    lines = list(axioms.illustrate(owner, name, law, tmp_path))
    assert f".. centered:: {statement}" in lines
    _, sides = axioms.brackets.overlay(axioms.construction(owner, law, 0))
    assert list(map(len, sides)) == frames
    svg, = tmp_path.glob("*.svg")
    assert "stroke-dasharray" in svg.read_text()


@pytest.mark.parametrize("owner, name, labels", [
    ("Category", "dagger_contravariance", [
        [("$\\dagger$", "f >> g")],
        [("$\\dagger$", "g"), ("$\\dagger$", "f")]]),
    ("DelayCategory", "delay_composition", [
        [("$\\partial$", "$\\partial$")], [("$\\partial^{2}$", "f")]]),
    ("DataflowCategory", "head_dagger", [
        [("$\\dagger$", "head")], [("head", "$\\dagger$")]]),
    ("MonoidalCategory", "dagger_unit", [[("$\\dagger$", "")], [("", "")]])])
def test_operator_is_labelled_around_its_argument(
        axioms, tmp_path, owner, name, labels):
    def label(diagram):
        return " >> ".join(
            getattr(box, "drawing_name", box.name) for box in diagram.boxes)

    owner = getattr(abc, owner)
    law = getattr(owner, name)
    sides = [side.argument for side in axioms.construction(owner, law, 0)]
    assert [[(label(box), label(box.args[0])) for box in side.boxes]
            for side in sides] == labels
    assert all(side.dom == sides[0].dom and side.cod == sides[0].cod
               for side in sides)
    list(axioms.illustrate(owner, name, law, tmp_path))
    svg, = tmp_path.glob("*.svg")
    assert "stroke-dasharray" in svg.read_text()


def test_every_law_with_equal_sides_is_framed(axioms):
    def apart(one, two):
        return one[2] <= two[0] or two[2] <= one[0] \
            or one[3] <= two[1] or two[3] <= one[1]

    def inside(one, two):
        return two[0] < one[0] and two[1] < one[1] \
            and one[2] < two[2] and one[3] < two[3]

    unframed = set()
    for owner, name, law in [
            (owner, name, law) for owner in vars(abc).values()
            if isinstance(owner, type) and owner.__module__ == abc.__name__
            for name, law in vars(owner).items()
            if isinstance(law, Axiom) and law.applicable]:
        equation = axioms.canonical(owner, law)
        parts = [] if equation is None else axioms.components(equation)
        for i, (_, part) in enumerate(parts):
            if not isinstance(part.terms[0], cat.Arrow) or any(
                    term != part.terms[0] for term in part.terms):
                continue
            terms = axioms.construction(owner, law, i)
            if len({term.formula for term in terms}) < 2:
                unframed.add(f"{owner.__name__}.{name}")
                continue
            if any(term.labelled for term in terms):
                continue
            layout, sides = axioms.brackets.overlay(terms)
            page = 0, 0, layout.width, layout.height
            for frames in sides:
                assert all(inside(frame, page) for frame in frames), name
                assert all(apart(one, two) or inside(one, two)
                           or inside(two, one)
                           for one, two in combinations(frames, 2)), name
    assert unframed == {"MonoidalCategory.object_composition"}


def test_different_sides_have_no_frame(axioms, tmp_path):
    owner, name = abc.MonoidalCategory, "interchanging"
    lines = list(axioms.illustrate(
        owner, name, owner.interchanging, tmp_path))
    assert not any(line.startswith(".. centered::") for line in lines)
    svg, = tmp_path.glob("*.svg")
    assert "stroke-dasharray" not in svg.read_text()


def test_failing_laws(axioms):
    def titles(category):
        return [line.removeprefix(".. rubric:: ")
                for line in axioms.list_failing(category)
                if line.startswith(".. rubric:: ")]
    undecided, omitted = axioms.KINDS
    assert not titles(symmetric.Diagram)
    assert titles(monoidal.Diagram) == [undecided]
    assert titles(balanced.Diagram) == [undecided, omitted]
    assert titles(string.Diagram) == [undecided]
    assert titles(channel.Channel) == ["Axioms that fail"]
    path = "discopy.abc.MonoidalCategory"
    lines = list(axioms.list_failing(monoidal.Diagram))
    i = lines.index(f"* :meth:`interchanging <{path}.interchanging>`, "
                    f":meth:`dagger_monoidality <{path}.dagger_monoidality>`")
    assert lines[i + 2] == f"  {messages.NO_PLANAR_NORMAL_FORM}"


def test_step_of_a_law(axioms):
    assert all(isinstance(getattr(owner, name), Axiom)
               for owner, name in axioms.STEPS)
    assert "As a rewrite step: :class:`symmetric.SwapSliding "\
        "<discopy.symmetric.SwapSliding>`."\
        in axioms.link_step(abc.SymmetricCategory, "swap_sliding")
    assert not list(axioms.link_step(abc.SymmetricCategory, "swapping"))


@pytest.mark.usefixtures("axioms")
def test_restored_axiom_is_inherited():
    members = importlib.import_module("members")
    assert members.restored(symmetric.Diagram, "interchanging")\
        is abc.MonoidalCategory
    assert members.restored(symmetric.Diagram, "atomic_inverse_braid")\
        is abc.SymmetricCategory
    for cls, name in [
            (monoidal.Diagram, "interchanging"),  # failing
            (symmetric.Diagram, "disjoint_interchange"),  # inapplicable
            (symmetric.Diagram, "dagger_monoidality_symmetric"),  # weakened
            (symmetric.Diagram, "swap")]:
        assert members.restored(cls, name) is None
