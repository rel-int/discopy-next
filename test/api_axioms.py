"""Only laws of the documented level belong on its module page."""

import importlib.util
from pathlib import Path

import pytest

from discopy import biproduct, cmap, compact
from discopy.dataflow import symmetric
from discopy.feedback import copydiscard, spacial


@pytest.fixture
def axioms():
    pytest.importorskip("sphinx")
    path = Path(__file__).parents[1] / "docs" / "_ext" / "axioms.py"
    spec = importlib.util.spec_from_file_location("axioms", path)
    axioms = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(axioms)
    return axioms


def test_module_axioms(axioms):
    laws = axioms.laws(copydiscard.Diagram)
    assert laws["copy_cocommutativity"][1].category is copydiscard.Diagram
    assert "yanking" in laws and "yanking" not in axioms.laws(spacial.Diagram)
    naturality = {"copying", "discarding",
                  "merge_naturality", "noise_naturality"}
    assert naturality.isdisjoint(laws)
    assert naturality <= axioms.laws(biproduct.Diagram).keys()


def test_law_without_a_schema(axioms, tmp_path):
    law = cmap.CMap[compact.Diagram].unitality
    lines = list(axioms.illustrate(law.name, law, tmp_path))
    assert lines == ["``unitality`` (no schematic diagram)", ""]


def test_tuple_law(axioms, tmp_path):
    law = symmetric.Diagram.head_monoidality
    lines = list(axioms.illustrate(law.name, law, tmp_path))
    assert sum(line.startswith("``Equation(") for line in lines) == 2
    assert len(list(tmp_path.glob("*.svg"))) == 3
