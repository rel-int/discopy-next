from pathlib import Path

from discopy import lean

ABC = Path(__file__).parents[1] / "discolean" / "DisCoLean" / "ABC.lean"


def test_abc_is_generated():
    "The compiled categories are generated from the classes of the ABC."
    assert ABC.read_text(encoding="utf-8") == lean.generate()


def test_monoid_composition_is_its_tensor():
    "The laws of a coloured monoid relate its ``comp`` to its ``tensor``."
    law = lean.generate().split("def ColouredMonoid.then_is_tensor", 1)[1]\
        .split("\n\n", 1)[0]
    assert "cat.comp f (Hom.cast g (by simp) rfl)" in law
    assert "≈" in law and "cat.tensor f g" in law
