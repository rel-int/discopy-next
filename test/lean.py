from pathlib import Path

from discopy import abc, lean

ROOT = Path(__file__).parents[1] / "discolean" / "DisCoLean"


def test_abc_is_generated():
    "The compiled categories are generated from the classes of the ABC."
    files = lean.generate()
    for name, text in files.items():
        assert (ROOT / name).read_text(encoding="utf-8") == text, name
    stale = [
        path.name for path in (ROOT / "ABC").glob("*.lean")
        if f"ABC/{path.name}" not in files
        and lean.GENERATED in path.read_text(encoding="utf-8")]
    assert not stale


def test_monoid_composition_is_its_tensor():
    "The laws of a coloured monoid relate its ``comp`` to its ``tensor``."
    law = lean.structure(abc.ColouredMonoid).split("then_is_tensor", 1)[1]
    assert "(comp f g).val ≈ (tensor f g).val" in law.split("/--", 1)[0]


def test_hexagon_is_cast_across_associativity():
    "A composition whose sides meet up to the laws of the objects is cast."
    law = lean.structure(abc.BraidedCategory).split("hexagon_left", 1)[1]
    assert "(tensor (id Y.val) (braid X Z)).cast (by simp) rfl" in law


def test_units_of_a_law_have_their_own_colours():
    "The unit on the left of a morphism is not the one on its right."
    law = lean.structure(abc.PremonoidalCategory).split("tensor_unit ", 1)[1]
    assert "ColouredMonoid.unit a" in law and "ColouredMonoid.unit b" in law


def test_write_replaces_the_generated_files(tmp_path):
    "Writing the files deletes a generated one that is no longer."
    stale, kept = tmp_path / "ABC" / "Stale.lean", tmp_path / "ABC" / "By.lean"
    stale.parent.mkdir()
    stale.write_text(lean.GENERATED, encoding="utf-8")
    kept.write_text("-- written by hand", encoding="utf-8")
    lean.write(str(tmp_path))
    assert not stale.exists() and kept.exists()
    assert {
        str(path.relative_to(tmp_path)) for path in tmp_path.rglob("*.lean")
    } == {*lean.generate(), "ABC/By.lean"}
