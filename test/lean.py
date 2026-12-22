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


def test_to_lean_rewrites_and_functors():
    "Parallel steps compose one after the other, a functor states its images."
    from discopy.monoidal import (
        Box, Diagram, Functor, Interchanging, Rewrite, Ty)
    from discopy.rewrite import Layer, Step
    X = Ty("X")
    f, g = Box("f", X, X), Box("g", X, X)
    a, b = Interchanging(f, g), Interchanging(g, f)
    parallel = Rewrite(
        (Layer(a.hole @ b.hole), ), a.dom @ b.dom, a.cod @ b.cod)
    context = {Diagram: "C", X: "X", f: "f", g: "g", a: "a", b: "b",
               "Signature": "S", "Step": "Step"}
    *hypotheses, term = parallel.to_lean(context).splitlines()
    assert hypotheses == ["variable (hf : S.dom f = [X] ∧ S.cod f = [X])",
                          "variable (hg : S.dom g = [X] ∧ S.cod g = [X])"]
    assert term.startswith("(Rewrite.comp (Rewrite.step")
    assert "{ right := [X, X], post := [⟨[X, X, X], g, []⟩, " in term
    assert "{ pre := [⟨[], g, [X, X, X]⟩, ⟨[X], f, [X, X]⟩], "\
        "left := [X, X] } b" in term
    assert Rewrite.id(f).to_lean(context).splitlines()[-1].startswith(
        "(Rewrite.id")
    assert Rewrite.id((f @ g).foliation()).to_lean(context)\
        == Rewrite.id(f @ g).to_lean(context)
    s = Step("s", f, g)
    assert s.to_lean(context).splitlines()[-1]\
        == "(s : Step [⟨[], f, []⟩] [⟨[], g, []⟩])"
    assert (s >> s.dagger()).to_lean(context).endswith(
        "(Rewrite.step (lv := Rewrite.layers S) {} s).dagger) : "
        "Rewrite (Rewrite.layers S) Step [⟨[], f, []⟩] [⟨[], f, []⟩])")
    assert lean.to_lean(Diagram, {Diagram: "C"})\
        == "(C : DaggerMonoidalCategory Unit C0 C1)"
    F = Functor({X: X}, {f: g >> g})
    assert "variable (F_f : (F.map f).val = (C.comp g g).val)"\
        in F.to_lean({Diagram: "C", X: "X", f: "f", g: "g"})


def test_to_lean_unsupported():
    "What ``ABC.lean`` does not compile raises, with the reason."
    import pytest
    from discopy import abc, monoidal, symmetric
    from discopy.cat import Arrow, Functor
    from discopy.rewrite import Step
    X = symmetric.Ty("X")
    with pytest.raises(lean.Unsupported, match="SymmetricCategory"):
        symmetric.Box("f", X, X).to_lean()
    with pytest.raises(lean.Unsupported, match="maps are functions"):
        monoidal.Functor(lambda x: x, lambda f: f).to_lean()
    with pytest.raises(lean.Unsupported, match="same structure"):
        Functor({}, {}, dom=monoidal.Diagram, cod=Arrow).to_lean()
    with pytest.raises(lean.Unsupported, match="not bound"):
        lean.to_lean(vars(abc.Category)["associativity"])
    with pytest.raises(lean.Unsupported, match="inapplicable"):
        abc.PivotalCategory.yanking.to_lean()
    with pytest.raises(lean.Unsupported, match="cannot record wires"):
        monoidal.Rewrite.id(monoidal.Id(monoidal.Ty("X"))).to_lean()
    f = monoidal.Box("f", monoidal.Ty(), monoidal.Ty())
    s = Step("s", f, f)
    with pytest.raises(lean.Unsupported, match="rewrites of rewrites"):
        Step("t", s, s).ar.id(s).to_lean()


def test_to_lean_names():
    "A taken name is primed, inside its guillemets."
    assert lean.Scope({0: "«f g»"}).fresh("f g") == "«f g'»"
    x, y = lean.Ty("x"), lean.Ty("y")
    from discopy.monoidal import Diagram
    C = lean.Lean[Diagram]
    assert C.id(x).whisker(left=y) == C.id(y @ x)


def test_lean_sources_and_sums():
    import pytest
    from discopy import cat, monoidal, rig
    for C in (cat.Arrow, monoidal.Diagram):
        X = C.ob("X")
        f = C.Box("f", X, X)
        F = lean.Scope({C: "D"}).compiler(C)
        assert type(F(f >> f)) is lean.Lean[C]
        assert str(F(f >> f)) == "D.comp f f"
        for value in (C.zero(X, X), f + f):
            with pytest.raises(lean.Unsupported, match="no Lean sum"):
                value.to_lean()
    x, y = map(cat.Ob, "XY")
    a, b = cat.Box("a", x, y), cat.Box("b", x, y)
    F = lean.Scope({rig.CMonCategory: "D"}).compiler(rig.CMonCategory)
    assert str(F(cat.Arrow.zero(x, y))) == "D.zero X Y"
    assert str(F(a + b)) == "D.add (D.add (D.zero X Y) a) b"
