from pathlib import Path

from discopy import lean

ABC = Path(__file__).parents[1] / "discolean" / "DisCoLean" / "ABC.lean"


def test_abc_is_generated():
    "discolean/DisCoLean/ABC.lean is what `python -m discopy.lean` prints."
    assert ABC.read_text(encoding="utf-8") == lean.generate()


def test_monoid_composition_is_its_tensor():
    "The laws of a coloured monoid relate its ``comp`` to its ``tensor``."
    assert "cat.comp f g = cat.tensor f g" in lean.generate()


def test_to_lean_rewrites_and_functors():
    "Parallel steps chain by ``Eq.trans``, a functor states its images."
    from discopy.monoidal import Box, Diagram, Functor, Pulling, Rewrite, Ty
    from discopy.rewrite import Layer
    X = Ty("X")
    f, g = Box("f", X, X), Box("g", X, X)
    a, b = Pulling(f, g), Pulling(g, f)
    parallel = Rewrite(
        (Layer(a.hole @ b.hole), ), a.dom @ b.dom, a.cod @ b.cod)
    context = {Diagram: "C", X: "X", f: "f", g: "g", a: "a", b: "b"}
    assert parallel.to_lean(context).startswith(
        "(Eq.trans (congrArg (fun (x : Hom) =>")
    assert parallel.to_lean(context).count("congrArg") == 2
    assert Rewrite.id(f).to_lean(context) == "(rfl : f = f)"
    assert lean.to_lean(Diagram, {Diagram: "C"})\
        == "(C : DaggerMonoidalCategory Ob Hom)"
    F = Functor({X: X}, {f: g >> g})
    assert "variable (F_f : F.map f = C.comp g g)"\
        in F.to_lean({Diagram: "C", X: "X", f: "f", g: "g"})


def test_to_lean_unsupported():
    "What ``ABC.lean`` does not compile raises, with the reason."
    import pytest
    from discopy import abc, monoidal, symmetric
    from discopy.cat import Arrow, Functor
    X = symmetric.Ty("X")
    with pytest.raises(lean.Unsupported, match="SymmetricCategory"):
        symmetric.Box("f", X, X).to_lean()
    with pytest.raises(lean.Unsupported, match="maps are functions"):
        monoidal.Functor(lambda x: x, lambda f: f).to_lean()
    with pytest.raises(lean.Unsupported, match="same structure"):
        Functor({}, {}, dom=monoidal.Diagram, cod=Arrow).to_lean()
    with pytest.raises(lean.Unsupported, match="not bound"):
        lean.to_lean(vars(abc.Category)["associativity"])


def test_to_lean_names():
    "A taken name is primed, inside its guillemets."
    assert lean.Scope({0: "«f g»"}).fresh("f g") == "«f g'»"
    x, y = lean.Ty("x"), lean.Ty("y")
    assert lean.Expr.id(x).whisker(left=y) == lean.Expr.id(y @ x)
