from discopy.monoidal import Box, Diagram, Interchanging, Layer, Ty
from discopy.text import TEXT
from discopy.tree import TREE
from discopy.utils import AxiomError, dumps, loads

X, Y, Z = map(Ty, "XYZ")
f, g = Box("f", X, Y), Box("g", Z, X)


def test_composition_checks_each_boundary():
    import pytest
    for F in (TEXT, TREE):
        assert F(Diagram.id(X)) == F.cod.id(F(X))
        assert F(f).then() == F(f)
        assert F(g).then(F(f)) == F(g >> f)
        with pytest.raises(AxiomError):
            F(g).then(F(f), F(f))


def test_plain_arrows_have_no_tensor():
    import pytest
    from discopy import cat
    x = cat.Ob("x")
    a = cat.Box("a", x, x)
    assert TREE(a) >> TREE(a) == TREE(a >> a)
    with pytest.raises(TypeError, match="layer trees"):
        TREE(a) @ TREE(a)


def test_tensor_merges_types():
    "Whiskering a layer that starts or ends with a type merges them."
    from discopy.monoidal import Nat
    h = Box("h", Nat(1), Nat(2))
    assert TREE(h @ Nat(2)) @ TREE(h) == TREE(h @ Nat(2) @ h)
    assert TREE(Diagram.id(Nat(0))) @ TREE(h) == TREE(h)
    for left, right in [(f @ X, g), (f, X @ g), (X @ f @ Y, Z @ g @ X)]:
        assert TREE(left) @ TREE(right) == TREE(left @ right)


def test_layer_is_a_generator():
    "A layer of two boxes is one layer, which reads back as itself."
    foliated = Diagram((Layer(f, g), ), X @ Z, Y @ X)
    assert str(foliated) == "f @ g" and len(TREE(foliated).inside) == 1
    assert loads(dumps(foliated)) == foliated


def test_rewrite_starts_from_a_diagram():
    "The objects of a rewrite are diagrams, serialised as such."
    step = Interchanging(f, g)
    rewrite = step.ar.id(step.dom)
    assert TREE(rewrite).dom == step.dom.to_tree()
    assert str(rewrite) == f"Id({step.dom})"


def test_boundary_of_a_rewrite_of_rewrites():
    "A 4-cell keeps the tree of its own codomain, a step, not a rewrite."
    from discopy.rewrite import Step
    s0, s1 = Box("s0", Ty(), Ty()), Box("s1", Ty(), Ty())
    left = Interchanging(s0, s1, left=True)
    eh = Step("eh", left, Interchanging(s0, s1))
    assert TREE(eh >> eh.dagger()).cod == left.to_tree()
