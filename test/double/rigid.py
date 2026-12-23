import pickle

from pytest import mark, raises

from discopy.config import DRAWING_DEFAULT
from discopy.double.rigid import (
    Box, Cap, Colour, Cup, Diagonal, Diagram, Layer, Staircase, Ty, Wire)
from discopy.drawing.double import MARGIN, Staircase as StaircaseDrawing
from discopy.utils import AxiomError, dumps, loads

red, blue, green = map(Colour, ("red", "blue", "green"))
X, L = Ty("X"), Ty(Wire("L", is_horizontal=True))
Z = Ty(Wire("Z", red, blue))
M = Ty(Wire("M", red, blue, is_horizontal=True))
N = Ty(Wire("N", blue, green))


@mark.parametrize("x", [X, L, Z, M, M @ N, M @ N @ N.l])
def test_snakes_are_straightened_in_both_directions(x):
    left = Staircase.caps(x, x.l) @ x >> x @ Staircase.cups(x.l, x)
    right = x @ Staircase.caps(x.r, x) >> Staircase.cups(x, x.r) @ x
    assert left.normal_form() == Staircase.id(x) == right.normal_form(
        left=True)


@mark.parametrize("x", [Z, M])
def test_mirror_image_exchanges_adjoints(x):
    assert x.r.dagger() == x.dagger().l and x.l.dagger() == x.dagger().r
    for f in (Cup(x, x.r), Cap(x, x.l)):
        layer = Layer(f, x)
        assert layer.flip().flip() == layer
        assert isinstance(layer.flip().boxes[0], (Cup, Cap))
        assert layer.flip().dom == layer.dom.dagger()
        assert layer.flip().cod == layer.cod.dagger()


def test_a_cup_joins_wires_of_one_direction():
    """ A quarter turn between the two is a companion or a conjoint. """
    turned = Ty(Wire("X", is_horizontal=True))
    with raises(AxiomError):
        Staircase.cups(X, turned.r)
    with raises(AxiomError):
        Staircase.cups(L, L)


@mark.parametrize("diagonal", Diagonal)
def test_cups_are_squares_of_one_side(diagonal):
    def square(f):
        result = Diagram(f)
        return result if diagonal is Diagonal.NE_SW else result.flip()
    empty = Ty.id(red)
    top = square(Staircase.cups(Z, Z.r)).sides()
    side = square(Staircase.cups(M, M.r)).sides()
    assert top[1:] == (empty, empty, empty) and len(top[0]) == 2
    if diagonal is Diagonal.NE_SW:
        assert side == (empty, empty, empty, M @ M.r)
    else:
        assert side == (empty, M @ M.r, empty, empty)


@mark.parametrize("f", [Cup(Z, Z.r), Cap(M, M.l), Staircase.Box("f", M, M).r])
def test_serialisation(f):
    from discopy import double, monoidal  # noqa: F401
    assert pickle.loads(pickle.dumps(f)) == loads(dumps(f)) == f
    assert eval(repr(f)) == f


def test_folds_go_away_from_the_edge_their_wires_cross():
    for f, axis, sign in [
            (Cup(X, X.r), 1, -1), (Cap(X, X.l), 1, 1),
            (Cup(L, L.r), 0, 1), (Cap(L, L.l), 0, -1)]:
        (start, first, last, stop), = StaircaseDrawing(f).layout.folds
        assert first[axis] - start[axis] == sign * MARGIN
        assert last[axis] - stop[axis] == sign * MARGIN
        assert stop[1 - axis] - start[1 - axis] == DRAWING_DEFAULT["wire_gap"]


def test_nested_cups_are_drawn_one_inside_the_other():
    x = M @ N @ Ty(Wire("P", green, red, is_horizontal=True))
    folds = StaircaseDrawing(Staircase.cups(x, x.r)).layout.folds
    boxes = [(min(p.x for p in f), min(p.y for p in f),
              max(p.x for p in f), max(p.y for p in f)) for f in folds]
    for (_, low, right, _), (_, other_low, other_right, _) in zip(
            boxes[1:], boxes):
        assert other_low - low >= MARGIN and right - other_right >= MARGIN


@mark.parametrize("x", [Z, M])
def test_the_region_inside_a_fold_is_not_the_one_outside(x):
    for f in (Staircase.cups(x, x.r), Staircase.caps(x, x.l)):
        drawing = StaircaseDrawing(f)
        (start, first, last, stop), = drawing.layout.folds
        inside, outside = (((start.x + stop.x) / 2 + t * (first.x - start.x),
                            (start.y + stop.y) / 2 + t * (first.y - start.y))
                           for t in (-.5, 1.5))

        def colour(point):
            return next(c for low, high, c in drawing.regions()
                        if low.x < point[0] < high.x
                        and low.y < point[1] < high.y)
        assert (colour(inside), colour(outside)) == (blue, red)


@mark.parametrize("x", [X, L, L @ X])
def test_gluing_with_cups_and_caps_is_associative(x):
    f = Staircase.Box("a wide label", x, x @ x.l @ x)
    g, h = x @ Staircase.cups(x.l, x), Staircase.Box("h", x, X)
    F, G, K = map(StaircaseDrawing, (f, g, h))
    left, right = F.glue(G).glue(K).layout, F.glue(G.glue(K)).layout
    assert left.values == right.values \
        == StaircaseDrawing(f >> g >> h).layout.values
    assert left.folds == right.folds


def test_a_diagram_stays_in_its_level():
    f = Box("f", X, X, L, L)
    for g in (f >> f, f @ f, f.flip(), Diagram.id(), Diagram.id(L)):
        assert type(g) is Diagram and isinstance(g.inside, Staircase)
        assert isinstance(g.dom, Ty) and isinstance(g.left, Ty)


def test_drawing_squares_with_cups_is_a_double_functor():
    f, cup = Box("f", X, X, L, L), Diagram(Staircase.cups(L, L.r))
    g = Box("g", X, X, right=L.r) >> Box("h", X, X, right=L)
    for left, right in [
            ((g @ cup).to_drawing(), g.to_drawing() @ cup.to_drawing()),
            ((f >> f).to_drawing(), f.to_drawing() >> f.to_drawing())]:
        assert left.layout.values == right.layout.values
        assert left.layout.folds == right.layout.folds
        assert left.inside == right.inside
