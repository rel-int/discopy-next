from itertools import combinations, permutations, product
import pickle

from pytest import mark, raises

from discopy.double import monoidal
from discopy.double.symmetric import (
    Box, Colour, Diagonal, Diagram, Layer, Permutation, Staircase, Swap, Ty,
    Wire)
from discopy.drawing.double import Staircase as StaircaseDrawing
from discopy.symmetric import Equation
from discopy.utils import AxiomError

X, Y = Ty("X"), Ty("Y")
L, M = (Ty(Wire(x, is_horizontal=True)) for x in "LM")


def samples(bend, size=40):
    """ Points along a wire through a permutation, in order. """
    start, a, b, c, d, stop = bend

    def cubic(t):
        weights = (1 - t) ** 3, 3 * t * (1 - t) ** 2, 3 * t ** 2 * (
            1 - t), t ** 3
        return tuple(sum(w * p[i] for w, p in zip(weights, (a, b, c, d)))
                     for i in range(2))
    return [tuple(start), *(cubic(i / size) for i in range(size + 1)),
            tuple(stop)]


def crossings(f, g):
    """ How many times two lines cross, each given by its points. """
    def side(p, q, r):
        return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])

    # A generic translation too small to matter, so that no vertex of one
    # line is on the other.
    g = [(x + 1.3e-7, y + 2.9e-7) for x, y in g]
    return sum(
        side(a, b, c) * side(a, b, d) < 0 and side(c, d, a) * side(c, d, b) < 0
        for (a, b), (c, d) in product(zip(f, f[1:]), zip(g, g[1:])))


def is_connected(perm):
    return all(max(perm[:i]) >= i for i in range(1, len(perm)))


@mark.parametrize("n", [2, 3, 4])
def test_two_wires_cross_once_if_swapped_and_else_not_at_all(n):
    for flags, perm in product(product([False, True], repeat=n), filter(
            is_connected, permutations(range(n)))):
        dom = Ty(*(Wire(f"x{i}", is_horizontal=flag)
                   for i, flag in enumerate(flags)))
        layout = StaircaseDrawing(Permutation(dom, perm), "NE-SW").layout
        shape, = layout.boxes
        wires = [samples(bend) for bend in layout.bends]
        for (i, f), (j, g) in combinations(enumerate(wires), 2):
            assert crossings(f, g) == (perm[i] > perm[j]), (dom, perm)
        for x, y in (p for wire in wires for p in wire[1:-1]):
            assert any(a <= x and y <= b for a, b in shape.nw)
            assert any(x <= a and b <= y for a, b in shape.se)


def test_a_square_of_crossings_is_drawn_straight():
    crossing = Staircase.permutation([1, 0], [L @ M, X @ Y])
    layout = Diagram(crossing).to_drawing().layout
    assert len(layout.slice.points) == 4
    for start, *_, stop in layout.bends:
        assert start.x == stop.x or start.y == stop.y


def test_a_permutation_keeps_the_wires_it_does_not_move_out():
    """ They are wires like those beside it, which can have any colour. """
    a, b = map(Colour, "ab")
    Z, W = Ty(Wire("Z", a, a)), Ty(Wire("W", a, b))
    spacing = StaircaseDrawing(Permutation(Z @ Z @ W, [1, 0, 2])).spacing
    assert len(spacing.bends) == 2 and len(spacing.strands) == 5
    with raises(AxiomError):  # A wire crosses inside one region.
        Staircase.swap(W, Z)


@mark.parametrize("perm", [[1, 2, 0], [2, 1, 0], [2, 0, 1]])
def test_gluing_with_a_permutation_is_associative(perm):
    f = Staircase.Box("a wide label", X, L @ X @ M)
    g = Permutation(f.cod, perm)
    h = Staircase.Box("h", g.cod, Ty("a wide label") @ M)
    F, G, K = map(StaircaseDrawing, (f, g, h))
    left, right = F.glue(G).glue(K).layout, F.glue(G.glue(K)).layout
    assert left.values == right.values \
        == StaircaseDrawing(f >> g >> h).layout.values
    assert left.bends == right.bends


def test_flip_reverses_a_permutation():
    perm = Permutation(L @ X @ M, [1, 2, 0])
    layer = Layer(X, Staircase.Box("f", X, Y), perm)
    assert layer.flip().diagonal is Diagonal.NW_SE
    assert layer.flip().flip() == layer
    assert layer.flip().dom == layer.dom.dagger()
    assert layer.flip().cod == layer.cod.dagger()


def test_the_other_diagonal_draws_the_mirror_image_of_a_permutation():
    square = Diagram(Staircase.swap(L, X)) @ Box("f", Y, Y, L, M)
    drawing, mirrored = square.to_drawing(), square.flip().to_drawing()
    assert mirrored.sides() == square.flip().sides()
    assert mirrored.width == drawing.width
    assert len(mirrored.layout.bends) == len(drawing.layout.bends) == 2


def test_a_diagram_stays_in_its_level():
    f = Box("f", X, X, L, L)
    for g in (f >> f, f @ f, f.flip(), Diagram.id(X), Diagram.id(L)):
        assert type(g) is Diagram and isinstance(g.inside, Staircase)
    assert type(monoidal.Diagram.id(X)) is monoidal.Diagram


def test_permutations_satisfy_the_axioms_of_symmetric_diagrams():
    f = Staircase.Box("f", L @ X, Y)
    assert Equation(Staircase.swap(L, X) >> Staircase.swap(X, L),
                    Staircase.id(L @ X))
    assert Equation(f @ M >> Staircase.swap(Y, M),
                    Staircase.swap(L @ X, M) >> M @ f)


def test_pickle():
    perm = Permutation(L @ X @ M, [1, 2, 0])
    assert pickle.loads(pickle.dumps(perm)) == perm
    assert isinstance(Permutation(L @ X, [1, 0]), Swap)
