import pickle

from pytest import fixture, raises

from discopy import double, monoidal
from discopy.double.monoidal import (
    Box, Colour, Diagonal, Diagram, Layer, Partial, Staircase, Ty, Wire)
from discopy.utils import AxiomError


@fixture
def grid():
    """ A 2×2 grid of squares, its nine regions named as on a keypad. """
    a, b, c, d, e, f, g, h, i = map(Colour, "abcdefghi")
    X1, X2 = Ty(Wire("X1", a, b)), Ty(Wire("X2", b, c))
    Y1, Y2 = Ty(Wire("Y1", d, e)), Ty(Wire("Y2", e, f))
    Z1, Z2 = Ty(Wire("Z1", g, h)), Ty(Wire("Z2", h, i))
    L1, M1, R1 = (Ty(Wire(n, x, y, is_horizontal=True)) for n, x, y in [
        ("L1", d, a), ("M1", e, b), ("R1", f, c)])
    L2, M2, R2 = (Ty(Wire(n, x, y, is_horizontal=True)) for n, x, y in [
        ("L2", g, d), ("M2", h, e), ("R2", i, f)])
    return dict(
        alpha=Box("alpha", X1, Y1, L1, M1),
        beta=Box("beta", X2, Y2, M1, R1),
        gamma=Box("gamma", Y1, Z1, L2, M2),
        delta=Box("delta", Y2, Z2, M2, R2),
        sides=(X1 @ X2, R2 @ R1, Z1 @ Z2, L2 @ L1))


def test_rows_and_columns_interchange(grid):
    alpha, beta, gamma, delta = (
        grid[x] for x in ("alpha", "beta", "gamma", "delta"))
    rows = (alpha @ beta) >> (gamma @ delta)
    columns = (alpha >> gamma) @ (beta >> delta)
    assert rows.sides() == columns.sides() == grid["sides"]
    assert rows != columns and rows.normal_form() == columns.normal_form()
    assert alpha.then(gamma) == alpha >> gamma == gamma << alpha


def test_identities_are_units(grid):
    alpha = grid["alpha"]
    top, right, bottom, left = alpha.sides()
    assert Diagram.id(left) @ alpha == alpha == alpha @ Diagram.id(right)
    assert Diagram.id(top) >> alpha == alpha == alpha >> Diagram.id(bottom)


def test_composites_must_share_a_side(grid):
    alpha, beta, delta = grid["alpha"], grid["beta"], grid["delta"]
    with raises(AxiomError):
        alpha @ delta
    with raises(AxiomError):
        alpha >> beta


def test_a_polyomino_is_a_staircase_not_a_diagram(grid):
    alpha = grid["alpha"]
    N = Ty(Wire("N", alpha.inside.cod.cod, alpha.inside.cod.cod, is_horizontal=True))
    L_shape = alpha.inside @ N
    assert Layer(*L_shape.inside[0].boxes_or_types).diagonal\
        is Diagonal.NE_SW
    for inside in (L_shape, Staircase.id(alpha.inside.dom)):
        with raises(AxiomError):
            Diagram(inside)


def test_the_inside_is_made_of_staircases(grid):
    rows = (grid["alpha"] @ grid["beta"]) >> (grid["gamma"] @ grid["delta"])
    assert all(isinstance(layer, Layer) for layer in rows.inside.inside)
    assert all(isinstance(layer, Layer)
               for layer in rows.normal_form().inside.inside)


def test_the_pinwheel_is_a_square():
    p = [[Colour(f"p{r}{c}") for c in range(4)] for r in range(4)]
    h = lambda r, c: Ty(Wire(f"h{r}{c}", p[r][c], p[r][c + 1]))  # noqa: E731
    v = lambda r, c: Ty(Wire(f"v{r}{c}", p[r + 1][c], p[r][c], is_horizontal=True))  # noqa
    A = Box("A", h(0, 0) @ h(0, 1), h(1, 0) @ h(1, 1), v(0, 0), v(0, 2))
    B = Box("B", h(0, 2), h(2, 2), v(1, 2) @ v(0, 2), v(1, 3) @ v(0, 3))
    C = Box("C", h(2, 1) @ h(2, 2), h(3, 1) @ h(3, 2), v(2, 1), v(2, 3))
    D = Box("D", h(1, 0), h(3, 0), v(2, 0) @ v(1, 0), v(2, 1) @ v(1, 1))
    E = Box("E", h(1, 1), h(2, 1), v(1, 1), v(1, 2))
    pinwheel = Diagram(
        v(2, 0) @ v(1, 0) @ A.inside @ h(0, 2)
        >> D.inside @ h(1, 1) @ v(0, 2) @ h(0, 2)
        >> h(3, 0) @ v(2, 1) @ E.inside @ v(0, 2) @ h(0, 2)
        >> h(3, 0) @ v(2, 1) @ h(2, 1) @ B.inside
        >> h(3, 0) @ C.inside @ v(1, 3) @ v(0, 3))
    assert pinwheel.sides() == (
        h(0, 0) @ h(0, 1) @ h(0, 2), v(2, 3) @ v(1, 3) @ v(0, 3),
        h(3, 0) @ h(3, 1) @ h(3, 2), v(2, 0) @ v(1, 0) @ v(0, 0))


def test_zigzags_are_refused():
    red, blue = Colour("red"), Colour("blue")
    L, K = Ty(Wire("L", red, blue, is_horizontal=True)), Ty(Wire("K", red, blue, is_horizontal=True))
    for diagonal in Diagonal:
        with raises(AxiomError):
            Diagram(Staircase.id(L @ K.dagger()), diagonal)


def test_the_two_diagonals_do_not_compose(grid):
    alpha, beta = grid["alpha"], grid["beta"]
    beta_ne = Box("beta", *beta.sides()[::2], beta.left, beta.right,
                  diagonal="NW-SE")
    assert beta_ne.sides() == beta.sides() and beta_ne != beta
    with raises(AxiomError):
        alpha @ beta_ne


def test_proarrows_are_not_arrows():
    red, blue = Colour("red"), Colour("blue")
    L = Wire("L", red, blue, is_horizontal=True)
    assert L != Wire("L", red, blue) and L.dagger().is_horizontal
    assert Ty("X").inside == (Wire("X"), )
    assert Diagram.id(Ty("X")).sides() == (Ty("X"), Ty(), Ty("X"), Ty())
    with raises(AxiomError):
        Ty(monoidal.Wire("X", red, red))
    with raises(AxiomError):
        Layer(monoidal.Box("f", monoidal.Ty("X"), monoidal.Ty("X")))
    X, L = Ty(Wire("X", red, red)), Ty(Wire("L", blue, red, is_horizontal=True))
    with raises(AxiomError):
        Diagram.id(X @ L)
    for diagonal in Diagonal:
        assert Diagram.unit(L, diagonal).sides()\
            == (Ty.id(red), L, Ty.id(blue), L)
        assert Diagram.unit(Ty.id(red), diagonal)\
            == Diagram.id(Ty.id(red), diagonal)
        for vertical in (X, Ty("X"), X @ L.dagger(), L @ X):
            with raises(AxiomError, match="horizontal wires only"):
                Diagram.unit(vertical, diagonal)


def test_squares_are_transparent(grid):
    alpha, beta = grid["alpha"], grid["beta"]
    scope = {"double": double, "monoidal": monoidal}
    beta_ne = Box("beta", beta.dom, beta.cod, beta.left, beta.right,
                  diagonal="NW-SE")
    for diagram in (alpha, alpha @ beta, beta_ne):
        assert eval(repr(diagram), scope) == diagram
        assert pickle.loads(pickle.dumps(diagram)) == diagram


def walk(ty):
    """ Where a staircase ends, starting at the origin, x east, y north. """
    steps = [(0, -1 if x.is_dagger else 1) if x.is_horizontal
             else (1, 0) for x in ty.inside]
    return tuple(map(sum, zip((0, 0), *steps)))


def test_diagonals_are_not_named_by_their_inputs(grid):
    alpha = grid["alpha"]  # inputs north and west, the up 2-category
    down = Box("alpha", *alpha.sides()[::2], alpha.left, alpha.right,
               diagonal="NW-SE")  # inputs north and east
    assert alpha.diagonal is Diagonal.NE_SW and walk(alpha.inside.dom) == (1, 1)
    assert down.diagonal is Diagonal.NW_SE and walk(down.inside.dom) == (1, -1)


def test_flip_mirrors_along_the_other_diagonal(grid):
    alpha, beta, gamma = grid["alpha"], grid["beta"], grid["gamma"]
    assert alpha.flip().diagonal is Diagonal.NW_SE
    assert alpha.flip().flip() == alpha
    assert (alpha @ beta).flip() == beta.flip() @ alpha.flip()
    assert (alpha >> gamma).flip() == alpha.flip() >> gamma.flip()
    top, right, bottom, left = alpha.sides()
    assert alpha.flip().sides() == (
        top.dagger(), left, bottom.dagger(), right)
    with raises(AxiomError):
        alpha @ beta.flip()
    layer, = alpha.inside.inside
    assert layer.flip().diagonal is Diagonal.NW_SE
    assert layer.flip().flip() == layer


def test_a_box_that_is_not_a_square_fits_with_an_offset():
    Y, R = Ty("Y"), Ty(Wire("R", is_horizontal=True))
    f, ell = Box("f", Ty(), Y, Ty(), R), Partial(Staircase.Box("ell", Y @ R, Ty()))
    composite = f.then(ell, offset=0)
    assert type(composite) is Diagram and type(ell) is Partial
    assert composite.inside == f.inside >> ell.inside
    assert composite == f.tensor(ell, offset=0) and str(composite) == "f.then(ell, offset=0)"
    for compose in (f.then, f.tensor):
        with raises(AxiomError):
            compose(ell)  # without an offset, both are squares
        with raises(AxiomError, match="offset between -2 and 2"):
            compose(ell, offset=3)
        with raises(AxiomError):
            compose(ell, offset=1)  # R against Y
