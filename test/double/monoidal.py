import pickle

from pytest import fixture, raises

from discopy import double, monoidal
from discopy.double.monoidal import Box, Colour, Diagram, Proarrow, Ty, Wire
from discopy.utils import AxiomError


@fixture
def grid():
    """ A 2×2 grid of squares, its nine regions named as on a keypad. """
    a, b, c, d, e, f, g, h, i = map(Colour, "abcdefghi")
    X1, X2 = Ty(Wire("X1", a, b)), Ty(Wire("X2", b, c))
    Y1, Y2 = Ty(Wire("Y1", d, e)), Ty(Wire("Y2", e, f))
    Z1, Z2 = Ty(Wire("Z1", g, h)), Ty(Wire("Z2", h, i))
    L1, M1, R1 = (Ty(Proarrow(n, x, y)) for n, x, y in [
        ("L1", d, a), ("M1", e, b), ("R1", f, c)])
    L2, M2, R2 = (Ty(Proarrow(n, x, y)) for n, x, y in [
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


def test_a_slice_that_is_not_a_square(grid):
    alpha = grid["alpha"]
    N = Ty(Proarrow("N", alpha.inside.cod.cod, alpha.inside.cod.cod))
    for inside in (alpha.inside @ N, monoidal.Diagram.id(alpha.inside.dom)):
        with raises(AxiomError):
            Diagram(inside)


def test_proarrows_are_not_arrows():
    red, blue = Colour("red"), Colour("blue")
    assert Proarrow("L", red, blue) != Wire("L", red, blue)
    X, L = Ty(Wire("X", red, red)), Ty(Proarrow("L", blue, red))
    with raises(AxiomError):
        Diagram.id(X @ L)


def test_squares_are_transparent(grid):
    alpha, beta = grid["alpha"], grid["beta"]
    scope = {"double": double, "monoidal": monoidal}
    for diagram in (alpha, alpha @ beta):
        assert eval(repr(diagram), scope) == diagram
        assert pickle.loads(pickle.dumps(diagram)) == diagram
