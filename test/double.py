import pickle

from pytest import fixture, raises

from discopy import double, monoidal
from discopy.double import Colour, Id, Proarrow, Ty, Wire, square
from discopy.utils import AxiomError, from_tree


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
        alpha=square("alpha", X1, Y1, L1, M1),
        beta=square("beta", X2, Y2, M1, R1),
        gamma=square("gamma", Y1, Z1, L2, M2),
        delta=square("delta", Y2, Z2, M2, R2),
        sides=(X1 @ X2, R2 @ R1, Z1 @ Z2, L2 @ L1))


def test_rows_and_columns_interchange(grid):
    alpha, beta, gamma, delta = (
        grid[x] for x in ("alpha", "beta", "gamma", "delta"))
    rows = alpha.beside(beta).above(gamma.beside(delta))
    columns = alpha.above(gamma).beside(beta.above(delta))
    assert rows.sides() == columns.sides() == grid["sides"]
    assert rows != columns and rows.normal_form() == columns.normal_form()


def test_identities_are_units(grid):
    alpha = grid["alpha"]
    top, right, bottom, left = alpha.sides()
    assert Id(left).beside(alpha) == alpha == alpha.beside(Id(right))
    assert Id(top).above(alpha) == alpha == alpha.above(Id(bottom))


def test_composites_must_share_a_side(grid):
    alpha, beta, delta = grid["alpha"], grid["beta"], grid["delta"]
    with raises(AxiomError):
        alpha.beside(delta)
    with raises(AxiomError):
        alpha.above(beta)


def test_a_slice_that_is_not_a_square(grid):
    alpha = grid["alpha"]
    N = Ty(Proarrow("N", alpha.cod.cod, alpha.cod.cod))
    for diagram in (alpha @ N, Id(alpha.dom)):
        with raises(AxiomError):
            diagram.sides()


def test_side_wires_are_not_top_wires():
    red, blue = Colour("red"), Colour("blue")
    assert Proarrow("L", red, blue) != Wire("L", red, blue)
    X, L = Ty(Wire("X", red, red)), Ty(Proarrow("L", blue, red))
    with raises(AxiomError):
        Id(X @ L).sides()


def test_squares_are_transparent(grid):
    alpha = grid["alpha"]
    assert eval(repr(alpha), {"double": double, "monoidal": monoidal})\
        == alpha
    assert from_tree(alpha.to_tree()) == alpha
    assert pickle.loads(pickle.dumps(alpha)) == alpha
