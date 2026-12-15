from pytest import mark, raises

from discopy import biproduct, conway
from discopy.matrix import Matrix
from discopy.python import additive, multiplicative
from discopy.traced import biproduct as traced, comarkov, copydiscard
from discopy.utils import AxiomError, Divergence


def test_fix():
    F = multiplicative.Function
    f = F(lambda a, x, y: (y, a), (int,) * 3, (int,) * 2)
    g = F(lambda a, x, y: (a + x, y, a), (int,) * 3, (int,) * 3)
    assert conway.fix(f)(4) == (4, 4)
    assert conway.trace_from_fix(g, conway.fix, 2)(4) == 8

    def trace(h, n):
        return conway.trace_from_fix(h, lambda k: k.fix(n), n)

    assert conway.fix(f, trace)(4) == f.fix(2)(4)


def test_iteration():
    F = additive.Function
    f = F(lambda x, i: (x + 1, 2) if i == 0 else (str(x), 0),
          (int, int), (str, int, int))
    g = F(lambda x, i: (x * 2, 1) if i == 0 else f(x, i - 1),
          (int, int, int), (str, int, int))
    assert conway.iterate(f)(4, 0) == "5"
    assert conway.trace_from_iteration(g, conway.iterate, 2)(4) == "9"

    def trace(h, n):
        return conway.trace_from_iteration(h, conway.iterate, n)

    assert conway.iterate(f, trace)(4, 1) == "4"
    assert conway.iterate(f, trace)(4, 0) == "5"
    with raises(Divergence):
        conway.iterate(F(lambda x: (x, 1), int, (str, int)))(1)


@mark.parametrize("operator, recover", [
    (conway.fix, conway.trace_from_fix),
    (conway.iterate, conway.trace_from_iteration),
    (conway.star, conway.trace_from_star)])
def test_trace_round_trip(operator, recover):
    M = Matrix[bool]
    f = M([[1, 0, 0, 1, 0], [0, 0, 0, 0, 1], [0, 1, 0, 0, 0]], 3, 5)
    assert recover(f, operator, 2) == f.trace(2) == M([1, 1, 0], 1, 3)
    assert recover(f, operator, 0) is f
    assert recover(M.id(2), operator, 2) == M.id(0)
    for n in [-1, 4]:
        with raises(ValueError):
            recover(f, operator, n)


def test_operators_from_reconstructed_trace():
    M = Matrix[bool]
    d = M([[0, 1], [0, 0]], 2, 2)
    b, c = M([1, 0], 1, 2), M([0, 1], 2, 1)

    def trace(f, n):
        return conway.trace_from_star(f, Matrix.repeat, n)

    assert conway.star(d, trace) == d.repeat() == M([1, 1, 0, 1], 2, 2)
    assert conway.fix(b @ d >> M.merge(2), trace) == b >> d.repeat()
    assert conway.iterate(M.copy(2) >> c @ d, trace) == d.repeat() >> c


def test_partial_star():
    M = Matrix[float]
    assert conway.star(M([0.5], 1, 1)) == M([2.], 1, 1)
    with raises(ValueError, match="partial"):
        conway.star(M.id(1))


def test_hypotheses():
    for C, operator in [(copydiscard, conway.fix), (comarkov, conway.iterate)]:
        with raises(TypeError):
            operator(C.Id(C.Ty("X")))
    with raises(TypeError):
        conway.star(multiplicative.Function.id(int))
    with raises(TypeError, match="trace"):
        conway.star(biproduct.Id(biproduct.Ty("X")))
    X, Y = map(traced.Ty, "XY")
    f = traced.Box("f", X, Y)
    for op in [conway.fix, conway.iterate, conway.star]:
        with raises(AxiomError):
            op(f)
    g = traced.Box("g", X @ Y, X @ Y)
    assert conway.star(g) == (
        X @ Y @ g >> traced.Diagram.merge(X @ Y)
        >> traced.Diagram.copy(X @ Y)).trace(2)
