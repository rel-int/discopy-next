from itertools import product

import numpy as np
from pytest import raises

from discopy.peirce.temporal import Box, Model, Next, Ty, lasso

x = Ty("x")
R = Box("R", x, x)


def successor(prefix, cycle):
    """ The next time point of each, read off the lasso by hand. """
    size = prefix + cycle
    return [t + 1 if t + 1 < size else prefix for t in range(size)]


def test_next_is_the_value_at_the_successor():
    rng = np.random.default_rng(0)
    for n, prefix, cycle in product((1, 2), (0, 1, 2), (1, 2, 3)):
        size, nxt = prefix + cycle, successor(prefix, cycle)
        r = rng.random((size, n, n)) < .5
        M = Model(ob={"T": size, "x": n}, ar={
            "R": r, "Next": lasso(prefix, cycle)})
        for d, expected in (
                (Next(R), r[nxt]), (Next(Next(R)), r[nxt][nxt]),
                (~Next(R), ~r[nxt]), (Next(~R), ~r[nxt]),
                (R & Next(R), r & r[nxt]), (R | Next(R), r | r[nxt]),
                (R >> Next(R), (r.astype(int) @ r[nxt].astype(int)) > 0)):
            assert (M(d).array.reshape(size, n, n) == expected).all(), d


def test_next_after_the_cycle_comes_back():
    # A prefix of two time points, then a cycle of one: p holds once, at the
    # second time point, and never again.
    p = Box("p", Ty(), Ty())
    M = Model(ob={"T": 3}, ar={"p": [0, 1, 0], "Next": lasso(2, 1)})
    assert M(Next(p)).array.astype(int).tolist() == [1, 0, 0]
    for prefix, cycle in ((1, 0), (-1, 2)):
        with raises(ValueError):
            lasso(prefix, cycle)


def test_laws_need_a_functional_successor():
    # A control: with no successor at the last time point, ``Next`` is
    # vacuously true there, and so is ``Next`` of the cut.
    p = Box("p", Ty(), Ty())
    M = Model(ob={"T": 2}, ar={"p": [0, 1], "Next": [[0, 1], [0, 0]]})
    assert M(Next(~p)).array.tolist() == [False, True]
    assert M(~Next(p)).array.tolist() == [False, False]
