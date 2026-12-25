import numpy as np
import pytest
from pytest import raises

from discopy.kernel import dagger_kernel
from discopy.matrix import Matrix


@pytest.mark.parametrize("dtype", [bool, float, complex])
def test_dagger_kernel(dtype):
    rng = np.random.default_rng(0)
    for rows, columns in [(0, 2), (2, 0), (3, 2), (2, 3), (4, 4)]:
        array = rng.integers(-1, 2, (rows, 1))\
            @ rng.integers(-1, 2, (1, columns))
        if dtype == complex:
            array = array * (1 + 2j)
        f = Matrix[dtype](array.astype(dtype).ravel(), rows, columns)
        k = dagger_kernel(f)
        assert type(k) is type(f) and k.cod == f.dom
        rank = array.astype(bool).any(axis=1).sum() if dtype == bool\
            else np.linalg.matrix_rank(array) if array.size else 0
        assert int(k.dom) == rows - rank
        assert not np.abs(np.asarray((k >> f).array).astype(complex)).max(
            initial=0) > 1e-9
        assert np.allclose(np.asarray((k >> k.dagger()).array).astype(complex),
                           np.eye(int(k.dom)))


def test_dagger_kernel_drops_rounding_error():
    f = Matrix[float]([1, 1, 1, 1 + 1e-15], 2, 2)
    assert int(dagger_kernel(f).dom) == 1
    with raises(TypeError):
        dagger_kernel(Matrix[int]([1], 1, 1))
