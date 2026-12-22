import numpy as np
import pytest

from discopy.pivotal import Ty, Box, Cup
from discopy.drawing.polygon import to_polygons

X, Y = Ty("X"), Ty("Y")
f, g, u = Box("f", X, X @ Y), Box("g", X, X @ Y.r), Box("u", X, X)


def test_unit_regular_polygons():
    strand = (f >> u @ Y >> u @ Y >> g @ Y >> X @ Cup(Y.r, Y))
    polygons = to_polygons(strand.trace())
    p = polygons.positions
    for a, b in polygons.edges:
        assert np.isclose(np.linalg.norm(p[a] - p[b]), 1)
    _, *bounded = polygons.faces
    assert sorted(len(face) for face in bounded) == [2, 4]
    square, = (face for face in bounded if len(face) == 4)
    for k in range(4):
        a, b, c = (p[square[(k + i) % 4]] for i in range(3))
        assert np.isclose(np.dot(a - b, c - b), 0)


def test_open_diagram():
    with pytest.raises(NotImplementedError):
        to_polygons(f)


def hairpins(boxes, n=6):
    loop = f
    for _ in range(boxes - 2):
        loop = loop >> u @ Y
    loop = loop >> g @ Y >> X @ Cup(Y.r, Y)
    strand = loop
    for _ in range(n - 1):
        strand = strand >> loop
    return strand.trace()


def test_overlap():
    to_polygons(hairpins(8))
    with pytest.raises(ValueError):
        to_polygons(hairpins(12))


def test_disconnected():
    square = (f >> u @ Y >> u @ Y >> g @ Y >> X @ Cup(Y.r, Y)).trace()
    with pytest.raises(NotImplementedError):
        to_polygons(square @ square)


def test_wobble_on_a_side():
    w = Box("w", Y, Y)
    wobble = (u >> f >> f @ Y >> u @ Y @ Y >> u @ Y @ Y >> u @ Y @ Y
              >> g @ Y @ Y >> X @ Cup(Y.r, Y) @ Y >> g @ w
              >> X @ Cup(Y.r, Y) >> u).trace()
    polygons = to_polygons(wobble)
    p = polygons.positions
    k = polygons.labels.index("w")
    a, b = (next(v for v in edge if v != k)
            for edge in polygons.edges if k in edge)
    assert np.allclose(p[k], (p[a] + p[b]) / 2)
    assert np.isclose(np.linalg.norm(p[a] - p[b]), 1)
