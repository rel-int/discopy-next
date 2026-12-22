from pytest import raises

from discopy.double.monoidal import Box, Ty, Wire
from discopy.drawing.double import segments, strands

X = Ty("X")
L, M = (Ty(Wire(name, is_horizontal=True)) for name in "LM")


def lines(*args):
    """ The name of each wire with its two ends. """
    return {(x.name, frozenset(line)) for (x, *_), line in zip(
        strands(args[0]), segments(*args))}


def test_flip_is_the_mirror_image():
    """ Two wires between the same boxes keep their heights, first below. """
    diagram = Box("f", X, X, right=L @ M) @ Box("g", Ty(), X, left=L @ M)
    boxes, size = [(1, 1, 2, 4), (5, 0.5, 7, 7)], (9, 9)
    mirrored = [(9 - r, b, 9 - l, t) for l, b, r, t in boxes]
    assert lines(diagram, boxes, size) >= {
        ("L", frozenset({(2, 2), (5, 2)})), ("M", frozenset({(2, 3), (5, 3)}))}
    assert lines(diagram, boxes, size) == {
        (name, frozenset((9 - x, y) for x, y in line))
        for name, line in lines(diagram.flip(), mirrored, size)}


def test_wires_go_where_they_are_said_to():
    f = Box("f", Ty(), Ty(), L, L)
    boxes, size = [(1, 0, 2, 4), (3, 0, 4, 4)], (5, 4)
    assert {a.y for a, _ in segments(
        f @ f, boxes, size, {L.inside[0]: 1})} == {1}
    with raises(ValueError):
        segments(f @ f, boxes, size, {L.inside[0]: 5})


def test_a_layout_that_does_not_draw_the_diagram_is_refused():
    f = Box("f", X, X, L, L)
    size = 6, 6
    segments(f @ f, [(1, 1, 2, 2), (3, 1, 4, 2)], size)
    for boxes in [
            [(1, 1, 2, 2)],  # One rectangle for two boxes.
            [(3, 1, 4, 2), (1, 1, 2, 2)],  # The second box on the left.
            [(1, 1, 2, 2), (3, 3, 4, 4)],  # At two heights.
            ]:
        with raises(ValueError):
            segments(f @ f, boxes, size)
    g = Box("g", X, Ty())
    with raises(ValueError, match="overlap"):  # A wire through a box.
        segments(g @ g, [(2, 3, 4, 4), (1, 1, 5, 2)], size)
