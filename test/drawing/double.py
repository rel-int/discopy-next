from itertools import combinations, product
from math import hypot
from random import Random

from pytest import approx, mark, raises

from discopy.config import DRAWING_DEFAULT
from discopy.double.monoidal import (
    Box, Colour, Diagram, Staircase, Ty, Wire)
from discopy.drawing.double import (
    MARGIN, Drawing, Outline, Staircase as StaircaseDrawing)
from discopy.utils import AxiomError, text_width

X, Y = Ty("X"), Ty("Y")


def H(name):
    return Ty(Wire(name, is_horizontal=True))


def random_staircase(seed, floating):
    """ A staircase whose boxes may have no domain or codomain if floating. """
    random, least = Random(seed), 0 if floating else 1

    def random_type(most):
        return Ty(*(Wire(
            random.choice(["a", "bb", "a long label"]),
            is_horizontal=random.random() < .5)
            for _ in range(random.randint(least, most))))
    result = Staircase.id(random_type(4))
    for i in range(random.randint(1, 7)):
        width = len(result.cod)
        n = random.randint(min(least, width), min(3, width))
        start = random.randint(0, width - n)
        row = result.cod[:start], result.cod[start:start + n], result.cod[
            start + n:]
        result >>= row[0] @ Staircase.Box(
            f"f{i}", row[1], random_type(3)) @ row[2]
    return result


def rectangles(outline):
    """ The largest rectangles in an outline, which cover it. """
    return [(a, d, c, b) for (a, b), (c, d) in product(
        outline.nw, outline.se) if a < c and d < b]


def edges(outline, upper):
    """ The edges of a staircase of an outline, as thin rectangles. """
    corners = outline.points
    k = corners.index(outline.ne[0])
    path = corners[:k + 1] if upper else corners[k:] + corners[:1]
    return [(min(a, c), min(b, d), max(a, c), max(b, d))
            for (a, b), (c, d) in zip(path, path[1:])]


def overlap(r, s, margin=0.):
    return r[0] < s[2] + margin and s[0] < r[2] + margin\
        and r[1] < s[3] + margin and s[1] < r[3] + margin


def within(p, r):
    return r[0] <= p[0] <= r[2] and r[1] <= p[1] <= r[3]


def owners(drawing):
    """ The box of each end of each wire, ``None`` for the boundary. """
    boxes = {i: j for j, box in enumerate(drawing.spacing.boxes)
             for point in box.points for i in point}
    return [(boxes.get(strand.start), boxes.get(strand.stop))
            for strand in drawing.spacing.strands]


@mark.parametrize("floating", [False, True])
@mark.parametrize("seed", range(60))
def test_the_picture_has_the_wiring_of_the_diagram(seed, floating):
    staircase = random_staircase(seed, floating)
    drawing = StaircaseDrawing(staircase, "NE-SW")
    layout, wires = drawing.layout, [x.wire for x in drawing.spacing.strands]
    assert wires == list(staircase.dom.inside) + [
        x for box in staircase.boxes for x in box.cod.inside]
    shapes = [rectangles(box) for box in layout.boxes]
    for wire, touched, (start, stop) in zip(
            wires, owners(drawing), layout.lines):
        horizontal = start.y == stop.y and start.x < stop.x
        vertical = start.x == stop.x and start.y > stop.y
        assert horizontal if wire.is_horizontal else vertical
        for j, port, is_source in zip(touched, (start, stop), (1, 0)):
            upper = bool(is_source) == (j is None)
            assert any(within(port, edge) for edge in edges(
                layout.slice if j is None else layout.boxes[j], upper))
        line = (start.x, stop.y, stop.x, start.y)
        assert not any(overlap(line, r, 0 if j in touched else .9 * MARGIN)
                       for j, rs in enumerate(shapes) for r in rs)
        shapes.append([line])
    boxes, wires = shapes[:len(layout.boxes)], shapes[len(layout.boxes):]
    for apart, items in [(2 * MARGIN, boxes), (MARGIN, wires)]:
        for rs, ss in combinations(items, 2):
            assert not any(overlap(r, s, .9 * apart)
                           for r, s in product(rs, ss))
    for left, bottom, right, top in (r for rs in shapes for r in rs):
        # The middle too, since a corner of the slice can cut into an edge.
        for p in product((left, (left + right) / 2, right),
                         (bottom, (bottom + top) / 2, top)):
            assert any(within(p, r) for r in rectangles(layout.slice))


@mark.parametrize("f", [
    Staircase.Box("f", H("L") @ X, Y @ H("R")),
    Staircase.Box("f", H("L") @ X @ H("M") @ X, Y @ H("R")),
    Staircase.Box("f", H("L") @ X @ H("M") @ X, Y @ H("R") @ Y @ H("S"))])
def test_the_slice_of_a_box_is_the_box_grown_by_one_margin(f):
    layout, m = StaircaseDrawing(f).layout, MARGIN
    (box, ), result = layout.boxes, layout.slice
    for corners, (x, y) in [
            (lambda o: o.sw, (-m, -m)), (lambda o: o.ne, (m, m)),
            (lambda o: o.nw + o.notches[0], (-m, m)),
            (lambda o: o.se + o.notches[1], (m, -m))]:
        assert corners(result) == [(a + x, b + y) for a, b in corners(box)]


def test_the_label_of_an_L_shape_moves_off_its_centre():
    """ The example of next#1297, whose ordinates go down. """
    L_shape = Outline(([0, 70, 100], [0, 30, 100]), ([0, 100], [0, 100]))
    assert L_shape.label(12, 12) == approx((76, 24))


@mark.parametrize("steps", [(1, 1), (2, 2), (3, 2), (2, 4), (6, 5)])
@mark.parametrize("name", ["f", "a long name", "two\nlines"])
def test_a_label_has_a_margin_at_the_centre_of_its_box(steps, name):
    upper, lower = (Ty().tensor(*n * pair) for n, pair in zip(
        steps, [(H("L"), X), (Y, H("R"))]))
    box, = StaircaseDrawing(Staircase.Box(name, upper, lower)).layout.boxes
    lines = name.split("\n")
    width = max(map(text_width, lines)) + MARGIN
    height = MARGIN * len(lines) + MARGIN
    x, y = box.label(width, height)
    assert any(a <= x - width / 2 and x + width / 2 <= c
               and b <= y - height / 2 and y + height / 2 <= d
               for a, b, c, d in rectangles(box))
    ((left, bottom), ), ((right, top), ) = box.sw, box.ne
    assert hypot(x - (left + right) / 2, y - (bottom + top) / 2) < 1


def test_wires_are_half_a_unit_apart():
    layout = StaircaseDrawing(
        Staircase.Box("f", H("L") @ H("M") @ X @ X, Y)).layout
    (_, a), (_, b) = (start for start, _ in layout.lines[:2])
    (c, _), (d, _) = (start for start, _ in layout.lines[2:4])
    assert b - a == d - c == DRAWING_DEFAULT["wire_gap"] == .5


def coordinates(drawing):
    """ What two drawings have in common when they are glued in two ways. """
    layout = drawing.layout
    return [layout.slice.points, layout.lines] + [
        box.points for box in layout.boxes]


@mark.parametrize("floating", [False, True])
@mark.parametrize("seed", range(40))
def test_gluing_is_associative_on_coordinates(seed, floating):
    staircase = random_staircase(seed, floating)
    layers = [StaircaseDrawing(staircase[i:i + 1], "NE-SW")
              for i in range(len(staircase))]
    random = Random(seed)
    while len(layers) > 1:
        i = random.randrange(len(layers) - 1)
        layers[i:i + 2] = [layers[i].glue(layers[i + 1])]
    whole = StaircaseDrawing(staircase, "NE-SW")
    assert coordinates(layers[0]) == coordinates(whole)
    for typ, one in [(staircase.dom, lambda x: x.glue(whole)),
                     (staircase.cod, whole.glue)]:
        assert coordinates(one(StaircaseDrawing(Staircase.id(typ), "NE-SW")))\
            == coordinates(whole)


def test_room_made_for_one_side_is_room_for_the_other():
    wide = Staircase.Box("wide", X, X, min_width=5)
    F = H_ = StaircaseDrawing(wide @ wide)
    G = StaircaseDrawing(Staircase.Box("g", X @ X, X @ X))
    left, right = F.glue(G).glue(H_), F.glue(G.glue(H_))
    assert coordinates(left) == coordinates(right)
    assert left.width == F.glue(G).width == G.glue(H_).width > 5 > G.width


@mark.parametrize("diagonal", ["NE-SW", "NW-SE"])
def test_drawing_is_a_double_functor(diagonal):
    a, b, c, d = map(Colour, "abcd")
    f = Box("f", Ty(Wire("X", a, b)), Ty(Wire("Y", c, d)),
            Ty(Wire("a long label", c, a, is_horizontal=True)),
            Ty(Wire("R", d, b, is_horizontal=True)), diagonal)
    g = Box("g", Ty(Wire("X", b, a)), Ty(Wire("Y", d, c)),
            f.right, f.left, diagonal)
    h = Box("h", f.cod, f.cod, diagonal=diagonal)
    F = Diagram.to_drawing
    assert coordinates(F(f @ g)) == coordinates(F(f) @ F(g))
    assert coordinates(F(f >> h)) == coordinates(F(f) >> F(h))
    for unit in (Drawing.id(f.dom, diagonal) >> F(f),
                 F(f) @ Drawing.id(f.right, diagonal)):
        assert coordinates(unit) == coordinates(F(f))
    assert (F(f) @ F(g)).sides() == (f @ g).sides()
    with raises(AxiomError):
        F(f) >> F(g)


def test_the_other_diagonal_is_the_mirror_image():
    f = Box("f", X @ X, X, H("L"), H("M") @ H("N"))
    drawing, mirrored = f.to_drawing(), f.flip().to_drawing()
    assert mirrored.width == drawing.width
    assert mirrored.sides() == f.flip().sides()
    assert mirrored.layout.slice.points == drawing.layout.slice.points


def test_a_polyomino_is_drawn_but_is_not_a_square():
    L_shape = Staircase.Box("f", H("L") @ X @ H("M") @ X, Y @ H("R"))
    assert len(StaircaseDrawing(L_shape).layout.slice.points) == 6
    with raises(AxiomError):
        Drawing(L_shape)


def test_regions_take_the_colours_of_their_wires():
    a, b, c, d = map(Colour, "abcd")
    f = Box("f", Ty(Wire("X", a, b)), Ty(Wire("Y", c, d)),
            Ty(Wire("L", c, a, is_horizontal=True)),
            Ty(Wire("R", d, b, is_horizontal=True)))
    regions = f.to_drawing().regions()

    def colour(x, y):
        return next(name for low, high, name in regions
                    if low.x < x < high.x and low.y < y < high.y)
    assert [colour(x, y) for y in (.9, .1) for x in (.1, .9)] == [a, b, c, d]
