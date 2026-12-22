"""
The corpus of :class:`discopy.double.monoidal.Diagram`, aimed at what its
strategy does not draw: a pinwheel, the square of five squares that no
sequence of ``>>`` and ``@`` composes, and squares with no wire at all, which
commute with each other.
"""

from discopy.double.monoidal import Box, Colour, Diagram, Ty, Wire


def grid(n):
    """ The edges of an ``n`` by ``n`` grid with a colour at each corner,
    the arrow and the proarrow from a row and a column. """
    corner = [[Colour(f"p{r}{c}") for c in range(n + 1)] for r in range(n + 1)]

    def arrow(r, c):
        return Ty(Wire(f"h{r}{c}", corner[r][c], corner[r][c + 1]))

    def proarrow(r, c):
        return Ty(Wire(f"v{r}{c}", corner[r + 1][c], corner[r][c],
                       is_horizontal=True))
    return arrow, proarrow


h, v = grid(4)


def square(name, r, c):
    """ The box that fills one square of the grid. """
    return Box(name, h(r, c), h(r + 1, c), v(r, c), v(r, c + 1))


def pinwheel():
    """ A pinwheel on the first three rows and columns of the grid. """
    a = Box("a", h(0, 0) @ h(0, 1), h(1, 0) @ h(1, 1), v(0, 0), v(0, 2))
    b = Box("b", h(0, 2), h(2, 2), v(1, 2) @ v(0, 2), v(1, 3) @ v(0, 3))
    c = Box("c", h(2, 1) @ h(2, 2), h(3, 1) @ h(3, 2), v(2, 1), v(2, 3))
    d = Box("d", h(1, 0), h(3, 0), v(2, 0) @ v(1, 0), v(2, 1) @ v(1, 1))
    e = Box("e", h(1, 1), h(2, 1), v(1, 1), v(1, 2))
    return Diagram(
        v(2, 0) @ v(1, 0) @ a.inside @ h(0, 2)
        >> d.inside @ h(1, 1) @ v(0, 2) @ h(0, 2)
        >> h(3, 0) @ v(2, 1) @ e.inside @ v(0, 2) @ h(0, 2)
        >> h(3, 0) @ v(2, 1) @ h(2, 1) @ b.inside
        >> h(3, 0) @ c.inside @ v(1, 3) @ v(0, 3))


def corner_of_a_pinwheel():
    """ A 2×2 grid whose top left square is a pinwheel. """
    f = pinwheel()
    right = Box("g", h(0, 3), h(3, 3), f.right, v(2, 4) @ v(1, 4) @ v(0, 4))
    below = Box("h", f.cod, h(4, 0) @ h(4, 1) @ h(4, 2), v(3, 0), v(3, 3))
    return {"f": f, "g": right, "h": below, "k": square("k", 3, 3)}


def scalars(names):
    """ Boxes with no wire, all in one region. """
    empty = Ty.id(Colour("red"))
    return {x: Box(x, empty, empty, empty, empty) for x in names}


CORPUS = {Diagram: {
    "interchanging": {
        "a pinwheel in a corner": corner_of_a_pinwheel,
        "four squares with no wire": lambda: scalars("fghk"),
    },
    "tensor_unit": {"a pinwheel": lambda: {"f": pinwheel()}},
}}
