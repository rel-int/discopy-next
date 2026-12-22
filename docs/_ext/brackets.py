"""
Draw how the two sides of a law were built when they are equal on the nose.

Such sides are the same diagram, so their pictures say nothing about the law,
e.g. ``(f >> g) >> h`` and ``f >> (g >> h)``. Running the law on terms that
remember the operations they come from gives each side its formula, and its
picture a dotted frame around the result of each operation, except for an
infix one that is the last or has frames inside already.
"""

import inspect
import re
from copy import copy

from discopy import abc, monoidal
from discopy.drawing.planegraph import Node

DOTTED = "#e67e00"
"""The colour of the frames, which no axiom uses for anything else."""

OUTSIDE_IN = "whisker", "trace", "feedback"
"""The operations that draw something around their diagram, frames included."""


def framed(diagram):
    """Put a diagram in a frame."""
    return diagram.bubble(
        draw_as_square=True, bubble_colour=DOTTED, drawing_name="")


def draw(drawing, path):
    """Save a drawing with its frames dotted and each wire labelled once."""
    def unlabelled(node):
        wires = tuple(map(copy, node.x.inside))
        for wire in wires:
            wire.skip_label = True
        return Node(node.kind, **dict(node.data, x=type(node.x)(*wires)))

    edges = {j for j, box in enumerate(drawing.boxes) if any(
        getattr(wire, "bubble_colour", None) == DOTTED
        for wire in box.dom.inside + box.cod.inside)
        and (box.bubble_opening or box.bubble_closing)}
    drawing.relabel_nodes({
        node: unlabelled(node) for node in drawing.nodes
        if node.kind == "box_cod" and node.j in edges}).draw(path=str(path))
    path.write_text(re.sub(
        f"(stroke: {DOTTED})", r"\1; stroke-dasharray: 3 3",
        path.read_text()))


def source(value):
    """The formula of an argument."""
    if isinstance(value, Term):
        return value.formula
    if isinstance(value, (list, tuple, range)):
        return f"[{', '.join(map(source, value))}]"
    return str(int(value) if isinstance(value, abc.Nat) else value)


def plain(value):
    """The diagram a term stands for."""
    if isinstance(value, (list, tuple)):
        return type(value)(map(plain, value))
    return value.diagram if isinstance(value, Term) else value


class Term:
    """
    A diagram with the formula it was built by.

    Parameters:
        diagram : The diagram itself.
        formula (str) : The expression that built it.
        picture : The diagram with a frame around each operation inside it.
        infix (str) : The last operation, if it is written between its terms.
        depth (int) : How many operations were applied in a row.
        bare (bool) : Whether the picture has no frame yet.
    """
    # pylint: disable-next=too-many-arguments,too-many-positional-arguments
    def __init__(self, diagram, formula, picture=None,
                 infix="", depth=0, bare=False):
        self.diagram, self.formula = diagram, formula
        self.picture = diagram if picture is None else picture
        self.infix, self.depth, self.bare = infix, depth, bare

    @property
    def inner(self):
        """The picture inside a bigger one, framed unless its parts are."""
        return framed(self.picture) if self.infix and self.bare\
            else self.picture

    def operand(self, symbol, right=False):
        """The formula next to an infix operation, in brackets if needed."""
        same = self.infix == symbol and (right or self.bare)
        return f"({self.formula})" if same or (
            self.infix == ">>" and symbol != ">>") or (
            self.infix and symbol == ".") else self.formula

    def then(self, *others):
        """Composition, written ``>>``."""
        result = self
        for other in others:
            result = result.infixed(">>", other)
        return result

    def infixed(self, symbol, other, flip=False):
        """Combine with a term, or a type on either side, by an operator."""
        operator = getattr(monoidal.Diagram, {
            ">>": "__rshift__", "@": "__matmul__"}[symbol])
        if not isinstance(other, Term):
            typ = self.diagram.id(other)
            other = Term(
                typ, f"({other})" if len(other) > 1 else str(other),
                None if len(other) else framed(typ), bare=bool(len(other)))
        left, right = (other, self) if flip else (self, other)
        return Term(
            operator(left.diagram, right.diagram),
            f"{left.operand(symbol)} {symbol} "
            f"{right.operand(symbol, right=True)}",
            operator(left.inner, right.inner), symbol,
            bare=left.bare and right.bare and not (
                left.infix or right.infix))

    def __rshift__(self, other):
        return self.infixed(">>", other)

    def __matmul__(self, other):
        return self.infixed("@", other)

    def __rmatmul__(self, other):
        return self.infixed("@", other, flip=True)

    def apply(self, name, result, *args, **kwargs):
        """The result of an operation named after its attribute."""
        depth, picture = self.depth + 1, result
        if name in OUTSIDE_IN:
            depth = 1
            picture = getattr(self.inner, name)(*args, **kwargs)
        for _ in range(depth):
            picture = framed(picture)
        call = ", ".join([*map(source, args), *(
            f"{key}={source(value)}" for key, value in kwargs.items())])
        formula = f"{self.operand(".")}.{name}"
        if callable(getattr(self.diagram, name)):
            formula += f"({call})"
        return Term(result, formula, picture, depth=depth)

    def __getattr__(self, name):
        value = getattr(self.diagram, name)
        if isinstance(value, monoidal.Diagram):
            return self.apply(name, value)
        if not inspect.ismethod(value):
            return value
        return lambda *args, **kwargs: self.apply(
            name, value(*args, **kwargs), *args, **kwargs)


class Recorder:
    """The category of terms that remember how they were built in another."""
    def __init__(self, category):
        self.category = category

    def __instancecheck__(self, instance):
        return isinstance(instance, Term)

    def Box(self, name, dom, cod):  # pylint: disable=invalid-name
        """A morphism of the law."""
        return Term(self.category.Box(name, dom, cod), name, bare=True)

    def Equation(self, *terms):  # pylint: disable=invalid-name
        """The sides of the law."""
        return [terms]

    def tuple_equation(self, *terms):
        """The sides of a law about several terms at once."""
        return list(zip(*terms, strict=True))

    def __getattr__(self, name):
        value = getattr(self.category, name)
        if name == "ob" or not callable(value):
            return value

        def operation(*args, **kwargs):
            result = value(*map(plain, args), **kwargs)
            if not isinstance(result, monoidal.Diagram):
                return result
            call = ", ".join(map(source, args))
            return Term(result, f"{name}({call})", framed(result), depth=1)
        return operation
