"""
Draw how the two sides of a law were built when they are equal on the nose.

Such sides are the same diagram, so their pictures say nothing about the law,
e.g. ``(f >> g) >> h`` and ``f >> (g >> h)``. Running the law on terms that
remember the operations they come from gives each side its formula, and its
picture a dotted frame around the result of each operation, except for an
infix one that is the last or has frames inside already. The frames are laid
over one drawing of the diagram, so that nothing else tells the sides apart.

An operator such as the dagger does more than group: its frame is labelled and
holds the diagram it applies to, e.g. ``f >> g`` for ``(f >> g).dagger()``, so
that the wires change type across the frame. The sides of a law with an
operator are drawn as they were built, without the frames that only group.
"""

import inspect
import re

from matplotlib.patches import Rectangle

from discopy import abc, monoidal
from discopy.drawing import side_by_side
from discopy.drawing.backend import TRANSPARENT, Matplotlib
from discopy.utils import text_width

DOTTED = "#e67e00"
"""The colour of the frames, which no axiom uses for anything else."""

OUTSIDE_IN = "whisker", "trace", "feedback"
"""The operations that draw something around their diagram, frames included."""

LABELS = {"dagger": r"$\dagger$", "delay": r"$\partial$"}
"""The label of an operator on its frame, its name by default."""


def framed(diagram, label="", **boundary):
    """Put a diagram in a frame, with another boundary for an operator."""
    return diagram.bubble(draw_as_square=True, bubble_colour=DOTTED,
                          drawing_name=label, **boundary)


def is_dotted(box):
    """Whether a box of a drawing is the top or the bottom of a frame."""
    return (box.bubble_opening or box.bubble_closing) and any(
        getattr(wire, "bubble_colour", None) == DOTTED
        for wire in box.dom.inside + box.cod.inside)


class Frame:
    """
    What a frame of a picture has inside, by the names its nodes have in the
    drawing of the diagram without any frame.

    Parameters
    ----------
    boxes : set of int
        The indices of the boxes inside.
    wires : list of pairs
        The two ends of each wire that comes in from above.
    level : int
        How many frames there are from the innermost one to this one.
    before : int
        How many boxes come before it.
    """
    def __init__(self, before):
        self.boxes, self.wires, self.level, self.before = set(), [], 1, before


def frames(picture):
    """List the frames in a picture, the inner ones first."""
    drawing = picture.to_drawing()
    index, stack, result = {}, [], []
    for j, box in enumerate(drawing.boxes):
        if not is_dotted(box):
            index[j] = len(index)
            for _, frame in stack:
                frame.boxes.add(index[j])
        elif box.bubble_opening:
            stack.append((j, Frame(len(index))))
        else:
            result.append(stack.pop())
            for _, frame in stack:
                frame.level = max(frame.level, result[-1][1].level + 1)

    def end(node, step):
        while node.kind.startswith("box") and node.j not in index:
            node, = step(node)
        return node.kind, node.i, index.get(node.data.get("j"))

    for j, frame in result:
        frame.wires = [
            tuple(end(node, step) for step in (
                drawing.graph.predecessors, drawing.graph.successors))
            for node in drawing.nodes
            if node.kind == "box_cod" and node.j == j
            and 0 < node.i < len(drawing.boxes[j].cod) - 1]
    return [frame for _, frame in result]


def spread(drawing, gap):
    """Leave at least a ``gap`` above and below each box, for the frames."""
    rows = {}
    for node, point in drawing.positions.items():
        if "box" in node.kind:
            box = drawing.box_nodes[node.j]
            rows.setdefault(drawing.positions[box].y, []).append(point.y)
    shifts, shift, below = {}, 0, 0
    for row, heights in sorted(rows.items()):
        shift += max(0, gap - min(heights) + below)
        shifts[row], below = shift, max(heights)
    shift += max(0, gap - drawing.height + below)
    result = drawing.relabel_nodes(positions={
        node: point.shift(y=(
            0 if node.kind == "cod" else shift if node.kind == "dom"
            else shifts[drawing.positions[drawing.box_nodes[node.j]].y]))
        for node, point in drawing.positions.items()})
    result.height += shift
    return result


def rectangle(frame, drawing):
    """The left, bottom, right and top of a frame over a drawing."""
    ends, labels = {}, {}
    for node, point in drawing.positions.items():
        end = node.kind, node.data.get("i"), node.data.get("j")
        ends[end], labels[end] = point, .25
        if node.kind == "box_cod":
            labels[end] = max(.25, .15 + text_width(str(node.x)))
    ports = {j: {end: point for end, point in ends.items() if end[2] == j}
             for j, _ in enumerate(drawing.boxes)}
    margin = .1 * frame.level
    xs = [x for j in frame.boxes for end, port in ports[j].items()
          for x in (port.x - .25, port.x + labels[end])] + [
        x for wire in frame.wires for end in wire
        for x in (ends[end].x - .25, ends[end].x + .25)]
    if frame.boxes:
        ys = [port.y for j in frame.boxes for port in ports[j].values()]
        # The labels of the outputs are inside.
        bottom, top = min(ys) - .2, max(ys)
    elif frame.wires:
        above, below = (
            ports.get(j, {}).values()
            for j in (frame.before - 1, frame.before))
        above = min((port.y for port in above), default=drawing.height)
        below = max((port.y for port in below), default=0)
        middle = (above + below) / 2 - .05
        bottom, top = middle - .1, middle + .1
    else:  # The empty diagram, beside whatever comes after or before it.
        middle, height = drawing.width / 2, drawing.height / 2
        if drawing.boxes:
            middle += (drawing.width / 2 + .35) * (1 if frame.before else -1)
        xs = [middle - .2, middle + .2]
        bottom, top = height - .2, height + .2
    return (min(xs) - margin, bottom - margin,
            max(xs) + margin, top + margin)


def overlay(terms):
    """
    The drawing all the sides of a law are equal to, with a rectangle for each
    frame of each side: only the rectangles tell the sides apart.
    """
    nested = [frames(term.picture) for term in terms]
    inside = [frame for side in nested for frame in side]
    gap = .35 + .2 * max((frame.level for frame in inside), default=1) + (
        .3 * any(not frame.boxes for frame in inside))
    layout = spread(terms[0].diagram.to_drawing(), gap)
    sides = [[rectangle(f, layout) for f in side] for side in nested]
    pad = .05 + max((
        max(0, -left, right - layout.width)
        for side in sides for left, _, right, _ in side), default=0)
    layout = layout.relabel_nodes(positions={
        node: point.shift(x=pad) for node, point in layout.positions.items()})
    layout.width += 2 * pad
    if layout.is_empty:  # An equation leaves out a side with nothing in it.
        blank = monoidal.Box("", monoidal.Ty(), monoidal.Ty(),
                             draw_as_spider=True, color=TRANSPARENT)
        blank = blank.to_drawing().stretch(layout.height - 1)
        blank.width, layout = layout.width, blank
    return layout, [[(left + pad, bottom, right + pad, top)
                     for left, bottom, right, top in side] for side in sides]


def draw(layout, sides, path, symbols=()):
    """Save the sides of a law, i.e. one layout under different frames."""
    drawings = [
        side_by_side(*(i + 1) * [layout], symbols=symbols[:i])
        for i, _ in enumerate(sides)]
    canvas = Matplotlib(figsize=(drawings[-1].width, drawings[-1].height))
    for drawing, side in zip(drawings, sides):
        shift = drawing.width - layout.width
        for left, bottom, right, top in side:
            canvas.axis.add_patch(Rectangle(
                (left + shift, bottom), right - left, top - bottom,
                fill=False, edgecolor=DOTTED, linestyle=(0, (3, 3)),
                zorder=5))
    drawings[-1].draw(path=str(path), backend=canvas)


def draw_dotted(term, path):
    """
    Save a diagram or an equation, the frames of its operators dotted. The
    halves of a bottom edge are turned to start with a dot where they meet.
    """
    term.draw(path=str(path))
    svg = re.sub(
        r'M (\S+ \S+) \nQ \1 (\S+ \S+) \n("[^>]*stroke: ' + DOTTED + ")",
        r"M \2 \nQ \1 \1 \n\3", path.read_text())
    path.write_text(re.sub(
        f"(stroke: {DOTTED})", r"\1; stroke-dasharray: 3 3", svg))


def source(value):
    """The formula of an argument."""
    if isinstance(value, Term):
        return value.formula
    if isinstance(value, (list, tuple, range)):
        return f"[{', '.join(map(source, value))}]"
    return str(int(value) if isinstance(value, abc.Nat) else value)


def arguments(*args, **kwargs):
    """The formula of the arguments of an operation."""
    return ", ".join([*map(source, args), *(
        f"{key}={source(value)}" for key, value in kwargs.items())])


def plain(value):
    """The diagram a term stands for."""
    if isinstance(value, (list, tuple)):
        return type(value)(map(plain, value))
    return value.diagram if isinstance(value, Term) else value


class Term:
    """
    A diagram with the formula it was built by.

    Parameters
    ----------
    diagram : monoidal.Diagram
        The diagram itself.
    formula : str
        The expression that built it.
    picture : monoidal.Diagram, optional
        The diagram with a frame around each operation inside it.
    infix : str
        The last operation, if it is written between its terms.
    bare : bool
        Whether the picture has no frame yet.
    labelled : bool
        Whether the picture has the frame of an operator, hence no other.
    """
    # pylint: disable-next=too-many-arguments,too-many-positional-arguments
    def __init__(self, diagram, formula, picture=None,
                 infix="", bare=False, labelled=False):
        self.diagram, self.formula = diagram, formula
        self.picture = diagram if picture is None else picture
        self.infix, self.bare, self.labelled = infix, bare, labelled

    @property
    def argument(self):
        """The picture without the frames that group, but an empty one."""
        empty = not self.diagram.boxes and not self.diagram.dom
        return self.picture if self.labelled or empty else self.diagram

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
        labelled = left.labelled or right.labelled
        return Term(
            operator(left.diagram, right.diagram),
            f"{left.operand(symbol)} {symbol} "
            f"{right.operand(symbol, right=True)}",
            operator(left.argument, right.argument) if labelled
            else operator(left.inner, right.inner), symbol,
            bare=left.bare and right.bare and not (
                left.infix or right.infix), labelled=labelled)

    def __rshift__(self, other):
        return self.infixed(">>", other)

    def __matmul__(self, other):
        return self.infixed("@", other)

    def __rmatmul__(self, other):
        return self.infixed("@", other, flip=True)

    def apply(self, name, result, *args, **kwargs):
        """The result of an operation named after its attribute."""
        labelled = self.labelled or name not in OUTSIDE_IN
        if name not in OUTSIDE_IN:
            label = LABELS.get(name, name)
            if args:
                label = f"${label.strip('$')}^{{{args[0]}}}$"
            picture = framed(
                self.argument, label, dom=result.dom, cod=result.cod)
        elif labelled:
            picture = getattr(self.picture, name)(*args, **kwargs)
        else:
            picture = framed(getattr(self.inner, name)(*args, **kwargs))
        formula = f"{self.operand(".")}.{name}"
        if callable(getattr(self.diagram, name)):
            formula += f"({arguments(*args, **kwargs)})"
        return Term(result, formula, picture, labelled=labelled)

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
            result = value(*map(plain, args), **{
                key: plain(arg) for key, arg in kwargs.items()})
            if not isinstance(result, monoidal.Diagram):
                return result
            formula = f"{name}({arguments(*args, **kwargs)})"
            return Term(result, formula, framed(result))
        return operation
