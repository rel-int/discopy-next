# -*- coding: utf-8 -*-

"""
Rewrites, i.e. the 2-cells between diagrams, composed from steps.

A :class:`Rewrite` is parametrised by the class of its diagrams, as
:class:`~discopy.cmap.CMap` is, and each level of the hierarchy has its own,
e.g. ``monoidal.Rewrite = Rewrite[monoidal.Diagram]``, with the steps of its
axioms defined in its module.

The objects of the category :class:`Rewrite` are diagrams and its arrows are
sequences of :class:`Layer`, each a diagram with holes, its ``context``,
where every hole is filled by a :class:`Step`, a generating 2-cell, e.g. an
:class:`~discopy.monoidal.Interchange` or a :class:`~discopy.braided.Slide` of
a box through a braid. Each step
of a layer happens at once, so that a rewrite can rewrite in parallel.

Rewrites form a precategory :cite:p:`ForestMimram22`, see
:class:`~discopy.abc.Precategory`: they compose vertically
with ``>>``, as in :mod:`~discopy.cat`, and they are whiskered by diagrams
(:meth:`Rewrite.whisker`) and tensored (:meth:`Rewrite.tensor`), but they do
not satisfy the interchange law of a 2-category. Their equality is strict:
two rewrites are equal when their layers are, so the two orders in which two
steps can happen one after the other differ, as do both and doing them at
once. The axioms of the free monoidal 2-category, e.g. the naturality of the
interchanger, are not checked.

The construction iterates: the objects of ``Rewrite[Rewrite[Diagram]]`` are
rewrites and its arrows rewrites of rewrites, e.g. a 4-cell between the two
interchangers of two scalars, whose layers are rewrites with holes filled by
a :class:`Functor` of rewrites, see :meth:`Layer.fill`, and whiskered by
cells of every lower dimension. The equation of the cells of a precategory is
a cell one dimension up, an :class:`Equation`, which the laws of
:class:`~discopy.abc.Precategory` return.

Drawing a rewrite is a pseudofunctor into animations, see
:meth:`Rewrite.to_gif`: the frame of a layer at time ``t`` is the drawing of
its context with each hole drawn by the frame of its step at time ``t``, see
:meth:`Step.frame`. The last frame of a layer and the first of the next are
both drawings of the same diagram, laid out around different holes, so they
need not be equal: the animation plays the laxator from one to the other,
see :meth:`~discopy.drawing.Drawing.interpolate`.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Rewrite
    Layer
    Step
    Equation
    Functor

Example
-------
Two interchangers take one scalar round the other: the side each one goes
is an argument of the step, since both interchangers of two scalars have the
same domain and codomain.

>>> from discopy.monoidal import Box, Interchange, Ty
>>> s0, s1 = Box("s0", Ty(), Ty()), Box("s1", Ty(), Ty())
>>> loop = Interchange(s0, s1, left=True) >> Interchange(s1, s0, left=True)
>>> print(loop)
Interchange(s0, s1, left=True) >> Interchange(s1, s0, left=True)
>>> assert loop.dom == s0 >> s1 == loop.cod
>>> assert Interchange(s0, s1).dom == Interchange(s0, s1, left=True).dom
>>> _ = loop.to_gif(tween=12, timestep=60, loop=True,
...     doctest="docs/_static/rewrite/eckmann-hilton.gif")

.. image:: /_static/rewrite/eckmann-hilton.gif
    :align: center

The steps that normalise a diagram are a rewrite, and so is the way from one
diagram to another through their normal form:

>>> X = Ty("X")
>>> f, g, h = Box("f", X, X), Box("g", X @ X, X), Box("h", X, X @ X)
>>> source = f @ X @ X >> X @ g >> X @ h
>>> target = X @ g >> X @ h >> f @ X @ X
>>> rewrite = source.normalization() >> target.normalization().dagger()
>>> for layer in rewrite.inside: print(layer)
Interchange(f, g, left=True) >> X @ h
X @ g >> Interchange(f, h, left=True)
>>> _ = rewrite.to_gif(tween=8, timestep=80, loop=True,
...     doctest="docs/_static/rewrite/planar-isotopy.gif")

.. image:: /_static/rewrite/planar-isotopy.gif
    :align: center
"""

from __future__ import annotations

from collections.abc import Callable
from copy import copy
from functools import partial
from typing import TYPE_CHECKING

from discopy import abc, cat, messages
from discopy.drawing import Drawing, Node, Point, to_gif
from discopy.drawing.planegraph import between
from discopy.testable import Serialisable, TestableGeneric
from discopy.utils import (
    AxiomError, NamedGeneric, assert_isinstance, classproperty, category)

if TYPE_CHECKING:
    import manim
    import sympy

    from discopy import monoidal
    from discopy.manim import Canvas, Script


class Parallel[category](NamedGeneric):
    """
    The cells of a ``category`` in one hom, from and to its
    :meth:`boundary`, which the property matrix draws the objects of a law of
    rewrites from, see :meth:`Rewrite.typeparams`: a step goes between
    parallel cells only, and objects drawn each with its own boundary are
    seldom parallel.

    Called with no arguments, it is the identity cell on the boundary, the
    unit a cell of the category is whiskered by as the identity, see
    :meth:`~discopy.abc.Precategory.whisker_unit`.

    >>> from discopy.monoidal import Diagram, Ty
    >>> assert Parallel[Diagram].boundary() == Ty("x")
    >>> assert Parallel[Rewrite[Diagram]].boundary() == Diagram.id(Ty("x"))
    >>> assert Parallel[Diagram]() == Diagram.id(Ty("x"))
    """
    def __new__(cls):
        return cls.category.id(cls.boundary())

    @classmethod
    def boundary(cls):
        """ The object named ``x``, or the identity on the boundary of the
        cells one dimension down for a category of rewrites. """
        if issubclass(cls.category, Rewrite):
            return cls.category.ob.id(Parallel[cls.category.ob].boundary())
        return cls.category.ob("x")

    @classmethod
    def strategy(cls):
        """ The cells of the category from and to the :meth:`boundary`. """
        return cls.category.strategy(dom=cls.boundary(), cod=cls.boundary())


def above(cell, category: type) -> bool:
    """
    Whether a cell is of higher dimension than the cells of a ``category``,
    i.e. a rewrite of them, or of rewrites of them, and so on.

    Parameters:
        cell : Any cell, e.g. a type, a diagram or a rewrite.
        category : The category of the cells to compare with.

    >>> from discopy.monoidal import Box, Diagram, Interchange, Ty
    >>> f = Box("f", Ty(), Ty())
    >>> step = Interchange(f, f)
    >>> assert above(step, Diagram) and not above(f, Diagram)
    >>> assert above(Step("s", step, step), Diagram)
    >>> assert not above(step, type(step).ar)
    """
    ar = getattr(cell, "ar", None)
    while isinstance(ar, type) and issubclass(ar, Rewrite):
        ar = ar.category
        if ar is category:
            return True
    return False


class Layer[category](cat.Box, TestableGeneric):
    """
    A layer of a rewrite of diagrams of the ``category``, taken from the
    ``context`` when not given: a diagram in which each box with
    a :class:`Step` as ``data`` is a hole, the :attr:`Step.hole` of that
    step. Its domain is the context with each hole replaced by the domain of
    its step and its codomain the same with their codomains.

    Parameters:
        context : The diagram with holes, or for a rewrite of rewrites the
            rewrite with holes, its steps with a step as ``data``, see
            :meth:`holes`.

    Example
    -------
    >>> from discopy.monoidal import Box, Diagram, Interchange, Ty
    >>> X = Ty("X")
    >>> f, g = Box("f", X, X), Box("g", X, X)
    >>> step = Interchange(f, g)
    >>> layer = Layer(f @ X >> step.hole)
    >>> assert type(layer) is Layer[Diagram]
    >>> print(layer, "|", layer.dom, "|", layer.cod)
    f @ X >> Interchange(f, g) | f @ X >> X @ f >> g @ X \
| f @ X >> g @ X >> X @ f
    >>> assert layer.steps == (step, )
    """
    ob = classproperty(lambda cls: cls.category)
    serialised_attrs = ("context", )

    def __new__(cls, context: monoidal.Diagram | Rewrite):
        return object.__new__(
            cls if cls.category is not None else cls[context.ar])

    @classmethod
    def checked_params(cls) -> tuple:
        """ None, a layer is checked with its rewrites, see
        :meth:`Rewrite.checked_params`. """
        return ()

    def __init__(self, context: monoidal.Diagram | Rewrite):
        self.context = context
        dom = self.fill(lambda step: step.dom)
        cod = self.fill(lambda step: step.cod)
        cat.Box.__init__(  # its objects are diagrams, not cat.Ob
            self, str(context), dom, cod)  # ty: ignore[invalid-argument-type]

    @property
    def steps(self) -> tuple[Step, ...]:
        """
        The steps of the holes, in the order of the boxes, those inside the
        args of a box in the order of its args, e.g. a hole inside a bubble.

        >>> from discopy.monoidal import Box, Interchange, Ty
        >>> X = Ty("X")
        >>> f, g = Box("f", X, X), Box("g", X, X)
        >>> step = Interchange(f, g)
        >>> layer = Layer(step.hole.bubble() >> f @ X)
        >>> assert layer.steps == (step, )
        >>> assert layer.dom == step.dom.bubble() >> f @ X
        """
        return tuple(self.holes(self.context))

    @staticmethod
    def holes(diagram: monoidal.Diagram | Rewrite):
        """
        The steps of the holes of a diagram, inside the args of its boxes too,
        or of a rewrite: those of its steps with a :class:`Step` as ``data``,
        each the :attr:`Step.hole` of a step one dimension up.

        Parameters:
            diagram : The diagram or the rewrite with holes.

        >>> from discopy.monoidal import Box, Interchange, Ty
        >>> X = Ty("X")
        >>> step = Interchange(Box("f", X, X), Box("g", X, X))
        >>> assert list(Layer.holes(step.hole.bubble().bubble())) == [step]
        >>> up = Step("up", step, step)
        >>> assert list(Layer.holes(up.hole)) == [up]
        """
        if isinstance(diagram, Rewrite):
            for layer in diagram.inside:
                yield from (
                    step.data for step in layer.steps
                    if isinstance(step.data, Step))
            return
        for box in diagram.boxes:
            if isinstance(box.data, Step):
                yield box.data
            for arg in getattr(box, "args", ()):
                yield from Layer.holes(arg)

    def fill(self, side, functor=None) -> monoidal.Diagram | Rewrite:
        """
        The context with each hole replaced by ``side`` of its step, and the
        rest sent by ``functor``, the identity by default: the image of the
        context by its ``Functor``, a
        :class:`monoidal.Functor <discopy.monoidal.Functor>` when it is a
        diagram and a :class:`rewrite.Functor <Functor>` when it is a
        rewrite, i.e. when the layer is a cell of dimension four or more.

        Parameters:
            side : The function from a step to the diagram in its hole, or
                to the rewrite when the context is a rewrite.
            functor : The functor on the cells one dimension down that sends
                the context around the holes, if any.
        """
        factory_ = self.context.ar
        below = functor.lower if isinstance(functor, Functor) else functor
        return self.context.Functor(
            ob_map=below or (lambda x: x),
            ar_map=lambda box: side(box.data) if isinstance(box.data, Step)
            else box if functor is None else functor(box),
            dom=factory_, cod=factory_ if functor is None else functor.cod
        )(self.context)

    def frame(self, t: float, blank: bool = False) -> Drawing:
        """
        The drawing of the context with each hole drawn by the frame of its
        step at time ``t``, see :meth:`Step.frame`, a box with holes inside
        its args drawn around their frames, e.g. a bubble. With ``blank``,
        the hole of a substitution, see :attr:`Step.is_substitution`, is a
        box with nothing drawn the size of its frame, see
        :meth:`~discopy.drawing.Drawing.blank`.

        Parameters:
            t : The fraction of the way, from ``0`` to ``1``.
            blank : Whether to leave the holes of substitutions blank.

        >>> from discopy.monoidal import Box, Interchange, Ty
        >>> X = Ty("X")
        >>> f, g = Box("f", X, X), Box("g", X, X)
        >>> layer = Layer(Interchange(f, g).hole.bubble())
        >>> assert layer.frame(0) == layer.dom.to_drawing()
        >>> layer = Layer(f @ X >> Step("s", f, g >> g).hole @ X)
        >>> blank = layer.frame(1, blank=True)
        >>> assert blank.boxes[1].blanked == (g >> g).to_drawing()
        >>> assert blank.width == layer.frame(1).width
        """
        # pylint: disable-next=import-outside-toplevel  # it imports this
        from discopy.monoidal import Functor

        def ar_map(box):
            if isinstance(box.data, Step):
                frame = box.data.frame(t)
                return frame.blank()\
                    if blank and box.data.is_substitution else frame
            if any(next(self.holes(arg), None) for arg in box.args):
                return box.to_drawing([functor(arg) for arg in box.args])
            return box.to_drawing()
        functor = Functor(ob_map=lambda x: x.to_drawing(), ar_map=ar_map,
                          dom=self.context.ar, cod=Drawing)
        return functor(self.context)

    @property
    def is_substitution(self) -> bool:
        """
        Whether every step of the layer is a substitution, see
        :attr:`Step.is_substitution`, which :meth:`to_manim` animates.

        >>> from discopy.monoidal import Box, Ty
        >>> X = Ty("X")
        >>> f, g = Box("f", X, X), Box("g", X, X)
        >>> assert Layer(Step("s", f, g >> f).hole @ X).is_substitution
        >>> assert not Layer(f @ X).is_substitution
        """
        return bool(self.steps) and all(
            step.is_substitution for step in self.steps)

    def to_manim(  # pylint: disable=too-many-locals  # the three phases
            self, canvas: Canvas, easing: str = "rewrite"
    ) -> Callable[[float], "manim.VGroup"]:
        """
        The animation of a layer of substitutions, see
        :attr:`is_substitution`, as a function from time, from ``0`` to
        ``1``, to manim mobjects, which needs manim: a dashed outline
        appears around the domain of each step, which shrinks to the centre
        of its hole by the first half of the way, its labels dropped once
        a third of its size, and its codomain grows out of it by the second,
        while each node of the context moves in a straight line from where
        it is around one to where it is around the other, see :meth:`frame`
        with ``blank``, so that the wires of the two sides are never drawn
        at once, and the outline fades.

        By default, the outline fades in over the first tenth of the way and
        out over the last, while the drawing stands still, and the motion
        between starts and stops at rest. With ``easing="steady"``, as in
        :meth:`Rewrite.to_manim`, the drawing moves at one speed from the
        start of the way to its end, the outline fading in over its first
        quarter and out over its last, so that a substitution keeps the speed
        of the moves around it.

        Parameters:
            canvas : The canvas each frame is drawn on, e.g. that of
                :meth:`Rewrite.to_script`.
            easing : ``"steady"`` to move all the way, the outline over
                the motion, else to stand still while the outline fades.

        Example
        -------
        >>> from discopy.monoidal import Box, Rewrite, Ty
        >>> X = Ty("X")
        >>> f, g = Box("f", X, X), Box("g", X, X)
        >>> step = Step("s", f, g >> g)
        >>> from discopy.manim import Canvas
        >>> height, params = step.canvas(step.frames(2))
        >>> layer, = step.inside
        >>> move = layer.to_manim(Canvas(height, **params))  # doctest: +EXTRA
        >>> print(*(type(move(t)[-1]).__name__ for t in (0, .5, 1)))
        VMobjectFromSVGPath DashedVMobject VMobjectFromSVGPath
        """
        # pylint: disable-next=import-outside-toplevel  # it needs manim
        from manim import (
            BLACK, DL, WHITE, DashedVMobject, Rectangle, config, smooth)
        # pylint: disable-next=import-outside-toplevel  # it imports this
        from discopy.drawing.backend import Backend
        # pylint: disable-next=import-outside-toplevel  # it imports this
        from discopy.manim import background
        height, params = canvas.height, canvas.params
        ends = [self.frame(side, blank=True) for side in (0, 1)]

        def colour():  # read as each frame is drawn, under its config
            return WHITE if Backend.readable_foreground(
                config.background_color.to_hex()) == "white" else BLACK

        fulls = [self.frame(side) for side in (0, 1)]

        def owners(side):  # each box of fulls[side]: its box of ends[side]
            result, shift = {}, 0
            for j, box in enumerate(ends[side].boxes):
                size = len(box.blanked.boxes) if hasattr(box, "blanked") else 1
                result.update({j + shift + k: (j, hasattr(box, "blanked"))
                               for k in range(size)})
                shift += size - 1
            return result
        owned = [owners(side) for side in (0, 1)]
        rectangles = [{j: fulls[side].rectangle(j)
                       for j, (_, inside) in owned[side].items() if inside}
                      for side in (0, 1)]

        def quiet(drawing, owner):
            """ The drawing with no label on the boxes and wires of holes. """
            def unlabelled(node):
                if node.kind == "box":
                    box = copy(node.box)
                    box.drawing_name = ""
                    return Node("box", **dict(node.data, box=box))
                wires = tuple(map(copy, node.x.inside))
                for wire in wires:
                    wire.skip_label = True
                return Node(node.kind, **dict(node.data, x=type(node.x)(
                    *wires)))
            mapping = {node: unlabelled(node) for node in drawing.nodes
                       if node.kind in ("box", "box_cod")
                       and owner[node.j][1]}
            result = drawing.relabel_nodes(mapping)
            result.boxes = tuple(
                mapping.get(node, node).box for node in drawing.box_nodes)
            return result

        def substituted(s):
            blank = ends[0].relabel_nodes(positions={
                node: between(p, ends[1].positions[node], s)
                for node, p in ends[0].positions.items()}).resized(*ends, s)
            side, scale = (0, 1 - 2 * s) if s < .5 else (1, 2 * s - 1)
            full, owner = fulls[side], owned[side]

            def inward(k, p):  # p in the hole k, scaled towards its centre
                start = ends[side].positions[ends[side].box_nodes[k]]
                centre = blank.positions[blank.box_nodes[k]]
                return Point(centre.x + scale * (p.x - start.x),
                             centre.y + scale * (p.y - start.y))

            def position(node, p):
                j = node.data.get("j")
                if j is None:
                    return blank.positions[node]
                k, inside = owner[j]
                return inward(k, p) if inside else blank.positions[
                    Node(node.kind, **dict(node.data, j=k))]
            result = full.relabel_nodes(positions={
                node: position(node, p) for node, p in full.positions.items()})
            if scale < 1 / 3:  # its labels would pile up at the centre
                result = quiet(result, owner)
            result.add_nodes({
                Node(f"box-corner-{a}{b}", j=j): inward(owner[j][0], Point(
                    corners[a].x, corners[b].y))
                for j, corners in rectangles[side].items()
                for a in range(2) for b in range(2)})
            result.width, result.height = blank.width, blank.height
            return result, blank

        def frame(t):  # pylint: disable=too-many-locals
            if easing == "steady":
                s, opacity = t, smooth(min(1, 4 * t, 4 - 4 * t))
            else:
                s = smooth(min(1, max(0, (t - .1) / .8)))
                opacity = smooth(min(1, 10 * t, 10 - 10 * t))
            drawing, blank = substituted(s)
            drawing = drawing.stretch(height - drawing.height)
            blank = blank.stretch(height - blank.height)
            result = canvas.draw(drawing)
            if not opacity:
                return result
            (cx, cy), corner = (
                params["xlim"][1], params["ylim"][1]), result.get_corner(DL)

            def place(x, y):
                if params["left_to_right"]:
                    x, y = height - y, drawing.width - x
                return corner + (x / cx * result.width, y / cy * result.height,
                                 0)
            for j, box in enumerate(ends[0].boxes):
                if not hasattr(box, "blanked"):
                    continue
                centre, sizes = blank.positions[blank.box_nodes[j]], [
                    (end.boxes[j].blanked.width, end.boxes[j].blanked.height)
                    for end in ends]
                w, h = (a + s * (b - a) for a, b in zip(*sizes))
                low, high = (place(centre.x - w / 2, centre.y - h / 2),
                             place(centre.x + w / 2, centre.y + h / 2))
                outline = Rectangle(width=abs(high[0] - low[0]),
                                    height=abs(high[1] - low[1]))
                with background(canvas.background_color):
                    result.add(DashedVMobject(
                        outline.move_to((low + high) / 2),
                        num_dashes=round(8 * max(sum(size) for size in sizes)))
                        .set_stroke(colour(), 2, opacity))
            return result
        return frame

    def dagger(self) -> Layer:
        """ The layer in the same context, with each step reversed. """
        return type(self)(self.fill(lambda step: step.dagger().hole))

    def locate(self, i: int, n: int = 1) -> int:
        """
        The index in the context of the layers ``i`` to ``i + n`` of the
        codomain, when they are in no hole and every layer of the context
        has one box.

        Parameters:
            i : The index of the first layer of the codomain.
            n : The number of layers.

        Raises:
            AxiomError : When one of the layers is in a hole, or a layer of
                the context has more than one box.

        Example
        -------
        >>> from discopy.monoidal import Box, Interchange, Ty
        >>> X = Ty("X")
        >>> f, g = Box("f", X, X), Box("g", X, X)
        >>> step = Interchange(f, g).whisker(left=f @ X, right=f @ X)
        >>> layer, = step.inside
        >>> print(layer)
        f @ X >> Interchange(f, g) >> f @ X
        >>> layer.locate(3)
        2
        >>> layer.locate(1)
        Traceback (most recent call last):
        ...
        discopy.utils.AxiomError: Layer 1 of ... is in a hole.
        """
        index, at = {}, 0
        for k, layer in enumerate(self.context.inside):
            if len(layer.boxes) != 1:
                raise AxiomError(messages.NOT_ONE_BOX_IN.format(k, self))
            if isinstance(layer.boxes[0].data, Step):
                at += len(layer.boxes[0].data.cod)
            else:
                index[at] = k
                at += 1
        if i not in index or any(
                index.get(i + t) != index[i] + t for t in range(n)):
            raise AxiomError(messages.IN_A_HOLE.format(i, self))
        return index[i]

    def position(self, other: Layer) -> tuple[int, int, Step]:
        """
        The index ``k`` of the hole of ``other``, a layer after this one
        with one step, the index ``q`` in this context of the layers that
        step rewrites, see :meth:`locate`, and the step.

        Parameters:
            other : The layer after, with one step.

        Raises:
            AxiomError : When ``other`` does not have one step, or its step
                rewrites a layer that this one rewrites.

        Example
        -------
        >>> from discopy.monoidal import Box, Interchange, Ty
        >>> X = Ty("X")
        >>> f, g = Box("f", X, X), Box("g", X, X)
        >>> first = Interchange(f, g).whisker(right=f @ X >> X @ g)
        >>> then = Interchange(f, g, left=True).whisker(left=first.cod[:2])
        >>> k, q, step = first.inside[0].position(then.inside[0])
        >>> print(k, q, step)
        2 1 Interchange(f, g, left=True)
        """
        holes = [k for k, layer in enumerate(other.context.inside)
                 if any(isinstance(box.data, Step) for box in layer.boxes)]
        if len(holes) != 1 or len(other.steps) != 1:
            raise AxiomError(messages.NOT_ONE_STEP.format(other))
        (k, ), (step, ) = holes, other.steps
        return k, self.locate(k, len(step.dom)), step

    def commute(self, other: Layer) -> tuple[Layer, Layer]:
        """
        The layers ``other`` then ``self`` that rewrite as ``self`` then
        ``other``, when ``other`` has one step and does nothing to the
        layers ``self`` rewrites: an instance of the interchange law, which
        the equality of rewrites does not quotient by, see :class:`Rewrite`.

        Parameters:
            other : The layer after, with one step.

        Raises:
            AxiomError : As :meth:`position`.

        Example
        -------
        >>> from discopy.monoidal import Box, Interchange, Ty
        >>> X = Ty("X")
        >>> f, g = Box("f", X, X), Box("g", X, X)
        >>> first = Interchange(f, g).whisker(right=f @ X >> X @ g)
        >>> then = Interchange(f, g, left=True).whisker(left=first.cod[:2])
        >>> before, after = first.inside[0].commute(then.inside[0])
        >>> print(before)
        X @ f >> g @ X >> Interchange(f, g, left=True)
        >>> print(after)
        Interchange(f, g) >> X @ g >> f @ X
        >>> assert (before.dom, after.cod) == (first.dom, then.cod)
        """
        k, q, step = self.position(other)
        r = q + sum(len(box.data.dom) - 1 for box in self.context[:q].boxes
                    if isinstance(box.data, Step))
        before = type(self)(self.dom[:r] >> other.context[k:k + 1]
                            >> self.dom[r + len(step.dom):])
        after = type(self)(self.context[:q] >> other.cod[k:k + len(step.cod)]
                           >> self.context[q + len(step.dom):])
        return before, after

    def merge(self, other: Layer) -> Layer:
        """
        The layer doing the steps of ``self`` and the step of ``other`` at
        once, when ``other`` does nothing to the layers ``self`` rewrites.

        Parameters:
            other : The layer after, with one step.

        Raises:
            AxiomError : As :meth:`position`.

        Example
        -------
        >>> from discopy.monoidal import Box, Interchange, Ty
        >>> X = Ty("X")
        >>> f, g = Box("f", X, X), Box("g", X, X)
        >>> first = Interchange(f, g).whisker(right=f @ X >> X @ g)
        >>> then = Interchange(f, g, left=True).whisker(left=first.cod[:2])
        >>> both = first.inside[0].merge(then.inside[0])
        >>> print(both)
        Interchange(f, g) >> Interchange(f, g, left=True)
        >>> assert (both.dom, both.cod) == (first.dom, then.cod)
        """
        k, q, step = self.position(other)
        return type(self)(self.context[:q] >> other.context[k:k + 1]
                          >> self.context[q + len(step.dom):])

    def __eq__(self, other):
        return isinstance(other, Layer) and self.context == other.context

    def __hash__(self):
        return hash(self.context)

    def __repr__(self):
        return f"rewrite.Layer({self.context!r})"


@category
class Rewrite[category](cat.Arrow, abc.Precategory, TestableGeneric):
    """
    A rewrite of diagrams of the ``category`` is a sequence of composable
    :class:`Layer` from a diagram ``dom`` to a diagram ``cod``. Each level
    of the hierarchy has its own, its :attr:`Diagram.Rewrite
    <discopy.monoidal.Diagram.Rewrite>`, with the steps of its
    axioms, e.g. :class:`~discopy.monoidal.Interchange` from
    :mod:`~discopy.monoidal` up and :class:`~discopy.braided.Slide` from
    :mod:`~discopy.braided` up.

    Parameters:
        inside : The layers of the rewrite.
        dom : The diagram it rewrites.
        cod : The diagram it rewrites into.

    Example
    -------
    >>> from discopy import braided, monoidal
    >>> X = monoidal.Ty("X")
    >>> f = monoidal.Box("f", X, X)
    >>> assert monoidal.Rewrite is Rewrite[monoidal.Diagram]
    >>> assert type(monoidal.Interchange(f, f)).ar is monoidal.Rewrite
    >>> braided.Rewrite.id(f)
    Traceback (most recent call last):
    ...
    TypeError: Expected braided.Diagram, got monoidal.Box instead.
    """
    ob = classproperty(lambda cls: cls.category)
    Layer = classproperty(lambda cls: Layer[cls.category])
    str_transparency = Serialisable.str_transparency.failing(
        "the string of a rewrite does not read back, see next#1047")
    Box = classproperty(lambda cls: Step[cls.category])

    @classmethod
    def cast_ob(cls, x):
        """ A diagram of the category, which is not cast but checked. """
        assert_isinstance(x, cls.ob)
        return x

    @classmethod
    def checked_params(cls) -> tuple:
        """
        The rewrites the property matrix checks: those of monoidal diagrams,
        the 3-cells, and the rewrites of those, the 4-cells, so that it
        checks the laws of :class:`~discopy.abc.Precategory` in two
        dimensions with the same code.

        >>> from discopy.testable import Testable
        >>> from discopy.monoidal import Diagram
        >>> assert Rewrite[Rewrite[Diagram]] in Testable.enrolled()
        """
        # pylint: disable-next=import-outside-toplevel  # it imports this
        from discopy import monoidal
        return (monoidal.Diagram, Rewrite[monoidal.Diagram])

    @classmethod
    def typeparams(cls) -> tuple[type, type]:
        """
        The cells one dimension down, in one hom, see :class:`Parallel`,
        and the rewrites: a step goes between parallel cells only, so the
        property matrix draws every object of a law in the same hom.

        >>> from discopy.monoidal import Diagram, Ty
        >>> assert Rewrite[Diagram].typeparams()[0].boundary() == Ty("x")
        """
        return Parallel[cls.category], cls

    @classmethod
    def strategy(cls, **params):
        """
        The rewrites the rules of a precategory derive from free steps,
        see :meth:`~discopy.cat.Arrow.search`, between the cells ``dom``
        and ``cod`` when given, else from one hom, see :class:`Parallel`.

        >>> from hypothesis import find
        >>> from discopy.monoidal import Diagram
        >>> f = find(Rewrite[Diagram].strategy(), lambda f: len(f.inside) > 1)
        >>> assert f.dom.dom == f.dom.cod == Parallel[Diagram].boundary()
        """
        from hypothesis import strategies as st

        cells = Parallel[cls.category].strategy()
        dom, cod = params.pop("dom", None), params.pop("cod", None)
        return st.tuples(
            cells if dom is None else st.just(dom),
            cells if cod is None else st.just(cod)).flatmap(
                lambda boundary: cls.search(
                    dom=boundary[0], cod=boundary[1], **params))

    @classmethod
    def generator_strategy(cls, *, dom=None, cod=None, **_):
        """
        Free steps from ``dom`` to ``cod``, named by identifiers.

        >>> from hypothesis import find
        >>> from discopy.monoidal import Box, Diagram, Ty
        >>> f = Box("f", Ty("x"), Ty("x"))
        >>> step = find(Rewrite[Diagram].generator_strategy(dom=f, cod=f),
        ...             lambda _: True)
        >>> assert isinstance(step, Step) and step.dom == step.cod == f
        """
        from hypothesis import strategies as st

        return st.uuids().map(lambda uuid: Step(f"s_{uuid.hex}", dom, cod))

    @classmethod
    def Equation(cls, *terms, **params) -> cat.Equation:
        """
        The equation of the cells of a precategory is a cell one dimension
        up, see :class:`Equation`.

        >>> from discopy.monoidal import Box, Interchange, Rewrite, Ty
        >>> s0, s1 = Box("s0", Ty(), Ty()), Box("s1", Ty(), Ty())
        >>> left, right = Interchange(s0, s1, left=True), Interchange(s0, s1)
        >>> eh = Rewrite.Equation(left, right, name="eh")
        >>> assert (eh.dom, eh.cod) == (left, right) and not eh
        """
        return Equation[cls](  # ty: ignore[invalid-type-form]
            *terms, **params)

    @property
    def generator(self) -> cat.Box | None:
        """
        The step of a rewrite of one layer that is the hole of that step
        and nothing else, else its layer, so that a step is equal to the
        rewrite of its hole, as a box is equal to the diagram of its layer.

        >>> from discopy.monoidal import Box, Interchange, Rewrite, Ty
        >>> X = Ty("X")
        >>> step = Interchange(Box("f", X, X), Box("g", X, X))
        >>> assert Rewrite.id(step.dom) >> step == step
        >>> assert Rewrite(step.inside, step.dom, step.cod).generator == step
        """
        layer = super().generator
        if layer is None or isinstance(self, Step):
            return layer
        steps = layer.steps
        return steps[0] if len(steps) == 1 and layer.context == steps[0].hole\
            else layer

    def whisker(self, *, left=None, right=None) -> Rewrite:
        """
        The rewrite in the context ``left >> - >> right``, where each of
        them is a cell of any lower dimension: a cell one dimension down,
        e.g. a diagram for a rewrite of diagrams, is composed before and
        after each layer, and a cell lower still, e.g. a type, whiskers each
        layer in turn, i.e. is tensored on its left and right.

        Parameters:
            left : The cell on the left, if any.
            right : The cell on the right, if any.

        Example
        -------
        >>> from discopy.monoidal import Box, Interchange, Ty
        >>> X = Ty("X")
        >>> f, g = Box("f", X, X), Box("g", X, X)
        >>> step = Interchange(f, g).whisker(right=X).whisker(left=f @ X @ X)
        >>> print(step)
        f @ X @ X >> Interchange(f, g) @ X
        >>> print(step.cod)
        f @ X @ X >> g @ X @ X >> X @ f @ X

        A rewrite of rewrites is whiskered by rewrites, diagrams and types:

        >>> up = Step("up", Interchange(f, g), Interchange(f, g))
        >>> after = Interchange(g, f, left=True)
        >>> print(up.whisker(right=after).whisker(left=X).dom)
        X @ Interchange(f, g) >> X @ Interchange(g, f, left=True)

        For a rewrite of diagrams, ``whisker(left=f)`` composes ``f``
        before it, whereas ``f @ step`` tensors ``f`` beside it, as for any
        cell of lower dimension; a cell of higher dimension does not
        whisker:

        >>> assert Interchange(f, g).whisker(left=f @ X).dom\\
        ...     == f @ X >> Interchange(f, g).dom
        >>> assert (f @ Interchange(f, g)).dom == f @ Interchange(f, g).dom
        >>> Interchange(f, g).whisker(left=up)
        Traceback (most recent call last):
        ...
        TypeError: Cannot whisker Interchange(f, g) by up, a cell of higher \
dimension: whisker the higher cell instead, e.g. with @.
        """
        for other in (left, right):
            if above(other, self.category) or above(other, self.ar):
                raise TypeError(messages.WHISKER_BY_HIGHER.format(self, other))

        def around(cell):
            for side, other in (("left", left), ("right", right)):
                if other is None:
                    continue
                if not isinstance(other, self.category):
                    cell = cell.whisker(**{side: other})
                else:
                    cell = other >> cell if side == "left" else cell >> other
            return cell
        return self.ar(
            tuple(self.Layer(around(layer.context))
                  for layer in self.inside),
            around(self.dom), around(self.cod))

    def bubble(self, **params) -> Rewrite:
        """
        The rewrite inside a bubble, deep inference: each layer with its
        context in the bubble, see :meth:`~discopy.monoidal.Diagram.bubble`,
        from the bubble of the domain to that of the codomain.

        Parameters:
            params : Passed to :meth:`~discopy.monoidal.Diagram.bubble`.

        Example
        -------
        >>> from discopy.monoidal import Box, Interchange, Ty
        >>> X = Ty("X")
        >>> f, g = Box("f", X, X), Box("g", X, X)
        >>> inside = Interchange(f, g).bubble()
        >>> assert inside.dom == Interchange(f, g).dom.bubble()
        >>> assert inside.cod == Interchange(f, g).cod.bubble()
        >>> _ = inside.to_gif(tween=8, timestep=80, loop=True,
        ...     doctest="docs/_static/rewrite/bubble.gif")

        .. image:: /_static/rewrite/bubble.gif
            :align: center
        """
        return self.ar(
            tuple(self.Layer(layer.context.bubble(**params))
                  for layer in self.inside),
            self.dom.bubble(**params), self.cod.bubble(**params))

    def tensor(self, other: Rewrite | monoidal.Diagram) -> Rewrite:
        """
        The rewrites side by side, at once: the layers of both in turn, each
        tensored with the one of the other at the same position, the shorter
        padded with layers with no holes. A cell of lower dimension, e.g. a
        type or a diagram, is tensored on the right of each layer. Called
        with ``@``, which tensors a lower cell on the left too.

        Parameters:
            other : The rewrite or the cell on the right.

        Example
        -------
        >>> from discopy.monoidal import Box, Interchange, Ty
        >>> X = Ty("X")
        >>> f, g = Box("f", X, X), Box("g", X, X)
        >>> both = Interchange(f, g, left=True) @ Interchange(g, f, left=True)
        >>> layer, = both.inside
        >>> assert len(layer.steps) == 2
        >>> print(both.cod)
        X @ g @ X @ X >> f @ X @ X @ X >> X @ X @ X @ f >> X @ X @ g @ X
        >>> print((f @ Interchange(f, g)).dom)
        f @ X @ X >> X @ X @ f >> X @ g @ X
        """
        if above(other, self.ar):
            raise TypeError(messages.WHISKER_BY_HIGHER.format(self, other))
        if not isinstance(other, self.ar):
            return self.ar(
                tuple(self.Layer(layer.context @ other)
                      for layer in self.inside),
                self.dom @ other, self.cod @ other)
        length = max(len(self.inside), len(other.inside))

        def padded(rewrite):
            return rewrite.inside + (self.Layer(rewrite.cod), )\
                * (length - len(rewrite.inside))
        return self.ar(tuple(
            self.Layer(this.context @ that.context)
            for this, that in zip(padded(self), padded(other))),
            self.dom @ other.dom, self.cod @ other.cod)

    def __matmul__(self, other):
        return NotImplemented if above(other, self.ar) else self.tensor(other)

    def __rmatmul__(self, other):
        return self.ar(
            tuple(self.Layer(other @ layer.context)
                  for layer in self.inside),
            other @ self.dom, other @ self.cod)

    def foliation(self) -> Rewrite:
        """
        The rewrite with each step done as early as it can, at once with the
        steps of an earlier layer: a step goes up past each layer that does
        nothing to the layers it rewrites, see :meth:`Layer.commute`, and
        into the earliest of them, see :meth:`Layer.merge`. It is equal to
        the rewrite up to the interchange law, has the same steps, and its
        animation is shorter, see :meth:`to_gif`.

        Example
        -------
        >>> from discopy.monoidal import Box, Interchange, Ty
        >>> X = Ty("X")
        >>> f, g = Box("f", X, X), Box("g", X, X)
        >>> source = (f @ X @ X @ X >> X @ g @ X @ X
        ...     >> X @ X @ f @ X >> X @ X @ X @ g)
        >>> target = (X @ g @ X @ X >> f @ X @ X @ X
        ...     >> X @ X @ X @ g >> X @ X @ f @ X)
        >>> rewrite = source.interchanges_to(target)
        >>> print(len(rewrite.inside), len(rewrite.foliation().inside))
        2 1
        >>> layer, = rewrite.foliation().inside
        >>> for step in layer.steps: print(step)
        Interchange(f, g, left=True)
        Interchange(f, g, left=True)
        """
        layers = []
        for layer in self.inside:
            earliest, current, afters = None, layer, {}
            for j in reversed(range(len(layers))):
                try:
                    merged = layers[j].merge(current)
                    current, afters[j] = layers[j].commute(current)
                except AxiomError:
                    break
                earliest = j, merged
            if earliest is None:
                layers.append(layer)
                continue
            j, layers[j] = earliest
            layers[j + 1:] = [afters[i] for i in range(j + 1, len(layers))]
        return self.ar(tuple(layers), self.dom, self.cod)

    def moves(self) -> list[Callable[[float], Drawing]]:
        """
        The moves of the animation of the rewrite, each a function from time,
        from ``0`` to ``1``, to drawings: the frame of each layer, see
        :meth:`Layer.frame`, and between two drawings of one diagram that are
        not equal, e.g. the drawing of the domain and the first frame of a
        layer, the laxator from one to the other, see
        :meth:`~discopy.drawing.Drawing.interpolate`. The first move starts at
        the drawing of the domain and the last ends at that of the codomain,
        unless a layer is drawn as a picture, e.g. by
        :class:`~discopy.braided.Pull`: there is no laxator between drawings
        of two kinds, and the picture plays alone.

        Example
        -------
        >>> from discopy.monoidal import Box, Interchange, Rewrite, Ty
        >>> X = Ty("X")
        >>> e, s = Box("e", X, Ty()), Box("s", Ty(), X @ X @ X)
        >>> m = Box("m", X @ X, X)
        >>> rewrite = Interchange(e, s, left=True).whisker(left=m)
        >>> laxator, layer = rewrite.moves()
        >>> assert laxator(0) == rewrite.dom.to_drawing()
        >>> assert laxator(1) == layer(0) != laxator(0)
        >>> assert layer(1) == rewrite.cod.to_drawing()
        >>> assert Rewrite.id(m).moves() == []
        """
        result, last = [], self.dom.to_drawing

        def add(source, target):
            if source() != target() and type(source()) is type(target()):
                result.append(partial(laxator, source, target))
        for layer in self.inside:
            add(last, partial(layer.frame, 0))
            result.append(layer.frame)
            last = partial(layer.frame, 1)
        add(last, self.cod.to_drawing)
        return result

    def frames(self, tween: int = 1) -> list[Drawing]:
        """
        The drawings of each move at times ``k / tween`` for ``k`` from
        ``1`` to ``tween``, see :meth:`moves`, after the start of the first,
        the drawing of the domain unless it is a picture.

        Parameters:
            tween : The number of frames for each layer and each laxator.

        Example
        -------
        >>> from discopy.monoidal import Box, Interchange, Rewrite, Ty
        >>> X = Ty("X")
        >>> e, s = Box("e", X, Ty()), Box("s", Ty(), X @ X @ X)
        >>> m = Box("m", X @ X, X)
        >>> rewrite = Interchange(e, s, left=True).whisker(left=m)
        >>> layer, = rewrite.inside
        >>> assert layer.frame(0) != rewrite.dom.to_drawing()
        >>> assert len(rewrite.frames(4)) == 1 + 4 + 4
        >>> assert len(Rewrite.id(m).frames(4)) == 1
        """
        if tween < 1:
            raise ValueError(messages.NOT_TWEEN.format(tween))
        moves = self.moves()
        return [moves[0](0) if moves else self.dom.to_drawing()] + [
            move(k / tween) for move in moves for k in range(1, tween + 1)]

    def to_gif(self, tween: int = 1, **params):
        """
        Animate the rewrite, its :meth:`frames`, see
        :func:`~discopy.drawing.to_gif`, which loops round a rewrite that ends
        where it starts. Every frame is stretched to the height of the
        tallest, see :meth:`~discopy.drawing.Drawing.stretch`, so that its
        boundary wires reach the top and the bottom of the gif.

        Parameters:
            tween : The number of frames for each layer and each laxator.
            params : Passed to :func:`~discopy.drawing.to_gif`.
        """
        frames = self.frames(tween)
        params.setdefault("smooth_wires", tween > 1)
        height, params = self.canvas(frames, **params)
        return to_gif(*(frame.stretch(height - frame.height)
                        for frame in frames), **params)

    def canvas(self, frames: list[Drawing], **params) -> tuple[float, dict]:
        """
        The height of the tallest of the ``frames``, to which each is
        stretched, see :meth:`~discopy.drawing.Drawing.stretch`, so that its
        boundary wires reach the top and the bottom, and the ``params`` that
        draw every frame on one canvas the size of the largest.

        Parameters:
            frames : The frames, e.g. :meth:`frames`.
            params : The params of the drawing, which are kept.

        Example
        -------
        >>> from discopy.monoidal import Box, Interchange, Ty
        >>> X = Ty("X")
        >>> rewrite = Interchange(Box("f", Ty(), X), Box("g", X, Ty()))
        >>> height, params = rewrite.canvas(rewrite.frames(2))
        >>> assert params["figsize"] == (2, height) == (2, 2)
        >>> assert (params["xlim"], params["ylim"]) == ((0, 2), (0, 2))
        """
        params.setdefault("left_to_right", getattr(
            type(self.dom), "draw_left_to_right", False))
        width, height = (max(getattr(frame, attr) for frame in frames)
                         for attr in ("width", "height"))
        size = (height, width) if params["left_to_right"] else (width, height)
        params.setdefault("xlim", (0, size[0]))
        params.setdefault("ylim", (0, size[1]))
        params.setdefault("figsize", size)
        return height, params

    def lengths(self, tween: int = 8) -> list[float]:
        """
        How far the drawing travels in each of the :meth:`moves`: the sum,
        over its frames at times ``k / tween``, of the Hausdorff distance
        between the points of one frame and of the next, those of the
        drawing it lies over included, see
        :attr:`~discopy.drawing.optimiser.Optimised.under`, which does not
        depend on how the nodes are named. The points are those drawn, once
        :meth:`~discopy.drawing.Drawing.add_box_corners` centres the boxes,
        so that a node moving where it is not drawn, e.g. that of a cap,
        does not count.

        Parameters:
            tween : The number of steps each move is measured in.

        Example
        -------
        >>> from discopy.monoidal import Box, Interchange, Ty
        >>> X = Ty("X")
        >>> rewrite = Interchange(Box("f", Ty(), X), Box("g", X, Ty()))
        >>> print([round(length, 2) for length in rewrite.lengths()])
        [2.0]
        >>> rewrite.lengths(0)
        Traceback (most recent call last):
        ...
        ValueError: tween must be a positive integer, not 0.

        The boxes swap heights, by one each, then the one that is now on top
        moves one to the left.
        """
        if tween < 1:
            raise ValueError(messages.NOT_TWEEN.format(tween))
        import numpy as np

        def points(drawing):
            framed, under = drawing.relabel_nodes(), getattr(
                drawing, "under", None)
            framed.add_box_corners()
            return [tuple(p) for p in framed.positions.values()] + (
                [] if under is None else points(under))

        def hausdorff(first, second):
            a, b = (np.array(points(d)).reshape(-1, 2)
                    for d in (first, second))
            if not len(a) or not len(b):
                return 0.
            distances = np.linalg.norm(a[:, None] - b[None], axis=2)
            return max(distances.min(axis=0).max(),
                       distances.min(axis=1).max())
        result = []
        for move in self.moves():
            frames = [move(k / tween) for k in range(tween + 1)]
            result.append(float(sum(
                hausdorff(*pair) for pair in zip(frames, frames[1:]))))
        return result

    def to_script(self, run_time: float = 1., tween: int = 8,
                  easing: str = "rewrite",
                  background_color: str | None = "white",
                  **params) -> Script:
        """
        The script of the animation of the rewrite, a term of its manim
        scene built without manim, see :mod:`~discopy.manim`, which
        :meth:`to_manim` evaluates: a :class:`~discopy.manim.Canvas` the
        size of the largest of the :meth:`frames`, see :meth:`canvas`, a
        mobject of the drawing the first of the :meth:`moves` starts at, fit
        to manim's frame, and the moves played on it in turn, each the term
        of the function that draws it, e.g. ``Layer(...).frame``, or
        ``Layer(...).to_manim(canvas, easing)`` for a layer of substitutions,
        see :meth:`Layer.to_manim`, with its run time and its rate function,
        the runs of moves eased at once nested in a ``Succession`` of their
        own, see :meth:`to_manim`.

        Parameters:
            run_time : The seconds of each move, on average.
            tween : The number of frames of each move that size the canvas.
            easing : ``"rewrite"`` to ease each run of moves between
                substitutions at once, ``"steady"`` to ease the whole rewrite
                at once, ``"move"`` to ease each move.
            background_color : The colour of the scene, manim's if ``None``.
            params : Passed to :meth:`~discopy.utils.RichDisplay.to_manim`.

        Example
        -------
        >>> from discopy.monoidal import Box, Interchange, Ty
        >>> X = Ty("X")
        >>> rewrite = Interchange(Box("f", Ty(), X), Box("g", X, Ty()))
        >>> script = rewrite.to_script(run_time=2)
        >>> (_, canvas), _ = script.bindings
        >>> print(canvas)  # doctest: +NORMALIZE_WHITESPACE
        Canvas(2, background_color='white', smooth_wires=True,
            left_to_right=False, xlim=(0, 2.0), ylim=(0, 2), figsize=(2.0, 2))
        >>> animation = script.animation
        >>> (_, move), (whole, ) = animation.args, animation.kwargs
        >>> print(*whole, *(f"{k}={v}" for k, v in move.kwargs))
        rate_func smootherstep run_time=2.0 rate_func=linear
        >>> assert script == rewrite.to_script(run_time=2)
        >>> assert script != rewrite.to_script(run_time=2, easing="move")
        >>> rewrite.to_script(tween=0)
        Traceback (most recent call last):
        ...
        ValueError: tween must be a positive integer, not 0.
        """
        # pylint: disable-next=import-outside-toplevel  # it imports this
        from discopy.manim import Canvas, Script, Term, quote
        if easing not in ("rewrite", "steady", "move"):
            raise ValueError(messages.NOT_EASING.format(easing))
        moves = self.moves() or [
            partial(laxator, self.dom.to_drawing, self.dom.to_drawing)]
        params.setdefault("smooth_wires", True)
        height, params = self.canvas(self.frames(tween), **params)
        canvas, mobject = Term.name("canvas"), Term.name("mobject")
        substitutions = [
            isinstance(getattr(move, "__self__", None), Layer)
            and move.__self__.is_substitution for move in moves]
        terms = [quote(move.__self__).to_manim(canvas, easing)
                 if substitution else quote(move)
                 for move, substitution in zip(moves, substitutions)]
        groups: list[list[int]] = []  # the runs of moves eased at once
        for k, substitution in enumerate(substitutions):
            if not groups or easing == "move" or easing == "rewrite" and (
                    substitution or substitutions[k - 1]):
                groups.append([])
            groups[-1].append(k)
        times = [run_time] * len(moves)
        lengths = self.lengths(tween) if easing != "move" else []
        for group in groups if lengths else ():
            total = sum(lengths[k] for k in group)
            for k in group if len(group) > 1 and total else ():
                times[k] = run_time * len(group) * lengths[k] / total

        def play(k, rate_func):
            return canvas.move(
                mobject, terms[k], run_time=round(float(times[k]), 6),
                rate_func=Term.name(rate_func))

        def eased(group):
            return Term.name("Succession")(
                *(play(k, "linear") for k in group),
                rate_func=Term.name("smootherstep"))
        animation = eased(groups[0]) if len(groups) == 1 and easing != "move"\
            else Term.name("Succession")(*(
                play(group[0], "smootherstep") if len(group) == 1
                else eased(group) for group in groups),
                rate_func=Term.name("linear"))
        return Script(animation, (
            ("canvas", quote(Canvas(height, background_color, **params))),
            ("mobject", canvas.fit(canvas.draw(quote(moves[0])(0))))),
            background_color)

    def to_manim(self, run_time: float = 1., tween: int = 8,
                 path: str | None = None, easing: str = "rewrite",
                 background_color: str | None = "white",
                 doctest: str | None = None, **params) -> "manim.Scene":
        """
        Animate the rewrite as a `manim <https://www.manim.community>`_
        scene, which needs manim, evaluated from its :meth:`to_script`: the
        scene plays its ``animation``, then waits a second on the codomain,
        in one play so that the video has no seam where the wait begins. The
        :meth:`moves` play for ``run_time`` seconds each on average, eased
        by manim's ``smootherstep``, which starts and stops with no speed
        and no acceleration: once over the whole rewrite by default, each
        move then taking a share of the time in proportion to how far it
        travels, see :meth:`lengths`, so that the drawing keeps one speed
        from move to move, or once for each move with ``easing="move"``,
        each then playing for ``run_time`` seconds. Every frame of the
        video drawn at its own time by DisCoPy, see
        :meth:`~discopy.utils.RichDisplay.to_manim`, on one canvas, see
        :meth:`canvas`. So the boxes and wires move continuously, at the
        frame rate of the scene, rather than through a fixed number of
        frames as in :meth:`to_gif`.

        The animation draws on one mobject, its ``mobject``, which fits the
        frame of the scene and may be moved or scaled before it plays: each
        frame keeps its height and its centre, see
        :meth:`~discopy.manim.Canvas.move`. The animation can also be played
        in a scene of one's own, with ``self.play``, whose background should
        then be ``background_color``, which the frames are drawn for, or
        pass ``background_color=None`` to draw them for manim's.

        A layer of steps with no move of their own, e.g. a box replaced by
        two, plays as a substitution, see :meth:`Layer.to_manim`: a dashed
        outline appears around each domain, which turns into its codomain
        while the rest of the diagram moves, then fades. By default, the
        motion eases to rest before a substitution and from rest after it,
        so that its outline fades in and out while the drawing stands
        still, and each run of other moves between is eased at once, as the
        whole rewrite is with ``easing="steady"``, where a substitution keeps
        the speed of the moves around it and its outline fades over the
        motion.

        With a ``path``, the scene is rendered there before it is returned,
        in the format its extension names, e.g. ``gif`` or ``mp4``, under
        manim's ``config``, e.g. of a ``with tempconfig(...)`` around the
        call; without one, ``scene.render()`` renders it in manim's
        ``media_dir``. With a ``doctest``, a gif of the docs, the code of
        the script is checked against the one beside it, and the gif
        rendered only when it changes, see
        :meth:`~discopy.manim.Script.doctest`.

        The scene is white by default, as are the drawings of :meth:`to_gif`,
        whatever manim's ``config.background_color``: on a dark background
        :meth:`~discopy.utils.RichDisplay.to_manim` turns only the wires that
        lie on the neutral canvas white, so a stroke of a fixed colour, e.g.
        the black rails of a ribbon, would disappear. With
        ``background_color=None`` the scene takes manim's.

        Parameters:
            run_time : The seconds of each move, on average.
            tween : The number of frames of each move that size the canvas.
            path : Where to render the scene, if anywhere.
            easing : ``"rewrite"`` to ease each run of moves between
                substitutions at once, ``"steady"`` to ease the whole rewrite
                at once, ``"move"`` to ease each move.
            background_color : The colour of the scene, manim's if ``None``.
            doctest : The gif of the docs the scene is checked against.
            params : Passed to :meth:`~discopy.utils.RichDisplay.to_manim`.

        Example
        -------
        >>> from discopy.monoidal import Box, Interchange, Ty
        >>> s0, s1 = Box("s0", Ty(), Ty()), Box("s1", Ty(), Ty())
        >>> loop = Interchange(s0, s1, left=True)\\
        ...     >> Interchange(s1, s0, left=True)
        >>> scene = loop.to_manim(run_time=2)  # doctest: +EXTRA
        >>> print(len(scene.animation.animations), scene.animation.run_time)
        2 4.0
        >>> move, _ = scene.animation.animations
        >>> print(scene.animation.rate_func(.5), move.rate_func(.25))
        0.5 0.25
        >>> scene = loop.to_manim(easing="move")  # doctest: +EXTRA
        >>> move, _ = scene.animation.animations
        >>> whole, each = scene.animation.rate_func, move.rate_func
        >>> print(whole(.25), round(each(.25), 3))
        0.25 0.104
        >>> print(scene.camera.background_color.to_hex())  # doctest: +EXTRA
        #FFFFFF

        Rendered to a gif of the docs, at manim's low quality, only when the
        code of its script changes:

        >>> scene = loop.to_manim(run_time=2,  # doctest: +EXTRA
        ...     doctest="docs/_static/rewrite/eckmann-hilton-manim.gif")

        .. image:: /_static/rewrite/eckmann-hilton-manim.gif
            :align: center
        """
        script = self.to_script(
            run_time, tween, easing, background_color, **params)
        if doctest is not None:
            return script.doctest(doctest)
        return script.to_manim() if path is None else script.render(path)


def laxator(source: Callable[[], Drawing], target: Callable[[], Drawing],
            t: float) -> Drawing:
    """
    The drawing a fraction ``t`` of the way from ``source()`` to
    ``target()``, two drawings of one diagram, see
    :meth:`~discopy.drawing.Drawing.interpolate`: a move of
    :meth:`Rewrite.moves`, given by the calls that draw its ends, e.g.
    ``partial(layer.frame, 1)``, so that its term in a
    :class:`~discopy.manim.Script` reads back, see
    :func:`~discopy.manim.quote`.

    Parameters:
        source : The call that draws the start.
        target : The call that draws the end.
        t : The fraction of the way, from ``0`` to ``1``.

    Example
    -------
    >>> from discopy.monoidal import Box, Interchange, Ty
    >>> X = Ty("X")
    >>> step = Interchange(Box("f", Ty(), X), Box("g", X, Ty()))
    >>> source, target = step.dom.to_drawing, step.cod.to_drawing
    >>> assert laxator(source, target, 1) == step.cod.to_drawing()
    """
    return source().interpolate(target(), t)


@Rewrite.extend
class Functor(cat.Functor):
    """
    A functor of rewrites, from the rewrites ``dom`` to the rewrites ``cod``,
    i.e. a functor of precategories: ``ob_map`` is a functor on the cells
    one dimension down, the identity by default, and ``ar_map`` sends each
    step to a rewrite from the image of its domain to that of its codomain,
    a step that it does not name being its own image, and the dagger of a
    step the dagger of its image. The image of a layer
    is its context sent by ``ob_map``, see :meth:`Layer.fill`, as many
    times as the longest image of its steps, the ``k``-th with each step
    replaced by the ``k``-th layer of its image, or by the codomain of that
    image once it is done, so that a step whose image is an identity is
    done at once and the steps of a layer stay in parallel.

    This is how a layer of a rewrite of rewrites fills its holes, see
    :meth:`Layer.fill`, as a monoidal functor fills those of a layer of
    diagrams, so that the same code gives every dimension, e.g. a functor
    of rewrites of rewrites with a functor of rewrites as ``ob_map``.

    Parameters:
        ob_map : The functor on the cells one dimension down, if any.
        ar_map : The map from steps to rewrites between their images.
        dom : The rewrites the functor maps, those of the domain of
            ``ob_map`` by default.
        cod : The rewrites it maps them to, those of the codomain of
            ``ob_map`` by default.

    Example
    -------
    >>> from discopy.monoidal import Box, Interchange, Rewrite, Ty
    >>> s0, s1 = Box("s0", Ty(), Ty()), Box("s1", Ty(), Ty())
    >>> step = Interchange(s0, s1, left=True)
    >>> loop = step >> Interchange(s1, s0, left=True)
    >>> F = Functor(ar_map={step: loop >> loop.dagger() >> step},
    ...             dom=Rewrite, cod=Rewrite)
    >>> assert (F(step).dom, F(step).cod) == (step.dom, step.cod)
    >>> assert len(F(step).inside) == 5 and F(loop.dagger()) == loop.dagger()

    With a functor on diagrams, e.g. one that doubles a box, each step is
    sent to a rewrite between the images of its boundaries:

    >>> from discopy import monoidal
    >>> G = monoidal.Functor(ar_map={s0: s0 >> s0})
    >>> H = Functor(G, {step: Interchange(s0 >> s0, s1, left=True)})
    >>> assert H(step).dom == G(step.dom) and H(step).cod == G(step.cod)
    >>> Functor(G, {step: step})(step)
    Traceback (most recent call last):
    ...
    discopy.utils.AxiomError: The image of Interchange(s0, s1, left=True) \
goes from s0 >> s1 to s1 >> s0, expected from s0 >> s0 >> s1 to s1 >> s0 >> s0.
    """
    dom = cod = Rewrite

    def __init__(self, ob_map=None, ar_map=None, dom=None, cod=None):
        self.lower = ob_map if isinstance(ob_map, cat.Functor) else None
        if self.lower is not None:
            dom = Rewrite[ob_map.dom] if dom is None else dom
            cod = Rewrite[ob_map.cod] if cod is None else cod
        super().__init__(ob_map or (lambda x: x), ar_map, dom, cod)

    def default(self, generator: Step) -> Step:
        """ A step that ``ar_map`` does not name is its own image. """
        return generator

    def __call__(self, other):
        if isinstance(other, Layer):
            images = {}
            for step in other.steps:
                image = self.image(step.dagger()).dagger()\
                    if step.is_dagger else self.image(step)
                expected = self(step.dom), self(step.cod)
                if (image.dom, image.cod) != expected:
                    raise AxiomError(messages.NOT_AN_IMAGE.format(
                        step, image.dom, image.cod, *expected))
                images[step] = image
            length = max(
                (len(rewrite.inside) for rewrite in images.values()),
                default=1)
            return self.cod(tuple(self.cod.Layer(other.fill(
                lambda step, k=k: images[step].inside[k].context
                if k < len(images[step].inside) else images[step].cod,
                self.lower))
                for k in range(length)), self(other.dom), self(other.cod))
        if isinstance(other, self.dom):
            return self.cod.id(self(other.dom)).then(
                *map(self, other.inside))
        return self.ob_map[other]


class Step[category](cat.Box, Rewrite):
    """
    A step is a generating rewrite from a diagram ``dom`` to a diagram
    ``cod`` with the same domain and codomain, of the ``category`` of
    ``dom`` when not given. It is the rewrite of one layer with one hole,
    its :attr:`hole`, a box named after the step with the step as ``data``.

    A step is drawn by :meth:`frame`. Its subclasses are the steps the axioms
    give, each in the module of its axiom with its own frames, e.g.
    :class:`~discopy.monoidal.Interchange` and
    :class:`~discopy.braided.Slide`, and a user's own 2-cells. Such a subclass
    takes the category from its arguments, see :meth:`category_of`.

    Parameters:
        name : The name of the step.
        dom : The diagram it rewrites.
        cod : The diagram it rewrites into.
        data : Extra data in the step, default is ``None``.
        is_dagger : Whether the step is reversed.

    Example
    -------
    >>> from discopy.monoidal import Box, Diagram, Rewrite, Ty
    >>> X = Ty("X")
    >>> f, g = Box("f", X, X), Box("g", X, X)
    >>> step = Step("commute", f >> g, g >> f)
    >>> assert isinstance(step, Rewrite) and type(step) is Step[Diagram]
    >>> print(step.dagger(), "|", step.dagger().dom)
    commute[::-1] | g >> f
    >>> Step("wrong", f, Box("h", X, X @ X))
    Traceback (most recent call last):
    ...
    discopy.utils.AxiomError: Expected parallel arrows, got f: X -> X and \
h: X -> X @ X instead.
    """
    @classmethod
    def levels(cls, C) -> tuple[type, ...]:
        """
        The rewrites of the category, of which a step is one.

        >>> from discopy.monoidal import Diagram
        >>> assert Step.levels(Diagram) == (Rewrite[Diagram], )
        """
        return (Rewrite[C], )

    @staticmethod
    def category_of(*args, **kwargs) -> type:
        """ The category of the diagram ``dom``, the second argument. """
        return (args[1] if len(args) > 1 else kwargs["dom"]).ar

    def __new__(cls, *args, **kwargs):
        return object.__new__(cls if cls.category is not None
                              else cls[cls.category_of(*args, **kwargs)])

    # pylint: disable-next=too-many-arguments,too-many-positional-arguments
    def __init__(self, name: str, dom: monoidal.Diagram,  # cat.Box's
                 cod: monoidal.Diagram, data=None, is_dagger=False):
        cat.Box.__init__(  # its objects are diagrams, not cat.Ob
            self, name, dom, cod,  # ty: ignore[invalid-argument-type]
            data, is_dagger)
        if (self.dom.dom, self.dom.cod) != (self.cod.dom, self.cod.cod):
            raise AxiomError(messages.NOT_PARALLEL.format(*(
                f"{d}: {d.dom} -> {d.cod}" for d in (self.dom, self.cod))))
        self.hole = self.dom.ar.Box(
            str(self), self.dom.dom, self.dom.cod, data=self)
        Rewrite.__init__(self, (Layer[self.category](self.hole), ),
                         self.dom, self.cod, _scan=False)

    @property
    def free_symbols(self) -> "set[sympy.Symbol]":
        """
        The free symbols of the step's data and of its fields that are
        diagrams.

        >>> from sympy.abc import phi  # doctest: +EXTRA
        >>> from discopy.monoidal import Box, Interchange, Ty
        >>> X = Ty("X")
        >>> assert Interchange(Box("f", X, X, data=phi), Box("g", X, X))\\
        ...     .free_symbols == {phi}
        """
        return super().free_symbols.union(*(
            value.free_symbols for value in self.fields().values()
            if isinstance(value, cat.Arrow)))

    def subs(self, *args) -> cat.Box:
        """
        The step with a substitution in its data and in each of its fields
        that is a diagram, e.g. the boxes of an interchanger.

        >>> from sympy.abc import phi  # doctest: +EXTRA
        >>> from discopy.monoidal import Box, Interchange, Ty
        >>> X = Ty("X")
        >>> f, g = Box("f", X, X, data=phi), Box("g", X, X)
        >>> assert Interchange(f, g).subs(phi, 1)\\
        ...     == Interchange(Box("f", X, X, data=1), g)
        """
        return super().subs(*args).rebuild(**{
            name: value.subs(*args) for name, value in self.fields().items()
            if isinstance(value, cat.Arrow)})

    def lambdify(self, *symbols: "sympy.Symbol", **kwargs) -> Callable:
        """
        The function from values of the ``symbols`` to the step substituted
        with them, as :meth:`subs` substitutes.

        >>> from sympy.abc import phi  # doctest: +EXTRA
        >>> from discopy.monoidal import Box, Interchange, Ty
        >>> X = Ty("X")
        >>> f, g = Box("f", X, X, data=phi), Box("g", X, X)
        >>> assert Interchange(f, g).lambdify(phi)(1)\\
        ...     == Interchange(Box("f", X, X, data=1), g)
        """
        step = super().lambdify(*symbols, **kwargs)
        fields = {name: value.lambdify(*symbols, **kwargs)
                  for name, value in self.fields().items()
                  if isinstance(value, cat.Arrow)}
        return lambda *xs: step(*xs).rebuild(
            **{name: field(*xs) for name, field in fields.items()})

    @property
    def is_substitution(self) -> bool:
        """
        Whether the step has no move of its own to draw: its class does not
        define :meth:`frame` and its diagrams are not one interchanger or
        one slide apart, see :meth:`~discopy.drawing.Drawing.interpolate`,
        so it substitutes its domain by its codomain, see
        :meth:`Layer.to_manim`.

        >>> from discopy.monoidal import Box, Interchange, Ty
        >>> X = Ty("X")
        >>> f, g = Box("f", X, X), Box("g", X, X)
        >>> assert Step("s", f, g >> f).is_substitution
        >>> step = Interchange(f, g)
        >>> assert not Step("s", step.dom, step.cod).is_substitution
        """
        if type(self).frame is not Step.frame:
            return False
        try:
            self.dom.to_drawing().interpolate(self.cod.to_drawing(), 0)
        except ValueError:
            return True
        return False

    def frame(self, t: float) -> Drawing:
        """
        The drawing a fraction ``t`` of the way from ``dom`` to ``cod``, by
        :meth:`~discopy.drawing.Drawing.interpolate` when they are one
        interchanger or one slide apart, else the drawing of ``dom`` for the
        first half of the way and of ``cod`` for the second, see
        :attr:`is_substitution`.

        Parameters:
            t : The fraction of the way, from ``0`` to ``1``.

        >>> from discopy.monoidal import Box, Ty
        >>> X = Ty("X")
        >>> f, g = Box("f", X, X), Box("g", X, X)
        >>> step = Step("s", f, g >> f)
        >>> assert step.frame(.4) == f.to_drawing()
        >>> assert step.frame(.5) == (g >> f).to_drawing()
        """
        if self.is_substitution:
            return (self.dom if t < .5 else self.cod).to_drawing()
        return self.dom.to_drawing().interpolate(self.cod.to_drawing(), t)


class Equation[category](cat.Equation, Rewrite):
    """
    An equation of the cells of a ``category`` of rewrites, its
    :meth:`~discopy.abc.Category.Equation`, is a cell one dimension up: the
    rewrite of a step named after the equation from each term to the next,
    the symbol between them if it has no name. It is still an equation:
    ``bool`` says whether its terms are equal, up to ``up_to``, i.e. whether
    each step is between equal cells, and it is equal to another equation
    with the same terms, symbols, name and ``up_to``, see
    :class:`~discopy.testable.Equation`.

    Parameters:
        terms : The parallel cells of the equation.
        symbol : The symbol between each pair of terms.
        symbols : The symbols between each pair of consecutive terms.
        up_to : The function up to which ``bool`` compares the terms.
        name : The name of the equation, and of each of its steps.

    Example
    -------
    >>> from discopy.monoidal import Box, Interchange, Ty
    >>> s0, s1 = Box("s0", Ty(), Ty()), Box("s1", Ty(), Ty())
    >>> left, right = Interchange(s0, s1, left=True), Interchange(s0, s1)
    >>> eh = Equation(left, right, left, name="eh")
    >>> print(eh, "|", eh.inside[0])
    Equation(Interchange(s0, s1, left=True), Interchange(s0, s1), \
Interchange(s0, s1, left=True), name='eh') | eh
    >>> assert isinstance(eh, Rewrite[type(left).ar]) and len(eh.inside) == 2
    >>> assert eh.dom == eh.cod == left and not eh
    >>> assert Equation(left, left)

    Its ``__eq__`` and ``__hash__`` are those of
    :class:`~discopy.cat.Equation`, not of a rewrite: an equation is equal
    to an equation only, so neither the rewrite of its steps nor its
    composite with an identity is equal to it, though both are equal to
    the rewrite of its steps.

    >>> R = Rewrite[type(left).ar]
    >>> one = Equation(left, right, name="eh")
    >>> step = Step("eh", left, right)
    >>> assert one != R(step.inside, left, right) and R.id(left) >> one != one
    >>> assert R.id(left) >> one == step == R(step.inside, left, right)
    """
    @classmethod
    def levels(cls, C) -> tuple[type, ...]:
        """
        The rewrites of the category, of which an equation is one.

        >>> from discopy.monoidal import Diagram
        >>> assert Equation.levels(Diagram) == (Rewrite[Diagram], )
        """
        return (Rewrite[C], )

    def __new__(cls, *terms, **_):
        return object.__new__(
            cls if cls.category is not None else cls[terms[0].ar])

    # pylint: disable-next=too-many-arguments
    def __init__(self, *terms, symbol=None, symbols=None, up_to=None,
                 name: str | None = None):
        cat.Equation.__init__(self, *terms, symbol=symbol, symbols=symbols,
                              up_to=up_to, name=name)
        steps = [Step(symbol if name is None else name, left, right)
                 for symbol, left, right in zip(
                     self.symbols, self.terms, self.terms[1:])]
        Rewrite.__init__(
            self, tuple(layer for step in steps for layer in step.inside),
            self.terms[0], self.terms[-1], _scan=False)

    __eq__, __hash__ = cat.Equation.__eq__, cat.Equation.__hash__
    __repr__ = cat.Equation.__repr__

    def __str__(self):
        return "Equation" + cat.Equation.__str__(self).removeprefix(
            type(self).__name__)
