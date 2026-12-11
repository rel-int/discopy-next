# -*- coding: utf-8 -*-

"""
The free balanced category, i.e. diagrams with braids and a twist.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Ty
    Nat
    Diagram
    Box
    BraidWord
    Braid
    Twist
    Ribbon
    DualRailBraid
    DualRailTwist
    Sum
    Functor
    TermBase
    Variable
    Constant
    Application
    Kappa
    Let
    Equation
    Twisting

.. admonition:: Functions

    .. autosummary::
        :template: function.rst
        :nosignatures:
        :toctree:

        double_rail
        scaled
        grow

The dual rail encoding :meth:`Diagram.to_braided` doubles every wire of a
balanced diagram into its two rails, see :meth:`Diagram.DualRail` and
:func:`double_rail`.

Axioms
------
The axiom for the twist holds on the nose.

>>> X, Y = map(Ty, "XY")
>>> assert Diagram.twist(X @ Y) == (Braid(X, Y)
...     >> Twist(Y) @ Twist(X) >> Braid(Y, X))
>>> Diagram.twist(X @ Y).draw(doctest="docs/_static/balanced/twist.svg")

.. image:: /_static/balanced/twist.svg
"""

from __future__ import annotations

from copy import copy
from math import cos, pi
from dataclasses import dataclass

from discopy import (
    config, monoidal, braided, cmap, hypergraph, messages, rewrite)
from discopy.abc import BalancedCategory, FeedbackCategory
from discopy.cat import category, kappa_calculus, Structural
from discopy.monoidal import (  # noqa: F401  pylint: disable=unused-import
    Colour)
from discopy.drawing import Drawing
from discopy.drawing.planegraph import between
from discopy.utils import Node, Point, export, factory_name, assert_isatomic


@dataclass(frozen=True)
class Ribbon(Colour):
    """
    The coloured region between the two rails of a ribbon in the dual rail
    drawing of a balanced or ribbon diagram, see :func:`double_rail`. Like
    any :class:`~discopy.monoidal.Colour` it fills the region between the two
    wires on either side of it; it also carries the ``width`` of the ribbon,
    i.e. how far apart its two rails are drawn. Taking the adjoint of a
    doubled type swaps the sides of each object, so the two rails stay one
    colour region when their order is reversed.

    Parameters:
        name : The colour filling the inside of the ribbon, ``"gray"`` by
            default with the back of a twisting ribbon filled dark gray.
        label : An optional label for the drawing legend.
        width : The gap between the two rails, defaults to the
            ``ribbon_width`` in :data:`~discopy.config.DRAWING_DEFAULT`.

    Example
    -------
    >>> assert Ribbon() == Ribbon("gray", width=0.25)
    """
    serialised_attrs = ("name", "label", "width")
    name: str = "gray"
    width: float | None = None

    def __post_init__(self):
        super().__post_init__()
        if self.width is None:
            object.__setattr__(
                self, "width", config.DRAWING_DEFAULT["ribbon_width"])

    def __repr__(self):
        label = "" if self.label is None else f", label={self.label!r}"
        return factory_name(type(self))\
            + f"({self.name!r}{label}, width={self.width})"

    def to_tree(self):
        return dict(super().to_tree(), width=self.width)

    @classmethod
    def from_tree(cls, tree):
        return cls(tree["name"], label=tree.get("label"),
                   width=tree["width"])


def double_rail(
        typ: monoidal.Ty, width: float | None = None, colour="gray"
) -> monoidal.Ty:
    """
    Doubles every object of a type into the two rails of a ribbon, i.e. two
    copies of the object with a shared :class:`Ribbon` as the colour region
    between them, carrying the colour and the width of the ribbon.

    Parameters:
        typ : The type to double.
        width : The gap between the two rails, defaults to the ``ribbon_width``
            in :data:`~discopy.config.DRAWING_DEFAULT`.
        colour : The name of the colour filling the inside of each ribbon,
            or a function from object to colour name.
    """
    rails = []
    for ob in typ.inside:
        left, right = copy(ob), copy(ob)
        left.cod = right.dom = Ribbon(
            colour(ob) if callable(colour) else colour, width=width)
        rails += [left, right]
    return type(typ)(*rails)


@category
class Diagram(braided.Diagram, BalancedCategory):
    """
    A balanced diagram is a braided diagram with :class:`Twist`, see
    :mod:`~discopy.feedback.balanced` for the traced ones.

    Parameters:
        inside(Layer) : The layers inside the diagram.
        dom (Ty) : The domain of the diagram, i.e. its input.
        cod (Ty) : The codomain of the diagram, i.e. its output.
    """
    twist_naturality = BalancedCategory.twist_naturality.failing(
        messages.FREE_TWIST)

    @classmethod
    def DualRail(  # pylint: disable=invalid-name  # a functor, as upstream
            cls, width: float | None = None, colour="gray"
    ) -> monoidal.Functor:
        """
        The dual rail encoding of the category, a functor to itself doubling
        every object into the two rails of a ribbon, see :func:`double_rail`,
        every box into the ``DualRail`` factory named after its class or the
        first of its bases that has one, on the rails of its fields, e.g. a
        :class:`Braid` into a single :class:`DualRailBraid` crossing two
        ribbons as a whole, else into a box of the same name on its rails. A
        plumbing box goes to the dual rail of its generators, unless it gives
        its own image with ``to_rails``.

        It sends a braid or a twist to a box rather than to the same structure,
        so it is a monoidal functor and not a balanced one, which its maps
        determine and which composes as any other. In a feedback category it
        is a feedback functor, so that a trace goes to a trace.

        Parameters:
            width : The gap between the two rails of each ribbon, defaults
                to the ``ribbon_width`` of
                :data:`~discopy.config.DRAWING_DEFAULT`.
            colour : The name of the colour filling the inside of each ribbon
                (or a function from object to colour name).

        Example
        -------
        >>> X, Y = map(Ty, "XY")
        >>> F, G = Diagram.DualRail(), Diagram.DualRail(colour="red")
        >>> assert F(Braid(X, Y)) == DualRailBraid(F(X), F(Y))
        >>> assert F(Twist(X)) == DualRailTwist(F(X))
        >>> assert F(Box("f", X, Y)) == Box("f", F(X), F(Y))
        >>> f = Braid(X, Y) >> Twist(Y) @ X
        >>> assert (F >> G)(f) == G(F(f)) and len(G(F(X))) == 4
        """
        width = config.DRAWING_DEFAULT["ribbon_width"]\
            if width is None else width
        level, functor = cls.ar, monoidal.Functor
        if issubclass(level, FeedbackCategory):
            from discopy.feedback import Functor as functor

        def image(box) -> monoidal.Diagram:
            if hasattr(box, "to_generators"):
                return rails(box.to_generators())
            if hasattr(box, "to_rails"):
                return box.to_rails(rails)
            fields = (getattr(box, attr) for attr in box.serialised_attrs)
            for base in type(box).__mro__:
                if hasattr(level, factory := "DualRail" + base.__name__):
                    return getattr(level, factory)(*(
                        rails(x) if isinstance(x, monoidal.Ty) else x
                        for x in fields))
            return level.Box(box.name, rails(box.dom), rails(box.cod),
                             is_dagger=box.is_dagger)
        rails = functor(
            ob_map=lambda x: level.ob(*double_rail(x, width, colour).inside),
            ar_map=image, dom=level, cod=level)
        return rails

    @classmethod
    def twist(cls, dom: monoidal.Ty) -> Diagram:
        """
        The twist on an object.

        Parameters:
            dom : The domain of the twist.

        Note
        ----
        This calls :attr:`Twist`.
        """
        if len(dom) == 0:
            return cls.id()
        return cls.braid(dom[0], dom[1:])\
            >> cls.twist(dom[1:]) @ cls.Twist(dom[0])\
            >> cls.braid(dom[1:], dom[0])

    def to_braided(self, width: float | None = None, colour="gray"):
        """
        The dual rail encoding of a diagram, see :meth:`DualRail`: it doubles
        every object and sends the twist to its two rails crossing twice. It
        lands in balanced :class:`Diagram`, as the dual rail of a ribbon
        diagram lands in ribbon diagrams.

        Parameters:
            width : The width of a ribbon, i.e. the gap between the two wires
                encoding each object, defaults to the ``ribbon_width`` in
                :data:`~discopy.config.DRAWING_DEFAULT`. Set to ``0`` to return
                the diagram as is, i.e. without doubling it into dual rails.
            colour : The name of the colour filling the inside of each ribbon
                (or a function from object to colour name), passed on to
                :func:`double_rail`.

        Example
        -------

        >>> X = Ty("X")
        >>> braided_twist = Diagram.twist(X).to_braided()

        >>> Equation(Twist(X), braided_twist, symbol="$\\\\mapsto$").draw(
        ...     wire_labels=False,
        ...     doctest="docs/_static/balanced/twist_dual_rail.svg")

        .. image:: /_static/balanced/twist_dual_rail.svg
        """
        width = config.DRAWING_DEFAULT["ribbon_width"]\
            if width is None else width
        return self if not width else self.DualRail(width, colour)(self)


@Diagram.factory
class DualRailBraid(Structural, Diagram.Box):
    """
    The crossing of two ribbons in the dual rail encoding of a swap.

    Unlike the braid of the doubled types (which decomposes into four wire
    crossings via the hexagon equation), this box is drawn as the two ribbons
    crossing as a whole. It is only used by :meth:`Diagram.to_braided`.

    Parameters:
        left : The ribbon (doubled type) on the top left and bottom right.
        right : The ribbon on the top right and bottom left.
        is_dagger (bool) : Which ribbon goes over the other.
    """
    serialised_attrs = ("left", "right", "is_dagger")

    def __init__(self, left: monoidal.Ty, right: monoidal.Ty, is_dagger=False):
        self.left, self.right = left, right
        name = type(self).__name__ + f"({left}, {right})"
        Diagram.Box.__init__(
            self, name, left @ right, right @ left,
            is_dagger=is_dagger, draw_as_dual_rail_braid=True)

    def __repr__(self):
        str_is_dagger = ", is_dagger=True" if self.is_dagger else ""
        return factory_name(type(self))\
            + f"({self.left!r}, {self.right!r}{str_is_dagger})"

    def dagger(self):
        return type(self)(self.right, self.left, not self.is_dagger)


@Diagram.factory
class DualRailTwist(Structural, Diagram.Box):
    """
    The twist of a ribbon in the dual rail encoding, i.e. its two rails
    crossing each other twice. It is only used by :meth:`Diagram.to_braided`.

    Parameters:
        dom : The ribbon (doubled type) being twisted.
        is_dagger (bool) : Which way the rails twist.
    """
    serialised_attrs = ("dom", "is_dagger")

    def __init__(self, dom: monoidal.Ty, is_dagger=False):
        name = type(self).__name__ + f"({dom})"
        Diagram.Box.__init__(
            self, name, dom, dom,
            is_dagger=is_dagger, draw_as_dual_rail_twist=True)

    def __repr__(self):
        str_is_dagger = ", is_dagger=True" if self.is_dagger else ""
        return factory_name(type(self)) + f"({self.dom!r}{str_is_dagger})"

    def dagger(self):
        return type(self)(self.dom, not self.is_dagger)


@Diagram.factory(BalancedCategory.twisting)
class Twist(Structural, Diagram.Box):
    """
    The twist on atomic type :code:`dom`.

    Parameters:
        dom : the domain of the twist.
        is_dagger (bool) : Whether this is the inverse twist.

    Important
    ---------
    :class:`Twist` is only defined for atomic types (i.e. of length 1).
    For complex types, use :meth:`Diagram.twist` instead.
    """
    serialised_attrs = ("dom", "is_dagger")

    @property
    def premises(self) -> dict[str, monoidal.Ty]:
        """
        The atom the twist is the :attr:`rule` of.

        Example
        -------
        >>> twist = Twist(Ty("X"))
        >>> assert twist.rule(**twist.premises) == twist
        """
        return {"x": self.dom}
    drawing_name = "Twist"

    def __init__(self, dom: monoidal.Ty, is_dagger=False):
        assert_isatomic(dom, monoidal.Ty)
        name = type(self).__name__ + f"({dom})"
        Diagram.Box.__init__(self, name, dom, dom, is_dagger=is_dagger)

    @classmethod
    # pylint: disable-next=arguments-differ  # drawn with no boundary
    def strategy(cls, *, types=None):
        """
        Generate the twist of an atomic type, or its inverse.

        Parameters:
            types : The strategy to draw the types from, see
                :meth:`atomic_strategy`.
        """
        from hypothesis import strategies as st

        return st.builds(cls, cls.atomic_strategy(types), st.booleans())

    def dagger(self):
        return type(self)(self.dom, not self.is_dagger)


@Diagram.extend
class Functor(braided.Functor):
    """
    A balanced functor is a braided functor that twists.

    Parameters:
        ob_map (Mapping[monoidal.Ty, monoidal.Ty]) :
            Map from :class:`monoidal.Ty` to :code:`cod.ob`.
        ar_map (Mapping[Box, Diagram]) : Map from :class:`Box` to :code:`cod`.
        cod (Category) :
            The codomain, :code:`Diagram` by default.
    """
    dom = cod = Diagram
    requires = BalancedCategory


CMap = cmap.CMap[Diagram]
Hypergraph = hypergraph.Hypergraph[Diagram]
Id = Diagram.id


class Equation(braided.Equation):
    """ The :class:`braided.Equation` of balanced diagrams. """


def scaled(drawing: Drawing, scale: float) -> Drawing:
    """
    The drawing with each of its boxes and their labels drawn ``scale``
    times their size about their centre, see the ``scale`` of
    :data:`~discopy.config.BOX_DRAWING_ATTRIBUTES`.

    Parameters:
        drawing : The drawing whose boxes to scale.
        scale : The size of each box, from ``0`` for nothing to ``1``.

    Example
    -------
    >>> drawing = scaled(Twist(Ty("X")).to_drawing(), .5)
    >>> drawing.boxes[0].scale
    0.5
    >>> drawing.add_box_corners()
    >>> drawing.rectangle(0)
    (Point(x=0.375, y=0.375), Point(x=0.625, y=0.625))
    """
    return restyled(drawing, {
        j: {"scale": scale} for j in range(len(drawing.boxes))})


def restyled(drawing: Drawing, styles: dict[int, dict]) -> Drawing:
    """
    The drawing with box ``j`` drawn with the attributes ``styles[j]``, see
    :data:`~discopy.config.BOX_DRAWING_ATTRIBUTES`.

    Parameters:
        drawing : The drawing to restyle.
        styles : The attributes of each box, by its index.

    Example
    -------
    >>> drawing = restyled(Twist(Ty("X")).to_drawing(), {0: {"turn": 1}})
    >>> drawing.boxes[0].turn
    1
    """
    boxes = list(drawing.boxes)
    for j, attributes in styles.items():
        boxes[j] = copy(boxes[j])
        for key, value in attributes.items():
            setattr(boxes[j], key, value)
    result = drawing.relabel_nodes({
        node: Node(node.kind, **dict(node.data, box=boxes[node.j]))
        for node in drawing.nodes if node.kind == "box"})
    result.boxes = tuple(boxes)
    return result


def turned_ports(
        drawing: Drawing, angles: dict[int, tuple[float, float]]) -> Drawing:
    """
    The drawing with the ports of box ``j`` where they are seen once its top
    and its bottom have turned ``angles[j]`` about its vertical axis: each
    is the cosine of its angle as far from the middle of its side, e.g. the
    rails of a ribbon turning, see :class:`DualRailStep`.

    Parameters:
        drawing : The drawing whose ports to turn.
        angles : The angles of the top and the bottom of each box, by its
            index.

    Example
    -------
    >>> from math import pi
    >>> drawing = Box("f", Ty("x", "y"), Ty("x")).to_drawing()
    >>> turned = turned_ports(drawing, {0: (pi, 0)})
    >>> [turned.positions[node].x for node in turned.box_dom_nodes]
    [1.5, 0.5]
    """
    positions = {}
    for j, (top, bottom) in angles.items():
        for kind, angle in [("box_dom", top), ("box_cod", bottom)]:
            ports = [node for node in drawing.nodes
                     if node.kind == kind and node.j == j]
            centre = sum(drawing.positions[node].x for node in ports)\
                / max(len(ports), 1)
            positions.update({node: Point(
                centre + (drawing.positions[node].x - centre) * cos(angle),
                drawing.positions[node].y) for node in ports})
    return drawing.relabel_nodes(positions=positions)


def joined(drawing: Drawing, angles: dict[int, float]) -> Drawing:
    """
    The drawing with the wires from box ``j`` to box ``j + 1`` the cosine of
    their angle ``angles[j]`` as long, none when it is negative: the rails of
    a ribbon seen from the back are the other way round, which only a box
    draws, see :class:`DualRailStep`.

    Parameters:
        drawing : The drawing whose wires to shorten.
        angles : The angle of the ribbon between box ``j`` and the next.

    Example
    -------
    >>> from math import pi
    >>> X = Ty("X")
    >>> twists = (Twist(X) >> Twist(X)).to_braided().to_drawing()
    >>> drawing = joined(twists, {0: pi})
    >>> sorted({p.y for node, p in drawing.positions.items()
    ...         if node.kind in ("box_dom", "box_cod")})
    [0.25, 1.0, 1.75]
    """
    def twists(node):
        return drawing.boxes[node.j].draw_as_dual_rail_twist
    positions = {}
    for j, angle in angles.items():
        ends = [node for node in drawing.nodes
                if (node.kind, node.data.get("j")) in (
                    ("box_cod", j), ("box_dom", j + 1))]
        # The ports of a box stay on its edge, those of a twist move to it.
        fixed = [node for node in ends if not twists(node)] or ends
        middle = sum(drawing.positions[node].y for node in fixed) / len(fixed)
        positions.update({node: Point(
            drawing.positions[node].x,
            middle + (drawing.positions[node].y - middle) * max(cos(angle), 0))
            for node in ends if twists(node)})
    return drawing.relabel_nodes(positions=positions)


def restack(drawing: Drawing, factors: list[float]) -> Drawing:
    """
    The drawing with the slice of each of its boxes ``factors[j]`` times as
    high, a slice going from half way to the box above to half way to the
    box below, the first from the top of the drawing and the last to its
    bottom, e.g. a box growing out of the next while the other shrinks.

    Parameters:
        drawing : The drawing to restack, one box per layer.
        factors : How high each slice is drawn, from ``0`` for nothing.

    Example
    -------
    >>> X = Ty("X")
    >>> drawing = restack((Twist(X) >> Twist(X)).to_drawing(), [0, 1])
    >>> drawing.height, drawing.positions[drawing.box_nodes[1]].y
    (1.0, 0.5)
    """
    def ys(j):
        return [p.y for node, p in drawing.positions.items()
                if node.kind != "box" and node.data.get("j") == j]
    cuts = [drawing.height] + [
        (min(ys(j)) + max(ys(j + 1))) / 2
        for j in range(len(drawing.boxes) - 1)] + [0]
    tops = [sum((cuts[k] - cuts[k + 1]) * factors[k]
                for k in range(j, len(factors))) for j in range(len(factors))]

    def move(y):
        j = next(j for j in range(len(factors)) if y >= cuts[j + 1])\
            if y > 0 else len(factors) - 1
        return tops[j] - (cuts[j] - y) * factors[j]
    result = drawing.relabel_nodes(positions={
        node: Point(p.x, move(p.y)) for node, p in drawing.positions.items()})
    result.height = tops[0]
    return result


def shifted(drawing: Drawing, dom: Drawing, cod: Drawing, t: float
            ) -> Drawing:
    """
    The drawing moved sideways so that its wires come in a fraction ``t`` of
    the way from where those of ``dom`` do to where those of ``cod`` do, its
    width that fraction of the way between theirs.

    Parameters:
        drawing : The drawing to move.
        dom : The drawing at ``t = 0``.
        cod : The drawing at ``t = 1``.
        t : The fraction of the way, from ``0`` to ``1``.

    Example
    -------
    >>> X = Ty("X")
    >>> wire, twist = Id(X).to_drawing(), Twist(X).to_drawing()
    >>> shifted(twist, wire, twist, 0).positions[twist.dom_nodes[0]].x
    0.25
    """
    def middle(d):
        nodes = d.dom_nodes or d.cod_nodes
        return sum(d.positions[node].x for node in nodes) / len(nodes)
    offset = (1 - t) * middle(dom) + t * middle(cod) - middle(drawing)
    result = drawing.relabel_nodes(positions={
        node: p.shift(x=offset) for node, p in drawing.positions.items()})
    result.width = dom.width + t * (cod.width - dom.width)
    return result


def grow(dom: Drawing, cod: Drawing, t: float) -> Drawing:
    """
    The drawing a fraction ``t`` of the way from ``dom`` to ``cod``, two
    drawings of one wire: ``dom`` shrinks to a point as ``cod`` grows from
    one, i.e. the drawing of ``dom`` then ``cod`` with each node of ``cod``
    moving in a straight line from the end of the last wire of ``dom`` to
    its place in ``cod``, and each node of ``dom`` from its place to the
    centre of the first box of ``cod``, under the box, or its bottom when it
    has none. The
    boxes of ``cod`` and their labels grow with it, see :func:`scaled`, and
    those of ``dom`` shrink, so that its ports stay on the edge of each box,
    and the drawing is that of ``dom`` at ``t = 0`` and of ``cod`` at
    ``t = 1``. A loop pulled straight is a ``cod`` with no box.

    Parameters:
        dom : The drawing at ``t = 0``.
        cod : The drawing at ``t = 1``.
        t : The fraction of the way, from ``0`` to ``1``.

    Example
    -------
    >>> X = Ty("X")
    >>> wire, twist = Id(X).to_drawing(), Twist(X).to_drawing()
    >>> assert grow(wire, twist, 0) == wire and grow(wire, twist, 1) == twist
    >>> middle = grow(wire, twist, .5)
    >>> middle.boxes[0].scale, middle.height
    (0.5, 1.0)
    """
    if t == 0:
        return dom
    if t == 1:
        return cod
    composite = scaled(dom, 1 - t).then(scaled(cod, t))
    above, = dom.graph.predecessors(dom.cod_nodes[0])
    n, bottom = len(dom.boxes), dom.positions[above]
    sink = cod.centre(0) if cod.boxes else cod.positions[cod.cod_nodes[0]]

    def ends(node):
        if node.kind in ("dom", "cod"):
            return dom.positions[node], cod.positions[node]
        if node.j < n:
            return dom.positions[node], sink
        return bottom, cod.positions[node.shift_j(-n)]
    result = composite.relabel_nodes(positions={
        node: between(a, b, t)
        for node in composite.nodes for a, b in [ends(node)]})
    return result.resized(dom, cod, t)


def pull(dom: Drawing, cod: Drawing, t: float, spin: float) -> Drawing:
    """
    The drawing a fraction ``t`` of the way from ``dom`` to ``cod``, the dual
    rail drawings of one ribbon, ``cod`` a twist: ``dom`` is pulled flat
    onto the top of the twist, each node of a rail moving in a straight line
    to the rail of the band on the same side of its ribbon, and its folds
    flattening with it, while the twist grows out of
    the bottom of ``dom`` and turns ``spin * t``, see
    :meth:`~discopy.drawing.backend.Backend.draw_ribbon_turn`. The loops of
    ``dom`` are pulled into the turn of the twist, e.g. in
    :class:`~discopy.traced.balanced.Yanking`.

    Parameters:
        dom : The dual rail drawing at ``t = 0``.
        cod : The dual rail drawing of a twist at ``t = 1``.
        t : The fraction of the way, from ``0`` to ``1``.
        spin : The turn of the twist at ``t = 1``.

    Example
    -------
    >>> from math import pi
    >>> X = Ty("X")
    >>> wire, twist = (d.to_braided().to_drawing() for d in (Id(X), Twist(X)))
    >>> assert pull(wire, twist, 0, 2 * pi) == wire
    >>> middle = pull(wire, twist, .5, 2 * pi)
    >>> middle.boxes[0].spin == pi
    True
    """
    if t in (0, 1):
        return cod if t else dom
    n = len(dom.boxes)
    composite = scaled(dom, 1 - t).then(
        restyled(cod, {0: {"turn": 0, "spin": spin * t}}))
    ports = sorted(cod.positions[node] for node in cod.box_dom_nodes)
    left, right, top = ports[0].x, ports[-1].x, ports[0].y
    bottom = sorted(dom.positions[node] for node in dom.cod_nodes)

    def ends(node):
        if node.kind in ("dom", "cod"):
            return dom.positions[node], cod.positions[node]
        if node.j < n:  # each rail onto the rail of the band on its side
            wire = getattr(node, "x", None)
            x = (left + right) / 2 if wire is None\
                else left if wire.inside[0].cod is not None else right
            return dom.positions[node], Point(x, top)
        end = cod.positions[node.shift_j(-n)]
        start = bottom[node.i] if "i" in node.data else Point(
            sum(p.x for p in bottom) / len(bottom), bottom[0].y)
        return start, end
    result = composite.relabel_nodes(positions={
        node: between(a, b, t)
        for node in composite.nodes for a, b in [ends(node)]})
    result.width = dom.width + t * (cod.width - dom.width)
    result.height = dom.height + t * (cod.height - dom.height)
    return result


class Twisting[category](rewrite.Step):
    """
    A twist and its inverse grown out of a wire: the instance of
    ``twist_inverse``, or ``inverse_twist``, of
    :class:`~discopy.abc.BalancedCategory`, a step of the rewrites of the
    ``category``, :class:`Diagram` when not given. Its dagger takes the pair
    back out.

    Parameters:
        x : The type of the wire.
        inverse : Whether the inverse comes first.
        is_dagger : Whether the step goes the other way, from the twists to
            the wire.

    Example
    -------
    >>> X = Ty("X")
    >>> step = Twisting(X)
    >>> print(step.dom, "|", step.cod)
    Id(X) | Twist(X) >> Twist(X)[::-1]
    >>> print(Twisting(X, inverse=True).cod)
    Twist(X)[::-1] >> Twist(X)
    >>> print(step.dagger(), "|", step.dagger().cod)
    Twisting(X)[::-1] | Id(X)

    Drawn with ribbons, see :class:`DualRailStep`, the ribbon turns over
    and back:

    >>> _ = (DualRailStep(step) >> DualRailStep(step.dagger())).to_gif(
    ...     tween=12, timestep=60, loop=True,
    ...     doctest="docs/_static/balanced/twisting.gif")

    .. image:: /_static/balanced/twisting.gif
        :align: center
    """
    serialised_attrs = ("x", "*", "inverse", "is_dagger")

    @classmethod
    def levels(cls, C) -> tuple[type, ...]:
        """
        The steps of the category, of which a twisting is one.

        >>> assert Twisting.levels(Diagram) == (rewrite.Step[Diagram], )
        """
        return (rewrite.Step[C], )

    @staticmethod
    def category_of(*args, **kwargs) -> type:
        """ Balanced diagrams, unless the class is given a category. """
        return Diagram

    def __init__(self, x: monoidal.Ty, *, inverse=False, is_dagger=False):
        self.x, self.inverse = x, inverse
        twist = self.category.twist(x)
        twists = twist[::-1] >> twist if inverse else twist >> twist[::-1]
        wire = self.category.id(x)
        rewrite.Step.__init__(
            self, f"Twisting({x}" + (", inverse=True)" if inverse else ")"),
            *((twists, wire) if is_dagger else (wire, twists)),
            is_dagger=is_dagger)

    def __repr__(self):
        if self.is_dagger:
            return repr(self.dagger()) + ".dagger()"
        return f"balanced.Twisting({self.x!r}"\
            + (", inverse=True)" if self.inverse else ")")

    def dagger(self) -> Twisting:
        return type(self)(self.x, inverse=self.inverse,
                          is_dagger=not self.is_dagger)

    def frame(self, t: float) -> Drawing:
        """
        The twists grow out of the wire, see :func:`grow`.

        Parameters:
            t : The fraction of the way, from ``0`` to ``1``.

        Example
        -------
        >>> step = Twisting(Ty("X"))
        >>> assert step.frame(0) == step.dom.to_drawing()
        >>> assert step.frame(1) == step.cod.to_drawing()
        >>> assert step.dagger().frame(.25) == step.frame(.75)
        """
        if self.is_dagger:
            return self.dagger().frame(1 - t)
        return grow(self.dom.to_drawing(), self.cod.to_drawing(), t)

    def dual_rail_frame(self, t: float) -> Drawing:
        """
        The ribbon turns a full circle in the middle and back, see
        :class:`DualRailStep`: the top of the twist and the bottom of its
        inverse stay put as their middle turns ``2 * pi * t``.

        Parameters:
            t : The fraction of the way, from ``0`` to ``1``.

        Example
        -------
        >>> step = DualRailStep(Twisting(Ty("X")))
        >>> assert step.frame(0) == step.dom.to_drawing()
        >>> assert step.frame(1) == step.cod.to_drawing()
        >>> step.frame(.5).boxes[1].turn == pi
        True
        """
        if self.is_dagger:
            return self.dagger().dual_rail_frame(1 - t)
        start, end = (side.to_braided().to_drawing()
                      for side in (self.dom, self.cod))
        if t in (0, 1):
            return end if t else start
        angle = (-1 if self.inverse else 1) * 2 * pi * t
        result = restyled(end, {0: {"turn": 0, "spin": angle},
                                1: {"turn": angle, "spin": -angle}})
        result = turned_ports(result, {0: (0, angle), 1: (angle, 0)})
        return shifted(joined(result, {0: angle}), start, end, t)


class BoxTwisting[category](rewrite.Step):
    """
    The twist pulled through a box: the instance of ``twist_naturality`` of
    :class:`~discopy.abc.BalancedCategory`, from ``f >> twist(f.cod)`` to
    ``twist(f.dom) >> f``, a step of the rewrites of the ``category``,
    :class:`Diagram` when not given. Drawn with ribbons, see
    :class:`DualRailStep`, the ribbon carries the box a full circle round
    its vertical axis as the twist goes through it. Its dagger pulls the
    twist back out.

    Parameters:
        f : The box, or any diagram drawn as one.
        is_dagger : Whether the step goes the other way.

    Example
    -------
    >>> x, y = Ty("x"), Ty("y")
    >>> f = Box("f", x, y)
    >>> step = BoxTwisting(f)
    >>> print(step.dom, "|", step.cod)
    f >> Twist(y) | Twist(x) >> f
    >>> print(step.dagger(), "|", step.dagger().cod)
    BoxTwisting(f)[::-1] | f >> Twist(y)
    >>> _ = (DualRailStep(step) >> DualRailStep(step.dagger())).to_gif(
    ...     tween=16, timestep=60, loop=True,
    ...     doctest="docs/_static/balanced/box-twisting.gif")

    .. image:: /_static/balanced/box-twisting.gif
        :align: center
    """
    serialised_attrs = ("f", "*", "is_dagger")

    @classmethod
    def levels(cls, C) -> tuple[type, ...]:
        """
        The steps of the category, of which a box twisting is one.

        >>> assert BoxTwisting.levels(Diagram) == (rewrite.Step[Diagram], )
        """
        return (rewrite.Step[C], )

    @staticmethod
    def category_of(*args, **kwargs) -> type:
        """ Balanced diagrams, unless the class is given a category. """
        return Diagram

    def __init__(self, f: Diagram, *, is_dagger=False):
        self.f, twist = f, self.category.twist
        dom, cod = f >> twist(f.cod), twist(f.dom) >> f
        rewrite.Step.__init__(
            self, f"BoxTwisting({f})",
            *((cod, dom) if is_dagger else (dom, cod)), is_dagger=is_dagger)

    def __repr__(self):
        if self.is_dagger:
            return repr(self.dagger()) + ".dagger()"
        return f"balanced.BoxTwisting({self.f!r})"

    def dagger(self) -> BoxTwisting:
        return type(self)(self.f, is_dagger=not self.is_dagger)

    def frame(self, t: float) -> Drawing:
        """
        The drawing of ``twist(f.dom) >> f >> twist(f.cod)`` with the first
        twist growing out of the top of the box as the second shrinks into
        its bottom, and the box turned ``2 * pi * t``.

        Parameters:
            t : The fraction of the way, from ``0`` to ``1``.

        Example
        -------
        >>> step = BoxTwisting(Box("f", Ty("x"), Ty("y")))
        >>> assert step.frame(0) == step.dom.to_drawing()
        >>> assert step.frame(1) == step.cod.to_drawing()
        >>> assert step.dagger().frame(.25) == step.frame(.75)
        """
        if self.is_dagger:
            return self.dagger().frame(1 - t)
        if t == 0:
            return self.dom.to_drawing()
        if t == 1:
            return self.cod.to_drawing()
        twist, f = self.category.twist, self.f
        above, below = twist(f.dom).to_drawing(), twist(f.cod).to_drawing()
        composite = scaled(above, t).then(
            f.to_drawing().relabel_nodes()).then(scaled(below, 1 - t))
        start, end = self.dom.to_drawing(), self.cod.to_drawing()
        n = len(above.boxes)

        def port(drawing, kind, j):
            xs = [p for node, p in drawing.positions.items()
                  if node.kind == kind and node.j == j]
            return Point(sum(p.x for p in xs) / len(xs), xs[0].y) if xs\
                else drawing.centre(j)

        def ends(node):
            if node.kind in ("dom", "cod"):
                return start.positions[node], end.positions[node]
            if node.j < n:
                return port(start, "box_dom", 0), end.positions[node]
            if node.j == n:
                return (start.positions[node.shift_j(-n)],
                        end.positions[node])
            return (start.positions[node.shift_j(-n)],
                    port(end, "box_cod", n))
        result = composite.relabel_nodes(positions={
            node: between(a, b, t)
            for node in composite.nodes for a, b in [ends(node)]})
        return result.resized(start, end, t)

    def dual_rail_frame(self, t: float) -> Drawing:
        """
        The box turns a full circle with its ribbons, see
        :class:`DualRailStep`: the twist above it grows ``2 * pi * t`` out
        of its top as the one below unwinds into its bottom, so that the
        ribbon carries the box round. The box is seen turned, its width and
        its ports the cosine of its turn, its back showing no label.

        Parameters:
            t : The fraction of the way, from ``0`` to ``1``.

        Example
        -------
        >>> step = DualRailStep(BoxTwisting(Box("f", Ty("x"), Ty("y"))))
        >>> assert step.frame(0) == step.dom.to_drawing()
        >>> assert step.frame(1) == step.cod.to_drawing()
        >>> step.frame(.5).boxes[1].turn == pi
        True
        """
        if self.is_dagger:
            return self.dagger().dual_rail_frame(1 - t)
        start, end = (side.to_braided().to_drawing()
                      for side in (self.dom, self.cod))
        if t in (0, 1):
            return end if t else start
        twist, f, angle = self.category.twist, self.f, 2 * pi * t
        whole = (twist(f.dom) >> f >> twist(f.cod)).to_braided().to_drawing()
        result = restyled(whole, {
            0: {"turn": 0, "spin": angle}, 1: {"turn": angle},
            2: {"turn": angle, "spin": 2 * pi - angle}})
        result = turned_ports(result, {
            0: (0, angle), 1: (angle, angle), 2: (angle, 2 * pi)})
        result = joined(restack(result, [t, 1, 1 - t]), {0: angle, 1: angle})
        return shifted(result, start, end, t)


class DualRailStep[category](rewrite.Step):
    """
    The dual rail of a step, from the dual rail of its domain to that of its
    codomain, see :meth:`Diagram.to_braided`, its frames drawn with its
    wires as ribbons by its ``dual_rail_frame``: a twist turns the ribbon
    over, showing its back, e.g. in :class:`Twisting` and
    :class:`BoxTwisting`. Its dagger is the dual rail of the dagger.

    Parameters:
        step : The step, of balanced or ribbon diagrams.

    Example
    -------
    >>> step = DualRailStep(Twisting(Ty("X")))
    >>> print(step.dom, "|", step.cod)
    Id(X @ X) | DualRailTwist(X @ X) >> DualRailTwist(X @ X)[::-1]
    >>> print(step.dagger())
    DualRailStep(Twisting(X)[::-1])
    """
    serialised_attrs = ("step", )

    @classmethod
    def levels(cls, C) -> tuple[type, ...]:
        """
        The steps of the category, of which a dual rail step is one.

        >>> assert DualRailStep.levels(Diagram) == (rewrite.Step[Diagram], )
        """
        return (rewrite.Step[C], )

    @staticmethod
    def category_of(step, *args, **kwargs) -> type:
        """ The category of the step, in which its dual rail lands. """
        return step.category

    def __init__(self, step: rewrite.Step):
        self.step = step
        rewrite.Step.__init__(
            self, f"DualRailStep({step})",
            step.dom.to_braided(), step.cod.to_braided())

    def __repr__(self):
        return f"balanced.DualRailStep({self.step!r})"

    def dagger(self) -> DualRailStep:
        return type(self)(
            self.step.dagger())  # ty: ignore[invalid-argument-type]

    def frame(self, t: float) -> Drawing:
        """
        The frame of the step drawn with ribbons.

        Parameters:
            t : The fraction of the way, from ``0`` to ``1``.
        """
        return self.step.dual_rail_frame(t)


TermBase = kappa_calculus(Diagram)
Term = TermBase.Variable | TermBase.Constant | TermBase.Application\
    | TermBase.Kappa | TermBase.Let


Bubble = Diagram.Box.from_args

export(__name__)
