# -*- coding: utf-8 -*-

"""
The free `balanced category
<https://ncatlab.org/nlab/show/balanced+monoidal+category>`_, i.e. diagrams
with braids and a twist.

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
    BoxTwisting
    Balancing
    DualRailStep

.. admonition:: Functions

    .. autosummary::
        :template: function.rst
        :nosignatures:
        :toctree:

        double_rail

The dual rail encoding :meth:`Diagram.to_braided` doubles every wire of a
balanced diagram into its two rails, see :meth:`Diagram.DualRail` and
:func:`double_rail`.
"""

from __future__ import annotations

from copy import copy
from functools import cached_property
from math import pi
from dataclasses import dataclass

from discopy import (
    config, monoidal, braided, combinatorial, messages, rewrite)
from discopy import cospan
from discopy.abc import BalancedCategory, FeedbackCategory
from discopy.cat import category, kappa_calculus, Structural
from discopy.monoidal import (  # noqa: F401  pylint: disable=unused-import
    Colour)
from discopy.drawing import string
from discopy.drawing.balanced import box_twisting, grow, on_rails
from discopy.drawing.strip import Simulation, balance, simulate
from discopy.utils import export, factory_name, assert_isatomic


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
    twist_sliding = BalancedCategory.twist_sliding.failing(
        messages.FREE_TWIST)

    @classmethod
    def DualRail(  # pylint: disable=invalid-name  # a functor, as upstream
            cls, width: float | None = None, colour="gray", *, drawing=False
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
            drawing : Keep existing rails and animate rewrite holes when
                preparing a diagram for display.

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
            from discopy.feedback.monoidal import Functor as functor

        def encoded(x):
            return isinstance(x.dom, Ribbon) or isinstance(x.cod, Ribbon)

        def on_wire(x):
            if drawing and encoded(x):
                return x
            return level.ob(*double_rail(x, width, colour).inside)

        def image(box) -> monoidal.Diagram:
            if drawing and isinstance(box.data, rewrite.Step):
                if isinstance(box.data, DualRailStep):
                    return box
                return DualRailStep(box.data).hole
            if drawing and (box.dom or box.cod) and all(
                    encoded(x) for side in (box.dom, box.cod) for x in side):
                return box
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
        rails = functor(ob_map=on_wire, ar_map=image, dom=level, cod=level)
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

        >>> from discopy.drawing import side_by_side
        >>> side_by_side(Twist(X), braided_twist, symbol="$\\\\mapsto$").draw(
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


@Diagram.factory(BalancedCategory.atomic_twist)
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
        cod (~discopy.abc.Category) :
            The codomain, :code:`Diagram` by default.
    """
    dom = cod = Diagram
    requires = BalancedCategory


Map = combinatorial.Map[Diagram]
Hypergraph = cospan.hypergraph.Hypergraph[Diagram]
Id = Diagram.id


@Diagram.extend
class Equation(braided.Equation):
    """ The :class:`braided.Equation` of balanced diagrams. """


class Twisting[category](rewrite.Equation):
    """
    A twist and its inverse grown out of a wire: the instance of
    ``double_twisting`` of :class:`~discopy.abc.BalancedCategory` with one
    twist, a step of the rewrites of the ``category``, :class:`Diagram` when
    not given. Its dagger takes the pair back out.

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
    >>> assert step.cod == Diagram.double_twisting.instance(X, 1).dom

    Drawn with ribbons, see :class:`DualRailStep`, the ribbon turns over
    and back:

    >>> _ = (DualRailStep(step) >> DualRailStep(step.dagger())).to_gif(
    ...     tween=12, timestep=60, loop=True,
    ...     doctest="docs/_static/balanced/twisting.gif")

    .. image:: /_static/balanced/twisting.gif
        :align: center
    """
    serialised_attrs = ("x", "*", "inverse", "is_dagger")
    __str__, to_tree = rewrite.Step.__str__, rewrite.Step.to_tree
    from_tree = classmethod(rewrite.Step.from_tree.__func__)

    @classmethod
    def levels(cls, C) -> tuple[type, ...]:
        """
        The equations of the category, of which a twisting is one.

        >>> assert Twisting.levels(Diagram) == (Diagram.Equation[Diagram], )
        """
        return (C.Equation[C], )

    @staticmethod
    def category_of(*args, **kwargs) -> type:
        """ Balanced diagrams, unless the class is given a category. """
        return Diagram

    def __init__(self, x: monoidal.Ty, *, inverse=False, is_dagger=False):
        self.x, self.inverse = x, inverse
        first, wire, second = self.category.double_twisting.instance(
            x, 1).terms
        twists = second if inverse else first
        self.root.__init__(
            self, *((twists, wire) if is_dagger else (wire, twists)),
            name=f"Twisting({x}" + (", inverse=True)" if inverse else ")"),
            is_dagger=is_dagger)

    def __repr__(self):
        if self.is_dagger:
            return repr(self.dagger()) + ".dagger()"
        return f"balanced.Twisting({self.x!r}"\
            + (", inverse=True)" if self.inverse else ")")

    def dagger(self) -> Twisting:
        return type(self)(self.x, inverse=self.inverse,
                          is_dagger=not self.is_dagger)

    def frame(self, t: float) -> string.Diagram:
        """
        The twists grow out of the wire, see
        :func:`~discopy.drawing.balanced.grow`.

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

    @cached_property
    def simulation(self) -> Simulation:
        """
        The ribbon turning a full circle in the middle, simulated in space,
        see :func:`~discopy.drawing.strip.simulate`: as its middle turns,
        the turn gathers into a twist above it and an inverse twist below.
        """
        dom, cod = (side.to_braided().to_drawing()
                    for side in (self.dom, self.cod))
        return simulate(dom, cod, spin=(
            .5, (-1 if self.inverse else 1) * 2 * pi))

    def dual_rail_frame(self, t: float) -> string.Diagram:
        """
        The frame of the ribbon turning, see :attr:`simulation` and
        :class:`DualRailStep`.

        Parameters:
            t : The fraction of the way, from ``0`` to ``1``.

        Example
        -------
        >>> step = DualRailStep(Twisting(Ty("X")))
        >>> assert step.frame(0) == step.dom.to_drawing()
        >>> assert step.frame(1) == step.cod.to_drawing()
        >>> strip = step.frame(.5).box_nodes[0].box.strip
        >>> round(float(min(strip.facing)), 1)
        -1.0
        """
        if self.is_dagger:
            return self.dagger().dual_rail_frame(1 - t)
        return self.simulation(t)


class BoxTwisting[category](rewrite.Equation):
    """
    The twist pulled through a box: the instance of ``twist_sliding`` of
    :class:`~discopy.abc.BalancedCategory`, from ``f >> twist(f.cod)`` to
    ``twist(f.dom) >> f``, a step of the rewrites of the ``category``, that
    of ``f`` when not given. Drawn with ribbons, see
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
    >>> assert step.terms == Diagram.twist_sliding.instance(f).terms
    >>> _ = (DualRailStep(step) >> DualRailStep(step.dagger())).to_gif(
    ...     tween=16, timestep=60, loop=True,
    ...     doctest="docs/_static/balanced/box-twisting.gif")

    .. image:: /_static/balanced/box-twisting.gif
        :align: center
    """
    serialised_attrs = ("f", "*", "is_dagger")
    __str__, to_tree = rewrite.Step.__str__, rewrite.Step.to_tree
    from_tree = classmethod(rewrite.Step.from_tree.__func__)

    @classmethod
    def levels(cls, C) -> tuple[type, ...]:
        """
        The equations of the category, of which a box twisting is one.

        >>> assert BoxTwisting.levels(Diagram) == (Diagram.Equation[Diagram], )
        """
        return (C.Equation[C], )

    @staticmethod
    def category_of(*args, **kwargs) -> type:
        """ The category of the box that twists, the first argument. """
        return (args[0] if args else kwargs["f"]).ar

    def __init__(self, f: Diagram, *, is_dagger=False):
        self.f = f
        terms = self.category.twist_sliding.instance(f).terms
        self.root.__init__(
            self, *(terms[::-1] if is_dagger else terms),
            name=f"BoxTwisting({f})", is_dagger=is_dagger)

    def __repr__(self):
        if self.is_dagger:
            return repr(self.dagger()) + ".dagger()"
        return f"balanced.BoxTwisting({self.f!r})"

    def dagger(self) -> BoxTwisting:
        return type(self)(self.f, is_dagger=not self.is_dagger)

    def frame(self, t: float) -> string.Diagram:
        """
        The first twist grows out of the top of the box as the second shrinks
        into its bottom, see :func:`~discopy.drawing.balanced.box_twisting`.

        Parameters:
            t : The fraction of the way, from ``0`` to ``1``.

        Example
        -------
        >>> step = BoxTwisting(Box("f", Ty("x"), Ty("y")))
        >>> assert step.frame(0) == step.dom.to_drawing()
        >>> assert step.frame(1) == step.cod.to_drawing()
        >>> assert step.dagger().frame(.25) == step.frame(.75)
        """
        return box_twisting(self, t)

    @cached_property
    def simulation(self) -> Simulation:
        """
        The box turning a full circle with its ribbon, simulated in space,
        see :func:`~discopy.drawing.strip.simulate`: the twist below it
        unwinds into it as the one above it winds out of it.
        """
        dom, cod = (side.to_braided().to_drawing()
                    for side in (self.dom, self.cod))
        return simulate(dom, cod, spin=(None, 2 * pi))

    def dual_rail_frame(self, t: float) -> string.Diagram:
        """
        The frame of the box turning, see :attr:`simulation` and
        :class:`DualRailStep`: the box is seen turned, its face narrowing
        with the cosine of its turn, its back showing no label.

        Parameters:
            t : The fraction of the way, from ``0`` to ``1``.

        Example
        -------
        >>> step = DualRailStep(BoxTwisting(Box("f", Ty("x"), Ty("y"))))
        >>> assert step.frame(0) == step.dom.to_drawing()
        >>> assert step.frame(1) == step.cod.to_drawing()
        """
        if self.is_dagger:
            return self.dagger().dual_rail_frame(1 - t)
        return self.simulation(t)


class Balancing[category](rewrite.Step):
    """
    The band of the ribbons of ``x`` and ``y`` twisted a full turn as one,
    pulled apart into their braid, each twisted, and the braid back: the
    instance of ``balancing`` of :class:`~discopy.abc.BalancedCategory`
    on ribbons, a step of the rewrites of the ``category``, :class:`Diagram`
    when not given. :meth:`Diagram.twist` is ``balancing`` itself, so
    the step lies in the dual rail encoding, see :meth:`Diagram.to_braided`,
    from the twist of the band, :class:`DualRailTwist` on all its rails, to
    the dual rail of :code:`twist(x @ y)`. Its dagger pulls them back into
    the band.

    Parameters:
        x : The type of the first ribbon, atomic.
        y : The type of the second ribbon, atomic.
        is_dagger : Whether the step goes the other way, into the band.

    Example
    -------
    >>> step = Balancing(Ty("x"), Ty("y"))
    >>> print(step.dom)
    DualRailTwist(x @ x @ y @ y)
    >>> print(step.cod)  # doctest: +NORMALIZE_WHITESPACE
    DualRailBraid(x @ x, y @ y) >> DualRailTwist(y @ y) @ x @ x
        >> y @ y @ DualRailTwist(x @ x) >> DualRailBraid(y @ y, x @ x)
    >>> assert step.frame(0) == step.dom.to_drawing()
    >>> assert step.frame(1) == step.cod.to_drawing()
    >>> assert step.dagger().frame(.25) == step.frame(.75)

    As the band turns over, its ribbons wind round each other once and
    each turns over once:

    >>> _ = (step >> step.dagger()).to_gif(
    ...     tween=12, timestep=60, loop=True,
    ...     doctest="docs/_static/balanced/balancing.gif")

    .. image:: /_static/balanced/balancing.gif
        :align: center
    """
    serialised_attrs = ("x", "y", "is_dagger")

    @classmethod
    def levels(cls, C) -> tuple[type, ...]:
        """
        The steps of the category, of which a balancing is one.

        >>> assert Balancing.levels(Diagram) == (rewrite.Step[Diagram], )
        """
        return (rewrite.Step[C], )

    @staticmethod
    def category_of(*args, **kwargs) -> type:
        """ Balanced diagrams, unless the class is given a category. """
        return Diagram

    def __init__(self, x: monoidal.Ty, y: monoidal.Ty, is_dagger=False):
        assert_isatomic(x, monoidal.Ty)
        assert_isatomic(y, monoidal.Ty)
        self.x, self.y = x, y
        apart = self.category.balancing.instance(x, y).terms[1].to_braided()
        band = DualRailTwist(apart.dom)
        rewrite.Step.__init__(
            self, f"Balancing({x}, {y})",
            *((apart, band) if is_dagger else (band, apart)),
            is_dagger=is_dagger)

    def __repr__(self):
        if self.is_dagger:
            return repr(self.dagger()) + ".dagger()"
        return f"balanced.Balancing({self.x!r}, {self.y!r})"

    def dagger(self) -> Balancing:
        return type(self)(self.x, self.y, is_dagger=not self.is_dagger)

    @cached_property
    def simulation(self) -> Simulation:
        """ The two ribbons pulled apart, see
        :func:`~discopy.drawing.strip.balance`. """
        forward = self.dagger() if self.is_dagger else self
        return balance(forward.dom.to_drawing(), forward.cod.to_drawing())

    def frame(self, t: float) -> string.Diagram:
        """
        The frame of the band pulled apart, see :attr:`simulation`.

        Parameters:
            t : The fraction of the way, from ``0`` to ``1``.
        """
        return self.simulation(1 - t if self.is_dagger else t)


class DualRailStep[category](rewrite.Step):
    """
    The dual rail of a step, from the dual rail of its domain to that of its
    codomain, see :meth:`Diagram.to_braided`, its frames drawn with its
    wires as ribbons by its ``dual_rail_frame``: a twist turns the ribbon
    over, showing its back, e.g. in :class:`Twisting` and
    :class:`BoxTwisting`. Other steps carry their pairs of ports along
    the paths of the original ports. Its dagger is the dual rail of the dagger.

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

    @cached_property
    def forward(self) -> rewrite.Step:
        """ The step, or its dagger when it is one, kept so that its
        frames, e.g. a simulation, are computed once. """
        return self.step.dagger() if self.step.is_dagger\
            else self.step  # ty: ignore[invalid-return-type]

    @property
    def is_substitution(self) -> bool:
        """ Whether the step is, see
        :attr:`~discopy.rewrite.Step.is_substitution`.

        >>> assert not DualRailStep(Twisting(Ty("X"))).is_substitution
        """
        return self.step.is_substitution

    def frame(self, t: float) -> string.Diagram:
        """
        The frame of the step drawn with ribbons, with the canonical
        layouts at the endpoints for composition with other steps.

        Parameters:
            t : The fraction of the way, from ``0`` to ``1``.
        """
        if t in (0, 1):
            return (self.cod if t else self.dom).to_drawing()
        return self.animation_frame(t)

    def animation_frame(self, t: float) -> string.Diagram:
        """
        Like :meth:`frame` but keeping the material pose of a ribbon move at
        its ends, so that a step turning round into its dagger does not cut
        to the canonical layout for one frame. A step without a material
        pose moves each pair of rails along the path of its port, see
        :func:`~discopy.drawing.balanced.on_rails`, or, when the frame of
        the step has other boxes than either side, or tilts its crossings
        as :class:`~discopy.braided.BraidSliding` does, as a plain
        :class:`~discopy.rewrite.Step` between the two sides on rails.

        Parameters:
            t : The fraction of the way, from ``0`` to ``1``.

        >>> step = DualRailStep(Twisting(Ty("X")))
        >>> assert step.animation_frame(0) == step.dom.to_drawing()
        >>> X, Y = map(Ty, "XY")
        >>> slide = DualRailStep(
        ...     braided.BraidSliding(Box("f", X, X), Y))
        >>> _ = slide.animation_frame(.5).to_svg()
        """
        material = getattr(self.forward, "dual_rail_frame", None)
        if material is not None:
            return material(1 - t if self.step.is_dagger else t)
        if t in (0, 1) or self.is_substitution\
                or isinstance(self.step, braided.BraidSliding):
            return super().frame(t)
        frame = self.step.frame(t)
        for plain, rails in (
                (self.step.dom, self.dom), (self.step.cod, self.cod)):
            if frame.boxes == plain.to_drawing().boxes:
                return on_rails(frame, rails.to_drawing())
        return super().frame(t)


TermBase = kappa_calculus(Diagram)
Term = TermBase.Variable | TermBase.Constant | TermBase.Application\
    | TermBase.Kappa | TermBase.Let


Bubble = Diagram.Box.from_args

export(__name__)
