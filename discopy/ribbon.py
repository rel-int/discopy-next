# -*- coding: utf-8 -*-

"""
The free `ribbon category <https://ncatlab.org/nlab/show/ribbon+category>`_,
i.e. diagrams with braids, cups and caps.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Ty
    Nat
    Layer
    Diagram
    Box
    Cup
    Cap
    Braid
    BraidWord
    Twist
    Tangle
    Feedback
    Feedforward
    Trace
    Wait
    Sum
    Functor
    DualRailBraid
    DualRailTwist
    DualRailCup
    DualRailCap
    Equation
    CupYanking
    CapYanking
    LeftYanking
    RightYanking
"""

from __future__ import annotations

from functools import cached_property
from typing import ClassVar

from discopy import (
    balanced, braided, cat, messages, monoidal, pivotal, rewrite)
from discopy.feedback.closed import balanced as traced
from discopy.abc import RibbonCategory
from discopy.cat import category, Structural
from discopy.drawing import string
from discopy.drawing.ribbon import curling
from discopy.drawing.strip import Turn
from discopy.traced.balanced import Yanking
from discopy.utils import (
    export, classproperty, factory_key, factory_name, from_tree, get_origin)


class Layer(pivotal.Layer):
    """
    A ribbon layer is a pivotal layer whose plumbing is a :class:`Tangle`
    when it is not the identity.

    Example
    -------
    >>> X, Y = map(Ty, "XY")
    >>> tangle = Tangle(Braid(X, Y))
    >>> assert Layer(tangle, X) == Layer(Tangle(Braid(X, Y) @ X))
    """


@category
# pylint: disable-next=inconsistent-mro  # astroid's, not Python's
class Diagram(pivotal.Diagram, traced.Diagram, RibbonCategory):
    """
    A ribbon diagram is a pivotal diagram and a balanced closed feedback
    diagram.

    Parameters:
        inside(Layer) : The layers of the diagram.
        dom (Ty) : The domain of the diagram, i.e. its input.
        cod (Ty) : The codomain of the diagram, i.e. its output.

    .. rubric:: The twist is the trace of the braid

    A ribbon category is a braided pivotal category such that the trace of
    the braid is unitary. Equivalently, it is a balanced pivotal category such
    that the twist is the trace of the braid :cite:`Selinger10`. This is made
    explicit by drawing wires as ribbons, see :meth:`to_ribbons`, i.e. two
    parallel wires with the twist drawn as the double braid.

    >>> X = Ty("X")
    >>> twist_l = Braid(X, X).trace(left=True)
    >>> twist_r = Braid(X, X).trace(left=False)
    >>> ribbon_twist = Diagram.twist(X).to_ribbons()
    >>> eq = Equation(ribbon_twist, twist_l.to_ribbons())
    >>> eq.draw(symbol="$\\\\mapsto$", wire_labels=False,
    ...     doctest="docs/_static/balanced/ribbon_twist.svg")

    .. image:: /_static/balanced/ribbon_twist.svg

    A ribbon category is strict whenever the twist is the identity. Strict
    ribbon categories have diagrams with knots, i.e. ribbons where the two
    parallel wires coincide and the twist is the identity.

    >>> eq_strict = Equation(twist_l, Id(X), twist_r)
    >>> eq_strict.draw(dual_rail=False, margins=(.2, .1),
    ...                doctest="docs/_static/ribbon/strict.svg")

    .. image:: /_static/ribbon/strict.svg
        :align: center
    """
    Box: ClassVar[type["pivotal.Box"]]
    Braid: ClassVar[type["Braid"]]
    Functor: ClassVar[type["Functor"]]
    Cup: ClassVar[type["pivotal.Cup"]]
    Cap: ClassVar[type["pivotal.Cap"]]
    Twist: ClassVar[type["Twist"]]
    Sum: ClassVar[type["pivotal.Sum"]]
    BraidWord: ClassVar[type["BraidWord"]]
    Tangle: ClassVar[type["Tangle"]]
    Plumbing = classproperty(lambda cls: cls.Tangle)
    Layer = Layer
    curling_cap = RibbonCategory.curling_cap.failing(messages.FREE_CURL)
    curling_cup = RibbonCategory.curling_cup.failing(messages.FREE_CURL)

    def cup(self, x, y):
        """
        Post-compose a ribbon diagram with a cup between wires ``x`` and ``y``
        by introducing braids.

        Parameters:
            x : The wire on the left of the cup.
            y : The wire on the right of the cup.
        """
        if min(x, y) < 0 or max(x, y) >= len(self.cod):
            raise ValueError(f"Indices {x, y} are out of range.")
        if x == y:
            raise ValueError(f"A cup joins two distinct wires, got {x, y}.")
        x, y = min(x, y), max(x, y)
        for i in range(x, y - 1):
            braid = self.Braid(self.cod[i], self.cod[i + 1])
            self = self >> self.cod[:i] @ braid @ self.cod[i + 2:]
        cup = self.Cup(self.cod[y - 1], self.cod[y])
        return self >> self.cod[:y - 1] @ cup @ self.cod[y + 1:]

    def to_ribbons(self, width: float | None = None, colour="gray"):
        """
        Doubles every object and sends the twist to the braid, folding cups
        and caps into a single box.

        Parameters:
            width : The width of a ribbon, i.e. the gap between the two wires
                encoding each object, defaults to the ``ribbon_width`` in
                :data:`discopy.config.DRAWING_DEFAULT`. Set to ``0`` to return
                the diagram as is, i.e. without doubling it into dual rails.
            colour : The name of the colour filling the inside of each ribbon
                (or a function from object to colour name), see
                :func:`~discopy.balanced.double_rail`.

        Example
        -------

        >>> X = Ty("X")
        >>> braided_twist = Diagram.twist(X).to_ribbons()

        .. image:: /_static/balanced/twist_dual_rail.svg

        Arbitrary ribbon diagrams, with boxes, braids, twists, cups and caps,
        are drawn in this dual rail encoding by default: pass
        ``dual_rail=False`` to ``draw``, ``to_gif`` or ``to_manim`` for single
        wires, or use this method to choose a colour or width. Only the
        drawing changes. Every object is doubled into a
        coloured ribbon, a braid becomes two ribbons crossing (the one going
        under is shadowed), a twist becomes a ribbon turning over and a cup or
        cap becomes a ribbon folding back.

        >>> Y, Z = map(Ty, "YZ")
        >>> f, g = Box("f", X @ Y, X @ Y), Box("g", X @ Y, X @ Y)
        >>> diagram = (f @ Z
        ...     >> X @ Y @ Twist(Z)
        ...     >> X @ Braid(Y, Z)
        ...     >> Braid(X, Z) @ Y
        ...     >> Z @ g
        ...     >> Braid(Z, X) @ Y
        ...     >> X @ Braid(Z, Y)).trace(left=False)
        >>> diagram.to_ribbons().draw(
        ...     wire_labels=False, doctest="docs/_static/ribbon/dual_rail.svg")

        .. image:: /_static/ribbon/dual_rail.svg
            :align: center
        """
        if width == 0:
            return self
        return self.open_traces().to_braided(width, colour)


@Diagram.extend
class BraidWord(traced.Diagram.BraidWord, Diagram.Box):
    """
    A braid word in a ribbon diagram, rotated by a half turn as its braids
    are: crossing ``i`` of ``n`` wires goes to crossing ``n - i``, over
    stays over, and the word is read backwards.

    >>> X, Y, Z = map(Ty, "XYZ")
    >>> braid = BraidWord(X @ Y @ Z, [1, -2])
    >>> assert braid.r.to_generators() == braid.to_generators().r
    """
    def rotate(self, left=False):
        n, dom = len(self.dom), self.cod.l if left else self.cod.r
        return type(self)(dom, [
            n - i if i > 0 else -n - i for i in self.word[::-1]])

    l = property(lambda self: self.rotate(left=True))
    r = property(lambda self: self.rotate(left=False))

    def tensor(self, *others):
        """
        Tensoring a braid word as :meth:`.braided.BraidWord.tensor` does,
        or as a :class:`Tangle` when a tangle is beside it.

        >>> X = Ty("X")
        >>> braid = BraidWord(X @ X, [1])
        >>> assert braid @ Tangle(Twist(X)) == Tangle(braid @ Twist(X))
        """
        if any(isinstance(other, Tangle) for other in others):
            empty = self.Tangle(self.id(self.dom[:0]))
            return empty.tensor(self, *others)
        return super().tensor(*others)


@Diagram.extend
class Braid(traced.Diagram.Braid, Diagram.Box):
    """
    A ribbon braid is a balanced braid in a ribbon diagram.

    Parameters:
        left (Ty) : The type on the top left and bottom right.
        right (Ty) : The type on the top right and bottom left.
        is_dagger (bool) : Braiding over or under.
    """

    def rotate(self, left=False):
        """
        The half-turn rotation of a braid is the braid of the adjoints, from
        ``cod.r`` to ``dom.r``, with the same strand over.

        >>> X, Y = map(Ty, "XY")
        >>> for braid in [Braid(X, Y), Braid(X, Y).dagger()]:
        ...     assert (braid.r.dom, braid.r.cod) == (braid.cod.r, braid.dom.r)
        ...     assert braid.r.is_dagger == braid.is_dagger
        """
        del left
        return type(self)(*self.cod.r, is_dagger=self.is_dagger)


@Diagram.extend
class DualRailBraid(balanced.DualRailBraid, Diagram.Box):
    """
    The crossing of two ribbons in the dual rail encoding of a ribbon swap.

    See also
    --------
    :class:`~discopy.balanced.DualRailBraid`
    """

    def rotate(self, left=False):
        return type(self)(*(x.l if left else x.r for x in (
            self.left, self.right)), self.is_dagger)


@Diagram.extend
class DualRailTwist(balanced.DualRailTwist, Diagram.Box):
    """
    The twist of a ribbon in the dual rail encoding of a ribbon twist.

    See also
    --------
    :class:`~discopy.balanced.DualRailTwist`
    """

    def rotate(self, left=False):
        return type(self)(self.dom.l if left else self.dom.r, self.is_dagger)


@Diagram.factory
class DualRailCup(Structural, Diagram.Box):
    """
    A cup joining two ribbons in the dual rail encoding, drawn as a single
    constant-width fold. It is only used by :meth:`Diagram.to_ribbons`.

    >>> X = Ty("X")
    >>> rails = Diagram.DualRail()
    >>> assert rails(Cup(X, X.r)) == DualRailCup(rails(X), rails(X.r))
    >>> assert rails(Cap(X, X.l)) == DualRailCap(rails(X), rails(X.l))

    Parameters:
        left : The ribbon (doubled type) on the outside left.
        right : The ribbon on the outside right.
    """
    serialised_attrs = ("left", "right", "is_dagger")
    z = 0

    def __init__(self, left, right, is_dagger=False):
        self.left, self.right = left, right
        name = type(self).__name__ + f"({left}, {right})"
        Diagram.Box.__init__(
            self, name, left @ right, type(left)(),
            is_dagger=is_dagger, draw_as_dual_rail_cup=True)

    def rotate(self, left=False):
        return self.ar.DualRailCap(*(x.l if left else x.r for x in (
            self.right, self.left)), self.is_dagger)

    def dagger(self):
        return self.ar.DualRailCap(self.left, self.right, not self.is_dagger)


@Diagram.factory
class DualRailCap(Structural, Diagram.Box):
    """
    A cap joining two ribbons in the dual rail encoding, see
    :class:`DualRailCup`.
    """
    serialised_attrs = ("left", "right", "is_dagger")
    z = 0

    def __init__(self, left, right, is_dagger=False):
        self.left, self.right = left, right
        name = type(self).__name__ + f"({left}, {right})"
        Diagram.Box.__init__(
            self, name, type(left)(), left @ right,
            is_dagger=is_dagger, draw_as_dual_rail_cap=True)

    def rotate(self, left=False):
        return self.ar.DualRailCup(*(x.l if left else x.r for x in (
            self.right, self.left)), self.is_dagger)

    def dagger(self):
        return self.ar.DualRailCup(self.left, self.right, not self.is_dagger)


@Diagram.extend
class Twist(traced.Diagram.Twist, Diagram.Box):
    """
    Balanced twist in a ribbon category.

    Parameters:
        dom (Ty) : The domain of the twist.
        is_dagger (bool) : Whether this is the inverse twist.
    """

    def rotate(self, left=False):
        del left
        return type(self)(self.dom.r, self.is_dagger)


@Diagram.factory
class Tangle(Diagram.Box):
    """
    A framed oriented tangle, i.e. a morphism of the free ribbon category on
    no boxes, stored as a ribbon diagram of crossings, cups, caps and twists,
    one in each layer, put in a form by sound rewrites alone:

    * a crossing or a twist followed by its inverse is removed,
    * a cap followed by a cup that yanks it straight, a snake, is removed,
    * a generator below one that ends to the left of it is slid up past it,
      unless both are crossings, and a cap only when it is strictly to the
      left, so that two loops one above the other do not swap forever,
    * a run of crossings is the word of its :class:`BraidWord`, i.e. of its
      Garside normal form.

    A closed loop is a scalar, which the free ribbon category does not
    delete: it is kept as data, a cap then a cup in the word, and never
    evaluated. A loop may be knotted, linked with others or twisted, so
    no rewrite takes it out of the word.

    The rewrites stop at a word they leave as it is or, should they
    cycle, at the least word of the cycle by its ``repr``, all of whose
    words are the same tangle. Two tangles in the same form are equal,
    so ``==`` is sound: ``True`` means equal. It is not complete:
    ``False`` does not prove them different, e.g. a twist slid through a
    crossing is not seen to be equal to itself, nor a Reidemeister move 1
    with a twist undone.

    A :class:`Layer` stores a tangle as plumbing, and the identity tangle
    is the identity diagram. :class:`Braid`, :class:`Cup`, :class:`Cap`
    and :class:`Twist` stay generators, and
    :meth:`~discopy.monoidal.Diagram.foliation` fuses runs of them, of
    braid words and of matchings into one tangle.

    Parameters:
        generators : A ribbon diagram of crossings, cups, caps and twists.

    Example
    -------
    >>> X, Y = map(Ty, "XY")
    >>> snake = X @ Cap(X.r, X) >> Cup(X, X.r) @ X
    >>> twists = Twist(X) >> Twist(X)[::-1]
    >>> assert (snake >> twists).foliation() == Id(X)
    >>> loop = Cap(X, X.r) >> Twist(X) @ X.r >> Cup(X, X.r)
    >>> assert loop.foliation() == Tangle(loop)
    >>> left = Braid(X, Y) @ X >> Y @ Braid(X, X) >> Braid(Y, X) @ X
    >>> right = X @ Braid(Y, X) >> Braid(X, X) @ Y >> X @ Braid(X, Y)
    >>> assert Tangle(left) == Tangle(right)

    A tangle draws as its generators.

    >>> Tangle(Cap(X, X.r) >> Twist(X) @ X.r >> Braid(X, X.r)).draw(
    ...     wire_labels=False, figsize=(2, 3),
    ...     doctest="docs/_static/ribbon/tangle.svg")

    .. image:: /_static/ribbon/tangle.svg
        :align: center
    """
    serialised_attrs = ("generators", )

    def __init__(self, generators: Diagram):
        dom, cod = generators.dom, generators.cod
        self.generators = self.normal_form(generators)
        name = f"Tangle({self.generators})"
        super().__init__(name, dom, cod, draw_as_wires=True)

    @staticmethod
    def letters(diagram: braided.Diagram) -> list:
        """
        The generators of a diagram with their offsets, one after the other,
        those of a tangle, a braid word or a matching unfolded.

        Parameters:
            diagram : A ribbon diagram of plumbing.
        """
        result = []
        for layer in diagram.inside:
            for box, offset in layer.boxes_and_offsets:
                if isinstance(box, (Braid, Diagram.Cup, Diagram.Cap, Twist)):
                    result.append((box, offset))
                elif hasattr(box, "to_generators"):
                    result += [(inner, offset + i) for inner, i in
                               Tangle.letters(box.to_generators())]
                else:
                    raise ValueError(messages.NOT_PLUMBING.format(box))
        return result

    @classmethod
    def normal_form(cls, diagram: Diagram) -> Diagram:
        """
        The form of a ribbon diagram of plumbing by the rewrites of
        :class:`Tangle`, one generator in each layer.

        Parameters:
            diagram : A ribbon diagram of plumbing.

        >>> X = Ty("X")
        >>> assert Tangle.normal_form(Braid(X, X) >> Braid(X, X)[::-1])\\
        ...     == Id(X @ X)
        """
        letters, dom, seen = cls.letters(diagram), diagram.dom, []
        while letters not in seen:
            seen.append(letters)
            letters = cls.rewrite(letters, dom)
        letters = min(seen[seen.index(letters):], key=repr)
        result = diagram.id(dom)
        for box, offset in letters:
            cod = result.cod
            result >>= cod[:offset] @ box @ cod[offset + len(box.dom):]
        return result

    @classmethod
    def rewrite(cls, letters: list, dom: monoidal.Ty) -> list:
        """ One step of each rewrite of :class:`Tangle`, see its docstring. """
        for k, ((f, i), (g, j)) in enumerate(zip(letters, letters[1:])):
            if i == j and isinstance(f, (Braid, Twist)) and g == f.dagger()\
                    or isinstance(f, Diagram.Cap)\
                    and isinstance(g, Diagram.Cup)\
                    and j in (i - 1, i + 1):
                return letters[:k] + letters[k + 2:]
            if j + len(g.dom) <= i and (g.dom or j < i) and not (
                    isinstance(f, Braid) and isinstance(g, Braid)):
                moved = (f, i - len(g.dom) + len(g.cod))
                return letters[:k] + [(g, j), moved] + letters[k + 2:]
        typ, start, result = dom, None, []
        for k, (box, offset) in enumerate(letters + [(None, 0)]):
            if isinstance(box, Braid):
                start = (k, typ) if start is None else start
            elif start is not None:
                (begin, before), start = start, None
                word = [-i - 1 if f.is_dagger else i + 1
                        for f, i in letters[begin:k]]
                braid = cls.ar.BraidWord(before, word).to_generators()
                result += [(f, i) for f, i in Tangle.letters(braid)]
            if box is None:
                break
            if not isinstance(box, Braid):
                result.append((box, offset))
            typ = typ[:offset] @ box.cod @ typ[offset + len(box.dom):]
        return result

    @classmethod
    def from_layer(cls, layer: Layer) -> Tangle | None:
        """
        The tangle of a layer of types and plumbing, ``None`` when it has a
        generator other than a crossing, a cup, a cap or a twist.

        Parameters:
            layer : The layer.

        >>> X = Ty("X")
        >>> assert Tangle.from_layer(Layer(X, Twist(X)))\\
        ...     == Tangle(X @ Twist(X))
        """
        diagram = cls.ar((layer, ), layer.dom, layer.cod)
        try:
            return cls(diagram)
        except ValueError:
            return None

    def compose(self, other: Tangle) -> Tangle:
        """
        The tangle of ``self`` then ``other``.

        Parameters:
            other : The tangle below.
        """
        return type(self)(self.generators >> other.generators)

    def to_generators(self) -> Diagram:
        """
        The crossings, cups, caps and twists of the tangle.

        >>> X = Ty("X")
        >>> assert Tangle(Twist(X)).to_generators() == Twist(X)
        """
        return self.generators

    @property
    def is_identity(self) -> bool:
        """
        Whether the tangle is the identity, as far as its form shows.

        >>> X = Ty("X")
        >>> assert Tangle(Twist(X) >> Twist(X)[::-1]).is_identity
        """
        return not self.generators.inside

    def setoid(self):
        if self.is_identity:
            return (), self.dom, self.cod
        return factory_key(type(self)), self.dom, self.cod, tuple(
            (box, offset) for layer in self.generators.inside
            for box, offset in layer.boxes_and_offsets)

    def __getnewargs__(self):
        return (self.generators, )

    def __repr__(self):
        return f"{factory_name(type(self))}({self.generators!r})"

    def __str__(self):
        return f"Tangle({self.generators})"

    def to_drawing(self):
        """ Draw as its generators. """
        return self.generators.to_drawing()

    def to_tree(self) -> dict:
        """
        Serialise a tangle by its generators.

        >>> from discopy.utils import dumps, loads
        >>> X = Ty("X")
        >>> tangle = Tangle(Cap(X, X.r) >> Twist(X) @ X.r)
        >>> assert loads(dumps(tangle)) == tangle
        """
        return dict(factory=factory_name(type(self)),
                    generators=self.generators.to_tree())

    @classmethod
    def from_tree(cls, tree: dict) -> Tangle:
        return cls(from_tree(tree["generators"]))

    def dagger(self) -> Tangle:
        return type(self)(self.generators.dagger())

    def rotate(self, left=False):
        return type(self)(self.generators.rotate(left))

    l = property(lambda self: self.rotate(left=True))
    r = property(lambda self: self.rotate(left=False))

    def tensor(self, *others):
        """
        Tensoring a tangle with tangles, braid words and types gives one
        wider tangle.
        A generator interrupts the run, from which point the layers are
        those of an ordinary :meth:`.monoidal.Diagram.tensor`.

        >>> X = Ty("X")
        >>> assert Tangle(Twist(X)).tensor(X) == Tangle(Twist(X) @ X)
        """
        generators, i = self.generators, 0
        while i < len(others) and (
                isinstance(others[i], (Tangle, BraidWord, monoidal.Ty))
                or isinstance(others[i], Diagram) and not others[i].inside):
            other, i = others[i], i + 1
            generators = generators @ (
                other.to_generators() if isinstance(other, (
                    Tangle, BraidWord)) else other)
        result = self if i == 0 else self.Tangle(generators)
        rest = others[i:]
        return result if not rest\
            else super(Tangle, result).tensor(*rest)

    def __rmatmul__(self, other):
        if not isinstance(other, monoidal.Ty):
            return super().__rmatmul__(other)
        return self.Tangle(other @ self.generators)


@Diagram.extend
class Functor(pivotal.Functor, traced.Functor):
    """
    A ribbon functor is both a pivotal functor and a balanced functor.

    Parameters:
        ob_map (Mapping[Ty, Ty]) :
            Map from atomic :class:`Ty` to :code:`cod.ob`.
        ar_map (Mapping[Box, Diagram]) : Map from :class:`Box` to :code:`cod`.
        cod (~discopy.abc.Category) : The codomain of the functor.
    """
    dom = cod = Diagram
    requires = RibbonCategory

    def __call__(self, other):
        if isinstance(other, Tangle):
            result = self(other.to_generators())
            return result.merge_layers()\
                if isinstance(result, Diagram) else result
        if isinstance(other, Braid):
            return balanced.Functor.__call__(self, other)
        return pivotal.Functor.__call__(self, other)


Layer.plumbing = (monoidal.Ty, Tangle, BraidWord)

Id = Diagram.id


@Diagram.extend
class Equation(pivotal.Equation):
    """
    The :class:`pivotal.Equation` of ribbon diagrams, compared up to the
    relations of braid groups and twists in each run of them, see
    :meth:`~discopy.braided.BraidWord.from_diagram`.
    """
    up_to = staticmethod(cat.termwise(BraidWord.from_diagram))


Bubble = Diagram.Box.from_args


class CupYanking[category](rewrite.Equation):
    """
    A braid closed by a cup pulled into a cup with a twist: Reidemeister
    move 1 in a ribbon category, the instance of ``curling_cup`` of
    :class:`~discopy.abc.RibbonCategory`, a step of the rewrites of the
    ``category``, :class:`Diagram` when not given. The inverse braid gives
    the mirror of that law, with the twist. Its dagger curls the twist back
    into the braid.

    The braid of ``x`` and ``x.r`` closed by the cup of ``x.r`` is the
    cup of ``x`` after the inverse twist of ``x``, and the inverse braid
    gives the twist:

    >>> X = Ty("X")
    >>> step = CupYanking(X)
    >>> print(step.dom, "|", step.cod)
    Braid(X, X.r) >> Cup(X.r, X) | Twist(X)[::-1] @ X.r >> Cup(X, X.r)
    >>> print(CupYanking(X, inverse=True).cod)
    Twist(X) @ X.r >> Cup(X, X.r)
    >>> assert step.terms == Diagram.curling_cup.instance(X).terms
    >>> _ = step.to_gif(dual_rail=False, tween=12, timestep=60, loop=True,
    ...     wire_labels=False, doctest="docs/_static/ribbon/curling.gif")

    .. image:: /_static/ribbon/curling.gif
        :align: center

    Parameters:
        x : The type of the wire, atomic.
        inverse : Whether the braid is the inverse, which curls into the
            twist rather than its inverse.
        is_dagger : Whether the step goes the other way, from the twist to
            the braid.
    """
    cap = False
    serialised_attrs = ("x", "*", "inverse", "is_dagger")
    __str__, to_tree = rewrite.Step.__str__, rewrite.Step.to_tree
    from_tree = classmethod(rewrite.Step.from_tree.__func__)

    @classmethod
    def levels(cls, C) -> tuple[type, ...]:
        """
        The equations of the category, of which a yanking is one.

        >>> assert CupYanking.levels(Diagram) == (Diagram.Equation[Diagram], )
        """
        return (C.Equation[C], )

    @staticmethod
    def category_of(*args, **kwargs) -> type:
        """ Ribbon diagrams, unless the class is given a category. """
        return Diagram

    def __init__(self, x: monoidal.Ty, *, inverse=False, is_dagger=False):
        self.x, self.inverse = x, inverse
        C = self.category
        if not inverse:
            law = C.curling_cap if self.cap else C.curling_cup
            curl, flat = law.instance(x).terms
        else:
            braid = C.braid(x.r, x)[::-1]
            curl, flat = (
                (C.caps(x, x.r) >> braid, C.twisted_caps(x.r, x, 1))
                if self.cap
                else (braid >> C.cups(x.r, x), C.twisted_cups(x, x.r, 1)))
        self.root.__init__(
            self, *((flat, curl) if is_dagger else (curl, flat)),
            name=f"{get_origin(type(self)).__name__}({x}"
            + (", inverse=True" if inverse else "") + ")",
            is_dagger=is_dagger)

    def __repr__(self):
        if self.is_dagger:
            return repr(self.dagger()) + ".dagger()"
        return f"{factory_name(get_origin(type(self)))}({self.x!r}"\
            + (", inverse=True" if self.inverse else "") + ")"

    def dagger(self) -> CupYanking:
        return type(self)(self.x, inverse=self.inverse,
                          is_dagger=not self.is_dagger)

    def frame(self, t: float) -> string.Diagram:
        """
        The curl tightens into a point and the cup or the cap opens from it
        as the twist grows, see :func:`~discopy.drawing.ribbon.curling`.

        Parameters:
            t : The fraction of the way, from ``0`` to ``1``.

        Example
        -------
        >>> step = CupYanking(Ty("X"))
        >>> assert step.frame(0) == step.dom.to_drawing()
        >>> assert step.frame(1) == step.cod.to_drawing()
        >>> assert step.dagger().frame(.25) == step.frame(.75)
        >>> [str(box) for box in step.frame(.4).boxes]
        ['Twist(X)[::-1]', 'Braid(X, X.r)', 'Cup(X.r, X)']
        >>> [str(box) for box in step.frame(.6).boxes]
        ['Twist(X)[::-1]', 'Cup(X, X.r)']
        """
        return curling(self, t)

    @cached_property
    def simulation(self) -> Turn:
        """
        The bend turns over, sharing the twist equally between its legs.
        This is a material drawing of the twist on ``x`` slid to the bend,
        not a change to the side on which the typed generator occurs.
        """
        dom, cod = (side.to_braided().to_drawing()
                    for side in (self.dom, self.cod))
        return Turn(dom, cod, self.inverse)

    def dual_rail_frame(self, t: float) -> string.Diagram:
        """
        The frame of the curl pulled into its twist, see :attr:`simulation`
        and :class:`~discopy.balanced.DualRailStep`.

        Parameters:
            t : The fraction of the way, from ``0`` to ``1``.

        Example
        -------
        >>> step = CupYanking(Ty("X"))
        >>> _ = (step >> step.dagger()).to_gif(
        ...     tween=12, timestep=60, loop=True,
        ...     doctest="docs/_static/ribbon/curling-ribbon.gif")

        .. image:: /_static/ribbon/curling-ribbon.gif
            :align: center
        """
        if self.is_dagger:
            return self.dagger().dual_rail_frame(1 - t)
        return self.simulation.drawing(t)


class CapYanking[category](CupYanking):
    """
    A cap opening into a braid pulled into a cap followed by a twist.
    The parameters are those of :class:`CupYanking`.

    >>> step = CapYanking(Ty("X"))
    >>> print(step.dom, "|", step.cod)
    Cap(X, X.r) >> Braid(X, X.r) | Cap(X.r, X) >> X.r @ Twist(X)[::-1]
    >>> assert step.terms == Diagram.curling_cap.instance(Ty("X")).terms
    """
    cap = True


class LeftYanking[category](Yanking):
    """
    Pull the left trace of a braid into a twist, with the trace opened
    into a cap and a cup: the instance of ``yanking`` of
    :class:`~discopy.abc.RibbonCategory`. Set ``inverse=True`` for the
    inverse braid.

    >>> X = Ty("X")
    >>> step = LeftYanking(X)
    >>> assert step.dom == Braid(X, X).trace(left=True).open_traces()
    >>> assert step.cod == Twist(X)
    """
    left = True
    serialised_attrs = ("x", "*", "inverse", "is_dagger")

    @staticmethod
    def category_of(*args, **kwargs) -> type:
        """ Ribbon diagrams, unless the class is given a category. """
        return Diagram

    def __init__(self, x: monoidal.Ty, *, inverse=False, is_dagger=False):
        self.x, self.inverse = x, inverse
        left_loop, twist, right_loop = self.category.yanking.instance(x).terms
        loop = left_loop if self.left else right_loop
        if inverse:
            loop, twist = loop[::-1], twist[::-1]
        loop = loop.open_traces()
        name = f"{get_origin(type(self)).__name__}({x}"\
            + (", inverse=True" if inverse else "") + ")"
        self.root.__init__(
            self, *((twist, loop) if is_dagger else (loop, twist)),
            name=name, is_dagger=is_dagger)

    def __repr__(self):
        if self.is_dagger:
            return repr(self.dagger()) + ".dagger()"
        return f"{factory_name(get_origin(type(self)))}({self.x!r}"\
            + (", inverse=True" if self.inverse else "") + ")"

    def dagger(self) -> LeftYanking:
        return type(self)(self.x, inverse=self.inverse,
                          is_dagger=not self.is_dagger)


class RightYanking[category](LeftYanking):
    """
    Pull the right trace of a braid into a twist, as for :class:`LeftYanking`.

    >>> X = Ty("X")
    >>> step = RightYanking(X, inverse=True)
    >>> assert step.dom == Braid(X, X)[::-1].trace().open_traces()
    >>> assert step.cod == Twist(X)[::-1]
    """
    left = False


export(__name__)
