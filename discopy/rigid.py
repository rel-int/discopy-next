# -*- coding: utf-8 -*-

"""
The free `rigid category
<https://ncatlab.org/nlab/show/rigid+monoidal+category>`_, i.e. diagrams with
cups and caps.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Wire
    Ty
    Nat
    Layer
    Diagram
    Box
    Cup
    Cap
    Snaking
    Track
    BendSliding
    CupSliding
    CapSliding
    Rotating
    Sum
    Functor
    Equation

.. admonition:: Functions

    .. autosummary::
        :template: function.rst
        :nosignatures:
        :toctree:

        nesting
        on_rails

Axioms
------

>>> unit, s, n = Ty(), Ty("s"), Ty("n")
>>> t = n.r @ s @ n.l
>>> assert t @ unit == t == unit @ t
>>> assert t.l.r == t == t.r.l
>>> left_snake, right_snake = Id(n.r).transpose(left=True), Id(n.l).transpose()
>>> assert left_snake.normal_form() == Id(n) == right_snake.normal_form()

>>> Equation(left_snake, Id(n), right_snake).draw(
...     figsize=(4, 1), doctest="docs/_static/rigid/typed-snake-equation.svg")

.. image:: /_static/rigid/typed-snake-equation.svg
    :align: center

Objects may be coloured on both sides, i.e. an object ``F : a -> b`` is a
wire separating a region ``a`` on its left from a region ``b`` on its
right. Taking an adjoint reverses the direction of the wire, hence it
swaps the two regions: ``G = F.r : b -> a``. The unit and counit of the
adjunction, i.e. ``eta = Cap(G, F)`` and ``epsilon = Cup(F, G)``, then
satisfy the snake equations, one for ``F`` and one for ``G``, for any
colours ``a`` and ``b``:

>>> from discopy.monoidal import Colour
>>> a = Colour("cornflowerblue", label="Function")
>>> b = Colour("palegreen", label="Morphism")
>>> F = Ty(Wire("F", dom=a, cod=b))
>>> G = F.r
>>> eta, epsilon = Cap(G, F), Cup(F, G)
>>> left_snake = Id(F) @ eta >> epsilon @ Id(F)
>>> right_snake = eta @ Id(G) >> Id(G) @ epsilon
>>> assert left_snake.normal_form() == Id(F)
>>> assert right_snake.normal_form() == Id(G)

>>> from discopy.monoidal import Equation
>>> Equation(left_snake, Id(F)).draw(
...     figsize=(3, 2), legend=True,
...     doctest="docs/_static/rigid/coloured-snake-equation.svg")
>>> Equation(right_snake, Id(G)).draw(
...     figsize=(3, 2), legend=True,
...     doctest="docs/_static/rigid/coloured-snake-equation-G.svg")

.. image:: /_static/rigid/coloured-snake-equation.svg
    :align: center

.. image:: /_static/rigid/coloured-snake-equation-G.svg
    :align: center

This is an instance of the free-forgetful adjunction between sets and
monoids, with ``F`` the free monoid functor, sending a set of generators to
the monoid of words over it, and ``G`` the forgetful functor, sending a
monoid to its underlying set. The unit ``eta`` sends a generator to the
length-one word on it, while the counit ``epsilon`` evaluates a word of
elements of a monoid as their product:

>>> from functools import lru_cache
>>> from discopy.abc import ColouredMonoid
>>> from discopy.python.function import Function
>>> from discopy.cat import Ob as CatOb, Functor, Transformation

>>> class Z3(ColouredMonoid):
...     ''' The monoid of integers modulo three, with addition. '''
...     ob, dom, cod = type(None), None, None
...     def __init__(self, n):
...         self.n = n % 3
...     def __eq__(self, other):
...         return isinstance(other, Z3) and self.n == other.n
...     def __repr__(self):
...         return f"Z3({self.n})"
...     @classmethod
...     def id(cls, dom=None):
...         return cls(0)
...     def tensor(self, *others):
...         return Z3(self.n + sum(other.n for other in others))

>>> @lru_cache
... def Free(X):
...     ''' The free monoid on a set ``X``, i.e. words over ``X``. '''
...     class Word(ColouredMonoid):
...         ob, dom, cod = type(None), None, None
...         def __init__(self, xs=()):
...             self.xs = list(xs)
...         def __eq__(self, other):
...             return isinstance(other, Word) and self.xs == other.xs
...         def __repr__(self):
...             return f"Word({self.xs})"
...         @classmethod
...         def id(cls, dom=None):
...             return cls()
...         def tensor(self, *others):
...             return Word(self.xs + sum((other.xs for other in others), []))
...     return Word

>>> class Morphism(Function):
...     ''' A morphism of monoids; homomorphism not enforced. '''

The forgetful functor ``G`` does nothing to objects, it just views a monoid
as a set, while the free functor ``F`` sends a set to its words. We spell
out the two objects needed below as ``cat.Ob`` instances so that
``Transformation`` can validate the domains and codomains of its components:

>>> X_, M_ = CatOb("X"), CatOb("M")
>>> Id_set = Functor({X_: str, M_: Z3}, {}, cod=Function)
>>> GF = Functor({X_: Free(str), M_: Free(Z3)}, {}, cod=Function)
>>> Id_monoid = Functor({M_: Z3}, {}, cod=Morphism)
>>> FG = Functor({M_: Free(Z3)}, {}, cod=Morphism)

>>> eta = Transformation(
...     lambda obj: Function(
...         lambda x: Free(Id_set(obj).inside[0])([x]), Id_set(obj), GF(obj)),
...     Id_set, GF)
>>> epsilon = Transformation(
...     lambda obj: Morphism(
...         lambda w: Id_monoid(obj).inside[0].id().tensor(*w.xs),
...         FG(obj), Id_monoid(obj)),
...     FG, Id_monoid)

>>> X, M = str, Z3
>>> assert all(eta(X_)(x) == Free(X)([x]) for x in ("a", "b"))
>>> assert epsilon(M_)(Free(M)([Z3(1), Z3(1), Z3(2)])) == Z3(1 + 1 + 2)
>>> assert all(epsilon(M_)(eta(M_)(x)) == x for x in (Z3(0), Z3(1), Z3(2)))
"""

from __future__ import annotations

import copy
from functools import reduce
from itertools import product
from abc import abstractmethod
from cmath import exp, phase
from math import ceil, cos, pi, sin

from networkx import node_connected_component

from collections.abc import Callable

from typing import Iterator, Self, ClassVar

from discopy import cat, monoidal, closed, messages, rewrite
from discopy.abc import (
    Pregroup, RigidCategory)
from discopy.testable import GENERATORS, Rule
from discopy.cat import category, Structural
from discopy.drawing import Drawing
from discopy.drawing.backend import Backend, wire_bezier_points
from discopy.drawing.planegraph import between
from discopy.utils import (
    export,
    assert_isatomic,
    assert_isinstance,
    AxiomError,
    BinaryBoxConstructor,
    deprecated_alias,
    factory_name,
    Node,
    Point,
)


class Wire(closed.monoidal.Wire):
    """
    A rigid object has adjoints :meth:`Wire.l` and :meth:`Wire.r`.

    Parameters:
        name : The name of the object.
        z : The winding number.
        dom : The domain colour.
        cod : The codomain colour.

    Note
    ----
    Taking an adjoint reverses the direction of the wire, hence it
    swaps the domain and codomain colours.

    Example
    -------
    >>> A = Wire("A")
    >>> assert A.l.r == A.r.l == A and A != A.l.l != A.r.r
    """
    serialised_attrs = ("name", "z", "dom", "cod")

    def __setstate__(self, state):
        if "_z" in state:  # Backward compatibility
            self.z = state["_z"]
            del state["_z"]
        super().__setstate__(state)

    def __init__(self, name: str, z: int = 0,
                 dom: monoidal.Colour | None = None,
                 cod: monoidal.Colour | None = None):
        assert_isinstance(z, int)
        self.z = z
        super().__init__(name, dom, cod)

    def dagger(self) -> Wire:
        raise AxiomError(messages.RIGID_TYPE_HAS_NO_DAGGER)

    def atoms(self) -> list[Wire]:
        """
        The wire with no winding, which the string of an adjoint rotates,
        e.g. ``x.r``.

        >>> X = Wire("X")
        >>> assert X.r.atoms() == X.l.atoms() == [X]
        """
        dom, cod = (self.dom, self.cod) if self.z % 2 == 0\
            else (self.cod, self.dom)
        return [type(self)(self.name, dom=dom, cod=cod)]

    @property
    def l(self) -> Self:
        """ The left adjoint of the object. """
        return type(self)(self.name, self.z - 1, dom=self.cod, cod=self.dom)

    @property
    def r(self) -> Self:
        """ The right adjoint of the object. """
        return type(self)(self.name, self.z + 1, dom=self.cod, cod=self.dom)

    def unwind(self) -> Wire:
        """ The object with winding number zero and the same colours. """
        result = copy.copy(self)
        result.z = 0
        return result

    windings = (0, 1, -1)
    """ The winding numbers :meth:`strategy` draws from, simplest first. """

    @classmethod
    def strategy(cls):
        """ Generate named objects with a winding number in
        :attr:`windings`. """
        from hypothesis import strategies as st

        return st.tuples(
            st.sampled_from(GENERATORS), st.sampled_from(cls.windings),
        ).map(lambda args: cls(args[0], z=args[1]))

    def __eq__(self, other):
        return monoidal.Wire.__eq__(self, other)\
            and isinstance(other, Wire) and self.z == other.z

    def __hash__(self):
        return hash(repr(self))

    def __repr__(self):
        cls_name = factory_name(type(self))
        z_repr = ", z=" + repr(self.z) if self.z else ""
        if self.dom is None and self.cod is None:
            return f"{cls_name}({self.name!r}{z_repr})"
        return f"{cls_name}({self.name!r}{z_repr}, " \
            f"dom={self.dom!r}, cod={self.cod!r})"

    def __str__(self):
        return str(self.name) + (
            - self.z * ".l" if self.z < 0 else self.z * ".r")

    def to_tree(self):
        tree = super().to_tree()
        if self.z:
            tree["z"] = self.z
        return tree

    @classmethod
    def from_tree(cls, tree):
        base = monoidal.Wire.from_tree(tree)  # Parses the dom/cod colours.
        return cls(base.name, tree.get("z", 0), dom=base.dom, cod=base.cod)


@category
class Ty(Pregroup, closed.monoidal.Ty):
    """
    A rigid type is a biclosed type with rigid objects inside.

    Parameters:
        inside (tuple[Wire, ...]) : The objects inside the type.

    Example
    -------
    >>> s, n = Ty("s"), Ty("n")
    >>> assert n.l.r == n == n.r.l
    >>> assert (s @ n).l == n.l @ s.l and (s @ n).r == n.r @ s.r
    """
    Atom = Wire

    def __setstate__(self, state):
        if "_z" in state:  # Backward compatibility
            del state["_z"]
        super().__setstate__(state)

    @property
    def l(self) -> Self:
        """
        The left adjoint of the type, i.e. the left adjoints of the objects
        inside in reverse order.

        The empty type is its own adjoint, colour and all: it has one colour
        on both sides, which reversing the wire swaps for itself, and there
        is no object left to read it off.

        Example
        -------
        >>> from discopy.monoidal import Colour
        >>> unit = Ty.id(Colour("black"))
        >>> assert unit.l == unit == unit.r
        """
        return self if not self.inside\
            else self.ar(*[x.l for x in self.inside[::-1]])

    @property
    def r(self) -> Self:
        """ The right adjoint of the type, see :meth:`Ty.l`. """
        return self if not self.inside\
            else self.ar(*[x.r for x in self.inside[::-1]])

    @property
    def z(self) -> int:
        """ The winding number is only defined for types of length 1. """
        assert_isatomic(self)
        return self.inside[0].z

    def unwind(self) -> Ty:
        """
        The atomic type with winding number zero, see :meth:`Wire.unwind`.
        This method is only defined for atomic types.

        The previous normalisation applied ``.r`` once, which is only an
        involution for pivotal types: it sent rigid ``n.r`` to ``n.r.r``.

        Example
        -------
        >>> n = Ty("n")
        >>> assert n.r.r.unwind() == n.l.unwind() == n
        """
        assert_isatomic(self)
        return self.ar(self.inside[0].unwind())


@Ty.extend
@category
class Nat(monoidal.Nat, Ty):
    """
    A rigid ``Nat`` is a natural number ``n`` seen as a rigid type of
    length ``n``. It is self-dual, so it has no winding: ``l``, ``r`` and
    :meth:`unwind` are the identity.

    Parameters
    ----------
    n : int
        The natural number.

    Example
    -------
    >>> assert Nat(1).l == Nat(1).r == Nat(1).unwind() == Nat(1)
    """
    l = r = property(lambda self: self)

    def unwind(self) -> "Nat":
        """
        The identity: a natural number has no winding.

        >>> assert Nat(1).unwind() == Nat(1)
        """
        return self


class Layer(monoidal.Layer):
    """
    A rigid layer is a monoidal layer that can be rotated.

    Parameters:
        inside : Boxes and non-empty types, with at least one box.
    """
    def rotate(self, left=False):
        return type(self)(
            *(x.l if left else x.r for x in list(self)[::-1]), normalise=False)

    l = property(lambda self: self.rotate(left=True))
    r = property(lambda self: self.rotate(left=False))


@category
class Diagram(closed.monoidal.Diagram, RigidCategory):
    """
    A rigid diagram is a biclosed diagram
    with :class:`Cup` and :class:`Cap` boxes.

    Parameters:
        inside (tuple[Layer, ...]) : The layers of the diagram.
        dom (Ty) : The domain of the diagram, i.e. its input.
        cod (Ty) : The codomain of the diagram, i.e. its output.

    Example
    -------
    >>> I, n, s = Ty(), Ty("n"), Ty("s")
    >>> Alice, jokes = Box("Alice", I, n), Box("jokes", I, n.r @ s)
    >>> d = Alice >> Id(n) @ jokes >> Cup(n, n.r) @ Id(s)
    >>> d.draw(figsize=(3, 2),
    ...        doctest="docs/_static/rigid/diagram-example.svg")

    .. image:: /_static/rigid/diagram-example.svg
        :align: center

    Currying and evaluation come from cups and caps:

    >>> from discopy.monoidal import Equation
    >>> X = Ty("X")
    >>> g = Box("g", X @ X, X)
    >>> assert g.curry().uncurry().normal_form() == g
    >>> assert g.curry(left=False).uncurry(left=False).normal_form() == g
    >>> from discopy.drawing import side_by_side
    >>> side_by_side(g.curry(left=False), g, g.curry(),
    ...     symbols=("$\\\\mapsfrom$", "$\\\\mapsto$")).draw(
    ...         doctest="docs/_static/rigid/curry.svg")

    .. image:: /_static/rigid/curry.svg
        :align: center
    """
    Box: ClassVar[type["Box"]]
    Cup: ClassVar[type["Cup"]]
    Cap: ClassVar[type["Cap"]]
    Sum: ClassVar[type["Sum"]]
    Functor: ClassVar[type["Functor"]]

    ob = Ty
    Layer = Layer

    def to_drawing(self, functor=None, functor_factory=None) -> Drawing:
        """
        Draw a diagram as :meth:`monoidal.Diagram.to_drawing` does, but for
        each run of nested cups, or of nested caps, e.g. those of
        :meth:`cups` and :meth:`caps`, which is drawn as one matching of
        concentric half circles, see
        :meth:`~discopy.drawing.Drawing.planar_matching`.

        Example
        -------
        >>> X, Y = map(Ty, "XY")
        >>> f = Box("f", X, Y @ Y @ Y)
        >>> diagram = f @ (Y @ Y @ Y).r >> Diagram.cups(Y @ Y @ Y,
        ...                                            (Y @ Y @ Y).r)
        >>> print(*(node.box.name for node in diagram.to_drawing().box_nodes))
        f Cup(Y, Y.r) Cup(Y, Y.r) Cup(Y, Y.r)
        >>> diagram.draw(doctest="docs/_static/rigid/nested-cups.svg")

        .. image:: /_static/rigid/nested-cups.svg
            :align: center
        """
        draw = monoidal.Diagram.to_drawing
        pieces, start, k = [], 0, 0
        while k < len(self.inside):
            run = self.nested_bends(k)
            if not run:
                k += 1
                continue
            if start < k:
                pieces.append(draw(self[start:k], functor, functor_factory))
            k += len(run[1])
            (left, (dom, cod), right), pairs = run
            pieces.append(
                Drawing.id(left.to_drawing())
                @ Drawing.planar_matching(dom, cod, pairs, [
                    box for layer in self.inside[k - len(run[1]):k]
                    for box in layer.boxes])
                @ Drawing.id(right.to_drawing()))
            start = k
        if not pieces:
            return draw(self, functor, functor_factory)
        if start < len(self.inside):
            pieces.append(draw(self[start:], functor, functor_factory))
        return reduce(Drawing.then, pieces)

    def nested_bends(self, k: int) -> tuple | None:
        """
        The longest run of two or more nested cups, or caps, from layer
        ``k``, each layer one bend: the wires left of it, the domain and
        codomain of the run and those right of it, and the pairs of the
        matching it is, in the order of the layers, see
        :meth:`~discopy.drawing.Drawing.planar_matching`.

        >>> X, Y = map(Ty, "XY")
        >>> (left, middle, right), pairs = Diagram.cups(
        ...     X @ Y, Y.r @ X.r).nested_bends(0)
        >>> print(left, "|", *middle, "|", right, "|", pairs)
        Ty() | X @ Y @ Y.r @ X.r Ty() | Ty() | [(1, 2), (0, 3)]
        >>> assert Cup(X, X.r).nested_bends(0) is None
        """
        def bend(j):
            if j >= len(self.inside) or len(self.inside[j].boxes) != 1:
                return None
            ((box, offset), ) = self.inside[j].boxes_and_offsets
            is_cup = getattr(box, "draw_as_cup", False)
            return (is_cup, offset) if is_cup or getattr(
                box, "draw_as_cap", False) else None
        first = bend(k)
        if first is None:
            return None
        is_cup, offset = first
        m = 1
        while bend(k + m) == (is_cup, offset + (-m if is_cup else m)):
            m += 1
        if m < 2:
            return None
        if is_cup:
            typ, lo = self.inside[k].dom, offset - m + 1
            middle = (typ[lo:lo + 2 * m], typ[:0])
        else:
            typ, lo = self.inside[k + m - 1].cod, offset
            middle = (typ[:0], typ[lo:lo + 2 * m])
        pairs = [(i, 2 * m - 1 - i) for i in range(m)]
        return ((typ[:lo], middle, typ[lo + 2 * m:]),
                pairs[::-1] if is_cup else pairs)

    ev = classmethod(RigidCategory.ev.__func__)
    curry = RigidCategory.curry

    @classmethod
    def cups(cls, left: Ty, right: Ty) -> Diagram:
        """
        Construct a diagram of nested cups for types ``left`` and ``right``.

        Parameters:
            left : The type left of the cup.
            right : Its right adjoint.

        Example
        -------
        >>> A, B = map(Ty, "AB")
        >>> Diagram.cups(A.l @ B, B.r @ A).draw(figsize=(3, 1),\\
        ... margins=(0.3, 0.05), doctest="docs/_static/rigid/cups.svg")

        .. image:: /_static/rigid/cups.svg
            :align: center
        """
        return nesting(cls, cls.Cup)(left, right)

    @classmethod
    def caps(cls, left: Ty, right: Ty) -> Diagram:
        """
        Construct a diagram of nested caps for types ``left`` and ``right``.

        Parameters:
            left : The type left of the cap.
            right : Its left adjoint.

        Example
        -------
        >>> A, B = map(Ty, "AB")
        >>> Diagram.caps(A.r @ B, B.l @ A).draw(figsize=(3, 1),\\
        ... margins=(0.3, 0.05), doctest="docs/_static/rigid/caps.svg")

        .. image:: /_static/rigid/caps.svg
            :align: center
        """
        return nesting(cls, cls.Cap)(left, right)

    def rotate(self, left=False):
        """
        The half-turn rotation of a diagram, called with ``.l`` and ``.r``.

        Example
        -------
        >>> X, Y = map(Ty, "XY")
        >>> f = Box("f", Ty(), X)
        >>> g = Box("g", Ty(), X.r @ Y)
        >>> diagram = f @ g >> Cup(X, X.r) @ Y
        >>> from discopy.drawing import side_by_side
        >>> side_by_side(diagram.l, diagram, diagram.r,
        ...     symbols=("$\\\\mapsfrom$", "$\\\\mapsto$")).draw(
        ...         figsize=(8, 3), doctest="docs/_static/rigid/rotate.svg")

        .. image:: /_static/rigid/rotate.svg
            :align: center
        """
        dom, cod = (x.l if left else x.r for x in (self.cod, self.dom))
        inside = tuple(
            layer.l if left else layer.r for layer in self.inside[::-1])
        return self.ar(inside, dom, cod, _scan=False)

    l = property(lambda self: self.rotate(left=True))
    r = property(lambda self: self.rotate(left=False))

    def transpose_box(self, i, j=0, left=False):
        """
        Transpose the box at index ``i``.

        Parameters:
            i : The vertical index of the box to transpose.
            j : The horizontal index of the box to transpose, only needed if
                the layer ``i`` has more than one box.
            left : Whether to transpose left or right.

        Example
        -------
        >>> x, y, z = Ty(*"xyz")
        >>> f, g = Box("f", x, y), Box("g", y, z)
        >>> d = (f @ g).foliation()
        >>> transpose_l = d.transpose_box(0, 0, left=True)
        >>> transpose_r = d.transpose_box(0, 1, left=False)
        >>> Equation(
        ...     transpose_l, d, transpose_r,
        ...     symbols=("$\\\\mapsfrom$", "$\\\\mapsto$")).draw(
        ...         figsize=(8, 3),
        ...         doctest="docs/_static/rigid/transpose_box.svg")

        .. image:: /_static/rigid/transpose_box.svg
        """
        layer = self.inside[i]
        k = [position for position, x in enumerate(layer)
             if isinstance(x, monoidal.Box)][j]
        transposed_box = (layer[k].r if left else layer[k].l).transpose(left)
        top, bottom = self[:i], self[i + 1:]
        left_layer, right_layer = [
            self.id().tensor(*(
                x if isinstance(x, monoidal.Box) else self.id(x) for x in xs))
            for xs in [layer[:k], layer[k + 1:]]]
        return top >> left_layer @ transposed_box @ right_layer >> bottom

    def snake_removal(self, left=False) -> rewrite.Rewrite:
        """
        The rewrite of the diagram to its normal form that yanks its snakes
        before it interchanges boxes, by exact moves, the steps of
        :meth:`normalize` one at a time, see
        :meth:`~discopy.monoidal.Diagram.normalization`: each an
        interchanger, of one box or of a box with a block of layers, see
        :meth:`~discopy.monoidal.Interchanging.at`, or the dagger of
        :class:`Snaking`, the split into staircases, if any, a step of its
        own.

        Parameters:
            left : Passed to :meth:`normalize`.

        Example
        -------
        >>> n, s = Ty("n"), Ty("s")
        >>> cup, cap = Cup(n, n.r), Cap(n.r, n)
        >>> f, g, h = Box("f", n, n), Box("g", s @ n, n), Box("h", n, n @ s)
        >>> diagram = g @ cap >> f[::-1] @ Id(n.r) @ f >> cup @ h
        >>> rewrite = diagram.snake_removal()
        >>> for layer in rewrite.inside: print(*layer.steps)
        Interchanging(Cap(n.r, n), f[::-1])
        Interchanging(f, Cup(n, n.r))
        Snaking(n)[::-1]
        >>> assert rewrite.cod == diagram.normal_form()\\
        ...     == g >> f[::-1] >> f >> h
        """
        return self.normalization(normalize=type(self).normalize, left=left)

    def normalize(self, left=False) -> Iterator[Diagram]:
        """
        Return a generator which yields normalization steps, yanking snakes
        before it interchanges boxes with
        :meth:`~discopy.monoidal.Diagram.normalize`, whose note says where
        these planar rewrites apply, the codomains of the layers of
        :meth:`snake_removal`.

        Parameters:
            left : Passed to :meth:`~discopy.monoidal.Diagram.normalize`.

        Example
        -------
        >>> from discopy.rigid import *
        >>> n, s = Ty("n"), Ty("s")
        >>> cup, cap = Cup(n, n.r), Cap(n.r, n)
        >>> f, g, h = Box("f", n, n), Box("g", s @ n, n), Box("h", n, n @ s)
        >>> diagram = g @ cap >> f[::-1] @ Id(n.r) @ f >> cup @ h
        >>> for d in diagram.normalize(): print(d)
        g >> f[::-1] >> n @ Cap(n.r, n) >> n @ n.r @ f >> Cup(n, n.r) @ n >> h
        g >> f[::-1] >> n @ Cap(n.r, n) >> Cup(n, n.r) @ n >> f >> h
        g >> f[::-1] >> f >> h

        A diagram with more than one box in a layer is split into staircases
        first, see :meth:`~discopy.monoidal.Diagram.to_staircases`, and that
        is the first step.

        >>> snake = n @ cap >> cup @ n
        >>> *_, normal_form = (f @ snake).foliation().normalize()
        >>> assert normal_form == f @ n
        """
        from discopy import monoidal
        from discopy.rigid import Cup, Cap

        def follow_wire(diagram, i, j):
            """
            Given a diagram, the index of a box i and the offset j of an output
            wire, returns (i, j, obstructions) where:
            - i is the index of the box which takes this wire as input, or
            len(diagram) if it is connected to the bottom boundary.
            - j is the offset of the wire at its bottom end.
            - obstructions is a pair of lists of indices for the boxes on
            the left and right of the wire we followed.
            """
            left_obstruction, right_obstruction = [], []
            while i < len(diagram) - 1:
                i += 1
                box, off = diagram.boxes[i], diagram.offsets[i]
                if off <= j < off + len(box.dom):
                    return i, j, (left_obstruction, right_obstruction)
                if off <= j:
                    j += len(box.cod) - len(box.dom)
                    left_obstruction.append(i)
                else:
                    right_obstruction.append(i)
            return len(diagram), j, (left_obstruction, right_obstruction)

        def find_snake(diagram):
            """
            Given a diagram, returns (cup, cap, obstructions, left_snake)
            if there is a yankable pair, otherwise returns None.
            """
            for cap in range(len(diagram)):
                if not isinstance(diagram.boxes[cap], Cap):
                    continue
                for left_snake, wire in [(True, diagram.offsets[cap]),
                                         (False, diagram.offsets[cap] + 1)]:
                    cup, wire, obstructions =\
                        follow_wire(diagram, cap, wire)
                    not_yankable =\
                        cup == len(diagram)\
                        or not isinstance(diagram.boxes[cup], Cup)\
                        or left_snake and diagram.offsets[cup] + 1 != wire\
                        or not left_snake and diagram.offsets[cup] != wire
                    if not_yankable:
                        continue
                    return cup, cap, obstructions, left_snake
            return None

        def unsnake(diagram, cup, cap, obstructions, left_snake=False):
            """
            Given a diagram and the indices for a cup and cap pair
            and a pair of lists of obstructions on the left and right,
            returns a new diagram with the snake removed.

            A left snake is one of the form Id @ Cap >> Cup @ Id.
            A right snake is one of the form Cap @ Id >> Id @ Cup.
            """
            left_obstruction, right_obstruction = obstructions
            if left_snake:
                for box in left_obstruction:
                    diagram = diagram.interchange(box, cap)
                    yield diagram
                    for i, right_box in enumerate(right_obstruction):
                        if right_box < box:
                            right_obstruction[i] += 1
                    cap += 1
                for box in right_obstruction[::-1]:
                    diagram = diagram.interchange(box, cup)
                    yield diagram
                    cup -= 1
            else:
                for box in left_obstruction[::-1]:
                    diagram = diagram.interchange(box, cup)
                    yield diagram
                    for i, right_box in enumerate(right_obstruction):
                        if right_box > box:
                            right_obstruction[i] -= 1
                    cup -= 1
                for box in right_obstruction:
                    diagram = diagram.interchange(box, cap)
                    yield diagram
                    cap += 1
            inside = diagram.inside[:cap] + diagram.inside[cup + 1:]
            yield diagram.ar(
                inside, diagram.dom, diagram.cod, _scan=False)

        diagram = self
        if any(len(layer.boxes) > 1 for layer in self.inside):
            diagram = self.to_staircases()
            yield diagram
        while True:
            yankable = find_snake(diagram)
            if yankable is None:
                break
            for _diagram in unsnake(diagram, *yankable):
                yield _diagram
                diagram = _diagram
        for _diagram in monoidal.Diagram.normalize(diagram, left=left):
            yield _diagram  # ty: ignore[invalid-yield]

    def rewrite_to(self, other: Diagram, left=False) -> rewrite.Rewrite:
        """
        The rewrite of one step from the diagram to ``other``: an
        interchanger, see :meth:`~discopy.monoidal.Diagram.rewrite_to`, or
        the dagger of :class:`Snaking` when ``other`` is the diagram without
        a cap and the cup under it.

        Parameters:
            other : The diagram to rewrite into.
            left : Passed to :meth:`~discopy.monoidal.Diagram.rewrite_to`.

        Example
        -------
        >>> X = Ty("X")
        >>> snake = X @ Cap(X.r, X) >> Cup(X, X.r) @ X
        >>> print(snake.rewrite_to(Id(X)))
        Snaking(X)[::-1]
        """
        if len(self) == len(other) + 2:
            i = next((i for i, (layer, that) in enumerate(
                zip(self.inside, other.inside)) if layer != that),
                len(other))
            try:
                step = Snaking.at(self, i)
            except AxiomError:
                step = None
            if step is not None and step.cod == other:
                return step
        return super().rewrite_to(other, left)

    def normal_form(self, **params):
        """
        Implements the normalisation of rigid categories,
        see Dunn and Vicary :cite:`DunnVicary19`, definition 2.12.

        Examples
        --------
        >>> A, B = map(Ty, "AB")
        >>> double_snake = Id(A @ B).transpose()
        >>> two_snakes = Id(B).transpose() @ Id(A).transpose()
        >>> double_snake == two_snakes
        False
        >>> *_, two_snakes_nf = monoidal.Diagram.normalize(two_snakes)
        >>> assert double_snake == two_snakes_nf

        >>> A, B = map(Ty, "AB")
        >>> double_snake = Id(A @ B).transpose(left=True)
        >>> snakes = Id(B).transpose(left=True) @ Id(A).transpose(left=True)
        >>> double_snake == snakes
        False
        >>> *_, two_snakes_nf = monoidal.Diagram.normalize(
        ...     snakes, left=True)
        >>> assert double_snake == two_snakes_nf
        """
        return super().normal_form(**params)

    # The curry of a rigid diagram is made of caps, which a map and a
    # hypergraph both read as wiring, so the two agree.
    map_agreement = monoidal.Diagram.map_agreement
    currying_left = RigidCategory.currying_left.failing(
        messages.NOT_BOUNDARY_CONNECTED)
    currying_right = RigidCategory.currying_right.failing(
        messages.NOT_BOUNDARY_CONNECTED)
    currying_eta_left = RigidCategory.currying_eta_left.failing(
        messages.NOT_BOUNDARY_CONNECTED)
    currying_eta_right = RigidCategory.currying_eta_right.failing(
        messages.NOT_BOUNDARY_CONNECTED)
    currying_naturality_left = RigidCategory.currying_naturality_left\
        .failing(messages.NOT_BOUNDARY_CONNECTED)
    currying_naturality_right = RigidCategory.currying_naturality_right\
        .failing(messages.NOT_BOUNDARY_CONNECTED)

    def bend(self, j: int, i: int) -> rewrite.Rewrite | None:
        """
        The rewrite of a diagram with one box in each layer that bends the
        first output of box ``j`` from which a path reaches box ``i``, by a
        snake under ``j``, see :class:`Snaking`, or None if there is none.
        Its cap is where the wire then starts, so that the path is cut: the
        match of two boxes where the second feeds the first is not convex
        (:cite:t:`BonchiEtAl22b`, Definition 25), and the snakes make it so,
        as a rigid category may.

        Parameters:
            j : The box whose output to bend.
            i : The box that its output must not reach.

        Example
        -------
        >>> x = Ty("x")
        >>> f, g = Box("f", x, x @ x), Box("g", x @ x, x)
        >>> print((f >> g).bend(0, 1).cod)
        f >> x @ Cap(x.r, x) @ x >> Cup(x, x.r) @ x @ x >> g
        >>> assert (f >> g).bend(1, 0) is None
        """
        n = next((n for n, k in enumerate(self.successors()[j])
                  if k is not None and i in self.reaches([k])), None)
        if n is None:
            return None
        wires, port = self.inside[j].cod, self.offsets[j] + n
        step = Snaking[self.ar](wires[port:port + 1])
        return step.whisker(left=wires[:port], right=wires[port + 1:])\
            .whisker(left=self[:j + 1], right=self[j + 1:])

    snaking = RigidCategory.snaking.modulo(normal_form)
    cap_sliding = RigidCategory.cap_sliding.modulo(normal_form)
    cup_sliding = RigidCategory.cup_sliding.modulo(normal_form)
    transpose_contravariance = RigidCategory.transpose_contravariance.failing(
        messages.NOT_BOUNDARY_CONNECTED)


@Diagram.extend
class Box(closed.monoidal.Box, Diagram):
    """
    A rigid box is a biclosed box in a rigid diagram.

    Parameters:
        name : The name of the box.
        dom : The domain of the box, i.e. its input.
        cod : The codomain of the box, i.e. its output.
        z : The winding number of the box,
            i.e. the number of half-turn rotations.

    Example
    -------
    >>> A, B = map(Ty, "AB")
    >>> f = Box("f", A, B.l @ B)
    >>> assert f.l.z == -1 and f.z == 0 and f.r.z == 1
    >>> assert f.r.l == f == f.l.r
    >>> assert f.l.l != f != f.r.r
    """
    serialised_attrs = closed.monoidal.Box.serialised_attrs + ("z", )
    z = 0

    def __setstate__(self, state):
        if "_z" in state:  # Backward compatibility
            self.z = state["_z"]
            del state["_z"]
        super().__setstate__(state)

    def __init__(self, name: str, dom: Ty, cod: Ty, data=None, z=0, **params):
        self.z = z
        closed.monoidal.Box.__init__(self, name, dom, cod, data=data, **params)

    def __str__(self):
        return cat.Box.__str__(self) if not self.z\
            else str(self.r) + ".l" if self.z < 0 else str(self.l) + ".r"

    def atoms(self) -> list:
        """
        The atoms of the box its string rotates, e.g. ``f.r`` names ``f``.

        >>> f = Box("f", Ty("X"), Ty("Y"))
        >>> assert f.r.atoms() == f.l.l.atoms() == f.atoms()
        """
        return super().atoms() if not self.z\
            else self.r.atoms() if self.z < 0 else self.l.atoms()

    def setoid(self):
        """
        Rigid boxes are equal when they are equal as :class:`cat.Box` and their
        winding numbers `z` are also equal.
        """
        return super().setoid() + (self.z, )

    def rotate(self, left=False):
        """
        The rotation of a rigid box, which its dagger keeps, as in a dagger
        pivotal category, see :meth:`~discopy.pivotal.Diagram.conjugate`.

        >>> f = Box("f", Ty("A"), Ty("B"))
        >>> assert f.r[::-1] == f[::-1].r and f.r[::-1].z == 1
        """
        dom, cod = (
            getattr(x, "l" if left else "r") for x in (self.cod, self.dom))
        return self.rebuild(dom=dom, cod=cod, z=self.z + (-1 if left else 1))

    @classmethod
    def strategy(cls, **params):
        """
        Generate free boxes as :meth:`cat.Box.strategy` does, rotated up to
        twice either way when their boundaries are free, so that the laws
        of a rigid category see boxes with a winding number.
        """
        from hypothesis import strategies as st

        boxes = super().strategy(**params)
        if params.get("dom") is not None or params.get("cod") is not None:
            return boxes

        def rotate(box, z):
            for _ in range(abs(z)):
                box = box.rotate(left=z < 0)
            return box
        return st.builds(rotate, boxes, st.integers(-2, 2))

    @property
    def is_transpose(self):
        """ Whether the box is an odd rotation of a generator. """
        return not self.is_dagger and self.z and bool(self.z % 2)

    @property
    def superscript(self) -> str:
        """
        The superscript of its label, its rotations, e.g. ``f^r`` for
        ``f.r`` and ``f^ll`` for ``f.l.l``: in a rigid category the corner
        cut off tells a box from its transpose but not ``f.r`` from
        ``f.l``, see :meth:`~discopy.drawing.backend.Backend.draw_box_label`.

        >>> f = Box("f", Ty("X"), Ty("Y"))
        >>> print(repr(f.superscript), f.r.superscript, f.l.l.superscript)
        '' r ll
        """
        return ("r" if self.z > 0 else "l") * abs(self.z)

    def to_drawing(self, args=None):
        if args is not None and self.z:
            raise NotImplementedError(
                f"{self} is drawn around its args rotated, not drawings.")
        if self.args and self.z and all(
                hasattr(arg, "rotate")
                and type(arg).draw_left_to_right == self.draw_left_to_right
                for arg in self.args):
            # A box drawn around its args is turned with them: each one as
            # many times as the box, and side by side in reverse order when
            # turned an odd number of times, i.e. half way round.
            args = self.args[::-1] if self.z % 2 else self.args
            for _ in range(abs(self.z)):
                args = tuple(arg.rotate(left=self.z < 0) for arg in args)
            box = copy.copy(self)
            box.args = args
            return super(Box, box).to_drawing()
        # the box a factory builds, which pylint misreads
        # pylint: disable-next=no-value-for-parameter
        result = super().to_drawing(args)
        if not self.args:
            result.is_transpose = self.is_transpose
        return result


@Diagram.extend
class Sum(closed.monoidal.Sum, Box):  # ty: ignore[inconsistent-mro]
    """
    A rigid sum is a biclosed sum that can be transposed.

    Parameters:
        terms (tuple[Diagram, ...]) : The terms of the formal sum.
        dom (Ty) : The domain of the formal sum.
        cod (Ty) : The codomain of the formal sum.
    """

    def rotate(self, left=False) -> Sum:
        if left:
            return self.Sum(
                tuple(term.l for term in self.terms), self.cod.l, self.dom.l)
        return self.Sum(
            tuple(term.r for term in self.terms), self.cod.r, self.dom.r)


@Diagram.factory(RigidCategory.counit)
class Cup(Structural, BinaryBoxConstructor, Box):
    """
    The counit of the adjunction for an atomic type.

    Parameters:
        left : The atomic type.
        right : Its right adjoint.

    Example
    -------
    >>> n = Ty("n")
    >>> Cup(n, n.r).draw(figsize=(2,1), margins=(0.5, 0.05),\\
    ... doctest="docs/_static/rigid/cup.svg")

    .. image:: /_static/rigid/cup.svg
        :align: center
    """
    has_dagger = False
    serialised_attrs = ("left", "right")

    @property
    def rule(self) -> Rule | None:
        """
        The counit of the category, unless left and right adjoints coincide,
        e.g. in a pivotal category, where a functor need not send ``x.l``
        to the left adjoint of the image of ``x``: the cup is then
        sent to the cups on the image of its boundary.

        Example
        -------
        >>> X = Ty("X")
        >>> cup = Cup(X, X.r)
        >>> assert cup.rule == Diagram.counit and cup.rule(X) == cup
        """
        return None if self.left.l == self.left.r else self.ar.counit

    @property
    def premises(self) -> dict[str, Ty]:
        """
        The atom on the left of the cup, see :attr:`rule`.

        Example
        -------
        >>> X = Ty("X")
        >>> assert Cup(X, X.r).premises == {"x": X}
        """
        return {"x": self.left}

    def __init__(self, left: Ty, right: Ty):
        assert_isatomic(left, Ty)
        assert_isatomic(right, Ty)
        left.assert_isadjoint(right)
        name = f"Cup({left}, {right})"
        dom, cod = left @ right, self.ob(dom=left.dom, cod=left.dom)
        BinaryBoxConstructor.__init__(self, left, right)
        Box.__init__(self, name, dom, cod, draw_as_cup=True)

    @classmethod
    # pylint: disable-next=arguments-differ  # drawn with no boundary
    def strategy(cls, *, types=None):
        """
        Generate the cup of an atomic type and its right adjoint.

        Parameters:
            types : The strategy to draw the types from, see
                :meth:`atomic_strategy`.
        """
        return cls.atomic_strategy(types).map(lambda x: cls(x, x.r))

    def rotate(self, left=False):
        return self.Cap(self.right.l, self.left.l) if left\
            else self.Cap(self.right.r, self.left.r)

    def dagger(self):
        """
        The dagger of a rigid cup is ill-defined,
        use a :class:`pivotal.Cup` instead.
        """
        raise AxiomError("Rigid cups have no dagger, use pivotal instead.")


@Diagram.factory(RigidCategory.unit)
class Cap(Structural, BinaryBoxConstructor, Box):
    """
    The unit of the adjunction for an atomic type.

    Parameters:
        left : The atomic type.
        right : Its left adjoint.

    Example
    -------
    >>> n = Ty("n")
    >>> Cap(n, n.l).draw(figsize=(2,1), margins=(0.5, 0.05),\\
    ... doctest="docs/_static/rigid/cap.svg")

    .. image:: /_static/rigid/cap.svg
        :align: center
    """
    has_dagger = False
    serialised_attrs = ("left", "right")

    @property
    def rule(self) -> Rule | None:
        """
        The unit of the category, unless left and right adjoints coincide,
        e.g. in a pivotal category, where a functor need not send ``x.l``
        to the left adjoint of the image of ``x``: the cap is then
        sent to the caps on the image of its boundary.

        Example
        -------
        >>> X = Ty("X")
        >>> cap = Cap(X, X.l)
        >>> assert cap.rule == Diagram.unit and cap.rule(X) == cap
        """
        return None if self.left.l == self.left.r else self.ar.unit

    @property
    def premises(self) -> dict[str, Ty]:
        """
        The atom on the left of the cap, see :attr:`rule`.

        Example
        -------
        >>> X = Ty("X")
        >>> assert Cap(X, X.l).premises == {"x": X}
        """
        return {"x": self.left}

    def __init__(self, left: Ty, right: Ty):
        assert_isatomic(left, Ty)
        assert_isatomic(right, Ty)
        right.assert_isadjoint(left)
        name = f"Cap({left}, {right})"
        dom, cod = self.ob(dom=left.dom, cod=left.dom), left @ right
        BinaryBoxConstructor.__init__(self, left, right)
        Box.__init__(self, name, dom, cod, draw_as_cap=True)

    @classmethod
    # pylint: disable-next=arguments-differ  # drawn with no boundary
    def strategy(cls, *, types=None):
        """
        Generate the cap of an atomic type and its left adjoint.

        Parameters:
            types : The strategy to draw the types from, see
                :meth:`atomic_strategy`.
        """
        return cls.atomic_strategy(types).map(lambda x: cls(x, x.l))

    def rotate(self, left=False):
        return self.Cup(self.right.l, self.left.l) if left\
            else self.Cup(self.right.r, self.left.r)

    def dagger(self):
        """
        The dagger of a rigid cap is ill-defined,
        use a :class:`pivotal.Cap` instead.
        """
        raise AxiomError("Rigid caps have no dagger, use pivotal instead.")


@Diagram.extend
class Functor(closed.monoidal.Functor):
    """
    A rigid functor is a biclosed functor that preserves cups and caps.

    Parameters:
        ob_map (Mapping[Ty, Ty]) :
            Map from atomic :class:`Ty` to :code:`cod.ob`.
        ar_map (Mapping[Box, Diagram]) : Map from :class:`Box` to :code:`cod`.
        cod (Category) : The codomain of the functor.

    Example
    -------
    >>> s, n = Ty("s"), Ty("n")
    >>> Alice, Bob = Box("Alice", Ty(), n), Box("Bob", Ty(), n)
    >>> loves = Box("loves", Ty(), n.r @ s @ n.l)
    >>> love_box = Box("loves", n @ n, s)
    >>> ob = {s: s, n: n}
    >>> ar = {Alice: Alice, Bob: Bob}
    >>> ar.update({loves: Cap(n.r, n) @ Cap(n, n.l) >> n.r @ love_box @ n.l})
    >>> F = Functor(ob, ar)
    >>> sentence = Alice @ loves @ Bob >> Cup(n, n.r) @ s @ Cup(n.l, n)
    >>> assert F(sentence).normal_form() == Alice >> Id(n) @ Bob >> love_box

    >>> Equation(F[sentence], F(sentence)).draw(
    ...     figsize=(6, 3), doctest="docs/_static/rigid/functor-example.svg")

    .. image:: /_static/rigid/functor-example.svg
        :align: center
    """
    dom = cod = Diagram
    requires = RigidCategory

    def __call__(self, other):
        if isinstance(other, Ty) or isinstance(other, Wire) and other.z == 0:
            return super().__call__(other)
        if isinstance(other, Wire):
            return self(other.r).l if other.z < 0 else self(other.l).r
        if isinstance(other, Cup) and other.rule is None:
            return self.cod.cups(self(other.dom[:1]), self(other.dom[1:]))
        if isinstance(other, Cap) and other.rule is None:
            return self.cod.caps(self(other.cod[:1]), self(other.cod[1:]))
        if isinstance(other, Box):
            if not other.z:
                return super().__call__(other)
            z = other.z
            for _ in range(abs(z)):
                other = other.l if z > 0 else other.r
            result = super().__call__(other)
            for _ in range(abs(z)):
                result = result.l if z < 0 else result.r
            return result
        return super().__call__(other)


def nesting[T](cls: type[T], factory: Callable) -> Callable[[Ty, Ty], T]:
    """
    Take a :code:`factory` for cups or caps of atomic types
    and extends it recursively, to types of the same length.

    Parameters:
        cls : A diagram factory, e.g. :class:`Diagram`.
        factory :
            A factory for cups (or caps) of atomic types, e.g. :class:`Cup`.

    Example
    -------
    >>> X = Ty("X")
    >>> Diagram.cups(X @ X, X.r)
    Traceback (most recent call last):
        ...
    discopy.utils.AxiomError: X @ X and X.r are not adjoints.
    """
    def method(left: Ty, right: Ty) -> Diagram:
        if len(left) != len(right):
            raise AxiomError(messages.NOT_ADJOINT.format(left, right))
        if len(left) == 0:
            return cls.id(left[:0])
        head, tail = factory(left[0], right[-1]), method(left[1:], right[:-1])
        if head.dom:  # We are nesting cups.
            return left[0] @ tail @ right[-1] >> head
        return head >> left[0] @ tail @ right[-1]

    return method  # ty: ignore[invalid-return-type]


def to_rigid(self):
    return Functor(
        ob_map=lambda x: Ty(x.inside[0].name),
        ar_map=lambda f: Box(
            f.name, to_rigid(f.dom), to_rigid(f.cod), data=f.data),
        dom=closed.monoidal.Diagram, cod=Diagram)(self)


closed.monoidal.Diagram.to_rigid = to_rigid


Rewrite = rewrite.Rewrite[Diagram]


class Snaking[category](rewrite.Step):
    """
    Bend a wire into a snake, an instance of ``snaking`` of
    :class:`~discopy.abc.RigidCategory`. The step belongs to the rewrites
    of the ``category``, :class:`Diagram` when not given.

    Parameters:
        x : The type of the wire.
        left : Whether the snake bends through the left adjoint ``x.l``,
            else through the right adjoint ``x.r``.
        is_dagger : Whether to straighten the snake instead.

    Example
    -------
    >>> X = Ty("X")
    >>> step = Snaking(X)
    >>> print(step.dom, "|", step.cod)
    Id(X) | X @ Cap(X.r, X) >> Cup(X, X.r) @ X
    >>> print(Snaking(X, left=True).cod)
    Cap(X, X.l) @ X >> X @ Cup(X.l, X)
    >>> print(step.dagger(), "|", step.dagger().cod)
    Snaking(X)[::-1] | Id(X)

    :meth:`Diagram.normalize` yanks snakes with the dagger of this step,
    between interchangers that move the boxes in the way, see
    :meth:`Diagram.rewrite_to`:

    >>> n = Ty("n")
    >>> f, g = Box("f", n, n), Box("g", n, n)
    >>> diagram = g @ Cap(n.r, n) >> n @ n.r @ f >> Cup(n, n.r) @ n
    >>> for layer in diagram.normalization().inside: print(layer)
    g >> n @ Cap(n.r, n) >> Interchanging(f, Cup(n, n.r))
    g >> Snaking(n)[::-1] >> f
    >>> _ = diagram.normalization().to_gif(
    ...     tween=8, timestep=80, loop=True,
    ...     doctest="docs/_static/rigid/unsnake.gif")

    .. image:: /_static/rigid/unsnake.gif
        :align: center
    """
    serialised_attrs = ("x", "*", "left", "is_dagger")

    @classmethod
    def levels(cls, C) -> tuple[type, ...]:
        """
        The steps of the category, of which snaking is one.

        >>> assert Snaking.levels(Diagram) == (rewrite.Step[Diagram], )
        """
        return (rewrite.Step[C], )

    @staticmethod
    def category_of(*args, **kwargs) -> type:
        """ Rigid diagrams, unless the class is given a category. """
        return Diagram

    def __init__(self, x: Ty, *, left=False, is_dagger=False):
        self.x, self.left = x, left
        if left:
            snake = self.category.caps(x, x.l) @ x\
                >> x @ self.category.cups(x.l, x)
        else:
            snake = x @ self.category.caps(x.r, x)\
                >> self.category.cups(x, x.r) @ x
        wire = self.category.id(x)
        rewrite.Step.__init__(
            self, f"Snaking({x}" + (", left=True)" if left else ")"),
            *((snake, wire) if is_dagger else (wire, snake)),
            is_dagger=is_dagger)

    def __repr__(self):
        if self.is_dagger:
            return repr(self.dagger()) + ".dagger()"
        return f"rigid.Snaking({self.x!r}"\
            + (", left=True)" if self.left else ")")

    def dagger(self) -> Snaking:
        return type(self)(
            self.x, left=self.left, is_dagger=not self.is_dagger)

    def frame(self, t: float) -> Drawing:
        """
        The wire bends into a snake. In the dagger each node moves in
        a straight line to the bottom of its wire, and the height to zero,
        that of a wire composed with other drawings, see
        :meth:`~discopy.drawing.Drawing.then`, so that the drawing around the
        snake closes up without a jump at ``t = 1``, where it is the drawing
        of the wire. The caps stay above the cups throughout. The cups and
        caps are ``placed``, so that :meth:`~discopy.drawing.Drawing.then`
        moves none of their ports and the two ends of the wire meet in any
        context, see :meth:`~discopy.drawing.Drawing.strand_end`.

        Parameters:
            t : The fraction of the way, from ``0`` to ``1``.

        Example
        -------
        >>> X = Ty("X")
        >>> step = Snaking(X)
        >>> assert step.frame(0) == Id(X).to_drawing()
        >>> assert step.frame(1) == step.cod.to_drawing()
        >>> middle = step.frame(.5)
        >>> sorted(p.x for node, p in middle.positions.items()
        ...        if node.kind in ("dom", "cod"))
        [0.375, 1.375]
        >>> middle.height
        1.0
        """
        if not self.is_dagger:
            return self.dagger().frame(1 - t)
        snake, wire = self.dom.to_drawing(), self.cod.to_drawing()
        if t == 1:
            return wire
        strands = snake.graph.to_undirected()
        target = {}
        for node in snake.nodes:
            if node.kind == "dom":
                x = wire.positions[node].x
                for other in node_connected_component(strands, node):
                    target[other] = Point(x, 0)
        result = snake.relabel_nodes(positions={
            node: between(p, target[node], t)
            for node, p in snake.positions.items()}).resized(snake, wire, t)
        result.height = (1 - t) * snake.height
        placed = {node: Node("box", j=node.j, box=copy.copy(node.box))
                  for node in result.box_nodes}
        for node in placed.values():
            node.box.placed = True
        result = result.relabel_nodes(placed)
        result.boxes = tuple(node.box for node in result.box_nodes)
        return result

    @classmethod
    def at(cls, diagram: Diagram, i: int) -> rewrite.Rewrite:
        """
        Cancel the cap at layer ``i`` and the cup at layer
        ``i + 1`` of a diagram with one box in each layer, whiskered by the
        rest: the diagram without them is its codomain.

        Parameters:
            diagram : The diagram to rewrite.
            i : The layer of the cap.

        Raises:
            AxiomError : When the two layers are not a snake.

        Example
        -------
        >>> X, Y = map(Ty, "XY")
        >>> diagram = Y @ X @ Cap(X.r, X) >> Y @ Cup(X, X.r) @ X
        >>> print(Snaking.at(diagram, 0))
        Y @ Snaking(X)[::-1]
        >>> Snaking.at(diagram >> diagram, 1)
        Traceback (most recent call last):
        ...
        discopy.utils.AxiomError: Layers 1 and 2 are not a snake.
        """
        factory_ = cls if cls.category is not None else cls[diagram.ar]
        cap, cup = diagram.boxes[i:i + 2] if i + 1 < len(diagram) else (
            None, None)
        if isinstance(cap, Cap) and isinstance(cup, Cup):
            offset, wires = diagram.offsets[i], diagram.inside[i].dom
            left = diagram.offsets[i + 1] == offset + 1
            start = offset if left else offset - 1
            if start >= 0:
                step = factory_(cap.cod[:1] if left else cap.cod[1:],
                                left=left).dagger()
                outside = wires[:start], wires[start + 1:]
                if diagram[i:i + 2] == outside[0] @ step.dom @ outside[1]:
                    return step.whisker(
                        left=outside[0], right=outside[1]).whisker(
                            left=diagram[:i], right=diagram[i + 2:])
        raise AxiomError(messages.NOT_A_SNAKE.format(i, i + 1))


class Track:
    """
    A track for a box to travel along, as a train on its rails: a sequence
    of straight legs and arcs of circle, each given by its length and the
    angles, in radians, of its tangent at its two ends, the tangent turning
    at a constant rate along it, e.g. ``(1, -pi / 2, -pi / 2)`` a straight
    leg down. Its points are those of the curve from ``start``, its length
    scaled by ``speed``, e.g. a snake pulled taut, see :class:`Rotating`.
    Its points are complex numbers, ``x + y * 1j``.

    Parameters:
        segments : The length and the angles at the ends of each segment.
        start : The point where the track starts.
        speed : The length of the curve along a unit of the track.

    Example
    -------
    >>> from math import pi
    >>> cup = Track([(1, -pi / 2, -pi / 2), (pi, -pi / 2, pi / 2),
    ...              (1, pi / 2, pi / 2)], 2j)
    >>> points = [cup.point(s) for s in (0, 1, 1 + pi / 2, 2 + pi)]
    >>> print(*(complex(round(p.real, 6), round(p.imag, 6)) for p in points))
    2j 1j (1+0j) (2+2j)
    >>> print(round(cup.angle(1 + pi / 2), 6), cup.length == 2 + pi)
    0.0 True
    """
    def __init__(self, segments: list[tuple[float, float, float]],
                 start: complex, speed: float = 1):
        self.segments, self.start, self.speed = segments, start, speed
        self.length = sum(length for length, *_ in segments)

    def locate(self, s: float) -> tuple[int, float]:
        """ The segment of the track at ``s`` and how far along it. """
        for k, (length, *_) in enumerate(self.segments[:-1]):
            if s <= length:
                return k, s
            s -= length
        return len(self.segments) - 1, s

    def angle(self, s: float) -> float:
        """ The angle of the tangent at ``s``. """
        k, u = self.locate(s)
        length, alpha, beta = self.segments[k]
        return alpha + (beta - alpha) * u / length if length else alpha

    def turn(self, s: float) -> float:
        """ How fast the tangent turns at ``s``, in radians per unit. """
        length, alpha, beta = self.segments[self.locate(s)[0]]
        return (beta - alpha) / length if length else 0

    def point(self, s: float) -> complex:
        """ The point at ``s``, the start shifted by the integral of the
        tangent, segment by segment. """
        x, y = self.start.real, self.start.imag
        for k, (length, alpha, beta) in enumerate(self.segments):
            u = min(s, length) if k < len(self.segments) - 1 else s
            rate = (beta - alpha) / length if length else 0
            end = alpha + rate * u
            if abs(rate) > 1e-12:
                x += self.speed * (sin(end) - sin(alpha)) / rate
                y -= self.speed * (cos(end) - cos(alpha)) / rate
            else:
                x += self.speed * u * cos(alpha)
                y += self.speed * u * sin(alpha)
            s -= length
            if s <= 0:
                break
        return complex(x, y)

    def knots(self, start: float, end: float) -> list[float]:
        """
        The points from ``start`` to ``end`` where the cubics of a strand
        along the track meet: the ends of the segments in between, and
        every eighth of a half turn on an arc, so that a cubic between two
        of them is a circle to the eye.

        >>> from math import pi
        >>> cup = Track([(1, -pi / 2, -pi / 2), (pi, -pi / 2, pi / 2)],
        ...             2j)
        >>> print([round(s, 2) for s in cup.knots(.5, 0)])
        [0.5, 0]
        >>> len(cup.knots(0, 1 + pi))
        10
        """
        result, at = {start, end}, 0
        low, high = min(start, end), max(start, end)
        for length, alpha, beta in self.segments:
            pieces = max(1, ceil(abs(beta - alpha) / (pi / 8)))
            for k in range(pieces + 1):
                if low < at + length * k / pieces < high:
                    result.add(at + length * k / pieces)
            at += length
        return sorted(result, reverse=start > end)

    def stops(self, start: float, end: float, n: int) -> list[float]:
        """
        Where the ``n`` nodes of a cup or a cap stand on a strand from
        ``start`` to ``end``: the start, the middle and the end of each arc
        on the way, three nodes an arc, as they stand when the drawing of a
        diagram is laid on the track.

        >>> from math import pi
        >>> cup = Track([(1, -pi / 2, -pi / 2), (pi, -pi / 2, pi / 2),
        ...              (1, pi / 2, pi / 2)], 2j)
        >>> print([round(s, 2) for s in cup.stops(.5, 2 + pi, 3)])
        [1, 2.57, 4.14]
        >>> print([round(s, 2) for s in cup.stops(2 + pi, 0, 3)])
        [4.14, 2.57, 1]
        """
        arcs, at = [], 0
        for length, alpha, beta in self.segments:
            if alpha != beta:
                arcs.append((at, at + length / 2, at + length))
            at += length
        if start > end:
            arcs = [arc[::-1] for arc in arcs[::-1]]
        arcs = [arc for arc in arcs if (arc[2] - start) * (end - start) > 0
                and (arc[0] - end) * (start - end) > 0] or [(end, end, end)]
        result = [stop for arc in arcs for stop in arc][:n]
        return result + result[-1:] * (n - len(result))

    def strand(self, offset: float, start: float, end: float
               ) -> list[complex]:
        """
        The control points of the cubics of the strand ``offset`` to the
        right of the track, from ``start`` to ``end``, each meeting the next
        at a knot, see :meth:`knots`, with the tangent of the strand there.

        >>> from math import pi
        >>> leg = Track([(2, -pi / 2, -pi / 2)], 2j)
        >>> print(*(complex(round(p.real, 6), round(p.imag, 6))
        ...         for p in leg.strand(.5, 0, 2)))
        (0.5+2j) (0.5+1.333333j) (0.5+0.666667j) (0.5+0j)
        """
        def at(s):
            return self.point(s) + self.normal(s) * offset

        def velocity(s):
            return self.tangent(s) * (self.speed - offset * self.turn(s))
        knots, points = self.knots(start, end), [at(start)]
        for a, b in zip(knots, knots[1:]):
            points += [at(a) + velocity(a) * ((b - a) / 3),
                       at(b) - velocity(b) * ((b - a) / 3), at(b)]
        return points

    def tangent(self, s: float) -> complex:
        """ The unit vector of the tangent at ``s``. """
        return exp(1j * self.angle(s))

    def normal(self, s: float) -> complex:
        """ The unit vector to the right of a box travelling down the track,
        i.e. to the left of its tangent. """
        return 1j * self.tangent(s)


def on_rails(diagram: Diagram, f: Box, track: Track, s: float,
             bounds: tuple[float, float, float, float] | None = None
             ) -> Drawing:
    """
    The drawing of ``diagram`` with its one box ``f``, or its rotation
    ``f.r``, at ``s`` along a ``track``, turned so that its wires go along
    the track: its inputs towards the start, its outputs towards the end,
    every other wire a strand of the track, see :meth:`Track.strand`, which
    ends where the wire meets the boundary. The box keeps its corner cut at
    its own bottom right as it turns, see
    :meth:`~discopy.drawing.backend.Backend.draw_box`, its ports on the
    track, so that it is aligned with the chord between them, which is the
    tangent at its centre on an arc. Its ``angle``, from ``0`` for ``f``
    upright to ``pi`` for ``f.r``, is that of its node. Each wire is drawn
    along its ``path``, see
    :meth:`~discopy.drawing.backend.Backend.edge_path`.

    Parameters:
        diagram : The diagram whose drawing it is, e.g. ``f`` on a cup.
        f : The box, the other boxes being cups and caps.
        track : The track.
        s : How far along the track the box is.
        bounds : The rectangle drawn, the one that holds the drawing by
            default, so that a track drawn with bounds stays in place while
            the box travels along it.

    Example
    -------
    >>> from math import pi
    >>> X, Y = map(Ty, "XY")
    >>> f = Box("f", X, Y)
    >>> cup = Track([(1, -pi / 2, -pi / 2), (pi, -pi / 2, pi / 2),
    ...              (1, pi / 2, pi / 2)], 2j)
    >>> upright = on_rails(f @ Y.r >> Cup(Y, Y.r), f, cup, .5)
    >>> turned = on_rails(X @ f.r >> Cup(X, X.r), f, cup, 1.5 + pi)
    >>> for drawing in upright, turned:
    ...     print(round(drawing.graph.nodes[drawing.box_nodes[0]]["angle"], 6),
    ...           [(round(p.x, 2), round(p.y, 2))
    ...            for n, p in drawing.positions.items() if n.kind == "dom"])
    0.0 [(0.5, 2.5), (2.5, 2.5)]
    3.141593 [(0.25, 2.5), (2.25, 2.5)]

    Without ``bounds``, each drawing is the rectangle that holds it, so the
    track is in place only for the same rectangle, e.g. that of
    :attr:`BendSliding.bounds`.
    """
    drawing = diagram.to_drawing()
    box_node = next(node for node in drawing.box_nodes
                    if not node.box.draw_as_wires)
    j, rotated = box_node.j, f not in diagram.boxes
    width, height = (max(len(f.dom), len(f.cod), 1) - 1) / 2 + .25, .25
    ends = (track.point(max(s - height, 0)),
            track.point(min(s + height, track.length)))
    chord = ends[1] - ends[0]
    turn, centre = 1j * chord / abs(chord), (ends[0] + ends[1]) / 2

    def strand_of(port):  # its offset and whether it goes to the start
        side = (port.kind == "box_dom") != rotated
        n = len(f.dom if side else f.cod)
        return (n - 1 - port.i if rotated else port.i) - (n - 1) / 2, side

    def edge(offset, axis, sign):  # where a strand leaves the box
        def ahead(u):
            point = track.point(u) + track.normal(u) * offset
            return ((point - centre) / axis).real - height
        low = high = s
        while ahead(high) < 0 and 0 < high < track.length:
            low, high = high, min(max(high + sign / 10, 0), track.length)
        for _ in range(30):
            low, high = (low, (low + high) / 2) if ahead(
                (low + high) / 2) >= 0 else ((low + high) / 2, high)
        return high

    def across(port, node):  # the other end of a strand of a matching
        n, box = len(node.box.dom), node.box
        a = port.i if port.kind == "box_dom" else n + port.i
        b = next(sum(pair) - a for pair in box.pairs if a in pair)
        return Node("box_dom", i=b, j=node.j, x=box.dom[b]) if b < n\
            else Node("box_cod", i=b - n, j=node.j, x=box.cod[b - n])
    ports = [node for node in drawing.nodes
             if node.kind in ("box_dom", "box_cod") and node.j == j]
    positions, paths = {box_node: centre}, {}
    corners = [centre + turn * (x * width + y * height * 1j)
               for x in (-1, 1) for y in (-1, 1)]
    strands = drawing.graph.to_undirected()
    strands.remove_node(box_node)
    for port in ports:
        offset, side = strand_of(port)
        axis = turn * (1j if side else -1j)
        end, sign = (0, -1) if side else (track.length, 1)
        near = edge(offset, axis, sign)
        positions[port] = track.point(near) + track.normal(near) * offset
        chain = [port]
        while len(chain) == 1 or chain[-1].kind not in ("dom", "cod"):
            chain.append(across(*chain[-2:]) if chain[-1].kind == "box"
                         and chain[-1].box.draw_as_matching else next(
                             node for node in strands[chain[-1]]
                             if node not in chain))
        stops = [near] + [
            min(stop, near) if side else max(stop, near)
            for stop in track.stops(near, end, len(chain) - 2)] + [end]
        for k, (u, v) in enumerate(zip(chain, chain[1:])):
            strand = track.strand(offset, stops[k], stops[k + 1])
            positions[v] = strand[-1]
            if drawing.graph.has_edge(u, v):
                paths[u, v] = strand
            else:
                paths[v, u] = strand[::-1]
    points = list(positions.values()) + corners + [
        p for path in paths.values() for p in path]
    x0, y0, x1, y1 = bounds or (
        min(p.real for p in points) - .25, min(p.imag for p in points) - .25,
        max(p.real for p in points) + .25, max(p.imag for p in points) + .25)
    result = drawing.relabel_nodes(positions={
        node: Point(positions[node].real - x0, positions[node].imag - y0)
        for node in drawing.nodes})
    result.width, result.height = x1 - x0, y1 - y0
    for node in result.dom_nodes + result.cod_nodes:
        result.positions[node] = Point(result.positions[node].x, (
            result.height if node.kind == "dom" else 0))
    for (source, target), path in paths.items():
        anchor = "target" if source.kind in ("dom", "cod", "box") else "source"
        origin = positions[source if anchor == "source" else target]
        result.graph.edges[source, target].update(anchor=anchor, path=[
            ((p - origin).real, (p - origin).imag) for p in path])
    angle = phase(turn) % (2 * pi)
    result.graph.nodes[box_node].update(
        angle=angle, label_angle=angle,
        superscript=(f.rotate().superscript, angle / pi))
    return result


GLIDE = .2
""" The fraction of a slide spent gliding on and off its track. """


def turned(diagram: Diagram, f: Box, angle: float) -> Drawing:
    """
    The drawing of ``diagram`` with its box ``f``, or its rotation, turned
    by ``angle``, see :meth:`~discopy.drawing.Drawing.turned_corners`.

    >>> from math import pi
    >>> X = Ty("X")
    >>> f = Box("f", X, X)
    >>> drawing = turned(f.r, f, pi)
    >>> assert drawing == f.r.to_drawing()
    >>> print(drawing.graph.nodes[drawing.box_nodes[0]]["angle"] == pi)
    True
    """
    result = diagram.to_drawing()
    box_node = next(node for node in result.box_nodes
                    if not node.box.draw_as_wires)
    result.graph.nodes[box_node].update(
        angle=angle, label_angle=2 * angle,
        superscript=(f.rotate().superscript, angle / pi))
    return result


def slide(terms: tuple[Diagram, Diagram], f: Box,
          rail: Callable[[float], Drawing], t: float) -> Drawing:
    """
    The frame ``t`` of the way through a slide of the box ``f`` from the
    term ``terms[0]`` to ``terms[1]``, its rotation: gliding from the
    drawing of the first onto the ``rail`` at ``0`` for the first
    :data:`GLIDE` of the way, along it for the middle and off it at ``1``
    onto the drawing of the second, turned half way round, see
    :func:`glide`. The corner of the box cut off grows or shrinks from the
    size it has in the drawing of the first term to that of the second, see
    :meth:`~discopy.drawing.Drawing.asymmetry`, so that the frames start and
    end as the terms are drawn: ``f`` is cut at its bottom right only when
    some other box is, and ``f.r`` always at its top left, the same corner
    turned half way round.

    >>> X = Ty("X")
    >>> f = Box("f", X, X)
    >>> step = CupSliding(f)
    >>> def rail(u):
    ...     return turned(step.dom if u < .5 else step.cod, f, u * pi)
    >>> frames = [slide((step.dom, step.cod), f, rail, t) for t in (0, .5, 1)]
    >>> print(*(frame.asymmetry() for frame in frames))
    0.0 0.0625 0.125
    """
    if t < GLIDE:
        result = glide(terms[0].to_drawing(), rail(0), t / GLIDE)
    elif t > 1 - GLIDE:
        result = glide(rail(1), turned(terms[1], f, pi),
                       (t - 1 + GLIDE) / GLIDE)
    else:
        result = rail((t - GLIDE) / (1 - 2 * GLIDE))
    start, end = (term.to_drawing().asymmetry() for term in terms)
    result.graph.graph["asymmetry"] = start + t * (end - start)
    return result


def curves(drawing: Drawing) -> dict[tuple[Node, Node], list[list[complex]]]:
    """
    The cubics each visible wire of a drawing is drawn along, with smooth
    wires: its ``path`` if it has one, see
    :meth:`~discopy.drawing.backend.Backend.edge_path`, else the curve a
    backend draws it with, bent into a cup or a cap where it meets one.

    >>> X = Ty("X")
    >>> cup = curves(Cup(X, X.r).to_drawing())
    >>> print(*sorted(f"{len(chain)} {chain[0][0]} {chain[0][-1]}"
    ...               for chain in cup.values()), sep="\\n")
    1 (0.5+1j) (0.5+1j)
    1 (0.5+1j) (1+0.5j)
    1 (1.5+1j) (1+0.5j)
    1 (1.5+1j) (1.5+1j)
    """
    result, matchings = {}, {}
    for node in drawing.box_nodes:
        if node.box.draw_as_matching:
            matchings.update(Backend.matching_paths(drawing.positions, node))
    for u, v in drawing.edges:
        p, q = (complex(*drawing.positions[n]) for n in (u, v))
        if "path" in drawing.graph.edges[u, v]:
            result[u, v] = [[complex(*point) for point in cubic] for cubic
                            in Backend.edge_path(drawing, u, v)]
        elif (u, v) in matchings:
            result[u, v] = [[complex(*point) for point in cubic]
                            for cubic in matchings[u, v]]
        elif any(n.kind == "box" and not n.box.draw_as_wires for n in (u, v)):
            continue
        elif u.kind == "box" or v.kind == "box":
            bent = wire_bezier_points(
                (p.real, p.imag), (q.real, q.imag), u.kind == "box")
            result[u, v] = [[p, *(complex(*c) for c in bent), q]] if bent\
                else [[p, p + (q - p) / 3, p + 2 * (q - p) / 3, q]]
        else:
            middle = (p.imag + q.imag) / 2
            result[u, v] = [[p, complex(p.real, middle),
                             complex(q.real, middle), q]]
    return result


def glide(start: Drawing, end: Drawing, t: float) -> Drawing:
    """
    The drawing ``t`` of the way from ``start`` to ``end``, two drawings of
    one diagram, every node and every cubic of every wire, see
    :func:`curves`, moving in a straight line, a wire of fewer cubics split
    into as many: e.g. from the drawing of a diagram to the first frame of
    a box on rails, see :func:`on_rails`, so that a slide starts where the
    drawing of its domain is and ends where that of its codomain is.

    >>> from math import pi
    >>> X, Y = map(Ty, "XY")
    >>> f = Box("f", X, Y)
    >>> step = CupSliding(f)
    >>> start, end = step.dom.to_drawing(), step.frame(.2)
    >>> assert glide(start, end, 0) == start and glide(start, end, 1) == end
    """
    def split(cubic):
        a, b, c, d = cubic
        ab, bc, cd = (a + b) / 2, (b + c) / 2, (c + d) / 2
        abc, bcd = (ab + bc) / 2, (bc + cd) / 2
        middle = (abc + bcd) / 2
        return [[a, ab, abc, middle], [middle, bcd, cd, d]]

    def longer(chain, n):
        while len(chain) < n:
            k = max(range(len(chain)),
                    key=lambda k: abs(chain[k][-1] - chain[k][0]))
            chain = chain[:k] + split(chain[k]) + chain[k + 1:]
        return chain
    result = start.relabel_nodes(positions={
        node: between(p, end.positions[node], t)
        for node, p in start.positions.items()})
    result.width = start.width + t * (end.width - start.width)
    result.height = start.height + t * (end.height - start.height)
    ends = curves(start), curves(end)
    for edge in ends[0].keys() & ends[1].keys():
        n = max(len(ends[0][edge]), len(ends[1][edge]))
        chain = [[a + t * (b - a) for a, b in zip(*cubics)] for cubics in zip(
            longer(ends[0][edge], n), longer(ends[1][edge], n))]
        source = edge[0]
        anchor = "target" if source.kind in ("dom", "cod", "box") else "source"
        origin = complex(*result.positions[edge[anchor == "target"]])
        points = [chain[0][0]] + [p for cubic in chain for p in cubic[1:]]
        result.graph.edges[edge].update(anchor=anchor, path=[
            ((p - origin).real, (p - origin).imag) for p in points])
    for node, key in product(result.box_nodes, ("angle", "label_angle")):
        angles = [d.graph.nodes[node].get(key) for d in (start, end)]
        if None not in angles:
            result.graph.nodes[node][key] = angles[0] + t * (
                angles[1] - angles[0])
        elif angles != [None, None]:
            result.graph.nodes[node][key] = next(
                a for a in angles if a is not None)
    for node in result.box_nodes:
        labels = [d.graph.nodes[node].get("superscript") for d in (start, end)]
        if None not in labels:
            result.graph.nodes[node]["superscript"] = (labels[1][0], labels[0][
                1] + t * (labels[1][1] - labels[0][1]))
    return result


class BendSliding[category](rewrite.Equation):
    """
    Dinaturality of a bend, either :class:`CupSliding` or
    :class:`CapSliding`: a box slides along a cup or a cap, which stays in
    place, into its rotation on the other leg, as a train follows its rails,
    see :func:`on_rails`. It is the ``cup_sliding`` or ``cap_sliding`` of
    :class:`~discopy.abc.RigidCategory` with the transpose drawn as the box
    it is rotated into, as an axiom: that the transpose is the rotation is
    :class:`Rotating`, which does not play here. Its dagger reverses the
    step without taking the dagger of a cup or cap.

    Example
    -------
    >>> f = Box("f", Ty("X"), Ty("Y"))
    >>> step = CupSliding(f)
    >>> assert isinstance(step, BendSliding) and isinstance(step, Equation)
    >>> print(step.dagger())
    CupSliding(f)[::-1]
    """
    serialised_attrs = ("f", "*", "is_dagger")
    f: Diagram
    __str__, to_tree = rewrite.Step.__str__, rewrite.Step.to_tree
    from_tree = classmethod(rewrite.Step.from_tree.__func__)

    def __init__(self, f: Diagram, *, is_dagger=False):
        self.f = f
        terms = self.terms_of(f)
        self.root.__init__(
            self, *(terms[::-1] if is_dagger else terms),
            name=f"{type(self).__name__.split('[')[0]}({f})",
            is_dagger=is_dagger)

    @classmethod
    def levels(cls, C) -> tuple[type, ...]:
        """ The equations of the category. """
        return (C.Equation[C], )

    @staticmethod
    def category_of(*args, **kwargs) -> type:
        """ The category of the diagram that slides. """
        return (args[0] if args else kwargs["f"]).ar

    def __repr__(self):
        return f"rigid.{self.caption}({self.f!r})"\
            + (".dagger()" if self.is_dagger else "")

    def dagger(self) -> Self:
        return type(self)(self.f, is_dagger=not self.is_dagger)

    @abstractmethod
    def terms_of(self, f: Diagram) -> tuple[Diagram, Diagram]:
        """
        The diagram before the slide and the one after it.

        >>> X, Y = map(Ty, "XY")
        >>> print(*CupSliding(Box("f", X, Y)).terms_of(Box("g", Y, X)),
        ...       sep=" | ")
        g @ X.r >> Cup(X, X.r) | Y @ g.r >> Cup(Y, Y.r)
        """

    @abstractmethod
    def track(self) -> Track:
        """
        The bend as a track, see :func:`on_rails`.

        >>> X = Ty("X")
        >>> print(len(CapSliding(Box("f", X, X)).track().segments))
        3
        """

    def frame(self, t: float) -> Drawing:
        """
        The box at ``t`` of the way along the bend, see :func:`on_rails`,
        the bend in place throughout: the domain until it is half way,
        the codomain after. The first and the last fifth glide from the
        drawing of the domain onto the track and off it onto that of the
        codomain, see :func:`glide`, so that the slide starts and ends where
        the steps around it do. A diagram of more than one box slides as an
        ordinary equation.

        Example
        -------
        >>> X, Y = map(Ty, "XY")
        >>> step = CupSliding(Box("f", X, Y))
        >>> start, middle, end = (step.frame(t) for t in (0, .5, 1))
        >>> assert start == step.dom.to_drawing()
        >>> assert end == step.cod.to_drawing()
        >>> print(*(round(frame.graph.nodes[frame.box_nodes[0]]["angle"], 6)
        ...         for frame in (start, middle, end)))
        0.0 1.570796 3.141593
        >>> assert step.dagger().frame(.25) == step.frame(.75)
        """
        if not isinstance(self.f, Box) or self.f.rotate() == self.f:
            return super().frame(t)
        track, t = self.track(), 1 - t if self.is_dagger else t
        forward = (self.cod, self.dom) if self.is_dagger else (
            self.dom, self.cod)
        travel = track.length - 2 * self.start

        def rail(u):
            s = self.start + travel * (u if self.is_cup else 1 - u)
            return on_rails(
                forward[int(u >= .5)], self.f, track, s, self.bounds)
        return slide(forward, self.f, rail, t)

    @property
    def start(self) -> float:
        """
        How far along the track the box starts: half way down a leg.

        >>> X = Ty("X")
        >>> CupSliding(Box("f", X, X)).start
        0.5
        """
        return self.track().segments[0][0] / 2

    @property
    def radius(self) -> float:
        """
        The radius of the bend: that of the drawing of a cup, half a wire,
        or wide enough for the strands of every wire of the box.

        >>> X = Ty("X")
        >>> print(CupSliding(Box("f", X, X)).radius,
        ...       CupSliding(Box("f", X @ X, X)).radius)
        0.5 1.0
        """
        return max(len(self.f.dom), len(self.f.cod), 1) / 2

    @property
    def bounds(self) -> tuple[float, float, float, float]:
        """
        The rectangle that holds the frames, see :func:`on_rails`: the bend
        with room for the box to turn round it, its legs reaching the
        boundary, as in the drawing of a box on a cup.

        >>> X = Ty("X")
        >>> print(CupSliding(Box("f", X, X)).bounds)
        (-0.5, -1.0, 1.5, 1)
        """
        radius = margin = self.radius
        if self.is_cup:
            return (-margin, -radius - margin, 2 * radius + margin, 1)
        return (-margin, 0, 2 * radius + margin, 1 + radius + margin)


class CupSliding[category](BendSliding):
    """
    Slide ``f`` from the left leg of a cup to its right as its rotation.

    Example
    -------
    >>> X, Y = map(Ty, "XY")
    >>> f = Box("f", X, Y)
    >>> step = CupSliding(f)
    >>> assert step.dom == f @ Y.r >> Cup(Y, Y.r)
    >>> assert step.cod == X @ f.r >> Cup(X, X.r)
    """
    is_cup = True

    def terms_of(self, f: Diagram) -> tuple[Diagram, Diagram]:
        """
        ``f`` on the left leg of a cup, then its rotation on the right leg.

        >>> X, Y = map(Ty, "XY")
        >>> f = Box("f", X, Y)
        >>> print(*CupSliding(f).terms_of(f), sep=" | ")
        f @ Y.r >> Cup(Y, Y.r) | X @ f.r >> Cup(X, X.r)
        """
        dom, _ = self.category.cup_sliding.instance(f).terms
        return dom, f.dom @ f.rotate() >> self.category.cups(f.dom, f.dom.r)

    def track(self) -> Track:
        """
        The cup, its legs one wire long, see :attr:`radius`.

        >>> X = Ty("X")
        >>> print(CupSliding(Box("f", X, X)).track().point(0))
        1j
        """
        radius = self.radius
        return Track([(1, -pi / 2, -pi / 2), (pi * radius, -pi / 2, pi / 2),
                      (1, pi / 2, pi / 2)], 1j)


class CapSliding[category](BendSliding):
    """
    Slide ``f`` from the right leg of a cap to its left as its rotation.

    Example
    -------
    >>> X, Y = map(Ty, "XY")
    >>> f = Box("f", X, Y)
    >>> step = CapSliding(f)
    >>> assert step.dom == Cap(X.r, X) >> X.r @ f
    >>> assert step.cod == Cap(Y.r, Y) >> f.r @ Y
    """
    is_cup = False

    def terms_of(self, f: Diagram) -> tuple[Diagram, Diagram]:
        """
        ``f`` on the right leg of a cap, then its rotation on the left leg.

        >>> X, Y = map(Ty, "XY")
        >>> f = Box("f", X, Y)
        >>> print(*CapSliding(f).terms_of(f), sep=" | ")
        Cap(X.r, X) >> X.r @ f | Cap(Y.r, Y) >> f.r @ Y
        """
        dom, _ = self.category.cap_sliding.instance(f).terms
        return dom, self.category.caps(f.cod.r, f.cod) >> f.rotate() @ f.cod

    def track(self) -> Track:
        """
        The cap, the cup of :class:`CupSliding` upside down, from its left
        leg.

        >>> X = Ty("X")
        >>> print(CapSliding(Box("f", X, X)).track().point(0))
        0j
        """
        radius = self.radius
        return Track([(1, pi / 2, pi / 2), (pi * radius, pi / 2, -pi / 2),
                      (1, -pi / 2, -pi / 2)], 0j)


class Rotating[category](rewrite.Step):
    """
    The transpose of a box, i.e. the box inside a snake, is its rotation
    ``f.r``, the box turned by half a turn with its corner cut at the bottom
    left, see :meth:`Diagram.rotate`. The snake is pulled taut while the
    box turns with it, see :class:`Track`.

    Parameters:
        f : The box.
        is_dagger : Whether to go from the rotation to the transpose.

    Example
    -------
    >>> X, Y = map(Ty, "XY")
    >>> f = Box("f", X, Y)
    >>> step = Rotating(f)
    >>> assert step.dom == f.transpose() and step.cod == f.r
    >>> print(step, "|", step.dagger())
    Rotating(f) | Rotating(f)[::-1]
    """
    serialised_attrs = ("f", "*", "is_dagger")

    @classmethod
    def levels(cls, C) -> tuple[type, ...]:
        """
        The steps of the category, of which rotating is one.

        >>> assert Rotating.levels(Diagram) == (rewrite.Step[Diagram], )
        """
        return (rewrite.Step[C], )

    @staticmethod
    def category_of(*args, **kwargs) -> type:
        """ The category of the box. """
        return (args[0] if args else kwargs["f"]).ar

    def __init__(self, f: Box, *, is_dagger=False):
        self.f = f
        terms = f.transpose(), f.rotate()
        rewrite.Step.__init__(
            self, f"Rotating({f})", *(terms[::-1] if is_dagger else terms),
            is_dagger=is_dagger)

    def __repr__(self):
        return f"rigid.Rotating({self.f!r})"\
            + (".dagger()" if self.is_dagger else "")

    def dagger(self) -> Rotating:
        return type(self)(self.f, is_dagger=not self.is_dagger)

    def track(self, t: float) -> Track:
        """
        The snake at ``t`` of the way to a straight wire: up, over a cap,
        down through the box, round a cup and up again, every tangent
        turning towards up, the curve shrinking to a third of its length.

        >>> from math import pi
        >>> X = Ty("X")
        >>> track = Rotating(Box("f", X, X)).track(1)
        >>> print(round(track.angle(0), 6), round(track.angle(7), 6))
        1.570796 1.570796
        """
        radius = (max(len(self.f.dom), len(self.f.cod), 1) - 1) / 2 + 1
        up, down = pi / 2, -pi / 2
        leg = radius + 2.5
        snake = [(leg, up, up), (pi * radius, up, down), (2, down, down),
                 (pi * radius, down, up), (leg, up, up)]
        return Track([(length, (1 - t) * a + t * up, (1 - t) * b + t * up)
                      for length, a, b in snake], 0j, speed=1 - 2 * t / 3)

    def frame(self, t: float) -> Drawing:
        """
        The snake at ``t`` of the way to a straight wire, the box in the
        middle of it, see :meth:`track`, gliding from the drawing of the
        transpose and onto that of the rotation, see :func:`glide`.

        >>> X = Ty("X")
        >>> step = Rotating(Box("f", X, X))
        >>> for t in (0, 1):
        ...     frame = step.frame(t)
        ...     print(*(round(angle, 6) for _, angle in
        ...             frame.graph.nodes(data="angle") if angle is not None))
        0.0
        3.141593
        """
        t = 1 - t if self.is_dagger else t
        terms = (self.cod, self.dom) if self.is_dagger else (
            self.dom, self.cod)

        def rail(u):
            track = self.track(u)
            return on_rails(
                terms[int(u >= .5)], self.f, track, track.length / 2)
        return slide(terms, self.f, rail, t)


Id = Diagram.id


@Diagram.extend
class Equation(closed.monoidal.Equation):
    """ The :class:`closed.monoidal.Equation` of rigid diagrams. """


__getattr__ = deprecated_alias(__name__, {"Ob": "Wire", "PRO": "Nat"})


Bubble = Box.from_args

Diagram.Eval, Diagram.Curry = closed.monoidal.Eval, closed.monoidal.Curry

export(__name__)
