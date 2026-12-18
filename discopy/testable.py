"""
Property-based testing of the axioms with `Hypothesis
<https://hypothesis.readthedocs.io>`_.

An :class:`Axiom` is an equation stated once on an abstract base class of
:mod:`~discopy.abc` and inherited by every category below it, its signature a
sequent: its type parameters are variables, e.g. objects ``A: Obj[C0]``, its
parameters premises, e.g. a morphism ``f: Hom[C1, A, B]`` from ``A`` to
``B``, and its return annotation the type of its output, e.g. an equation
``Equation[Hom[C1, A, B]]``, which every value can be checked against, see
:func:`inhabits`. A :class:`Rule` is stated the same way, an operation of
the structure with a morphism as conclusion:
the terms of a free category are those its rules derive from boxes, see
:meth:`~discopy.cat.Arrow.search`, and from symmetric categories on also
those of the combinatorial representation their equations compare by, see
:meth:`~discopy.symmetric.Diagram.strategy`. Every strategy of a free category
honours any boundary it is asked for.

A law a category breaks is declared :meth:`Declaration.failing` where it
breaks, one that does not apply :meth:`Declaration.inapplicable`, and one
that holds up to a quotient or on a subspace :meth:`Axiom.modulo` and
:meth:`Axiom.weaken`.

A :class:`Testable` category generates its own objects and arrows, and
:meth:`Testable.axiom_matrix` lists every law of every such category. A
:class:`Serialisable` type states the laws of writing a term down and
reading it back: from its representation, its string, its pickle, its deep
copy and its tree, and a :class:`Sortable` one is totally ordered by its
syntax. An :class:`Equivalence` is a testable type with an
equivalence relation besides equality, and states the laws of one once:
reflexivity, symmetry and transitivity. The matrix in ``proptest/`` checks
every axiom of every category against generated arguments, one cell per
pair: how to run it, select cells and falsify a law is in `Run the property
tests
<https://github.com/rel-int/discopy-next/blob/main/CONTRIBUTING.md#run-the-property-tests>`_.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Equation
    Inequation
    Declaration
    Axiom
    Rule
    Preservation
    Factory
    Generator
    Deprecated
    AxiomFailure
    Constructor
    Tensor
    Unit
    L
    R
    Delay
    Head
    Tail
    Bang
    Reflexive
    Over
    Under
    Repeat
    Then
    Testable
    Sortable
    Serialisable
    Equivalence
    Related
    Generated

.. admonition:: Functions

    .. autosummary::
        :template: function.rst
        :nosignatures:
        :toctree:

        axiom
        rule
        factories
        inhabits
        substitute
        is_open
        position
        draw_morphisms
"""

from __future__ import annotations

import ast
import builtins
import inspect
import numbers
import textwrap
import pickle
import re
import sys
import types
from abc import ABC, ABCMeta, abstractmethod
from collections.abc import Callable, Iterator, Mapping
from copy import copy, deepcopy
from dataclasses import KW_ONLY, dataclass, field, replace
from functools import (
    cache, cached_property, partial, partialmethod, reduce, wraps)
from operator import ge, gt, index, le, lt, matmul
from types import GenericAlias, MappingProxyType, NoneType, UnionType
from typing import (
    TYPE_CHECKING, Annotated, Any, ClassVar, Concatenate, ParamSpec, Self,
    TypeVar,
    TypeVarTuple,
    get_args, get_origin, overload)

from discopy import messages
from discopy.utils import (
    AxiomError,
    assert_isatomic,
    assert_isinstance,
    NamedGeneric,
    classproperty,
    dumps,
    factory_key,
    factory_name,
    from_tree,
    is_level,
    loads,
    tuplify,
)

if TYPE_CHECKING:
    from hypothesis import strategies as st


GENERATORS = tuple("abcde")
"""
The names the generators of a free category are sampled from.

They are finitely many and shared, so a generated functor can name every one
of them: composing two functors keeps only the keys of the left-hand map, so
a functor that named just a few would compose to one defined nowhere else.
"""

FUEL = 3
""" How deep the rules nest in a term of a free category, by default. """


class Inequation[T]:
    """
    An inequation is a list of ``terms`` in increasing order, compared up to
    a function ``up_to``, the identity by default: casting it to ``bool``
    checks that each term comes before the next in its :meth:`order`,
    ``<=`` by default. An axiom states an inclusion by returning one, e.g.
    between relations as Boolean matrices, and an equality by returning an
    :class:`Equation`, the inequation whose order is ``==``.

    Parameters:
        terms : The terms of the inequation.
        symbol : The symbol between each pair of terms, by default the
            :attr:`symbol` of the class, ``"<="``.
        symbols : The symbols between each pair of consecutive terms, one
            fewer than the terms, overriding ``symbol``.
        up_to : The function up to which ``bool(inequation)`` compares its
            terms, overriding the subclass' :attr:`up_to` if given.
        name : The name of the inequation, ``None`` by default. A named
            inequation is a generating 2-cell between its terms, so the name
            counts in equality as the name of a box does.

    Example
    -------
    >>> from discopy.matrix import Matrix
    >>> R, S = Matrix[bool]([1, 0, 0, 0], 2, 2), Matrix[bool].id(2)
    >>> assert Inequation(R, S) and not Inequation(S, R)
    >>> assert Inequation(R >> R, R, S) and not Inequation(R, S, R)
    >>> assert Inequation(S, R).modulo(lambda matrix: matrix.array.any())
    >>> Inequation(1, 2)
    testable.Inequation(1, 2)
    >>> print(Inequation(1, 2))
    Inequation(1, 2)

    Terms with no order raise ``TypeError``, as ``<=`` does:

    >>> bool(Inequation(1j, 2j))
    Traceback (most recent call last):
    ...
    TypeError: '<=' not supported between instances of 'complex' and 'complex'
    """
    up_to = None
    symbol = "<="

    @staticmethod
    def order(left, right) -> bool:
        """
        Whether ``left`` comes before ``right``, ``left <= right``.

        >>> assert Inequation.order(1, 2) and not Inequation.order(2, 1)
        """
        return left <= right

    def __init__(self, *terms, symbol=None, symbols=None, up_to=None,
                 name: str | None = None):
        if name is not None:
            assert_isinstance(name, str)
        self.terms, self.name = terms, name
        gaps = max(len(terms) - 1, 0)
        symbol = self.symbol if symbol is None else symbol
        self.symbols = gaps * (symbol, ) if symbols is None\
            else tuple(symbols)
        if len(self.symbols) != gaps:
            raise ValueError(
                f"Expected {gaps} symbols between {len(terms)} terms, "
                f"got {len(self.symbols)}.")
        if up_to is not None:
            self.up_to = up_to

    def modulo(self, up_to: Callable) -> Self:
        """
        The same equation compared up to the given function, rebinding
        :attr:`up_to`, whose name the attribute already takes.

        >>> from discopy.cat import Ob, Box, Equation
        >>> x = Ob("x")
        >>> f, g = Box("f", x, x), Box("g", x, x)
        >>> assert Equation(f >> g, g >> f).modulo(lambda _: True)
        """
        result = copy(self)
        vars(result).pop("up_to", None)
        if up_to is not None:
            result.up_to = up_to
        return result

    def __eq__(self, other):
        """
        Two equations are equal when they have the same type, terms,
        symbols and name, and equal ``up_to``: a function is equal only to
        itself, as when both equations take it from their type, a model of
        :mod:`~discopy.peirce` to one that reads every name the same. Whether
        an equation holds is :meth:`__bool__`, not this.

        >>> from discopy.cat import Ob, Box, Equation
        >>> x = Ob("x")
        >>> f, g = Box("f", x, x), Box("g", x, x)
        >>> assert Equation(f, g) == Equation(f, g) != Equation(g, f)
        >>> assert Equation(f, g) != Equation(f, g, symbol="->")
        >>> assert Equation(f, g, name="e") != Equation(f, g, name="d")
        >>> assert Equation(f, g).modulo(len) == Equation(f, g).modulo(len)
        >>> assert Equation(f, g).modulo(lambda term: term)\\
        ...     != Equation(f, g).modulo(lambda term: term)
        """
        return type(self) is type(other) and self.terms == other.terms\
            and self.symbols == other.symbols and self.name == other.name\
            and self.up_to == other.up_to

    def __hash__(self):
        """
        The hash of the type, terms, symbols and name, so that equal
        equations have equal hashes: as for a tuple, an equation is
        hashable when its terms are.

        >>> from discopy.cat import Ob
        >>> assert hash(Equation(Ob("x"))) == hash(Equation(Ob("x")))
        >>> hash(Equation([1], [1]))
        Traceback (most recent call last):
        ...
        TypeError: unhashable type: 'list'
        """
        return hash((
            factory_key(type(self)), self.terms, self.symbols, self.name))

    def __repr__(self):
        """
        The terms, then the symbols unless they are all the :attr:`symbol`
        of the class, then the name unless it is ``None``, so that
        an equation reads back from its representation, unless it was given
        an ``up_to`` of its own, a callable with no representation. A class
        subscripted by the category of its terms, e.g. a
        :class:`~discopy.cat.Equation`, is named without it, which its terms
        say.

        >>> from discopy.cat import Ob, Box
        >>> from discopy import cat
        >>> cat.Equation(Box("f", Ob("x"), Ob("x")))
        cat.Equation(cat.Box('f', cat.Ob('x'), cat.Ob('x')))
        >>> Equation(Ob("x"), Ob("y"), symbol="->", name="e")
        testable.Equation(cat.Ob('x'), cat.Ob('y'), symbols=('->',), name='e')
        """
        symbols = () if all(symbol == self.symbol for symbol in self.symbols)\
            else (f"symbols={self.symbols!r}", )
        name = () if self.name is None else (f"name={self.name!r}", )
        return factory_name(vars(type(self)).get("__origin__", type(self)))\
            + f"({', '.join((*map(repr, self.terms), *symbols, *name))})"

    def __str__(self):
        name = () if self.name is None else (f"name={self.name!r}", )
        return f"{vars(type(self)).get('__origin__', type(self)).__name__}"\
            f"({', '.join((*map(str, self.terms), *name))})"

    def __bool__(self):
        terms = self.terms if self.up_to is None\
            else list(map(self.up_to, self.terms))
        return all(map(self.order, terms, terms[1:]))


class Equation[T](Inequation[T]):
    """
    An equation is an :class:`Inequation` in both directions, i.e. whose
    :meth:`order` is ``==``: casting it to ``bool`` checks whether its terms
    are all equal up to ``up_to``. It takes the parameters of an inequation,
    its :attr:`symbol` being ``"="``.

    Example
    -------
    The number of boxes inside an arrow is left unchanged by associativity,
    so we can compare arrows up to the function that counts them modulo 2:

    >>> from discopy.cat import Ob, Box, Equation
    >>> x = Ob("x")
    >>> f, g = Box("f", x, x), Box("g", x, x)
    >>> parity = lambda term: len(term.inside) % 2
    >>> assert not Equation(f, f >> g >> g)
    >>> assert Equation(f, f >> g >> g, up_to=parity)

    A name labels an equation without changing whether it holds:

    >>> involution = Equation(f >> f, Box("id", x, x), name="involution")
    >>> print(involution)
    Equation(f >> f, id, name='involution')
    >>> assert involution != Equation(*involution.terms)
    """
    symbol = "="

    @staticmethod
    def order(left, right) -> bool:
        """
        Whether ``left`` and ``right`` are equal.

        >>> assert Equation.order(1, 1) and not Equation.order(1, 2)
        """
        return left == right


def quotient(category, term):
    """
    A term up to the equation of its category, i.e. its image under the
    ``up_to`` of :meth:`~discopy.abc.Category.Equation`, the term
    itself when the category compares on the nose, so that a construction
    over any category, e.g. a parametric map or a lens, compares its parts
    as that category does.

    >>> from discopy import symmetric
    >>> from discopy.matrix import Matrix
    >>> x = symmetric.Ty("x")
    >>> f = symmetric.Box("f", x, x)
    >>> assert quotient(symmetric.Diagram, f) == f.to_hypergraph()
    >>> m = Matrix[int].id(2)
    >>> assert quotient(Matrix[int], m) is m
    """
    equation = category.Equation
    up_to = equation.up_to if isinstance(equation, type)\
        else equation(term).up_to
    return term if up_to is None else up_to(term)


def values(typ: type) -> tuple:
    """
    A finite sample of the values of a Python type, the same every time, so
    that the two sides of an :class:`Extensional` equation are called on the
    same arguments: a few of each base type, the union of the samples of a
    union type, and ``TypeError`` for a type with no sample.

    Parameters:
        typ : The type to sample, e.g. ``int`` or ``int | None``.

    >>> assert values(bool) == (False, True)
    >>> assert values(int | None) == values(int) + (None, )
    """
    if typ is type(None):
        return (None, )
    if isinstance(typ, UnionType):
        return tuple(value for arg in get_args(typ) for value in values(arg))
    if typ not in VALUES:
        raise TypeError(messages.NO_VALUES.format(typ))
    return VALUES[typ]


VALUES: dict[type, tuple] = {
    bool: (False, True),
    int: (0, 1, -1, 2),
    float: (0., 1.5, -1.),
    str: ("", "a", "ab"),
    object: (None, False, 1, 1.5, "ab", (True, "a")),
}
""" The sample :func:`values` gives each base type. """


class Extensional[T](Equation[T]):
    """
    An equation of functions, compared by their graphs on a finite sample of
    their domain rather than by their insides, which are callables compared
    by identity: each term is called on every argument that the
    ``arguments`` of its category gives for its domain, see :func:`values`.

    >>> from discopy.python import Function
    >>> f = Function(lambda x: x + 1, int, int)
    >>> g = Function(lambda x: 1 + x, int, int)
    >>> assert f != g and Extensional(f, g)
    >>> assert not Extensional(f, Function(lambda x: x, int, int))
    """
    @staticmethod
    def up_to(term):
        """
        The graph of a term on the arguments of its domain, where an output
        of type ``object`` that is callable is a function of the untyped
        universe, compared by its own graph on the values of ``object``, or
        by itself when it rejects one of them, e.g. ``len``, and one that is
        a tuple by its entries, as the retracts of :mod:`~discopy.karoubi`
        need.

        >>> from discopy.python import Function
        >>> curry = Function(lambda x: (x, lambda y: x), object, object)
        >>> assert Extensional(curry, Function(
        ...     lambda x: (x, lambda y: x), object, object))
        >>> assert Extensional(*2 * [Function(lambda x: len, object, object)])
        """
        def observe(value, typ):
            if typ is not object:
                return value
            if isinstance(value, tuple):
                return tuple(observe(entry, object) for entry in value)
            if not callable(value):
                return value
            try:
                return tuple(observe(value(x), object) for x in values(object))
            except (TypeError, ValueError):
                return value

        def outputs(args):
            result = term(*args)
            if object not in term.cod.inside:
                return result
            return tuple(map(observe, tuplify(result, len(term.cod)),
                             term.cod.inside))
        return tuple(
            (args, outputs(args)) for args in type(term).arguments(term.dom))


def draw_morphisms(category, dom, cod, max_size: int) -> list:
    """
    Between one and ``max_size`` morphisms from ``dom`` to ``cod`` drawn from
    the strategy of a category, in the run of Hypothesis that calls it, else
    the smallest list the strategy finds, the same every time, see
    :meth:`Axiom.extensionally`.

    >>> from discopy.python import Function
    >>> f, = draw_morphisms(Function, bool, bool, 3)
    >>> assert (f.dom, f.cod) == (Function.ob(bool), Function.ob(bool))
    """
    # pylint: disable-next=import-outside-toplevel  # off the package
    from hypothesis import find, settings, strategies as st
    # pylint: disable-next=import-outside-toplevel  # off the package
    from hypothesis.control import current_build_context
    # pylint: disable-next=import-outside-toplevel  # off the package
    from hypothesis.errors import InvalidArgument
    strategy = st.lists(category.strategy(dom=dom, cod=cod),
                        min_size=1, max_size=max_size)
    try:
        return current_build_context().data.draw(strategy)
    except InvalidArgument:
        return find(strategy, lambda _: True, settings=settings(
            database=None, derandomize=True))


class AxiomFailure(AxiomError):
    """
    A law declared broken, raised when the bound axiom is called on a
    counterexample: the reason is the message and :attr:`equation` is the
    law evaluated on the arguments, whose sides say how it failed, or the
    error raised when its terms could not be built.
    """

    def __init__(self, reason: str, equation):
        super().__init__(reason, equation)
        self.equation = equation

    def __str__(self):
        return str(self.args[0])


type Obj[Coarse] = Annotated[Coarse, "object"]
"""
The sort of the objects of type ``Coarse``, as the bound of a variable
``A: Obj[C0]`` of a declaration. A typechecker reads it as ``Coarse``.
"""

type Atom[Coarse] = Annotated[Coarse, "atom"]
""" The sort of the atomic objects, i.e. a single wire, ``X: Atom[C0]``. """

type Var[Coarse, Value] = Annotated[Coarse, Value]
"""
The premise standing for the value of an expression over the variables of a
declaration, e.g. ``x: Var[C0, X]`` for ``X: Obj[C0]``, ``mem: Var[C0,
Tensor[M, X]]`` or ``n: Var[Nat, N]`` for ``N: Nat``. A typechecker reads
it as ``Coarse``.
"""

type Hom[Coarse, Dom, Cod] = Annotated[Coarse, Dom, Cod]
"""
The morphisms of type ``Coarse`` from ``Dom`` to ``Cod``, as a premise to
sample, e.g. ``f: Hom[C1, A, B]``, or the conclusion of a rule. A typechecker
reads it as ``Coarse``.
"""


type Perm[N] = Annotated[tuple[int, ...], N]
"""
The premise standing for a permutation of ``range(N)`` for ``N: Nat``,
as the list of where each position comes from, e.g. ``xs: Perm[N]`` in
``permutation(xs, doms)``. A typechecker reads it as a tuple of integers.
"""

type Objs[Coarse, N] = Annotated[tuple[Coarse, ...], N]
"""
The premise standing for ``N`` atomic objects of type ``Coarse``, e.g.
``doms: Objs[C0, N]``, drawn as ``N`` generators of ``category.ob``. A
typechecker reads it as a tuple of them.
"""


type Homs[Coarse] = Annotated[tuple[Coarse, ...], "morphisms"]
"""
The premise standing for some more morphisms of type ``Coarse`` with any
boundary, e.g. ``others: Homs[C1] = ()`` for the other args of a bubble,
none by default. A typechecker reads it as a tuple of them.
"""


def is_open(annotation) -> bool:
    """
    Whether an annotation has a variable left in it, i.e. a type parameter
    of a declaration or of the class stating it.

    >>> X = TypeVar("X")
    >>> assert is_open(Hom[None, X, X]) and not is_open(Hom[None, 1, 1])
    """
    if isinstance(annotation, TypeVar | TypeVarTuple | ParamSpec):
        return True
    return any(map(is_open, get_args(annotation)))


def substitute(annotation, scope: dict):
    """
    The annotation with each variable of the scope replaced by its value,
    from the leaves up, so that an object expression is computed once its
    variables are, see :class:`Constructor`.

    >>> from discopy.monoidal import Ty
    >>> A, B = TypeVar("A"), TypeVar("B")
    >>> x, y = Ty("x"), Ty("y")
    >>> assert substitute(Tensor[A, B], {A: x, B: y}) == x @ y
    """
    if isinstance(annotation, TypeVar | TypeVarTuple | ParamSpec)\
            or annotation is Self:
        return scope.get(annotation, annotation)
    origin, args = get_origin(annotation), get_args(annotation)
    if origin is None or not args:
        return annotation
    args = tuple(substitute(arg, scope) for arg in args)
    return origin[args if len(args) > 1 else args[0]]


def unify(pattern, value, scope: dict) -> None:
    """
    Bind in the scope the variables of an object expression that a
    ``value`` determines: a variable is the value itself, and a tensor is
    split by the widths of its parts, a closed part as wide as it is, a
    variable of sort ``Atom`` one wire and an adjoint as wide as what it is
    the adjoint of, so that one variable of unknown width, however often it
    occurs, takes the rest. A closed expression must be the value, and any
    other is left for another premise to bind.

    Raises:
        AxiomError : When a closed expression is not the value.

    >>> from discopy.rigid import Ty
    >>> from discopy.abc import RigidCategory
    >>> A, B = TypeVar("A"), TypeVar("B")
    >>> scope = {B: Ty("z")}
    >>> unify(Tensor[A, B], Ty("x", "y", "z"), scope)
    >>> assert scope[A] == Ty("x", "y")
    >>> X = inspect.unwrap(RigidCategory.counit.function).__type_params__[0]
    >>> unify(Tensor[X, R[X]], Ty("x", "y") @ Ty("x", "y").r, scope)
    >>> assert scope[X] == Ty("x", "y")
    """
    def width(part) -> tuple:
        """ The width of a part, known or as the variable it is that of. """
        if not is_open(part):
            return len(part), None
        if get_origin(part) in (L, R):
            return width(get_args(part)[0])
        if isinstance(part, TypeVar):
            return (1, None) if get_origin(part.__bound__) is Atom\
                else (None, part)
        return None, None
    pattern = substitute(pattern, scope)
    if isinstance(pattern, TypeVar):
        scope[pattern] = value
    elif not is_open(pattern):
        if pattern != value:
            raise AxiomError(messages.DOES_NOT_UNIFY.format(pattern, value))
    elif get_origin(pattern) is Tensor:
        parts = get_args(pattern)
        widths = list(map(width, parts))
        unknown = {variable for size, variable in widths if size is None}
        if None in unknown or len(unknown) > 1:
            return
        known = sum(size for size, _ in widths if size is not None)
        count = sum(size is None for size, _ in widths)
        size, rest = divmod(len(value) - known, count or 1)
        if rest or size < 0 or not count and known != len(value):
            raise AxiomError(messages.DOES_NOT_UNIFY.format(pattern, value))
        start = 0
        for part, (width_, _) in zip(parts, widths):
            width_ = size if width_ is None else width_
            unify(part, value[start:start + width_], scope)
            start += width_


class Constructor:
    """
    A constructor of object expressions in a signature, e.g.
    ``Tensor[A, B]``: a type for a typechecker, an expression while a
    variable is left in it, see :func:`is_open`, and the object
    :meth:`form` builds once there is none. Subscripting a constructor is
    therefore not always a type: once every variable is substituted, see
    :func:`substitute`, ``Tensor[x, y]`` *is* the object ``x @ y``, which is
    how an annotation becomes the boundary a premise is drawn with.

    >>> from discopy.monoidal import Ty
    >>> A = TypeVar("A")
    >>> assert isinstance(Tensor[A, Ty("y")], GenericAlias)
    >>> assert Tensor[Ty("x"), Ty("y")] == Ty("x", "y")
    """
    def __class_getitem__(cls, args):
        args = args if isinstance(args, tuple) else (args, )
        if any(map(is_open, args)):
            return GenericAlias(cls, args)
        return cls.form(*args)

    @staticmethod
    def form(*args):
        """ The object the constructor builds from objects. """
        raise NotImplementedError


class Tensor[*Objects](Constructor):
    """
    The tensor of objects in a signature: ``Tensor[A, B]`` is a type for a
    typechecker and the object ``A @ B`` once the variables are sampled.

    >>> from discopy.monoidal import Ty
    >>> assert Tensor[Ty("x"), Ty("y")] == Ty("x", "y")
    """
    @staticmethod
    def form(*objects):
        return reduce(matmul, objects)


class Unit[Coarse, *Objects](Constructor):
    """
    The unit of a monoid of objects in a signature: ``Unit[C0]`` is the
    object ``C0()`` and ``Unit[C0, X]`` the unit of the colour of ``X``,
    ``X[:0]``, e.g. the codomain of a cup.

    >>> from discopy.monoidal import Ty, Wire, Colour
    >>> assert Unit[Ty] == Ty()
    >>> x = Ty(Wire("x", dom=Colour("a"), cod=Colour("b")))
    >>> assert Unit[Ty, x] == Ty.id(Colour("a")) != Ty()
    """
    @staticmethod
    def form(*args):
        ob, *objects = args
        return objects[0][:0] if objects else ob()


class L[Object](Constructor):
    """ The left adjoint of an object in a signature, ``x.l``. """
    @staticmethod
    def form(*args):
        obj, = args
        return obj.l


class R[Object](Constructor):
    """ The right adjoint of an object in a signature, ``x.r``. """
    @staticmethod
    def form(*args):
        obj, = args
        return obj.r


class Delay[Coarse, Object](Constructor):
    """
    The delay of an object by one time step in a signature, read off the
    delay of its identity in a category ``Coarse``, i.e.
    ``Coarse.id(M).delay().dom``, so that an object with no time step of
    its own, e.g. a natural number, is its own delay.

    >>> from discopy.feedback.monoidal import Ty, Diagram
    >>> assert Delay[Diagram, Ty("x")] == Ty("x").delay()
    """
    @staticmethod
    def form(*args):
        category, obj = args
        return category.id(obj).delay().dom


class Head[Object](Constructor):
    """
    The head of an object in a signature, ``x.head``, see
    :class:`~discopy.abc.DataflowCategory`.

    >>> from discopy.dataflow.symmetric import Ty
    >>> assert Head[Ty("x")] == Ty("x").head
    """
    @staticmethod
    def form(*args):
        obj, = args
        return obj.head


class Tail[Object](Constructor):
    """ The tail of an object in a signature, ``x.tail``. """
    @staticmethod
    def form(*args):
        obj, = args
        return obj.tail


class Times[Coarse, *Objects](Constructor):
    """
    The product of objects in a signature of a rig category ``Coarse``, read
    off the :meth:`~discopy.abc.RigCategory.otimes` of their identities, as
    :class:`Delay` reads an object off its identity.

    >>> from discopy.abc import Nat
    >>> from discopy.python.finset import Function
    >>> assert Times[Function, Nat(2), Nat(3)] == Nat(6)
    """
    @staticmethod
    def form(*args):
        category, *objects = args
        return category.id(objects[0]).otimes(
            *map(category.id, objects[1:])).dom


class Bang[Coarse, Object](Constructor):
    """
    The bang of an object in a signature, read off the bang of its identity
    in a category ``Coarse``, i.e. ``Coarse.id(M).bang().dom``, as
    :class:`Delay` reads the delay, so that a category whose bang is the
    identity reads each object as its own bang.

    >>> from discopy.linear.monoidal import Ty, Diagram
    >>> assert Bang[Diagram, Ty("x")] == Ty("x").bang()
    """
    @staticmethod
    def form(*args):
        category, obj = args
        return category.id(obj).bang().dom


class Reflexive[Coarse](Constructor):
    """
    The reflexive object of a :class:`~discopy.abc.GoISituation` ``Coarse`` in
    a signature, i.e. ``Coarse.reflexive()``.
    """
    @staticmethod
    def form(*args):
        category, = args
        return category.reflexive()


class Over[Base, Exponent](Constructor):
    """
    The exponential on the left in a signature, ``base << exponent``, called
    by its name :meth:`~discopy.abc.ResiduatedMonoid.over`: in a monoid
    with no exponential, ``<<`` is composition, see
    :class:`~discopy.abc.Monoid`.

    >>> from discopy.closed.monoidal import Ty
    >>> assert Over[Ty("x"), Ty("y")] == Ty("x") << Ty("y")
    >>> from discopy.monoidal import List
    >>> Over[List[int](1), List[int](2)]
    Traceback (most recent call last):
     ...
    AttributeError: 'List[int]' object has no attribute 'over'
    """
    @staticmethod
    def form(*args):
        base, exponent = args
        return base.over(exponent)


class Under[Exponent, Base](Constructor):
    """
    The exponential on the right in a signature, ``exponent >> base``,
    called by its name :meth:`~discopy.abc.ResiduatedMonoid.under`, as
    :class:`Over` is.

    >>> from discopy.closed.monoidal import Ty
    >>> assert Under[Ty("x"), Ty("y")] == Ty("x") >> Ty("y")
    """
    @staticmethod
    def form(*args):
        exponent, base = args
        return base.under(exponent)


class Repeat[Object, N](Constructor):
    """
    An object repeated a number of times in a signature, ``x ** n``.

    >>> from discopy.monoidal import Ty
    >>> assert Repeat[Ty("x"), 2] == Ty("x", "x")
    """
    @staticmethod
    def form(*args):
        obj, n = args
        return obj ** n


class Then[*Objects](Constructor):
    """
    The composite of objects in a signature, when the objects are themselves
    arrows, as the objects of a :class:`~discopy.abc.Precategory` are the
    cells one dimension down: ``Then[A, B]`` is the object ``A.then(B)``,
    which is ``A >> B`` but for the types of a closed category, where
    ``>>`` is the exponential.

    >>> from discopy.monoidal import Box, Ty
    >>> f, g = Box("f", Ty("x"), Ty("x")), Box("g", Ty("x"), Ty("x"))
    >>> assert Then[f, g] == f >> g
    """
    @staticmethod
    def form(*objects):
        return reduce(lambda left, right: left.then(right), objects)


def position(variable: TypeVar, category: type) -> int | None:
    """
    Which parameter of :meth:`~discopy.abc.Category.typeparams` a type
    parameter of a class above a category stands for.

    The answer is read off the class that defines ``typeparams``. A type
    parameter of a subclass gets there through the generic bases: e.g. a
    ``Monoid[C1]`` is a ``ColouredMonoid[NoneType, C1]``, which is a
    ``Category[NoneType, C1]``, so the ``C1`` of a monoid is the second
    parameter of a category. :obj:`None` when the bases lose the parameter
    before they reach that class.

    >>> from discopy.abc import Category, Monoid
    >>> assert position(Monoid.__type_params__[0], Monoid) == 1
    >>> assert position(Category.__type_params__[0], Category) == 0
    """
    owner = next((
        klass for klass in category.__mro__
        if variable in getattr(klass, "__type_params__", ())), None)
    while owner is not None and "typeparams" not in vars(owner):
        base = next((
            base for base in vars(owner).get("__orig_bases__", ())
            if variable in get_args(base)
            and getattr(get_origin(base), "__type_params__", ())), None)
        if base is None:
            return None
        owner, variable = get_origin(base), get_origin(base).__type_params__[
            get_args(base).index(variable)]
    return None if owner is None else owner.__type_params__.index(variable)


def inhabits(value, kind) -> bool:
    """
    Whether a value has an evaluated type of a sequent: a morphism of
    ``Hom[C, dom, cod]`` has that boundary, compared by the
    :meth:`~discopy.abc.Category.ob_equation` of ``C``, the value of
    ``Var[T, x]`` is ``x``, an equation of ``Equation[T]`` has terms of
    type ``T``, as an inequation of ``Inequation[T]`` does, a tuple of
    ``tuple[T, ...]`` has its elements of these types and ``type[T]`` is a
    subclass of ``T``.

    >>> from discopy.monoidal import Ty, Box, Diagram
    >>> x, y = Ty("x"), Ty("y")
    >>> f = Box("f", x, y)
    >>> assert inhabits(f, Hom[Diagram, x, y])
    >>> assert not inhabits(f, Hom[Diagram, y, x])
    >>> assert inhabits(Equation(f, f), Equation[Hom[Diagram, x, y]])
    >>> assert inhabits(Equation(1, 2), Inequation[int])
    >>> assert not inhabits(Inequation(1, 2), Equation[int])
    """
    origin, args = get_origin(kind), get_args(kind)
    if origin is Hom:
        return isinstance(value, args[0])\
            and bool(args[0].ob_equation(value.dom, args[1]))\
            and bool(args[0].ob_equation(value.cod, args[2]))
    if origin is Var:
        return value == args[1]
    if isinstance(origin, type) and issubclass(origin, Inequation):
        return isinstance(value, origin) and all(
            inhabits(term, args[0]) for term in value.terms)
    if origin is tuple:
        if not isinstance(value, tuple):
            return False
        if len(args) == 2 and args[1] is Ellipsis:
            return all(inhabits(item, args[0]) for item in value)
        return len(value) == len(args) and all(map(inhabits, value, args))
    if origin is type:
        return isinstance(value, type) and issubclass(value, args[0])
    return isinstance(value, kind)


@dataclass
class Declaration[**P, T]:
    """
    A declaration of a category, stated once on an abstract base class and
    inherited by every category below it: an :class:`Axiom`, a :class:`Rule`
    or a :class:`Factory`.

    The category is the class the declaration is bound to, e.g.
    :class:`~discopy.cat.Arrow` for those of :class:`~discopy.abc.Category`.
    Its function is a classmethod of it, implicitly: its first parameter is
    the category and the others are its arguments, sampled in order. Its
    signature is a sequent: each type parameter is a variable of the sort
    its bound states, ``A: Obj[C0]`` an object, ``X: Atom[C0]`` an atomic
    one and ``N: Nat`` a number, see :class:`~discopy.abc.Nat`, each
    parameter a premise, ``f: Hom[C1, A, B]`` a morphism from ``A`` to
    ``B``, ``x: Var[C0, X]`` the value of an
    object expression and :data:`typing.Self` a term, and the return
    annotation the type of its output, see :meth:`output`. Object
    expressions are built by :class:`Tensor`, :class:`Unit`, :class:`L`,
    :class:`R`, :class:`Delay`, :class:`Bang`, :class:`Over`, :class:`Under`
    and :class:`Repeat`, which stay expressions until the variables are
    substituted, see :func:`substitute`. The type parameters of the class
    stating it stand for what :meth:`~discopy.abc.Category.typeparams` says,
    see :func:`position`, and the annotations are read as objects, see
    :meth:`annotations`, so that a module stating a law may use ``from
    __future__ import annotations``.

    Parameters:
        function : The function the declaration states, from the category and
            its arguments.
        category : The class the declaration is bound to, :obj:`None` until
            :meth:`bind` or the attribute access on a class binds it.
        name : The attribute the declaration is stored under, the name of the
            function by default.
        params : The parameters passed to the strategy of every morphism the
            declaration quantifies over, see :meth:`Axiom.weaken`.
        broken : Whether the declaration is declared broken by
            :meth:`failing`.
        applicable : Whether the structure applies at all, ``False`` once
            declared :meth:`inapplicable`.
        proof : The proof of a law declared :meth:`Axiom.admissible`, from
            the category and the arguments of the law to a rewrite.
    """

    function: Callable[Concatenate[Any, P], T]
    _: KW_ONLY
    category: type = None  # ty: ignore[invalid-assignment]
    name: str = None  # ty: ignore[invalid-assignment]
    params: dict[str, Any] = None  # ty: ignore[invalid-assignment]
    broken: bool = False
    applicable: bool = True
    proof: Callable[Concatenate[Any, P], Any] | None = None

    def __post_init__(self):
        if isinstance(self, classmethod):
            classmethod.__init__(self, self.function)
        self.name = self.name or self.function.__name__
        self.params = dict(self.params or {})
        self.__doc__ = self.function.__doc__

    def failing(self, reason: str) -> Self:
        """
        The same declaration declared broken: calling it returns what it
        evaluates to on the arguments when that is an :class:`Inequation`
        which holds on them, or :obj:`NotImplemented`, and otherwise raises
        an :class:`AxiomFailure` with the reason as message and what it
        evaluates to, e.g. an inequation of terms with no order, or the
        error raised when the implementation refuses to build it, e.g.
        ``braid_sliding =
        BraidedCategory.braid_sliding.failing("A free braid is a box.")``.
        A broken rule, which concludes a term rather than an equation,
        always raises.
        """
        @wraps(self.function)
        def equation(*args, **kwargs):
            try:
                evaluated = self.function(*args, **kwargs)
            except Exception as error:
                raise AxiomFailure(reason, error) from error
            try:
                holds = evaluated is NotImplemented\
                    or isinstance(evaluated, Inequation) and bool(evaluated)
            except TypeError:
                holds = False
            if holds:
                return evaluated
            raise AxiomFailure(reason, evaluated)
        equation.__doc__ = reason
        return replace(self, function=equation, broken=True)

    def weaken(self, **params) -> Self:
        """
        The same declaration quantified over the morphisms the strategy of
        the category generates with the given parameters, e.g. the rigid
        diagrams of the underlying monoidal category
        ``RigidCategory.dagger_involution.weaken(within=MonoidalCategory)``,
        see :meth:`~discopy.cat.Arrow.search`, or a rule that is partial
        over the premises it is defined on, e.g. the head of a stream with
        no memory. Assigned to its own attribute beside a ``.failing``
        declaration, it shows the matrix one expected failure and one green
        cell instead of one blanket expected failure.

        >>> from discopy.stream import Stream, Ty
        >>> assert Stream.heading.params == {"mem": Ty()}
        >>> assert not Stream.tailing.params
        """
        return replace(self, params=dict(self.params, **params))

    def inapplicable(self, reason: str) -> Self:
        """
        The same declaration declared not to apply to the category: it
        takes no argument and returns :obj:`NotImplemented`, with the reason
        as its documentation, e.g. ``trace_vanishing =
        TracedCategory.trace_vanishing.inapplicable("No trace.")``.
        """
        def law(_category):
            return NotImplemented
        law.__doc__ = reason
        return replace(
            self, function=law, params={}, broken=False, applicable=False)

    def __repr__(self):
        """
        A bound declaration is the attribute of its category, e.g.
        ``cat.Arrow.unitality``; an unbound one wraps a function and has no
        transparent representation.
        """
        if self.category is None:
            return f"{type(self).__name__}({self.name})"
        return f"{factory_name(self.category)}.{self.name}"

    def __hash__(self):
        """
        The hash of the name and the category's key, the same in every
        interpreter: the function is compared but not hashed, and the
        category is hashed by its :func:`factory_key`, the hash of a function
        or of a class being its address, see #506.
        """
        category = None if self.category is None\
            else factory_key(self.category)
        return hash((category, self.name))

    def bind(self, category: type[T]) -> Self:
        """ Bind the declaration to a concrete category. """
        return replace(self, category=category)

    def __get__(self, instance, owner: type[T]) -> Self:
        return self.bind(owner)

    @property
    def parameters(self) -> tuple[inspect.Parameter, ...]:
        """
        The parameters whose arguments are generated: all but the first,
        which is the category, those with a default and the keywords it
        collects, e.g. the label of a bubble.
        """
        return tuple(
            parameter for parameter in tuple(
                inspect.signature(self.function).parameters.values())[1:]
            if parameter.default is inspect.Parameter.empty
            and parameter.kind is not parameter.VAR_KEYWORD)

    def annotations(self) -> Mapping[str, Any]:
        """
        The annotations of the function read as objects, where ``from
        __future__ import annotations`` leaves strings: each is evaluated in
        the module of the function, with the type parameters of the class
        stating it and then those of the function itself in scope. They are
        evaluated once for each function and class, see :meth:`evaluate`: a
        functor reads them for every box that concludes a rule.
        """
        return self.evaluate(inspect.unwrap(self.function), self.category)

    @staticmethod
    @cache
    def evaluate(function: Callable, category: type | None = None
                 ) -> Mapping[str, Any]:
        """
        The annotations of a ``function`` stated by a class above a
        ``category``, see :meth:`annotations`, read-only since every
        declaration of the function shares them.

        >>> from discopy.cat import Arrow
        >>> cut = Arrow.cut
        >>> kinds = Declaration.evaluate(cut.function, Arrow)
        >>> assert kinds is cut.annotations() and list(kinds) == [
        ...     "f", "g", "return"]
        """
        owner = next((
            klass for klass in (category or object).__mro__
            if (klass.__module__, f"{klass.__qualname__}.{function.__name__}")
            == (function.__module__, function.__qualname__)), None)
        names = {
            parameter.__name__: parameter for parameter in (
                getattr(owner, "__type_params__", ())
                + function.__type_params__)}
        return MappingProxyType({
            name: eval(annotation, function.__globals__, names)
            if isinstance(annotation, str) else annotation
            for name, annotation in function.__annotations__.items()})

    def scope(self, variable: Callable, given: dict | None = None) -> dict:
        """
        The values of the variables of a signature: the category for
        :data:`typing.Self`, what each type parameter of a class above it
        stands for, see :func:`position`, and then ``variable(name, sort)``
        for each type parameter of the declaration not ``given`` by name,
        the sort being its bound.
        """
        if self.category is None:
            raise TypeError(f"{self.name} is not bound to a class.")
        given, category = given or {}, self.category
        scope: dict[Any, Any] = {Self: category}
        for klass in category.__mro__:
            for parameter in getattr(klass, "__type_params__", ()):
                index = position(parameter, category)
                if index is not None:
                    scope[parameter] = category.typeparams()[index]
        for parameter in inspect.unwrap(self.function).__type_params__:
            name = parameter.__name__
            scope[parameter] = given[name] if name in given\
                else variable(name, substitute(parameter.__bound__, scope))
        return scope

    def instantiate(self, scope: dict, value: Callable) -> dict:
        """
        The arguments of the bound declaration: ``value(name, kind)`` for each
        of its :attr:`parameters`, their annotation substituted in the scope.
        """
        annotations = self.annotations()
        return {
            parameter.name: value(
                parameter.name, substitute(annotations[parameter.name], scope))
            for parameter in self.parameters}

    def output(self, scope: dict):
        """
        The type of the output of the declaration, its return annotation
        substituted in the scope its arguments were sampled in, which the
        output :func:`inhabits`.
        """
        return substitute(self.annotations()["return"], scope)

    def sequents(
            self, given: dict | None = None, **params
    ) -> st.SearchStrategy[tuple]:
        """
        Generate the scope and the arguments of the bound declaration: a
        variable of sort ``Obj`` from the strategy of the objects
        :meth:`~discopy.abc.Category.typeparams` names, :obj:`None` for the
        single object of a monoid, of sort ``Atom`` from their
        ``generator_strategy`` and of a testable sort, e.g. ``N: Nat``, from
        its own strategy, see :meth:`~discopy.abc.Nat.strategy`, then a premise
        ``Hom[C1, A, B]`` from the strategy of the category with its boundary
        and ``params``, a premise ``Var[T, x]`` the value ``x``, a premise
        ``Perm[N]`` a permutation, ``Objs[C0, N]`` that many atomic objects,
        a testable shape of ``Self``, e.g. ``Related[Self]``, from its own
        strategy over the category with ``params``, and :data:`typing.Self`
        a term, from the strategy of the category with ``params`` too.
        """
        from hypothesis import strategies as st

        @st.composite
        def sequents(draw):
            def variable(name, sort):
                if isinstance(sort, type) and issubclass(sort, Testable):
                    return draw(sort.strategy(), label=name)
                ob = self.category.typeparams()[0]
                if ob is NoneType:
                    return None
                return draw(ob.generator_strategy() if get_origin(sort) is Atom
                            else ob.strategy(), label=name)

            def value(name, kind):
                if get_origin(kind) is Var:
                    return get_args(kind)[1]
                if get_origin(kind) is Perm:
                    n, = get_args(kind)
                    strategy = st.permutations(range(n)).map(tuple)
                elif get_origin(kind) is Objs:
                    n = index(get_args(kind)[1])
                    strategy = st.lists(
                        self.category.ob.generator_strategy(),
                        min_size=n, max_size=n).map(tuple)
                elif get_origin(kind) is Hom:
                    _, dom, cod = get_args(kind)
                    strategy = self.category.strategy(
                        dom=dom, cod=cod, **params)
                elif isinstance(kind, type) and issubclass(kind, Testable)\
                        and getattr(kind, "category", None) is Self:
                    strategy = kind.__origin__[self.category].strategy(
                        **params)
                else:
                    strategy = self.category.strategy(**params)
                return draw(strategy, label=name)

            scope = self.scope(variable, given)
            return scope, self.instantiate(scope, value)

        return sequents()

    def arguments(
            self, given: dict | None = None, **params
    ) -> st.SearchStrategy[dict]:
        """ Generate the arguments of the bound declaration, see
        :meth:`sequents`. """
        return self.sequents(given, **params).map(lambda sequent: sequent[1])

    def __call__(self, *args: P.args, **kwargs: P.kwargs) -> T:
        if self.category is None:
            raise TypeError(f"{self.name} is not bound to a class.")
        return self.function(self.category, *args, **kwargs)


@dataclass(repr=False)
class Axiom[**P, T](Declaration[P, T], classmethod):
    """
    An axiom of a category: a :class:`Declaration` whose function states a
    law, from the category and its arguments to an :class:`Equation`, or to
    :obj:`NotImplemented` when the structure does not apply.

    Calling a bound axiom returns its own verdict: :obj:`NotImplemented`
    when the structure does not apply to the category, and the equation
    itself otherwise; a law declared broken raises an
    :class:`AxiomFailure` carrying that equation instead of returning it
    when it is false.

    A law is broken when *some* argument is a counterexample, not every one,
    so :attr:`broken` is declared by :meth:`failing` before any argument is
    generated — the property matrix marks such an axiom as an expected
    failure and lets the search find the counterexample, so that a law
    which holds after all passes unexpectedly.
    """

    __hash__ = Declaration.__hash__

    def modulo(self, up_to) -> Axiom[P, T]:
        """
        The same law with its equation compared up to a function, so that a
        category weakens an inherited axiom in one statement, e.g.
        ``Diagram.yanking = BalancedTracedCategory.yanking.modulo(
        Diagram.to_hypergraph)`` in :mod:`~discopy.feedback.symmetric`.
        """
        @wraps(self.function)
        def equation(*args, **kwargs):
            return self.function(*args, **kwargs).modulo(up_to)
        return replace(self, function=equation)

    def extensionally(self, max_size=3) -> Axiom[P, T]:
        """
        The same law with its equation compared by the graph of each term,
        ``category.graph(term, sample)``, as :meth:`modulo` compares up to a
        function, where a function among the arguments of a term is a
        morphism of the category: ``sample(dom, cod)`` is a few morphisms
        from ``dom`` to ``cod`` drawn from the strategy of the category,
        the same for every term of the equation, so that its sides are
        called on the same functions. Drawn in a run of Hypothesis, e.g. a
        cell of the property matrix or :meth:`falsify`, they shrink with
        the other arguments; outside of one, the sample is the smallest the
        strategy finds, the same every time.

        Parameters:
            max_size : The number of morphisms ``sample`` draws at most.

        >>> from discopy.python import Function, Ty, exp
        >>> eta = Function.currying_eta_left
        >>> X = Ty(bool)
        >>> assert eta(X, X)
        >>> assert exp(X, X) == eta(X, X).terms[0].dom
        """
        @wraps(self.function)
        def equation(category, *args, **kwargs):
            samples = {}

            def sample(dom, cod):
                if (dom, cod) not in samples:
                    samples[dom, cod] = draw_morphisms(
                        category, dom, cod, max_size)
                return samples[dom, cod]
            return self.function(category, *args, **kwargs).modulo(
                lambda term: category.graph(term, sample))
        return replace(self, function=equation)

    def strategy(self) -> st.SearchStrategy[dict]:
        """
        Generate the arguments of the bound axiom, with the parameters
        :meth:`weaken` declared, see :meth:`Declaration.arguments`.
        """
        return self.arguments(**self.params)

    def to_lean(self, context: dict | None = None) -> str:
        """
        The Lean statement of the law, bound to a category: that its
        definition in ``DisCoLean/ABC.lean`` is the statement compiled from
        it, proved by ``Iff.rfl``, see :func:`~discopy.lean.to_lean`.

        Parameters:
            context : The objects already declared, by identifier.

        >>> from discopy.cat import Arrow
        >>> print(Arrow.unitality.to_lean({Arrow: "C"}))
        ... # doctest: +NORMALIZE_WHITESPACE
        (Iff.rfl : C.unitality ↔ ∀ (A B : Ob) (f : Hom), C.dom f = A →
        C.cod f = B → C.comp (C.id (C.dom f)) f = f ∧
        f = C.comp f (C.id (C.cod f)))
        """
        # pylint: disable-next=import-outside-toplevel  # it imports this
        from discopy.lean import to_lean
        return to_lean(self, context)

    def instance(self, *args, **kwargs):
        """
        The instance of the law at the arguments, whether or not the
        category satisfies it: the equation of the function it was declared
        with, before :meth:`failing` or :meth:`modulo` wrapped it, built by
        the factory ``Equation`` of the category, or ``Inequation`` when it is
        not an :class:`Equation`, a rewrite step from its first term to its
        last, see :class:`~discopy.rewrite.Inequation`.

        >>> from discopy.monoidal import Box, Diagram, Ty
        >>> X = Ty("X")
        >>> f, g, I = Box("f", X, X), Box("g", X, X), Diagram.id(X)
        >>> step = Diagram.interchanging.instance(I, g, f, I)
        >>> print(step.name, "|", step.dom, "|", step.cod)
        interchanging | X @ g >> f @ X | f @ X >> X @ g
        """
        if self.category is None:
            raise TypeError(f"{self.name} is not bound to a class.")
        equation = inspect.unwrap(self.function)(
            self.category, *args, **kwargs)
        if equation is NotImplemented:
            raise TypeError(f"{self} does not apply, so has no instance.")
        factory = self.category.Equation if isinstance(equation, Equation)\
            else self.category.Inequation
        result = factory(*equation.terms, name=self.name)
        if equation.up_to is not None:
            result.up_to = equation.up_to
        return result

    def admissible(self, proof: Callable[Concatenate[Any, P], Any]) -> Self:
        """
        The same law with a ``proof`` of it from other laws: a function from
        the category and the arguments of the law to a rewrite of instances
        of those laws, see :meth:`instance`, from the first term of its
        equation to the last, which :meth:`derivation` relates to the law.
        A category below the one stating the law declares it admissible
        there, e.g. the laws of a premonoidal category in a monoidal one, by
        decorating the proof:

        .. code-block:: python

            class MonoidalCategory(Precategory):
                @Precategory.left_whiskering.admissible
                def left_whiskering(cls, x, f, g):
                    ...

        >>> from discopy.monoidal import Diagram
        >>> assert Diagram.tensor_whiskering.proof is not None
        >>> assert Diagram.interchanging.proof is None
        """
        return replace(self, proof=proof)

    def derivation(self, *args, **kwargs):
        """
        The 3-cell from the instance of an admissible law at the arguments to
        its proof, see :meth:`admissible`, an equation of the rewrites of the
        category named after the law, which raises unless the proof goes
        from the first term of the law to its last.

        >>> from discopy.monoidal import Box, Diagram, Ty
        >>> x, y = Ty("x"), Ty("y")
        >>> f, g = Box("f", x, y), Box("g", y, x)
        >>> cell = Diagram.tensor_whiskering.derivation(f, g)
        >>> step, proof = cell.terms
        >>> print(proof.dom, "|", proof.cod)
        f @ y >> y @ g | f @ y >> y @ g
        >>> print(*proof.captions, sep=", ")
        unitality, unitality, interchanging
        """
        if self.proof is None:
            raise TypeError(f"{self} is not admissible.")
        return self.category.Rewrite.Equation(
            self.instance(*args, **kwargs),
            self.proof(self.category, *args, **kwargs), name=self.name)

    def canonical(self) -> Equation:
        """
        The law as a schema: its equation with an object named after each
        type parameter, a ``Box`` named after each morphism, cast
        into the category when it is a generator rather than a term, e.g.
        the wire of a type, and two for each number, the equation a law
        declared broken raises included, and ``NotImplemented`` for a law
        that assumes its instance away, e.g. :meth:`str_transparency`, whose
        box and objects share the name of their variable. A category whose
        objects take no name, e.g. the shapes of a network, has none and
        raises ``TypeError``.

        The equation is named after the law, the generating 2-cell it states:

        >>> from discopy.cat import Arrow
        >>> print(Arrow.associativity.canonical())
        Equation(f >> g >> h, f >> g >> h, name='associativity')
        """
        try:
            self.category.ob("A")
        except TypeError as error:
            raise TypeError(f"{self} has no canonical instance: the objects "
                            f"of {self.category} take no name.") from error

        def value(name, kind):
            if get_origin(kind) is Var:
                return get_args(kind)[1]
            if get_origin(kind) is Perm:
                return tuple(reversed(range(get_args(kind)[0])))
            if get_origin(kind) is Objs:
                return tuple(self.category.ob(f"{name}{i}")
                             for i in range(get_args(kind)[1]))
            dom, cod = get_args(kind)[1:] if get_origin(kind) is Hom\
                else (self.category.ob(name), ) * 2
            box = self.category.Box(name, dom=dom, cod=cod)
            return box if isinstance(box, self.category)\
                else self.category.cast(box)

        scope = self.scope(lambda name, sort: getattr(
            sort, "canonical", None) or self.category.ob(name))
        arguments = self.instantiate(scope, value)
        # pylint: disable-next=import-outside-toplevel  # off the package
        from hypothesis.errors import UnsatisfiedAssumption
        try:
            equation = self(**arguments)
        except AxiomFailure as failure:
            equation = failure.equation
        except UnsatisfiedAssumption:
            return NotImplemented
        if isinstance(equation, Inequation) and equation.name is None:
            equation = copy(equation)
            equation.name = self.name
        return equation  # ty: ignore[invalid-return-type]

    def draw(self, **params):
        """
        Draw the :meth:`canonical` equation of the law, the parameters those
        of :meth:`~discopy.monoidal.Equation.draw`.

        >>> from discopy import rigid
        >>> rigid.Diagram.snaking.draw(
        ...     doctest="docs/_static/rigid/snake-equations-law.svg")

        .. image:: /_static/rigid/snake-equations-law.svg
            :align: center
        """
        equation = self.canonical()
        if equation is NotImplemented:
            raise TypeError(f"{self} does not apply, so has nothing to draw.")
        draw = getattr(equation, "draw", None)
        if draw is None:
            raise TypeError(f"{self} is not an equation of diagrams.")
        return draw(**params)

    def falsify(self, **params) -> dict:
        """
        Search for a shrunk counterexample to the bound axiom: arguments for
        which the verdict fails — the equation is false, or the
        implementation refuses to build its terms — raising
        :class:`hypothesis.errors.NoSuchExample` when no counterexample is
        found. Keyword arguments are passed to :func:`hypothesis.find`.

        >>> from hypothesis import settings
        >>> from discopy.cat import Arrow
        >>> Arrow.associativity.falsify(
        ...     settings=settings(max_examples=10))  # doctest: +ELLIPSIS
        Traceback (most recent call last):
         ...
        hypothesis.errors.NoSuchExample: No examples found of condition ...
        """
        from hypothesis import errors, find

        def refutes(arguments):
            try:
                verdict = self(**arguments)
            except errors.UnsatisfiedAssumption:
                raise
            except Exception:  # pylint: disable=broad-exception-caught
                return True
            return verdict is not NotImplemented and not verdict

        return find(self.strategy(), refutes, **params)


@dataclass(repr=False)
class Rule[**P, T](Declaration[P, T], classmethod):
    """
    An inference rule of a category: a :class:`Declaration` whose function
    concludes a morphism from its premises, the objects and morphisms it
    quantifies over, forwarding to the method that implements the operation,
    e.g. the cut ``def cut[A: Obj[C0], B: Obj[C0], C: Obj[C0]](cls, f:
    Hom[C1, A, B], g: Hom[C1, B, C]) -> Hom[C1, A, C]`` composes. Its return
    annotation ``Hom[C1, dom, cod]`` is the
    boundary of its conclusion, read by :meth:`strategy`, and never
    evaluated.

    >>> from discopy.cat import Arrow, Ob, Box
    >>> sorted(Arrow.rules)
    ['ax', 'bubbling', 'cut', 'daggering']
    >>> f, g = Box("f", Ob("x"), Ob("y")), Box("g", Ob("y"), Ob("z"))
    >>> assert Arrow.cut(f, g) == f >> g
    """

    __hash__ = Declaration.__hash__

    @cached_property
    def conclusion(self) -> tuple[str | None, ...]:
        """
        The type parameter each side of the conclusion is, or :obj:`None`
        for a side that is not a variable.

        >>> from discopy.abc import MonoidalCategory
        >>> MonoidalCategory.cut.conclusion
        ('A', 'C')
        >>> MonoidalCategory.mix.conclusion
        (None, None)
        """
        function = inspect.unwrap(self.function)
        sides = get_args(self.annotations()["return"])[1:]
        return tuple(
            side.__name__ if side in function.__type_params__ else None
            for side in sides)

    @cached_property
    def level(self) -> type:
        """
        The abstract base class declaring the rule, which a category must
        subclass for a functor to send a generator to the rule in it, e.g.
        :class:`~discopy.abc.BraidedCategory` for the braiding.

        >>> from discopy.braided import Diagram
        >>> from discopy.abc import BraidedCategory
        >>> assert Diagram.atomic_braid.level is BraidedCategory
        """
        return next(klass for klass in reversed(self.category.__mro__)
                    if isinstance(vars(klass).get(self.name), Rule))

    @cached_property
    def operation(self) -> str | None:
        """
        The method of the category the rule calls first, which a codomain
        needs for a functor to send a generator to the rule there, see
        :class:`Generator`, or :obj:`None` when the rule calls none.

        >>> from discopy.abc import BraidedCategory, RigidCategory
        >>> BraidedCategory.atomic_braid.operation
        'braid'
        >>> RigidCategory.counit.operation
        'cups'
        """
        function = inspect.unwrap(self.function)
        tree = ast.parse(textwrap.dedent(inspect.getsource(function)))
        first = next(iter(tree.body[0].args.args), None)
        calls = sorted((
            node for node in ast.walk(tree) if isinstance(node, ast.Call)
            and isinstance(node.func, ast.Attribute)
            and isinstance(node.func.value, ast.Name)
            and first is not None and node.func.value.id == first.arg),
            key=lambda node: (node.lineno, node.col_offset))
        return calls[0].func.attr if calls else None

    @cached_property
    def is_recursive(self) -> bool:
        """
        Whether the rule has a morphism among its premises, i.e. a parameter
        annotated with ``Hom``.
        """
        annotations = self.annotations()
        return any(
            get_origin(annotations[parameter.name]) is Hom
            for parameter in self.parameters)

    def given(self, dom=None, cod=None) -> dict:
        """
        The variables a goal from ``dom`` to ``cod`` binds: each side of the
        conclusion that is a variable takes the side of the goal, unless the
        variable is an :class:`Atom` and the side is not.

        >>> from discopy.abc import Category
        >>> from discopy.cat import Ob
        >>> Category.cut.given(Ob("x"), Ob("y"))
        {'A': cat.Ob('x'), 'C': cat.Ob('y')}
        """
        variables = {
            variable.__name__: variable
            for variable in inspect.unwrap(self.function).__type_params__}
        return {
            name: side for name, side in zip(self.conclusion, (dom, cod))
            if name is not None and side is not None
            and (get_origin(variables[name].__bound__) is not Atom
                 or side.is_atomic)}

    def strategy(
            self, dom=None, cod=None, **params) -> "st.SearchStrategy[dict]":
        """
        Generate the premises of the rule for a conclusion from ``dom`` to
        ``cod``, see :meth:`Declaration.arguments`, the variables it binds
        :meth:`given` and the others sampled. The conclusion need not meet the
        goal on a side that is not a variable.
        """
        return self.arguments(self.given(dom, cod), **params)

    def fold(self, functor: Callable, premises: dict):
        """
        The rule of the codomain of a ``functor`` on the image of the
        ``premises``, each mapped by its sort in the sequent: an object
        ``Var[C0, X]``, a morphism ``Hom[C1, A, B]`` and each of the objects
        ``Objs[C0, N]`` or of the morphisms ``Homs[C1]`` by the functor, a
        number ``Var[int, N]``, a permutation ``Perm[N]`` or a keyword the
        rule collects, e.g. the label of a bubble, by nothing. A functor is
        the map that sends
        the conclusion of every rule of its domain to this, see
        :class:`Preservation`.

        >>> from discopy.braided import Ty, Diagram, Functor
        >>> x, y, z = map(Ty, "xyz")
        >>> F = Functor({x: y @ z, y: x}, {})
        >>> rule, premises = Diagram.atomic_braid, {"x": x, "y": y}
        >>> assert rule.fold(F, premises) == Diagram.braid(y @ z, x)
        """
        annotations = self.annotations()

        def image(name, value):
            sort = get_origin(annotations.get(name))
            if sort in (Objs, Homs):
                return tuple(map(functor, value))
            return functor(value) if sort is Hom or sort is Var\
                and self.takes_object(name) else value
        return getattr(functor.cod, self.name)(**{
            name: image(name, value) for name, value in premises.items()})

    def boundary(self, **premises) -> tuple:
        """
        The domain and codomain of the conclusion of the rule on some
        ``premises``, its sequent read in the scope they bind, see
        :func:`unify`: an object ``Var[C0, X]`` binds ``X``, a number
        ``Var[int, N]`` binds ``N`` and a morphism ``Hom[C1, A, B]`` binds the
        variables of ``A`` and ``B`` its boundary determines. A
        :class:`~discopy.testable.Generator` builds its boxes on it, so that
        the boundary of a box is stated once, by its rule.

        Raises:
            AxiomError : When the premises do not meet the sequent, e.g. a
                morphism whose boundary is not of the shape the rule asks.
            ValueError : When a variable of sort ``Atom`` is not atomic.

        >>> from discopy.braided import Ty, Diagram
        >>> x, y = Ty("x"), Ty("y", "z")
        >>> Diagram.atomic_braid.boundary(x=x, y=x)
        (braided.Ty(monoidal.Wire('x'), monoidal.Wire('x')), \
braided.Ty(monoidal.Wire('x'), monoidal.Wire('x')))
        >>> Diagram.atomic_braid.boundary(x=x, y=y)
        Traceback (most recent call last):
        ...
        ValueError: Expected braided.Ty of length 1, got length 2 instead.
        """
        annotations, scope = self.annotations(), self.constants()
        variables = inspect.unwrap(self.function).__type_params__
        for name in sorted(premises, key=lambda name: get_origin(
                annotations[name]) is Hom):
            kind, value = annotations[name], premises[name]
            if get_origin(kind) is Var:
                unify(get_args(kind)[1], value, scope)
            elif get_origin(kind) is Hom:
                unify(get_args(kind)[1], value.dom, scope)
                unify(get_args(kind)[2], value.cod, scope)
        for variable in variables:
            if get_origin(variable.__bound__) is Atom and variable in scope\
                    and hasattr(scope[variable], "is_atomic"):
                assert_isatomic(scope[variable])
        return get_args(substitute(annotations["return"], scope))[1:]

    def constants(self) -> dict:
        """ The scope of the sequent before a premise binds a variable. """
        variables = inspect.unwrap(self.function).__type_params__
        return {key: value for key, value in self.scope(
            lambda *_: None).items() if key not in variables}

    def match(self, dom, cod, is_dagger=False) -> dict:
        """
        The premises, by name, that the boundary of a conclusion, or of its
        dagger, determines, the converse of :meth:`boundary`: its domain
        then its codomain, unless :obj:`None`, is unified with its side of
        the sequent, see :func:`unify`, a side that does not unify binding
        nothing.

        >>> from discopy.rigid import Ty, Diagram
        >>> x = Ty("x", "y")
        >>> assert Diagram.unit.match(None, x @ x.l) == {"x": x}
        >>> assert Diagram.counit.match(x @ x.r, None) == {"x": x}
        >>> from discopy import braided
        >>> y = braided.Ty("x", "y")
        >>> braid = braided.Diagram.atomic_braid
        >>> assert braid.match(y, y[::-1], True)["x"] == braided.Ty("y")
        """
        annotations, scope = self.annotations(), self.constants()
        patterns = get_args(annotations["return"])[1:]
        for pattern, value in zip(patterns[::-1] if is_dagger else patterns, (
                dom, cod)):
            try:
                unify(pattern, value, scope) if value is not None else None
            except AxiomError:
                continue
        return {
            name: scope[get_args(kind)[1]]
            for name, kind in annotations.items() if name != "return"
            and self.takes_object(name) and get_args(kind)[1] in scope}

    def takes_object(self, name: str) -> bool:
        """
        Whether the premise of that ``name`` is an object, ``Var[C0, X]``,
        rather than a number, ``Var[int, N]``, or anything else.

        >>> from discopy.abc import HypergraphCategory
        >>> spider = HypergraphCategory.spider
        >>> assert spider.takes_object("x") and not spider.takes_object("m")
        """
        kind = self.annotations()[name]
        return get_origin(kind) is Var\
            and isinstance(get_args(kind)[0], TypeVar)


@dataclass(repr=False)
class Preservation[**P, T](Axiom[P, T]):
    """
    The law that the functors of a category preserve a rule of their domain:
    the image of its conclusion is its conclusion in the codomain on the
    image of its premises, see :meth:`Rule.fold`, an equation of the
    codomain, see :meth:`~discopy.abc.Category.Equation`. The class of
    functors of a level states one for each rule of the level, see
    :class:`~discopy.cat.Functor`: together they say that a functor is a
    homomorphism of the models of the rules, which determines it on a free
    category.

    Its arguments are a functor, from the strategy of its category, and the
    premises of the rule in the domain of that functor. It does not apply
    where the domain does not have the rule, or breaks it.

    Parameters:
        rule : The name of the rule preserved.

    Example
    -------
    >>> from discopy.braided import Ty, Diagram, Functor
    >>> x, y = map(Ty, "xy")
    >>> F = Functor({x: y, y: x @ x}, {})
    >>> assert Functor.preserves_atomic_braid(F, x=x, y=y)
    """
    rule: str = None  # ty: ignore[invalid-assignment]

    __hash__ = Declaration.__hash__

    @classmethod
    def of(cls, rule: str) -> Self:
        """
        The law that functors preserve the ``rule`` of that name.

        >>> Preservation.of("cut")
        Preservation(preserves_cut)
        """
        def law(_category, functor, **premises):
            preserved = getattr(functor.dom, rule)
            return functor.cod.Equation(
                functor(preserved(**premises)),
                preserved.fold(functor, premises))
        law.__name__ = f"preserves_{rule}"
        law.__doc__ = f"A functor preserves the rule ``{rule}``."
        return cls(law, rule=rule)

    def bind(self, category: type[T]) -> Self:
        preserved = getattr(category.dom, self.rule, None)
        applicable = self.applicable and isinstance(preserved, Rule)\
            and preserved.applicable and not preserved.broken
        return replace(self, category=category, applicable=applicable)

    def sequents(
            self, given: dict | None = None, **params
    ) -> st.SearchStrategy[tuple]:
        """
        Generate a functor of the category and the premises of the rule in
        its domain, see :meth:`Declaration.sequents`, with the functor and
        the variables of the rule as scope.
        """
        from hypothesis import strategies as st

        @st.composite
        def sequents(draw):
            functor = draw(self.category.strategy(**params), label="functor")
            preserved = getattr(functor.dom, self.rule)
            variables, premises = draw(preserved.sequents(
                given, **preserved.params), label=self.rule)
            scope = {"functor": functor, "variables": variables}
            return scope, {"functor": functor} | premises

        return sequents()

    def output(self, scope: dict):
        """
        The type of the equation, the sequent of the rule read in the
        codomain on the image of its variables: a law about the object
        expressions of the rule too, e.g. that the image of an adjoint is
        the adjoint of the image.

        >>> from discopy.rigid import Ty, Diagram, Functor
        >>> x, y = map(Ty, "xy")
        >>> F, law = Functor({x: x @ y}, {}), Functor.preserves_counit
        >>> X, = Diagram.counit.function.__type_params__
        >>> _, dom, cod = get_args(get_args(
        ...     law.output({"functor": F, "variables": {X: x}}))[0])
        >>> assert (dom, cod) == (x @ y @ y.r @ x.r, Ty())
        """
        functor, variables = scope["functor"], scope["variables"]
        preserved = getattr(functor.cod, self.rule)
        images = {
            variable.__name__: functor(variables[variable])
            if get_origin(variable.__bound__) in (Obj, Atom)
            else variables[variable]
            for variable in inspect.unwrap(
                preserved.function).__type_params__}
        conclusion = preserved.output(preserved.scope(
            lambda name, sort: images[name], images))
        return Equation[conclusion]  # ty: ignore[invalid-type-form]


@dataclass(repr=False)
class Composition[**P, T](Preservation[P, T]):
    """
    The law that the functors of a category compose by their data: the
    image of a term by the composite of two functors is the image by the
    second of its image by the first, an equation of the codomain. Its
    arguments are two functors of the category, which its strategy draws
    from a level into itself, and a term of that level.

    Example
    -------
    >>> from discopy.cat import Ob, Box, Functor
    >>> X, Y = map(Ob, "XY")
    >>> f = Box("f", X, Y)
    >>> F, G = Functor({X: Y, Y: X}, {}), Functor({X: X, Y: X}, {})
    >>> assert Functor.composition(F, G, f)
    >>> assert (F >> G)(f) == G(F(f)) == Box("f", X, X)
    """
    rule: str = "cut"

    __hash__ = Declaration.__hash__

    @classmethod
    def stated(cls) -> Self:
        """
        The law, named ``composition``.

        >>> Composition.stated()
        Composition(composition)
        """
        def composition(_category, functor, other, f):
            """ Functors compose by their data. """
            return other.cod.Equation(
                functor.then(other)(f), other(functor(f)))
        return cls(composition)

    def sequents(
            self, given: dict | None = None, **params
    ) -> st.SearchStrategy[tuple]:
        """ Generate two functors of the category and a term of their
        domain, with all three as scope. """
        from hypothesis import strategies as st

        @st.composite
        def sequents(draw):
            strategy = self.category.strategy(**params)
            arguments = {
                "functor": draw(strategy, label="functor"),
                "other": draw(strategy, label="other")}
            arguments["f"] = draw(
                arguments["functor"].dom.strategy(), label="f")
            return arguments, arguments

        return sequents()

    def output(self, scope: dict):
        """ The type of the equation: the image of the boundary of the
        term by both functors. """
        image = scope["other"](scope["functor"](scope["f"]))
        coarse, dom, cod = type(image), image.dom, image.cod
        conclusion = Hom[coarse, dom, cod]  # ty: ignore[invalid-type-form]
        return Equation[conclusion]  # ty: ignore[invalid-type-form]


def legacy_name(name: str) -> str:
    """
    The ``*_factory`` attribute that the :class:`Factory` named ``name``
    replaces, read and written by code written before it.

    >>> assert legacy_name("Swap") == "swap_factory"
    >>> assert legacy_name("DualRail") == "dual_rail_factory"
    """
    return "".join(
        f"_{c.lower()}" if c.isupper() and i else c.lower()
        for i, c in enumerate(name)) + "_factory"


def modern_name(legacy: str) -> str | None:
    """
    The name that replaced a ``*_factory`` attribute, the inverse of
    :func:`legacy_name`, or :obj:`None` for any other name.

    >>> assert modern_name("dual_rail_factory") == "DualRail"
    >>> assert modern_name("swap") is None
    """
    if not legacy.endswith("_factory") or legacy.startswith("_"):
        return None
    return "".join(map(str.capitalize, legacy.split("_")[:-1]))


class Deprecated(ABCMeta):
    """
    The metaclass of :class:`Testable`, which reads a ``*_factory`` attribute
    as the name that replaced it, see :func:`modern_name`, and assigns it in
    or after the body of a class, with a :class:`DeprecationWarning`. One
    assigned in the body of a class is read by its :class:`Factory`, see
    :meth:`Factory.resolve`; one assigned after it, e.g. ``box_factory`` or
    ``equation_factory``, assigns the name that replaced it.

    Example
    -------
    >>> import warnings
    >>> from discopy import monoidal, symmetric
    >>> with warnings.catch_warnings(record=True) as caught:
    ...     warnings.simplefilter("always")
    ...     assert symmetric.Diagram.swap_factory is symmetric.Swap
    ...     equation = monoidal.Diagram.equation_factory
    >>> assert equation == monoidal.Diagram.Equation
    >>> assert {w.category for w in caught} == {DeprecationWarning}
    """
    def __getattr__(cls, name: str):
        modern = modern_name(name)
        if modern is None or not hasattr(cls, modern):
            raise AttributeError(
                f"type object {cls.__name__!r} has no attribute {name!r}")
        cls.deprecate(name)
        return getattr(cls, modern)

    def __setattr__(cls, name: str, value):
        modern = modern_name(name)
        if modern is not None and hasattr(cls, modern):
            cls.deprecate(name)
            name = modern
        super().__setattr__(name, value)

    def deprecate(cls, name: str):
        """ Warn that the ``*_factory`` attribute ``name`` is deprecated. """
        import warnings
        warnings.warn(
            f"{factory_name(cls)}.{name} is deprecated, "
            f"use {factory_name(cls)}.{modern_name(name)} instead.",
            DeprecationWarning, stacklevel=3)


@dataclass(repr=False)
class Factory[**P, T](Declaration[P, T]):
    """
    The class of a generator, declared once by the category introducing it
    and built on first access by every level below, i.e. every subclass of
    the category decorated with :func:`~discopy.utils.category`, see
    :meth:`Testable.factory`.

    Its function is the class it builds the others from, its root, e.g.
    :class:`~discopy.symmetric.Swap` for ``symmetric.Diagram.Swap``. At a
    level below, the factory is the subclass of the factory of each base of the
    level, of the factories of the level that the root subclasses, and of the
    level itself when the root subclasses its category, so that
    ``closed.copydiscard.Swap`` subclasses ``copydiscard.Swap``,
    ``closed.symmetric.Swap``, ``closed.copydiscard.Permutation``,
    ``closed.copydiscard.Box`` and ``closed.copydiscard.Diagram``. A class
    attribute assigned by hand wins, :meth:`Testable.extend` adds a class
    of its own to the bases of a level and a subscript of a generic level, e.g.
    ``tensor.Diagram[complex]``, subscripts the factory of its origin.

    Code written before factories read and assigned their ``*_factory``, see
    :class:`Deprecated`: reading one is deprecated, and a level assigning
    one gets it as its factory, with a :class:`DeprecationWarning`.

    Example
    -------
    >>> from discopy import symmetric, copydiscard, closed
    >>> assert symmetric.Diagram.Swap is symmetric.Swap
    >>> assert closed.copydiscard.Swap.__bases__ == (
    ...     copydiscard.Swap, closed.symmetric.Swap,
    ...     closed.copydiscard.Permutation,
    ...     closed.copydiscard.Box, closed.copydiscard.Diagram)
    """
    cache: dict = field(default_factory=dict, init=False, compare=False)

    __hash__ = Declaration.__hash__

    def __set_name__(self, owner: type, name: str):
        self.category, self.name = owner, name

    def bind(self, category: type) -> Self:
        return self

    def __get__(self, instance, owner: type) -> type[T]:
        level = owner if owner in self.cache else getattr(owner, "ar", owner)
        if level not in self.cache:
            self.cache[level] = self.resolve(level)
        return self.cache[level]

    def __call__(self, *args: P.args, **kwargs: P.kwargs) -> T:
        return self.function(*args, **kwargs)

    def resolve(self, level: type) -> type[T]:
        """
        The factory at a ``level``, built unless it is the category declaring
        it, the subscript of a generic level, a level assigning its
        ``*_factory`` by hand or one that is an instance of the factory, e.g.
        the natural numbers of a level, which are their own.

        >>> from discopy import braided
        >>> assert braided.Ty.Nat.Nat is braided.Ty.Nat

        A root parametrised by its ``category`` is subscripted by the level,
        e.g. the instances of the laws of braided diagrams:

        >>> from discopy import rewrite
        >>> assert braided.Diagram.Inequation\\
        ...     is rewrite.Inequation[braided.Diagram]
        """
        if "category" in (param.__name__ for param in getattr(
                self.function, "__type_params__", ())):
            return self.function[level]  # ty: ignore[not-subscriptable]
        if level is self.category:
            return self.function
        if issubclass(level, self.function):
            return level
        legacy = legacy_name(self.name)
        for klass in level.__mro__:
            if legacy in vars(klass):
                import warnings
                warnings.warn(
                    f"{factory_name(klass)}.{legacy} is deprecated, "
                    f"assign {factory_name(klass)}.{self.name} instead.",
                    DeprecationWarning, stacklevel=4)
                return vars(klass)[legacy]
            if klass is self.category:
                break
        if vars(level).get("__is_named_generic__"):
            origin = getattr(level.__origin__, self.name)
            if type_params(origin) != type_params(level.__origin__):
                return origin
            try:
                return origin[level.__values__]
            except TypeError:
                return origin
        return self.build(level)

    @cached_property
    def of_category(self) -> bool:
        """
        Whether the root is an arrow of the category it is declared in,
        e.g. a box, which a level builds as one of its own arrows, rather
        than a cell of a higher ``dimension``, e.g. an
        :class:`~discopy.cat.Equation`, a step of the rewrites of the
        category, which a level inherits.

        >>> from discopy import cat
        >>> assert factories(cat.Arrow)["Box"].of_category
        >>> assert not factories(cat.Arrow)["Equation"].of_category
        """
        return issubclass(self.function, self.category) and getattr(
            self.function, "dimension", 1) == getattr(
                self.category, "dimension", 1)

    @cached_property
    def parents(self) -> tuple[str, ...]:
        """
        The names of the factories of the category that the root subclasses
        directly or through bases that are not factories, e.g. the box of
        :class:`~discopy.linear.cat.Structural`, or the ``Atom`` of a type,
        e.g. the wire of a :class:`~discopy.closed.copydiscard.Product`.
        """
        roots = {
            getattr(self.category, name): name for name in (
                *(() if "Box" in factories(self.category) else ("Atom", )),
                *factories(self.category))
            if name != self.name and hasattr(self.category, name)}

        def walk(klass: type) -> Iterator[str]:
            for base in klass.__bases__:
                if base in roots:
                    yield roots[base]
                elif issubclass(base, self.category):
                    yield from walk(base)
        is_cell = issubclass(self.function, self.category)\
            and not self.of_category
        return () if is_cell else tuple(dict.fromkeys(walk(self.function)))

    @cached_property
    def lower(self) -> tuple[str, ...]:
        """
        The names of the factories of a category above that the root
        subclasses, e.g. the braid of :class:`~discopy.symmetric.Swap`: at a
        level with a base above the category, e.g. the ribbon diagrams below
        compact diagrams, the factory subclasses theirs too.

        >>> from discopy import compact, ribbon
        >>> assert factories(compact.Diagram)["Swap"].lower == ("Braid", )
        >>> assert issubclass(compact.Swap, ribbon.Braid)
        """
        return tuple(dict.fromkeys(
            name for base in self.function.__bases__
            if not issubclass(base, self.category)
            and isinstance(category := getattr(base, "ar", None), type)
            for name in factories(category)
            if getattr(category, name, None) is base))

    def mixins(self, level: type) -> tuple[type, ...]:
        """
        The bases of a box's root that are no category, nor a class of one,
        nor a base of ``level`` or of its parents, e.g. the
        :class:`~discopy.cat.Structural` of a braid: the factory at ``level``
        lists them before its box, as the root does, so that a braid reads
        its arguments before its box at every level, and the braid of a
        level above linearises with it.

        >>> from discopy import closed, cat
        >>> mro = closed.symmetric.Diagram.Braid.__mro__
        >>> assert mro.index(cat.Structural) < mro.index(
        ...     closed.symmetric.Box)
        """
        def before_box(root: type, base: type) -> bool:
            mro = root.__mro__
            box = next(i for i, klass in enumerate(mro) if isinstance(
                category := getattr(klass, "ar", None), type)
                and getattr(category, "Box", None) is klass)
            return mro.index(base) < box
        roots = [getattr(base, self.name) for base in level.__bases__
                 if isinstance(getattr(base, self.name, None), type)]
        return () if "Box" not in self.parents else tuple(
            base for base in self.function.__bases__
            if not isinstance(getattr(base, "ar", None), type)
            and not issubclass(level, base) and not any(
                issubclass(getattr(level, parent), base)
                for parent in self.parents)
            and all(before_box(root, base) for root in roots
                    if issubclass(root, base)))

    def build(self, level: type, extension: type | None = None) -> type[T]:
        """
        The subclass of the factories of the bases of ``level``, its parents at
        ``level`` and ``level`` itself, with the ``extension`` first, or the
        root when no base of ``level`` has the factory. A class that depends on
        no level, i.e. that is no morphism, has no parent and refers to no
        category, e.g. :class:`~discopy.monoidal.Layer`, is that of the base,
        but a level is built anew at each level, e.g. the type of a diagram
        category, which knows the terms of its level.

        >>> from discopy import braided, monoidal
        >>> assert braided.Ty is not monoidal.Ty
        >>> assert issubclass(braided.Ty, monoidal.Ty)
        """
        roots = list(dict.fromkeys(
            value for base in level.__bases__
            if isinstance(value := getattr(base, self.name, None), type)))
        roots = [root for root in roots if not any(
            other is not root and issubclass(other, root) for other in roots)]
        lower = tuple(
            value for base in level.__bases__
            if not issubclass(base, self.category) for name in self.lower
            if isinstance(value := getattr(base, name, None), type))
        rebound = {
            key: level for klass in reversed([
                klass for root in (self.function, *roots)
                for klass in root.__mro__
                if vars(klass).get("ar") is not klass
                or issubclass(klass, self.function)])
            for key, value in vars(klass).items()
            if isinstance(value, type) and value is not level
            and is_level(value)
            and issubclass(level, value)}
        if extension is None and not roots and not lower:
            return self.function
        if extension is None and len(roots) == 1 and not self.parents\
                and not rebound and not is_level(self.function)\
                and not self.of_category:
            return roots[0]
        name = (extension or self.function).__name__
        bases = tuple(dict.fromkeys((
            *(() if extension is None else (extension, )), *roots,
            *(getattr(level, parent) for parent in self.parents
              if parent != "Box"), *lower, *self.mixins(level),
            *(getattr(level, parent) for parent in self.parents
              if parent == "Box"),
            *((level, ) if self.of_category else ()))))
        module = sys.modules.get(level.__module__)
        existing = vars(module).get(name) if module is not None else None
        qualname = f"{level.__qualname__}.{name}"\
            if existing is not None and existing is not extension else name
        doc = extension.__doc__ if extension is not None else None
        if not doc:
            def reference(root):
                origin = vars(root).get("__origin__", root)
                path = f"{origin.__module__}.{origin.__qualname__}"
                return f":class:`{factory_name(root)} <{path}>`"

            description = inspect.cleandoc(self.function.__doc__ or name)
            paragraph = description.split("\n\n", 1)[0].replace("\n", " ")
            summary = re.split(r"\. +(?=[A-Z])", paragraph, maxsplit=1)[0]
            summary = summary.rstrip(".")
            references = ", ".join(map(reference, roots))
            doc = f"{summary} (from {references})." if roots else summary + "."
        namespace = rebound | {
            "__module__": level.__module__, "__qualname__": qualname,
            "__doc__": doc}
        built = types.new_class(
            name, bases, exec_body=lambda body: body.update(namespace))
        if is_level(self.function):
            built.ar = built
        return built


@dataclass(repr=False)
class Generator[**P, T](Factory[P, T]):
    """
    A :class:`Factory` whose class is the conclusion of an inference rule,
    e.g. the braid of two atoms is
    :meth:`~discopy.abc.BraidedCategory.atomic_braid`: its constructor takes
    the premises of the rule, by the names of the rule, and its boxes are
    their conclusions. The generator derives from the signature of the rule
    what the class would otherwise state again:

    * its constructor, :meth:`conclude`, which takes the premises and builds
      the box on the boundary of the rule, see :meth:`Rule.boundary`,
    * its ``rule``, a constant of the class, see :class:`Conclusion`,
    * the ``premises`` of a box, its fields named after the parameters of
      the rule, which a functor maps by their sorts, see :meth:`Rule.fold`,
    * its ``serialised_attrs``, the same fields and the dagger, unless the
      class declares more, and the ``upgrade`` of the fields an older
      version wrote, or of a dagger with no boundary, see :meth:`upgrade`,
      which ``construct`` reads them through.

    The dagger of a box is that of any box, which concludes
    :meth:`~discopy.abc.DaggerCategory.daggering` on the box.

    Parameters:
        rule : The rule the generator concludes.

    Example
    -------
    >>> from discopy.abc import BraidedCategory
    >>> from discopy.braided import Braid, Ty
    >>> x, y = Ty("x"), Ty("y")
    >>> assert Braid.rule.function is BraidedCategory.atomic_braid.function
    >>> assert Braid(x, y).premises == {"x": x, "y": y}
    >>> for braid in (Braid(x, y), Braid(x, y).dagger()):
    ...     assert braid.rule(**braid.premises) == braid
    >>> assert Braid(x, y).dagger().rule.name == "daggering"
    >>> assert Braid.serialised_attrs == ("x", "y", "is_dagger")
    """
    rule: Rule = None  # ty: ignore[invalid-assignment]

    __hash__ = Declaration.__hash__

    def __set_name__(self, owner: type, name: str):
        super().__set_name__(owner, name)
        names = tuple(parameter.name for parameter in self.rule.parameters)
        generator, rule = self.function, self.rule

        def build(box, **premises):
            vars(box).update(premises)
            dom, cod = getattr(type(box).ar, rule.name).boundary(**premises)
            arguments = ", ".join(map(str, premises.values()))
            generator.ar.Box.__init__(
                box, f"{type(box).__name__}({arguments})", dom, cod)
        scope: dict = {"build": build}
        exec(f"def conclude(self, {', '.join(names)}):\n"  # noqa: S102
             f"    build(self, {', '.join(f'{n}={n}' for n in names)})",
             scope)
        own = "__init__" in vars(generator)

        @cache
        def fields() -> tuple[str, ...]:
            from discopy.cat import parameters
            return tuple(parameter.name for parameter in parameters(
                generator)[:len(names)]) if own else names
        namespace = {
            "rule": Conclusion(rule, generator),
            "premises": property(
                lambda box: super(generator, box).premises
                if not Conclusion.concludes(box) else {
                    name: getattr(box, field)
                    for name, field in zip(names, fields())}),
            "serialised_attrs": (*names, "is_dagger"),
            "conclude": scope["conclude"], "__init__": scope["conclude"]}
        if not own:
            namespace |= {
                "upgrade": classmethod(lambda cls, fields: Generator.upgrade(
                    cls, getattr(cls.ar, rule.name), fields)),
                "construct": classmethod(lambda cls, fields: super(
                    generator, cls).construct(cls.upgrade(fields)))}
        for key, value in namespace.items():
            if key not in vars(self.function):
                setattr(self.function, key, value)

    @staticmethod
    def upgrade(factory: type, rule: Rule, fields: dict) -> dict:
        """
        The fields of a box of a ``factory`` from those an older version
        wrote, see :meth:`~discopy.cat.Box.upgrade`: when they miss a
        premise of the ``rule``, the premises its boundary determines, see
        :meth:`Rule.match`, the boundary being its ``dom`` and ``cod``, or
        else the objects among its fields, e.g. the ``left`` and ``right``
        of a cup, which were its domain, or of a cap, which were its
        codomain. A dagger with no boundary, as a tree writes it, gets that
        of the rule swapped.

        >>> from discopy.rigid import Ty, Cup, Cap
        >>> x = Ty("x")
        >>> assert Cup.construct(Cup.upgrade({"left": x, "right": x.r}))\\
        ...     == Cup(x)
        >>> assert Cap.upgrade({"left": x, "right": x.l})["x"] == x
        """
        names = [parameter.name for parameter in rule.parameters]
        if not set(names) <= fields.keys():
            upgraded = {key: value for key, value in fields.items() if key in (
                "dom", "cod") or not isinstance(value, factory.ob)}
            objects = [value for key, value in fields.items()
                       if key not in upgraded]
            old = objects[0].tensor(*objects[1:]) if objects else None
            dom, cod = fields.get("dom", old), fields.get("cod", old)
            premises = rule.match(dom, cod, fields.get("is_dagger", False))
            if set(premises) != set(names):
                return fields
            name = {"name": factory(**premises).name} if "name" in fields\
                else {}
            fields = upgraded | premises | name
        if fields.get("is_dagger") and "dom" not in fields:
            cod, dom = rule.boundary(**{name: fields[name] for name in names})
            fields = fields | {"dom": dom, "cod": cod}
        return fields


class Conclusion:
    """
    The rule a box of a :class:`Generator` concludes: its ``rule``, bound to
    the category of the class it is read on, but for a dagger, which
    concludes :meth:`~discopy.abc.DaggerCategory.daggering` as any box does.

    >>> from discopy.braided import Braid, Ty, Diagram
    >>> assert Braid.rule == Diagram.atomic_braid
    >>> braid = Braid(Ty("x"), Ty("y"))
    >>> assert braid.dagger().rule == Diagram.daggering
    """
    def __init__(self, rule: Rule, generator: type):
        self.rule, self.generator = rule, generator

    def __get__(self, box, owner: type) -> Rule | None:
        if box is not None and not self.concludes(box):
            return super(self.generator, box).rule
        return getattr(owner.ar, self.rule.name)

    @staticmethod
    def concludes(box) -> bool:
        """
        Whether a box of a generator is the conclusion of its rule: not
        when it is a dagger or carries data, e.g. the phase of a spider,
        which conclude the rule of any box.

        >>> from discopy.frobenius import Spider, Ty
        >>> assert Conclusion.concludes(Spider(2, 1, Ty("x")))
        >>> assert not Conclusion.concludes(Spider(2, 1, Ty("x"), data=.5))
        """
        return not box.is_dagger and box.data is None


def type_params(cls: type) -> tuple[str, ...]:
    """
    The names of the type parameters of a class, those of the first class in
    its method resolution order that has any, as a subscript reads them.

    >>> from discopy import cat, tensor
    >>> assert type_params(tensor.Box) == ("dtype", )
    >>> assert type_params(cat.Equation) == ("category", )
    """
    return next((tuple(param.__name__ for param in klass.__type_params__)
                 for klass in cls.__mro__ if klass.__type_params__), ())


def factories(category: type) -> dict[str, Factory]:
    """
    The factories of a ``category``, by name, those of its subclasses
    overriding those of its bases. A factory that a level shadows with a
    behaviour, e.g. the trace of a pivotal diagram made of cups and caps, is
    still a factory of it: the class it builds there is the generator that
    level does not use.

    >>> from discopy import symmetric, pivotal
    >>> names = set(factories(symmetric.Diagram))
    >>> assert {"Box", "Swap", "Permutation"} <= names
    >>> assert "Trace" in factories(pivotal.Diagram)
    """
    return {
        name: value for base in reversed(category.__mro__)
        for name, value in vars(base).items() if isinstance(value, Factory)}


def axiom[**P, T](
        equation: Callable[Concatenate[Any, P], Equation[T]]
) -> Axiom[P, Equation[T]]:
    """
    Decorate an equation as a categorical axiom: a classmethod of its
    category, implicitly, whose remaining parameters are generated.
    """
    return Axiom(equation)


def rule[**P, T](
        function: Callable[Concatenate[Any, P], T]) -> Rule[P, T]:
    """
    Decorate an operation as an inference rule: a classmethod of its
    category, implicitly, from its premises to its conclusion.
    """
    return Rule(function)


# B024: strategy is optional, see the docstring
class Testable[T](ABC, metaclass=Deprecated):  # noqa: B024
    """
    A testable class states axioms, which its subclasses inherit along with
    the structure they axiomatise, and says how to generate the terms those
    axioms quantify over with :meth:`strategy`.

    A :class:`~discopy.abc.Category` states the laws of a categorical
    structure, a :class:`Serialisable` those of writing a term down and
    reading it back, which is why the two meet here rather than in either.
    """

    @classmethod
    def strategy(cls, **params) -> st.SearchStrategy[T]:
        """
        Build a `search strategy
        <https://hypothesis.readthedocs.io/en/latest/data.html>`_ for the
        instances of ``cls``: implementing it is how a category enrols in
        the property matrix, see :meth:`enrolled`.

        An override that delegates to another strategy accepts
        ``**params``, pops the parameters it consumes and forwards the
        rest, so that a caller's bounds pass through unchanged. A terminal
        strategy instead declares exactly the parameters it implements: a
        constraint it cannot honour fails loudly as an unexpected keyword
        rather than being silently dropped.

        The default raises, deliberately not as an
        :func:`abc.abstractmethod`, which would make every category that has
        not implemented one uninstantiable rather than merely unchecked.

        >>> from discopy.abc import Category
        >>> Category.strategy()
        Traceback (most recent call last):
         ...
        NotImplementedError: No strategy implemented for abc.Category.
        """
        raise NotImplementedError(
            f"No strategy implemented for {factory_name(cls)}.")

    def __init_subclass__(cls, **kwargs):
        """
        A class assigned in the body of a subclass to the name of a
        :class:`Factory` it inherits, and subclassing the root of it, e.g.
        ``ob = Ty`` in a diagram category, is that factory at the subclass
        rather than an attribute hiding it, so that the levels below build
        theirs from it, as :meth:`extend` does.

        >>> from discopy import rigid, pivotal
        >>> assert "ob" not in vars(rigid.Diagram)
        >>> assert rigid.Diagram.ob is rigid.Ty
        >>> assert issubclass(pivotal.Diagram.ob, rigid.Ty)

        A ``*_factory`` defined in the body, e.g. an ``equation_factory``
        written before :meth:`~discopy.abc.Category.Equation`, defines the
        name that replaced it, see :class:`Deprecated`.
        """
        super().__init_subclass__(**kwargs)
        for name in [name for name in vars(cls) if modern_name(name)]:
            value = vars(cls)[name]
            type.__delattr__(cls, name)
            setattr(cls, name, value)
        for name, factory in factories(cls).items():
            value = vars(cls).get(name)
            if isinstance(value, type) and factory.category is not cls\
                    and issubclass(value, factory.function):
                factory.cache[cls] = value
                delattr(cls, name)

    @classmethod
    def declared[D: Declaration](cls, kind: type[D]) -> dict[str, D]:
        """
        The declarations of a kind inherited by ``cls``, by name, subclasses
        overriding bases, bound to ``cls``.

        Names are collected before they are filtered, so that assigning
        anything that is not a declaration over an inherited one drops it
        altogether, rather than restating it. Each declaration is named after
        the attribute it is stored under, so that a law weakened beside its
        failing declaration, e.g. ``dagger_involution_monoidal``, is a
        cell of its own in the matrix.
        """
        visible = {
            name: value
            for base in reversed(cls.__mro__)
            for name, value in base.__dict__.items()}
        return {name: replace(value.bind(cls), name=name)
                for name, value in visible.items()
                if isinstance(value, kind)}

    @overload
    @classmethod
    def factory[S: type](cls, root: S) -> S: ...

    @overload
    @classmethod
    def factory[S: type](cls, root: Rule) -> Callable[[S], S]: ...

    @classmethod
    def factory[S: type](cls, root: S | Rule) -> S | Callable[[S], S]:
        """
        Declare a class as a :class:`Factory` of ``cls`` named after it, e.g.
        ``@Diagram.factory`` above ``class Swap`` binds ``Diagram.Swap``, which
        every level below builds a subclass of, or, given a rule, as the
        :class:`Generator` concluding it, e.g.
        ``@Diagram.factory(BraidedCategory.atomic_braid)`` above
        ``class Braid``, which defines the ``premises`` of its boxes.

        Example
        -------
        >>> from discopy import braided, symmetric
        >>> assert isinstance(vars(braided.Diagram)["Braid"], Generator)
        >>> assert issubclass(symmetric.Diagram.Braid, braided.Braid)
        """
        if isinstance(root, Rule):
            return lambda klass: cls.declare(
                Generator(klass, rule=root))
        return cls.declare(Factory(root))

    @classmethod
    def declare[S: type](
            cls, factory: Factory[..., S], name: str | None = None) -> S:
        """
        Bind a :class:`Factory` to ``cls`` under ``name``, by default the
        name of its class, e.g. the wire
        :class:`~discopy.linear.monoidal.BangOb` of a linear type is its
        ``Bang``.

        Example
        -------
        >>> from discopy import symmetric
        >>> factory = vars(symmetric.Diagram)["Swap"]
        >>> assert factory.category is symmetric.Diagram
        >>> assert factory.name == "Swap"
        """
        name = name or factory.function.__name__
        factory.__set_name__(cls, name)
        setattr(cls, name, factory)
        return factory.function

    @classmethod
    def extend[S: type](cls, extension: S) -> S:
        """
        Extend the :class:`Factory` of ``cls`` named after a class, e.g.
        ``@Diagram.extend`` above ``class Swap`` in :mod:`~discopy.compact`.
        A class that subclasses the root of the factory or the level is the
        factory at that level as it is written, bases included. Any other class
        is a mixin holding what the level adds: the factory is built with it
        first among its bases.

        Raises:
            TypeError : When the factory was already built at that level.

        Example
        -------
        >>> from discopy import symmetric, compact
        >>> assert issubclass(compact.Swap, symmetric.Swap)
        >>> try:
        ...     compact.Diagram.extend(compact.Swap)
        ... except TypeError as error:
        ...     print(error)
        compact.Diagram.Swap was built before compact.Swap extends it.
        """
        factory = factories(cls)[extension.__name__]
        level = getattr(cls, "ar", cls)
        if level in factory.cache:
            raise TypeError(
                f"{factory_name(level)}.{factory.name} was built before "
                f"{factory_name(extension)} extends it.")
        factory.cache[level] = extension if issubclass(
            extension, (factory.function, level))\
            else factory.build(level, extension)
        return factory.cache[level]

    axioms = classproperty(lambda cls: cls.declared(Axiom))
    """ The axioms inherited by ``cls``, see :meth:`declared`. """

    rules = classproperty(lambda cls: cls.declared(Rule))
    """ The rules inherited by ``cls``, see :meth:`declared`. """

    @classmethod
    def subclasses(cls) -> tuple[type[Self], ...]:
        """
        Every transitive subclass of ``cls``, ``cls`` itself included, once,
        in the order a breadth-first walk of the subclass graph meets it.

        >>> from discopy.cat import Arrow, Box
        >>> assert Arrow.subclasses()[0] is Arrow
        >>> assert Box in Arrow.subclasses()
        """
        found, queue = {cls: None}, [cls]
        while queue:
            for subclass in queue.pop(0).__subclasses__():
                if subclass not in found:
                    found[subclass] = None
                    queue.append(subclass)
        return tuple(found)

    @classmethod
    def enrolled(cls) -> "tuple[type[Testable], ...]":
        """
        The categories the property matrix checks, by name: those that state
        laws, generate their terms and are their own ``ar``. A box inherits
        the strategy of the category it lives in, whose terms it is part of,
        rather than being a category of its own, while a type is a category
        of its own, the free coloured monoid on its wires. A box that is not
        the generator of its category but defines a strategy of its own,
        e.g. a lambda term, is checked on the terms that strategy generates,
        and so is a testable that is no category at all, e.g. a proof net,
        but not a structural box, e.g. a braid, which the laws of its
        category over :class:`Generated` boxes check instead, e.g.
        :meth:`~discopy.monoidal.Diagram.generation`.
        A :class:`TestableGeneric` is checked on the subscripts by the
        parameters its ``checked_params`` names, and on no other, while a
        class of its own that subclasses a subscript, e.g. a circuit, a
        tensor diagram of complex numbers, is checked as any other class.

        >>> from discopy.cat import Arrow, Box
        >>> from discopy.quantum.circuit import Circuit
        >>> assert Circuit in Testable.enrolled()
        >>> from discopy.monoidal import Ty
        >>> from discopy.closed.monoidal import TermBase
        >>> assert Arrow in Testable.enrolled() and Ty in Testable.enrolled()
        >>> assert Box not in Testable.enrolled()
        >>> from discopy.lambek.abstract.proofnet import ProofNet
        >>> assert TermBase in Testable.enrolled()
        >>> assert ProofNet in Testable.enrolled()
        """
        def generates(testable):
            try:
                testable.strategy()
            except NotImplementedError:
                return False
            return True

        def own_terms(testable):
            ar = getattr(testable, "ar", None)
            return ar is testable or (ar is None or isinstance(ar, type))\
                and "strategy" in vars(testable)\
                and getattr(testable, "Box", None) is not testable\
                and testable not in getattr(ar, "structural_boxes", ())

        def is_subscripted(testable):
            return "__is_named_generic__" not in vars(testable) and any(
                "__is_named_generic__" in vars(base)
                for base in testable.__mro__[1:])

        checked = {
            generic[param] for generic in TestableGeneric.subclasses()[1:]
            if "__is_named_generic__" not in vars(generic)
            and not is_subscripted(generic)
            for param in generic.checked_params()}
        return tuple(sorted((
            testable for testable in cls.subclasses()
            if (testable in checked
                or not issubclass(testable, TestableGeneric)
                or is_subscripted(testable))
            and own_terms(testable)
            and testable.axioms and generates(testable)), key=factory_name))

    @classmethod
    def axiom_matrix(cls, once: bool = False,
                     kind: type[Declaration] = Axiom) -> list[Declaration]:
        """
        Every law of every :meth:`enrolled` category, or every declaration
        of another ``kind``, e.g. its rules, bound to it, or only ``once``
        per declaration: bound to the enrolled category nearest the class
        declaring it, rather than to every category inheriting it. A
        category restating a law, broken, weakened or modulo a quotient,
        declares it anew and is the nearest to that.

        >>> from discopy.abc import Category
        >>> for law in (Category.unitality, Category.cut):
        ...     assert len([cell for cell in Testable.axiom_matrix(
        ...         True, type(law)) if cell.function is law.function]) == 1
        """
        cells = [
            law for testable in cls.enrolled()
            for law in testable.declared(kind).values()]
        if not once:
            return cells
        nearest = {}
        for law in cells:
            distance, declaring = next(
                (i, base) for i, base in enumerate(law.category.__mro__)
                if law.name in vars(base))
            key = (declaring, law.name)
            if key not in nearest or distance < nearest[key][0]:
                nearest[key] = (distance, law)
        return sorted(
            (law for _, law in nearest.values()),
            key=lambda law: (factory_name(law.category), law.name))


no_strategy = Testable.__dict__["strategy"]
"""
The default :meth:`Testable.strategy`, under a name that can be assigned: a
category that would inherit a strategy for terms it cannot read back, e.g.
a pregroup diagram, declares ``strategy = no_strategy`` to stay out of the
matrix until it implements its own.
"""


def attribute_key(value, _active: frozenset = frozenset()) -> tuple:
    """
    The key an attribute is compared by in :meth:`Sortable.order_key`,
    ranked by kind so that any two keys compare: ``None``, then numbers,
    strings, terms with :code:`serialised_attrs`, tuples, sets and frozensets
    (sorted by element key), dicts (sorted by item key), shortest first then
    lexicographically, and anything else by its ``repr``. A real number is
    ranked by its value, whatever its type, and so is a complex one with no
    imaginary part; a container met again inside itself is keyed by its
    ``repr``, the ids of those being read held in ``_active``.

    >>> assert attribute_key(None) < attribute_key(2) < attribute_key(10)
    >>> assert attribute_key(10) < attribute_key("a") < attribute_key(("b", ))
    >>> assert attribute_key(("b", )) < attribute_key(("a", "a"))
    >>> assert attribute_key({1, 2}) == attribute_key(frozenset({2, 1}))
    >>> assert attribute_key({"a": 1, "b": 2})\\
    ...     == attribute_key({"b": 2, "a": 1})
    """
    if value is None:
        return (0, )
    if isinstance(value, numbers.Complex) and not isinstance(
            value, numbers.Real) and value.imag == 0:
        value = value.real
    if isinstance(value, numbers.Real) and value == value:
        return (1, value)
    if isinstance(value, str):
        return (2, value)
    if isinstance(value, Sortable) and hasattr(value, "serialised_attrs"):
        return (3, value.order_key())
    if isinstance(value, (tuple, frozenset, set, dict)):
        if id(value) in _active:
            return (7, repr(value))
        key = partial(attribute_key, _active=_active | {id(value)})
        if isinstance(value, tuple):
            return (4, len(value), tuple(map(key, value)))
        if isinstance(value, (frozenset, set)):
            return (5, len(value), tuple(sorted(map(key, value))))
        return (6, len(value), tuple(sorted(
            (key(k), key(v)) for k, v in value.items())))
    return (7, repr(value))


class Sortable:
    """
    A mixin for the types whose terms are totally ordered by their syntax:
    a type that declares :code:`serialised_attrs`, the arguments of its
    constructor as its signature lists them, is ordered by them, see
    :meth:`compare`. A serialisable type with an order of its own, e.g. a
    matrix ordered pointwise, is not sortable.

    Example
    -------
    >>> from discopy.cat import Ob
    >>> from discopy.matrix import Matrix
    >>> assert isinstance(Ob("x"), Sortable)
    >>> assert not isinstance(Matrix.id(1), Sortable)
    >>> assert sorted(map(Ob, "zxy")) == list(map(Ob, "xyz"))
    """
    serialised_attrs: ClassVar[tuple[str, ...]]

    def order_key(self) -> tuple:
        """
        The factory of a term then the :func:`attribute_key` of each of its
        :code:`serialised_attrs`, which :meth:`compare` compares
        lexicographically.

        >>> from discopy.cat import Box, Ob
        >>> print(*Box("f", Ob("x"), Ob("y"), data=[1]).order_key())
        cat.Box (2, 'f') (3, ('cat.Ob', (2, 'x'))) (3, ('cat.Ob', (2, 'y'))) \
(1, False) (7, '[1]') (4, 0, ()) (2, 'bubble')
        """
        return (factory_name(type(self)), *(
            attribute_key(getattr(self, attr.lstrip("*")))
            for attr in self.serialised_attrs if attr != "*"))

    def compare(self, other, relation: Callable[[Any, Any], bool]) -> bool:
        """
        Whether two terms are in a ``relation`` between keys, e.g.
        :func:`operator.lt`: each is keyed by its :meth:`order_key`, i.e. by
        factory then by its :code:`serialised_attrs` lexicographically, then
        by ``repr``, which is how ``<``, ``<=``, ``>`` and ``>=`` are defined.
        Of two terms with distinct ``repr``, as transparency asks of unequal
        ones, exactly one is less than the other, and two equal terms of
        distinct ``repr``, e.g. colours of distinct labels, are ordered too.

        >>> from discopy.cat import Box, Ob
        >>> x, y, z = map(Ob, "xyz")
        >>> f, g = Box("f", x, y), Box("f", x, z)
        >>> assert f < g and not g < f and g > f and f <= f and g >= f
        >>> assert Box("f", y, y) < Box("g", x, x)
        >>> h = Box("f", x, y, data=1)
        >>> assert (f < h) != (h < f) and not f < f
        >>> assert sorted([g, f]) == sorted([f, g]) == [f, g]

        Wires are ordered by name, then by colours and dagger.

        >>> from discopy.monoidal import Colour, Diagram, Ty, Wire
        >>> w = Wire("x")
        >>> assert Wire("w") < w < w.dagger() and not w.dagger() < w
        >>> assert w.dagger() > w and not w > w.dagger() and not w < w

        Types are ordered by length first, then lexicographically on the
        objects inside, then by colour.

        >>> x, y, z = map(Ty, "xyz")
        >>> assert sorted([z, x @ y, x, y]) == [x, y, z, x @ y]
        >>> assert x < x[::-1] and x[::-1] > x and not x > x[::-1]
        >>> assert Ty.id(Colour("green")) < Ty.id(Colour("red"))

        Terms of distinct factories are ordered by factory, and a term with
        no :code:`serialised_attrs`, e.g. a diagram, is not ordered.

        >>> from discopy.tensor import Dim
        >>> assert Dim(2) < Colour("x") < Ty("x") < Wire("x")
        >>> Diagram.id(x) < Diagram.id(y)
        Traceback (most recent call last):
        ...
        TypeError: '<' not supported between instances of 'Diagram' and \
'Diagram'
        """
        if not all(hasattr(term, "serialised_attrs") and isinstance(
                term, Sortable) for term in (self, other)):
            return NotImplemented
        left, right = self.order_key(), other.order_key()
        if left != right:
            return relation(left, right)
        return relation(repr(self), repr(other))

    __lt__ = partialmethod(compare, relation=lt)
    __le__ = partialmethod(compare, relation=le)
    __gt__ = partialmethod(compare, relation=gt)
    __ge__ = partialmethod(compare, relation=ge)


class Serialisable[T](Testable[T]):
    """
    A type whose terms are written down and read back: by their
    representation, their string, their pickle, their deep copy and their
    tree, each with the law that it is a roundtrip. A serialisable type need
    not be ordered, e.g. a matrix, whose ``<=`` is pointwise: the syntactic
    order is :class:`Sortable`.
    """

    @classmethod
    def environment(cls) -> dict:
        """
        The namespace the representation of a term reads back in: the
        public names of the package, as ``from discopy import *`` binds
        them, so that a representation qualified by module such as
        ``cat.Box('f', cat.Ob('x'), cat.Ob('y'))`` evaluates, and then
        those of the module the type is defined in, so that one
        printing bare names such as ``Tensor[int]([0], dom=Dim(1),
        cod=Dim(1))`` evaluates too. The module comes second because a
        term prints the names its own module binds: ``Dim`` in
        ``discopy.tensor`` is the one a tensor is built from. Under both
        come numpy's scalar types whose names ``builtins`` lacks, where
        :func:`~discopy.utils.resolve_factory` reads a ``dtype``, so that
        ``Tensor[float32]([1.], dom=Dim(1), cod=Dim(1))`` evaluates.

        The import is local because the package imports this module.

        >>> import numpy as np
        >>> from discopy.tensor import Box, Dim
        >>> b = Box[np.float32]("f", Dim(1), Dim(1), [0.5])
        >>> assert eval(repr(b), type(b).environment()) == b
        """
        import numpy
        import discopy

        public = lambda namespace: {
            name: value for name, value in namespace.items()
            if not name.startswith("_")}
        scalars = {
            name: value for name, value in vars(numpy).items()
            if isinstance(value, type) and issubclass(value, numpy.generic)
            and name not in vars(builtins)}
        module = sys.modules[cls.__module__]
        return {**scalars, **public(vars(discopy)), **public(vars(module))}

    @classproperty
    def axioms(cls) -> dict[str, Axiom]:
        """
        The axioms inherited by ``cls``, by name, subclasses overriding bases.

        Names are collected before they are filtered, so that assigning
        anything that is not an axiom over an inherited one drops it
        altogether, rather than restating it.
        """
        visible = {
            name: value
            for base in reversed(cls.__mro__)
            for name, value in base.__dict__.items()}
        return {name: value.bind(cls) for name, value in visible.items()
                if isinstance(value, Axiom)}

    def atoms(self) -> list:
        """
        The generators the string of a term names, see :meth:`str_environment`:
        none by default, e.g. for a matrix, whose string is its representation.
        """
        return []

    @classmethod
    def str_environment(cls, term: Self) -> dict:
        """
        The namespace the string of a term reads back in, under the naming
        convention of STYLE.md: the :meth:`environment` with each of its
        :meth:`atoms` named by an identifier bound to itself by that name,
        raising :class:`NameError` when two of them, or one and the
        environment, take the same name.
        """
        environment = cls.environment()
        for atom in term.atoms():
            name = str(atom)
            if name.isidentifier()\
                    and environment.setdefault(name, atom) != atom:
                raise NameError(messages.NAME_CLASH.format(name, term))
        return environment

    @axiom
    def repr_transparency(cls, term: Self) -> Equation[Self]:
        """
        The representation of a term evaluates back to it, in the
        :meth:`environment` of its type.
        """
        return Equation(eval(repr(term), cls.environment()), term)

    @axiom
    def str_transparency(cls, term: Self) -> Equation[Self]:
        """
        The string of a term evaluates back to it, in its
        :meth:`str_environment`, if its generators are named apart by
        identifiers, as those the strategies draw: a term with two of one
        name is assumed away, one named e.g. ``"a box"`` or ``"class"`` does
        not read back. Nor do the colours of a wire, which no string prints,
        a bubble of other than one argument or a gate with parameters, e.g.
        ``Rz(0.5)``.
        """
        try:
            environment = cls.str_environment(term)
        except NameError:
            # pylint: disable-next=import-outside-toplevel  # off the domain
            from hypothesis import reject
            return reject()
        return Equation(eval(str(term), environment), term)

    @axiom
    def pickling(cls, term: Self) -> Equation[tuple[type[Self], Self]]:
        """
        A term loads back from its pickle, of the same class: the equation
        is between the pairs of a class and a term, since a subscript of a
        :class:`~discopy.utils.NamedGeneric` is part of what a pickle keeps.
        """
        loaded = pickle.loads(pickle.dumps(term))
        return Equation((type(loaded), loaded), (type(term), term))

    @axiom
    def copying(cls, term: Self) -> Equation[tuple[type[Self], Self]]:
        """
        A term is equal to its deep copy, of the same class. Copying goes
        through the same protocol as :meth:`pickling` without the bytes, so
        a class whose reduction drops what its state needs breaks one law
        with the other.
        """
        copied = deepcopy(term)
        return Equation((type(copied), copied), (type(term), term))

    @axiom
    def serialisation(cls, term: Self) -> Equation[Self]:
        """
        A term decodes back from its tree and from the JSON of its tree.
        A type without a tree declares the law inapplicable.
        """
        return Equation(from_tree(term.to_tree()), loads(dumps(term)), term)


class TestableGeneric(NamedGeneric, Testable):
    """
    A testable class with type parameters, e.g. ``Hypergraph[C]``, which
    names the parameters of the subscripts the property matrix checks, see
    :meth:`Testable.enrolled`: a subscript is a class of its own, built on
    demand, so the matrix cannot find it by walking the subclasses, and not
    every subscript generates terms whose laws hold up to its equation.
    """
    @classmethod
    @abstractmethod
    def checked_params(cls) -> tuple:
        """
        The parameters of the subscripts of the class the property matrix
        checks, its default parameter for the class itself.
        """


class Related[category](TestableGeneric, tuple):
    """
    Three instances of the ``category``, an :class:`Equivalence`: two related
    by construction and a third that may be or not, see
    :meth:`Equivalence.related`.
    """
    def __new__(cls, terms):
        terms = tuple(terms)
        if len(terms) != 3:
            raise ValueError("Expected three terms.")
        return super().__new__(cls, terms)

    @classmethod
    def checked_params(cls) -> tuple:
        """ None, a sort of premises being drawn over a category. """
        return ()

    @classmethod
    def strategy(cls, **params) -> st.SearchStrategy[Related]:
        """ Generate the triples the category relates. """
        from hypothesis import strategies as st

        return st.builds(cls, cls.category.related(**params))


class Generated[category](TestableGeneric):
    """
    A box of the ``category`` drawn by the strategy of its class: one of its
    structural boxes, see
    :attr:`~discopy.monoidal.Diagram.structural_boxes`, or one of its plain
    boxes when it has none. The premise of the laws that each box a factory
    builds satisfies, e.g. :meth:`~discopy.monoidal.Diagram.generation`.

    >>> from hypothesis import find
    >>> from discopy import braided
    >>> box = find(Generated[braided.Diagram].strategy(), lambda _: True)
    >>> assert isinstance(box, braided.Braid)
    """
    @classmethod
    def checked_params(cls) -> tuple:
        """ None, a sort of premises being drawn over a category. """
        return ()

    @classmethod
    def strategy(cls, **params) -> st.SearchStrategy:
        """ Generate the boxes the factories of the category build. """
        del params
        from hypothesis import strategies as st

        boxes = cls.category.structural_boxes or (cls.category.Box, )
        return st.sampled_from(boxes).flatmap(lambda box: box.strategy())


class Equivalence(Testable):
    """
    A type with an equivalence relation on its instances besides equality,
    e.g. lambda terms up to the names of their bound variables, and the
    laws of an equivalence relation stated once: reflexivity, symmetry and
    transitivity.

    The relation is the :class:`Equation` subclass ``Equation``,
    which holds when its terms are related. A search over arbitrary
    instances would rarely meet related ones, so the two laws that need
    them quantify over :class:`Related` instances, which the type generates
    with :meth:`related`: two related by construction and a third that may
    be or not, so that a law runs in both directions.

    Example
    -------
    >>> from discopy.closed.monoidal import Ty, TermBase
    >>> X = Ty("X")
    >>> f, g = (X << X)("f"), (X << X)("g")
    >>> terms = X(lambda x: f(x)), X(lambda y: f(y)), g
    >>> assert TermBase.equivalent(*terms[:2])
    >>> assert not TermBase.equivalent(terms[0], g)
    >>> assert TermBase.transitivity(Related[TermBase](terms))
    """
    Equation: ClassVar[type[Equation]]

    @classmethod
    @abstractmethod
    def related(cls, **params) -> st.SearchStrategy[tuple]:
        """
        Generate three instances: two related by construction and a third
        comparable to them, related or not.
        """

    @classmethod
    def equivalent(cls, *terms) -> bool:
        """ Whether the terms are related, by the ``Equation``. """
        return bool(cls.Equation(*terms))

    @axiom
    # the testable.Equation the axiom checks, not the class attribute
    # pylint: disable-next=undefined-variable
    def reflexivity(cls, term: Self) -> Equation:
        """ A term is related to itself. """
        return cls.Equation(term, term)

    @axiom
    # the testable.Equation the axiom checks, not the class attribute
    # pylint: disable-next=undefined-variable
    def symmetry(cls, terms: Related[Self]) -> Equation:
        """ A term is related to another exactly when the other is to it. """
        first, _, third = terms
        return Equation(
            cls.equivalent(first, third), cls.equivalent(third, first))

    @axiom
    # the testable.Equation the axiom checks, not the class attribute
    # pylint: disable-next=undefined-variable
    def transitivity(cls, terms: Related[Self]) -> Equation:
        """
        Terms related to each other are related to the same terms: a third
        term is related to the first exactly when it is to the second,
        which is transitivity in both directions given symmetry.
        """
        first, second, third = terms
        return Equation(
            cls.equivalent(first, third), cls.equivalent(second, third))
