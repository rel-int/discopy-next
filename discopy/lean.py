"""
The categories of :mod:`~discopy.abc` compiled to definitions of `Lean
<https://lean-lang.org>`_, read off the classes themselves.

Each :class:`~discopy.testable.Declaration` of a class is evaluated on
:class:`Term`, symbols that record what is done to them, instead of the
morphisms of a category. A class compiles to a Lean ``class`` on a type
``C1`` of raw arrows, typed extrinsically by a judgement ``f : A ⟶ B`` on
objects ``C0`` and compared up to a chosen ``Setoid``, as the Python types
its arrows by ``dom`` and ``cod`` and compares them by ``==``:

- a :class:`~discopy.testable.Rule` that concludes an operation applied to
  its premises types that operation, which takes and returns typed arrows
  ``Hom C1 A B``, e.g. ``cut`` gives ``comp : Hom C1 A B → Hom C1 B C →
  Hom C1 A C``,
- an :class:`~discopy.testable.Axiom` is a law that compares the raw arrows
  of its sides, each typed by the rules of its operations, see
  :class:`Checker`,
- the objects of a monoidal category are themselves the arrows of a
  :class:`~discopy.abc.ColouredMonoid`, typed by colours ``K`` and equal on
  the nose, see :func:`bound`,
- a class may specialise its objects, e.g. to ``Nat`` for
  :class:`~discopy.abc.PRO`, see :func:`ob_type`.

Only definitions are compiled, with the hand-written proofs of the laws a
class declares admissible, see :func:`admissible`: the Lean package
``discolean/`` gives the structures of the diagrams of DisCoPy and proves
theorems about them, and checks every definition compiled here, see
:func:`generate`.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Term
    Checker
    Unsupported
    Ty
    Lean
    Scope

.. admonition:: Functions

    .. autosummary::
        :template: function.rst
        :nosignatures:
        :toctree:

        declaration
        structure
        functor
        module
        lean_module
        free_categories
        lattice
        generate
        write
        to_lean
"""


from __future__ import annotations

import importlib
import inspect
import itertools
import pkgutil
import re
import sys
from collections.abc import Callable, Hashable, Iterator, Mapping
from contextvars import ContextVar
from dataclasses import dataclass, field, replace
from functools import cache, reduce
from pathlib import Path
from typing import Any, Self, TypeVar, get_args, get_origin

from discopy import abc, cat, monoidal, rewrite, rig
from discopy.utils import assert_isparallel, factory_name
from discopy.testable import (
    Atom, Axiom, Declaration, Equation, Hom, Inequation, Obj, Rule,
    TestableGeneric, Var,
    position, substitute)

LEAN_NAMES = {"then": "comp", "__add__": "add", "__neg__": "neg"}
""" The Lean names of methods whose own name is a keyword there. """

SORTS = {Obj: "Ob", Atom: "Ob"}
""" The Lean type of a variable, from the sort its bound states. """


CLASS: ContextVar[type | None] = ContextVar("CLASS", default=None)
""" The class whose declaration is being evaluated, see :func:`apply`. """


class Unsupported(Exception):
    """ A declaration the compiler does not translate, with the reason. """


@dataclass(frozen=True)
class Term:
    """
    A symbol that records what is done to it: a method called on a term, or
    on the category, is a term with that method as symbol, the term and the
    arguments as arguments, and the sort of the result.

    Parameters:
        symbol : The variable, or the name of the method.
        args : The arguments of the method, terms or numbers.
        sort : ``"Ob"`` for an object, ``"Hom"`` for a morphism.
        applied : Whether the symbol is a method rather than a variable.

    >>> f, g = Term("f"), Term("g")
    >>> print((f >> g).dom)
    dom (comp f g)
    """
    symbol: str
    args: tuple = ()
    sort: str = "Hom"
    applied: bool = False

    def __str__(self):
        args = (f"({arg})" if isinstance(arg, Term) and arg.args else str(arg)
                for arg in self.args)
        return " ".join((self.name, *args))

    @property
    def name(self) -> str:
        """ The Lean name of the symbol: ``Ob`` after one returning objects
        from objects, as ``tensorOb`` is the tensor of objects. """
        name = LEAN_NAMES.get(self.symbol, self.symbol)
        is_object_operation = self.applied and self.sort == "Ob" and all(
            isinstance(arg, Term) and arg.sort == "Ob" for arg in self.args)
        return f"{name}Ob" if is_object_operation else name

    @property
    def signature(self) -> str:
        """ The Lean type of the head, e.g. ``Hom → Hom → Hom``. """
        return " → ".join([
            arg.sort if isinstance(arg, Term) else "Nat"
            for arg in self.args] + [self.sort])

    def operations(self) -> dict[str, str]:
        """ The signature of each operation the term applies. """
        result = {self.name: self.signature} if self.applied else {}
        for arg in self.args:
            if isinstance(arg, Term):
                result.update(arg.operations())
        return result

    def __getattr__(self, name):
        if name.startswith("_"):
            raise AttributeError(name)
        if name in ("dom", "cod", "l", "r", "head", "tail"):
            return Term(name, (self, ), "Ob" if name in ("dom", "cod")
                        else self.sort, True)
        return lambda *args, **kwargs: apply(name, (self, *args), kwargs,
                                             self.sort)

    def __matmul__(self, other):
        """
        The tensor, whiskering an object beside a morphism into its identity
        as ``@`` does on a
        :class:`~discopy.abc.MonoidalCategory`.
        """
        left, right = (
            apply("id", (term, ), {}, "Hom") if term.sort == "Ob"
            and {self.sort, other.sort} == {"Ob", "Hom"} else term
            for term in (self, other))
        return left.tensor(right)

    def __rshift__(self, other):
        return self.then(other)

    def __add__(self, other):
        return apply("__add__", (self, other), {}, self.sort)

    def __neg__(self):
        return apply("__neg__", (self, ), {}, self.sort)

    def __lshift__(self, other):
        return other.then(self)

    def __len__(self):
        raise Unsupported("it takes the length of a symbol")

    def __getitem__(self, key):
        raise Unsupported("it slices a symbol")


def apply(name, args, kwargs, sort) -> Term:
    """
    The term of a method applied. The keywords that the abstract method
    requires, see :func:`required`, are arguments of the operation like any
    other, in the order it declares them: ``f.feedback(dom=x, cod=y, mem=m)``
    is ``feedback f x y m``. A call with any other keyword is an operation of
    its own, named after the method and those keywords in the order given,
    their values its last arguments: ``f.trace(mem=m)`` is ``traceMem f m``.
    A keyword that is true names the operation and is no argument of it,
    one that is false is left out.

    >>> f, x, m = Term("f"), Term("x", sort="Ob"), Term("m", sort="Ob")
    >>> term = f.trace(mem=m, left=True)
    >>> print(term, ":", term.signature)
    traceMemLeft f m : Hom → Ob → Hom
    >>> from discopy.abc import FeedbackCategory
    >>> token = CLASS.set(FeedbackCategory)
    >>> term = f.feedback(mem=m, dom=x, cod=x, left=True)
    >>> print(term, ":", term.signature)
    feedbackLeft f x x m : Hom → Ob → Ob → Ob → Hom
    >>> CLASS.reset(token)
    """
    args = (*args, *defaults(name, args, kwargs))
    flags = {key for key, value in kwargs.items() if isinstance(value, bool)}
    for key, value in kwargs.items():
        if key not in flags and not isinstance(value, Term):
            raise Unsupported(f"it calls {name} with {key}={value!r}")
    given = [key for key in required(name) if key in kwargs]
    values = [kwargs[key] for key in given] + [
        value for key, value in kwargs.items()
        if key not in flags and key not in given]
    name += "".join(key.title().replace("_", "") for key, value
                    in kwargs.items()
                    if key not in given and (key not in flags or value))
    return Term(name, (*args, *values), sort, True)


def required(name: str) -> tuple[str, ...]:
    """
    The keywords that the abstract method of that name requires in the class
    being evaluated, see :data:`CLASS`, i.e. its keyword-only parameters
    with no default: none when the class has no such abstract method.

    >>> from discopy.abc import FeedbackCategory, TracedCategory
    >>> token = CLASS.set(TracedCategory)
    >>> assert required("feedback") == ("dom", "cod", "mem")
    >>> assert required("trace") == () == required("delay")
    >>> CLASS.reset(token)
    """
    for base in getattr(CLASS.get(), "__mro__", ()):
        function = vars(base).get(name)
        function = getattr(function, "__func__", function)
        if getattr(function, "__isabstractmethod__", False):
            return tuple(
                parameter.name for parameter
                in inspect.signature(function).parameters.values()
                if parameter.kind == parameter.KEYWORD_ONLY
                and parameter.default is parameter.empty)
    return ()


def defaults(name, args, kwargs) -> tuple:
    """
    The default numbers of a call with no keywords to a method of the class
    being evaluated, see :data:`CLASS`, after its positional arguments, so
    that ``f.delay()`` is ``f.delay(1)``. It stops at the first default
    that is not a number, e.g. ``left=False`` of a trace.
    """
    function = getattr(CLASS.get(), name, None)
    if kwargs or function is None:
        return ()
    parameters = list(inspect.signature(function).parameters.values())
    result = []
    for parameter in parameters[len(args):]:
        default = parameter.default
        if parameter.kind != parameter.POSITIONAL_OR_KEYWORD\
                or not isinstance(default, int) or isinstance(default, bool):
            break
        result.append(default)
    return tuple(result)


class Symbolic:
    """
    The category or the objects of an abstract class as symbols: calling
    one of its class methods is a term of the sort its annotation returns,
    and calling the objects themselves, including through the ``ob``
    factory, is the unit.

    >>> print(Symbolic(abc.MonoidalCategory).ob())
    unitOb
    """
    def __init__(self, cls: type):
        self.cls = cls

    def __call__(self, *args):
        return apply("unit", args, {}, "Ob")

    def Equation(self, *terms):
        """
        The equation of the terms, unchecked.

        Example
        -------
        >>> from discopy.abc import Category
        >>> assert Symbolic(Category).Equation(1, 2) == Equation(1, 2)
        """
        return Equation(*terms)

    @property
    def ob(self) -> Symbolic:
        """
        The objects of the category, whose unit is that of the category.

        Example
        -------
        >>> from discopy.abc import MonoidalCategory
        >>> print(Symbolic(MonoidalCategory).ob.unit())
        unitOb
        """
        return Objects(self.cls)

    def tuple_equation(self, *terms):
        """
        The equation of tuples of terms, unchecked, Lean comparing tuples
        component by component.

        Example
        -------
        >>> from discopy.abc import Category
        >>> assert Symbolic(Category).tuple_equation((1, 2), (1, 2))\\
        ...     == Equation((1, 2), (1, 2))
        """
        return Equation(*terms)

    def __getattr__(self, name):
        if name.startswith("_"):
            raise AttributeError(name)
        if name == "ob":
            return self
        if not hasattr(self.cls, name):
            raise Unsupported(f"{name} is not declared")
        returns = inspect.signature(
            getattr(self.cls, name)).return_annotation
        sort = {"C0": "Ob", "C1": "Hom", "Self": "Hom"}.get(
            getattr(returns, "__name__", returns))
        if sort is None:
            raise Unsupported(f"{name} returns {returns}")
        return lambda *args, **kwargs: apply(name, args, kwargs, sort)


class Objects(Symbolic):
    """
    The objects of an abstract class as a symbol: their :meth:`unit` is the
    unit of the category, as calling them is.

    Example
    -------
    >>> from discopy.abc import MonoidalCategory
    >>> objects = Objects(MonoidalCategory)
    >>> assert objects.unit() == objects()
    """
    def unit(self) -> Term:
        """ The unit of the objects, see :meth:`Symbolic.__call__`. """
        return self()


@dataclass
class Compiled:
    """
    A declaration evaluated on symbols, see :func:`declaration`.

    Parameters:
        output : What it evaluates to on the symbols.
        objects : The name of each object it quantifies over.
        arrows : The name, the domain and the codomain of each morphism it
            quantifies over.
        result : The boundary its return annotation states.
    """
    output: Any
    objects: tuple = ()
    arrows: tuple = ()
    result: tuple = ()

    @property
    def explicit(self) -> tuple[str, ...]:
        """
        The objects that the boundary of no morphism mentions, i.e. the
        ones Lean cannot infer, which it takes as explicit arguments.

        >>> declaration(abc.Category, abc.Category.ax).explicit
        ('X',)
        >>> declaration(abc.Category, abc.Category.cut).explicit
        ()
        """
        mentioned = {
            leaf.symbol for _, dom, cod in self.arrows
            for leaf in (*leaves(dom), *leaves(cod))
            if isinstance(leaf, Term)}
        return tuple(name for name in self.objects if name not in mentioned)

    def operations(self) -> dict[str, str]:
        """ The signature of each operation the declaration applies. """
        result = {}
        terms = self.output.terms if isinstance(self.output, Inequation)\
            else (self.output, )
        boundaries = [side for _, *sides in self.arrows for side in sides]
        for term in flatten((*terms, *boundaries, self.result)):
            if isinstance(term, Term):
                result.update(term.operations())
        return result


def flatten(value) -> list:
    """
    The terms of nested tuples, in order.

    >>> flatten((1, (2, (3, ))))
    [1, 2, 3]
    """
    if not isinstance(value, tuple):
        return [value]
    return [term for item in value for term in flatten(item)]


def leaves(term) -> list:
    """
    The variables, the colours and the numbers of a term, in order.

    >>> f, g = Term("f"), Term("g")
    >>> print(*leaves(f >> g.delay(2)))
    f g 2
    """
    if not isinstance(term, Term) or not term.applied:
        return [term]
    return [leaf for arg in term.args for leaf in leaves(arg)]


def instantiate(term, binding: dict):
    """
    A term with its variables replaced by what they are bound to.

    >>> A, B = Term("A", sort="Ob"), Term("B", sort="Ob")
    >>> print(instantiate(A @ B, {"A": B, "B": A}))
    tensorOb B A
    """
    if not isinstance(term, Term):
        return term
    if term.applied:
        return replace(term, args=tuple(
            instantiate(arg, binding) for arg in term.args))
    if term.symbol not in binding:
        raise Unsupported(f"nothing binds {term}")
    return binding[term.symbol]


def variables(cls: type, decl: Declaration) -> tuple[dict, list]:
    """
    The scope a declaration of an abstract class is evaluated in, the
    category and its objects as :class:`Symbolic`, and the names of its
    objects: each type parameter of sort ``Obj`` or ``Atom``.
    """
    category = Symbolic(cls)
    scope: dict = {Self: category}
    for klass in cls.__mro__:
        for parameter in getattr(klass, "__type_params__", ()):
            index = position(parameter, cls)
            if index is not None:
                scope[parameter] = Symbolic(cls) if index else category
    objects = []
    for parameter in inspect.unwrap(decl.function).__type_params__:
        if get_origin(parameter.__bound__) not in SORTS:
            raise Unsupported(f"{parameter} is not an object")
        scope[parameter] = Term(parameter.__name__, (), "Ob")
        objects.append(parameter.__name__)
    return scope, objects


def declaration(cls: type, decl: Declaration) -> Compiled:
    """
    A declaration of an abstract class evaluated on symbols, see
    :func:`variables`: a premise ``Hom[C1, A, B]`` is a morphism with its
    boundary and ``Var[C0, x]`` the object ``x``.

    >>> from discopy.abc import Category
    >>> compiled = declaration(Category, Category.associativity)
    >>> print(compiled.output)
    Equation(comp (comp f g) h, comp f (comp g h))
    """
    token = CLASS.set(cls)
    try:
        return evaluate(cls, decl.bind(cls))
    finally:
        CLASS.reset(token)


def evaluate(cls: type, decl: Declaration) -> Compiled:
    """ The body of :func:`declaration`, with :data:`CLASS` set. """
    scope, objects = variables(cls, decl)
    arguments, arrows = {}, []
    for parameter in decl.parameters:
        kind = substitute(decl.annotations()[parameter.name], scope)
        if get_origin(kind) is Var:
            arguments[parameter.name] = get_args(kind)[1]
        elif get_origin(kind) is Hom:
            arguments[parameter.name] = Term(parameter.name)
            arrows.append((parameter.name, *get_args(kind)[1:]))
        else:
            raise Unsupported(f"it quantifies over {kind}")
    output = decl.function(scope[Self], **arguments)
    if output is NotImplemented:
        return Compiled(output)
    if isinstance(decl, Axiom) and not isinstance(output, Equation):
        raise Unsupported(f"it evaluates to {output!r}")
    result = result_boundaries(substitute(decl.annotations()["return"], scope))
    return Compiled(output, tuple(objects), tuple(arrows), result)


def result_boundaries(annotation) -> tuple:
    """
    The hom boundaries in a rule or equation's return annotation.

    >>> result_boundaries(abc.Category.cut.annotations()["return"])
    (A, C)
    >>> result_boundaries(abc.Category.unitality.annotations()["return"])
    (A, B)
    """
    origin, args = get_origin(annotation), get_args(annotation)
    if origin is Equation:
        return result_boundaries(args[0])
    if origin is Hom:
        return args[1:]
    if origin is tuple:
        return tuple(map(result_boundaries, args))
    return ()


@cache
def declarations(cls: type) -> dict[str, tuple[Declaration, Compiled]]:
    """
    The rules then the axioms a class states itself, evaluated on symbols,
    leaving out the axioms it declares inapplicable.
    """
    result = {}
    for kind in (Rule, Axiom):
        for name, value in vars(cls).items():
            if isinstance(value, kind):
                compiled = declaration(cls, value)
                if compiled.output is not NotImplemented:
                    result[name] = (value, compiled)
    return result


RIGS = (rig.CMonCategory, rig.Rig, rig.Ring)
""" The classes of :mod:`~discopy.rig` that state the laws of a rig, compiled
after those of :mod:`~discopy.abc`: the others are rigs. """


def compiles(cls) -> bool:
    """
    Whether :func:`generate` compiles a class: an abstract category of
    :mod:`~discopy.abc` or one of the :data:`RIGS`.

    >>> assert compiles(abc.Category) and compiles(rig.Rig)
    >>> assert not compiles(rig.Natural) and not compiles(abc.Nat)
    """
    return cls in RIGS or isinstance(cls, type)\
        and issubclass(cls, abc.Category) and cls.__module__ == abc.__name__\
        and inspect.isabstract(cls)


def bases(cls: type) -> list[type]:
    """ The classes a class extends that :func:`generate` compiles. """
    return [base for base in cls.__bases__ if compiles(base)]


def levels(cls: type) -> list[type]:
    """
    The classes of :mod:`~discopy.abc` a class is or extends, the one that
    extends nothing first.

    >>> print(*(level.__name__ for level in levels(abc.MonoidalCategory)))
    Category Precategory PremonoidalCategory MonoidalCategory
    """
    return [klass for klass in reversed(cls.__mro__) if compiles(klass)]


OBJECTS = {abc.Nat: "Nat", type(None): "Unit"}
""" The Lean type of the objects a class specialises its bases to. """


def ob_type(cls: type) -> str:
    """
    The Lean type of the objects of an abstract class: ``Ob``, unless it or
    one of its bases specialises them, e.g. :class:`~discopy.abc.PRO` to
    ``Nat`` and :class:`~discopy.abc.Monoid` to the single object ``Unit``.

    >>> print(ob_type(abc.PROB), ob_type(abc.Group), ob_type(abc.Category))
    Nat Unit Ob
    """
    found = set()
    for base in getattr(cls, "__orig_bases__", ()):
        origin, args = get_origin(base) or base, get_args(base)
        if origin not in bases(cls):
            continue
        if len(origin.__type_params__) < 2 or isinstance(args[0], TypeVar):
            found.add(ob_type(origin))
        elif args[0] in OBJECTS:
            found.add(OBJECTS[args[0]])
        else:
            raise Unsupported(f"its objects are {args[0]}")
    if len(found) > 1:
        raise Unsupported(f"its objects are {' and '.join(sorted(found))}")
    return found.pop() if found else "Ob"


def bound(cls: type) -> type | None:
    """
    The class the objects of an abstract class are themselves the arrows
    of, the bound of its ``C0``, or :obj:`None`: the types of a monoidal
    category are a :class:`~discopy.abc.ColouredMonoid`, with the colours
    of the regions as objects.

    >>> print(bound(abc.PRO).__name__, bound(abc.DaggerCategory))
    ColouredMonoid None
    """
    for level in reversed(levels(cls)):
        for parameter in level.__type_params__:
            if parameter.__name__ == "C0" and parameter.__bound__ is not None:
                return parameter.__bound__
    return None


def type_arguments(cls: type, prime: str = "") -> str:
    """
    The Lean arguments of a class: its arrows ``C1``, before them its
    objects ``C0`` unless it specialises them, and before those their
    colours ``K`` when the objects are arrows themselves, see :func:`bound`.

    >>> for cls in (abc.Category, abc.Monoid, abc.BraidedCategory, abc.PRO):
    ...     print(type_arguments(cls))
    C0 C1
    C1
    K C0 C1
    C1
    """
    if ob_type(cls) != "Ob":
        return f"C1{prime}"
    colours = f"K{prime} " if bound(cls) else ""
    return f"{colours}C0{prime} C1{prime}"


def instances(cls: type, prime: str = "") -> str:
    """
    The Lean binders of an instance of a class: a class whose objects are
    arrows asks for them as an instance of their :func:`bound`, equal on
    the nose.

    >>> print(instances(abc.SpacialCategory))
    [ColouredMonoid K C0] [OnTheNose C0] [SpacialCategory K C0 C1]
    >>> print(instances(abc.Precategory))
    [Category K C0] [OnTheNose C0] [Precategory K C0 C1]
    """
    objects = (f"[{bound(cls).__name__} K{prime} C0{prime}] "
               f"[OnTheNose C0{prime}] ") if bound(cls) else ""
    return f"{objects}[{cls.__name__} {type_arguments(cls, prime)}]"


def specialise(cls: type, text: str) -> str:
    """
    Lean text about a class with its objects replaced by the ones it
    specialises them to, on a single colour when they are arrows.

    >>> print(specialise(abc.PRO, instances(abc.MonoidalCategory)))
    [MonoidalCategory Unit Nat C1]
    """
    if ob_type(cls) == "Ob":
        return text
    text = re.sub(r"\bC0\b'?", ob_type(cls), re.sub(r"\bK\b'?", "Unit", text))
    given = f"[ColouredMonoid Unit {ob_type(cls)}] [OnTheNose {ob_type(cls)}] "
    return text.replace(given, "")


def group(binders: list[tuple[str, str, bool]]) -> str:
    """
    Lean binders, adjacent ones of one type together, explicit or implicit.

    >>> print(group([("A", "C0", False), ("B", "C0", False),
    ...              ("f", "Hom C1 A B", True)]))
    {A B : C0} (f : Hom C1 A B)
    """
    groups: list[tuple[list[str], str, bool]] = []
    for name, kind, explicit in binders:
        if groups and groups[-1][1:] == (kind, explicit):
            groups[-1][0].append(name)
        else:
            groups.append(([name], kind, explicit))
    return " ".join(
        ("({} : {})" if explicit else "{{{} : {}}}").format(
            " ".join(names), kind) for names, kind, explicit in groups)


def wrap(expression: str) -> str:
    """
    An expression in parentheses when it is an application.

    >>> print(wrap("f"), wrap("comp f g"), wrap("(map f)"))
    f (comp f g) (map f)
    """
    depth, closed = 0, len(expression) - 1
    for index, character in enumerate(expression):
        depth += (character == "(") - (character == ")")
        if depth == 0:
            closed = index
            break
    is_atom = " " not in expression or (
        expression.startswith("(") and closed == len(expression) - 1)
    return expression if is_atom else f"({expression})"


def is_pattern(term) -> bool:
    """
    Whether a term is an operation applied to distinct variables, which is
    how a rule types the operation.

    >>> f, g = Term("f"), Term("g")
    >>> assert is_pattern(f >> g) and not is_pattern(f >> f >> g)
    """
    return isinstance(term, Term) and term.applied and all(
        isinstance(arg, Term) and not arg.applied for arg in term.args)\
        and len(set(term.args)) == len(term.args)


def operation_rule(cls: type, name: str) -> Compiled | None:
    """
    The rule that types an operation, its own or one it inherits: the one
    that concludes the operation applied to its premises.

    >>> print(operation_rule(abc.BraidedCategory, "braid").output)
    braid X Y
    >>> assert operation_rule(abc.Category, "braid") is None
    """
    for level in reversed(levels(cls)):
        for decl, compiled in declarations(level).values():
            if isinstance(decl, Rule) and is_pattern(compiled.output)\
                    and compiled.output.name == name:
                return compiled
    # Dagger has no @rule yet: its abstract operation reverses a hom.
    if name == "dagger" and issubclass(cls, abc.DaggerCategory):
        dom, cod = Term("A", sort="Ob"), Term("B", sort="Ob")
        return Compiled(
            Term("dagger", (Term("f"), ), applied=True),
            objects=("A", "B"), arrows=(("f", dom, cod), ), result=(cod, dom))
    return None


def typing_rule(cls: type, name: str) -> Compiled:
    """
    The :func:`operation_rule` of an operation, which has to have one.

    >>> print(typing_rule(abc.Category, "comp").output)
    comp f g
    """
    rule = operation_rule(cls, name)
    if rule is None:
        raise Unsupported(f"{name} has no typing rule")
    return rule


def abstract(cls: type) -> list[str]:
    """
    The Lean names of the abstract methods a class declares that return a
    morphism, leaving out those that take keywords, each call of which is an
    operation of its own, see :func:`apply`.

    >>> abstract(abc.Category), abstract(rig.CMonCategory)
    (['id', 'comp'], ['add', 'zero'])
    """
    result = []
    for name, value in vars(cls).items():
        if not getattr(getattr(value, "__func__", value),
                       "__isabstractmethod__", False):
            continue
        function = getattr(value, "fget", None) or getattr(cls, name)
        signature = inspect.signature(function)
        if any(parameter.kind == parameter.KEYWORD_ONLY
               for parameter in signature.parameters.values()):
            continue
        returns = signature.return_annotation
        returns = getattr(returns, "__name__", returns)
        if returns != "C1":
            raise Unsupported(f"{name} returns {returns}")
        result.append(LEAN_NAMES.get(name, name))
    return result


@cache
def operations(cls: type) -> dict[str, type]:
    """
    The operations on morphisms of a class, each with the class that
    declares it: those of its bases, those its rules and axioms apply and
    its abstract methods. A rule has to type each one.

    >>> for name, owner in operations(abc.BraidedCategory).items():
    ...     print(name, owner.__name__)
    id Category
    comp Category
    whiskerLeft Precategory
    whiskerRight Precategory
    tensor PremonoidalCategory
    braid BraidedCategory
    braid_inverse BraidedCategory
    """
    result: dict[str, type] = {}
    for base in bases(cls):
        result.update(operations(base))
    found = [name for _, compiled in declarations(cls).values()
             for name, signature in compiled.operations().items()
             if signature.endswith("Hom")]
    for name in found + abstract(cls):
        typing_rule(cls, name)
        result.setdefault(name, cls)
    return result


@dataclass
class Checker:
    """
    The types of the terms of one declaration of a class, and their Lean.

    In a class whose objects are themselves arrows, see :func:`bound`, an
    object is typed by the colours on either side of it: checking a term
    unifies the colours its operations ask to be equal, e.g. those between
    the two objects of a tensor or of a composite, and then names each
    class of colours. A
    unit is tagged by its colour, so that two units of a law need not be on
    the same one. Where an operation asks two types to be equal that are so
    by the laws of the monoid and not by syntax, the morphism is cast.

    Parameters:
        cls : The class the declaration is stated of.
        arrows : The domain and the codomain of each morphism variable.
        parent : The union-find of the colours.
        fresh : The colours of the units, yet to be unified.
        names : The name of each class of colours, once it is printed.

    >>> decl = abc.PremonoidalCategory.tensor_whiskering
    >>> compiled = declaration(abc.PremonoidalCategory, decl)
    >>> checker = Checker.of(abc.PremonoidalCategory, compiled)
    >>> left, right = map(checker.typed, compiled.output.terms)
    >>> print(checker.object_type("A"), "|", checker.object_type("C"))
    Hom C0 a b | Hom C0 b c
    >>> print(checker.relation(left, right))
    (tensor f g).val ≈ (comp (tensor f (id C.val)) (tensor (id B.val) g)).val
    """
    cls: type
    arrows: dict[str, tuple[Term, Term]] = field(default_factory=dict)
    parent: dict = field(default_factory=dict)
    fresh: Iterator[int] = field(default_factory=itertools.count)
    names: dict = field(default_factory=dict)

    @classmethod
    def of(cls, category: type, compiled: Compiled) -> Self:
        """ The checker of a declaration, with its morphisms typed. """
        checker = cls(category)
        for name, dom, cod in compiled.arrows:
            sides = checker.object(dom), checker.object(cod)
            checker.parallel(*sides)
            checker.arrows[name] = sides
        return checker

    @property
    def coloured(self) -> bool:
        """ Whether the objects of the class are themselves arrows. """
        return bound(self.cls) is not None

    @property
    def products(self) -> dict[str, str]:
        """
        The Lean of each product of two objects: the objects of a
        :class:`~discopy.abc.Precategory` are the arrows of a category and
        compose with ``then``, those of a monoidal category are a coloured
        monoid, with a ``tensor`` too.

        >>> print(*Checker(abc.Precategory).products)
        then
        >>> print(*Checker(abc.BraidedCategory).products)
        then tensor
        """
        monoid = issubclass(bound(self.cls) or object, abc.ColouredMonoid)
        return {"then": "Category.comp"} | (
            {"tensor": "ColouredMonoid.tensor"} if monoid else {})

    def find(self, colour):
        """ The representative of the class of a colour. """
        while colour in self.parent:
            colour = self.parent[colour]
        return colour

    def union(self, left, right) -> None:
        """ Make two colours the same. """
        left, right = self.find(left), self.find(right)
        if left != right:
            self.parent[right] = left

    def name(self, colour) -> str:
        """ The name of a colour, the next letter when it has none yet. """
        return self.names.setdefault(
            self.find(colour), "abcdefghijklmnopq"[len(self.names)])

    def tag(self, term: Term) -> Term:
        """
        An object with each of its units tagged by a fresh colour, the
        boundary of a morphism read off its type and a tensor made binary:
        the objects of a :class:`~discopy.abc.Precategory` compose with
        ``then``, those of a monoidal category with ``tensor`` too.
        """
        if not term.applied:
            return term
        if term.symbol in ("dom", "cod") and isinstance(term.args[0], Term):
            sides = self.check(term.args[0])[1:]
            return sides[term.symbol == "cod"]
        if not self.coloured or term.symbol not in (*self.products, "unit"):
            raise Unsupported(f"its objects have no {term.symbol}")
        if term.symbol in self.products:
            return reduce(
                lambda left, right: replace(term, args=(left, right)),
                map(self.tag, term.args))
        if any(isinstance(arg, Term) for arg in term.args):
            raise Unsupported(f"it takes the unit of {term.args[0]}")
        return term if term.args else replace(term, args=(next(self.fresh), ))

    def colour(self, term: Term) -> tuple:
        """ The colours on either side of a tagged object. """
        if not term.applied:
            return ("dom", term.symbol), ("cod", term.symbol)
        if term.symbol == "unit":
            return term.args[0], term.args[0]
        left, right = map(self.colour, term.args)
        self.union(left[1], right[0])
        return left[0], right[1]

    def object(self, term: Term) -> Term:
        """ An object tagged, with the colours inside it unified. """
        tagged = self.tag(term)
        if self.coloured:
            self.colour(tagged)
        return tagged

    def parallel(self, left: Term, right: Term) -> None:
        """ Give two objects the same colours on either side. """
        if self.coloured:
            for one, other in zip(self.colour(left), self.colour(right)):
                self.union(one, other)

    def bind(self, pattern: Term, actual: Term, binding: dict) -> tuple:
        """
        Bind the variable a rule types one side of a premise with to the
        object on that side, or to what bound it first: the pair of what the
        side is and what the rule expects it to be.
        """
        if pattern.applied:
            raise Unsupported(f"a rule takes a morphism at {pattern}")
        expected = binding.setdefault(pattern.symbol, actual)
        self.parallel(expected, actual)
        return actual, expected

    def check(self, term) -> tuple[Term, Term, Term]:
        """
        A morphism typed by the rule of each of its operations: the term,
        with its objects tagged and each morphism an operation takes cast to
        what its rule expects, then its domain and its codomain.
        """
        if not isinstance(term, Term) or term.sort != "Hom":
            raise Unsupported(f"{term} is not a morphism")
        if not term.applied:
            if term.symbol not in self.arrows:
                raise Unsupported(f"{term} has no type")
            return term, *self.arrows[term.symbol]
        rule = typing_rule(self.cls, term.name)
        if len(rule.output.args) != len(term.args):
            raise Unsupported(f"{term.name} has no typing rule")
        premises = {name: sides for name, *sides in rule.arrows}
        binding: dict = {}
        args = []
        for formal, actual in zip(rule.output.args, term.args):
            if formal.symbol in premises:
                actual, *sides = self.check(actual)
                casts = tuple(
                    self.bind(pattern, side, binding) for pattern, side
                    in zip(premises[formal.symbol], sides))
                args.append(Term("cast", (actual, casts), applied=True))
            elif isinstance(actual, Term) and actual.sort == "Ob":
                binding[formal.symbol] = self.object(actual)
                args.append(binding[formal.symbol])
            else:
                raise Unsupported(f"{term.name} takes {actual}")
        boundaries = [
            tuple(self.object(instantiate(side, binding)) for side in sides)
            for sides in (*premises.values(), rule.result)]
        for sides in boundaries:
            self.parallel(*sides)
        dom, cod = boundaries[-1]
        return replace(term, args=tuple(args)), dom, cod

    def typed(self, term, result: tuple = ()):
        """
        A side of a law typed, its tuples componentwise: a morphism has the
        colours of the boundary the law declares, see :meth:`check`.
        """
        if isinstance(term, tuple):
            nested = len(result) == len(term) and all(
                isinstance(sides, tuple) for sides in result)
            return tuple(map(
                self.typed, term, result if nested else ((), ) * len(term)))
        if isinstance(term, Term) and term.sort == "Ob":
            return self.object(term)
        typed, *sides = self.check(term)
        if len(result) == 2 and all(isinstance(x, Term) for x in result):
            for side, declared in zip(sides, result):
                self.parallel(side, self.object(declared))
        return typed

    def canonical(self, term):
        """ An object with each unit on the representative of its colour. """
        if not isinstance(term, Term) or not term.applied:
            return term
        if term.symbol == "unit":
            return replace(term, args=(self.find(term.args[0]), ))
        return replace(term, args=tuple(map(self.canonical, term.args)))

    def variable(self, name: str, kind: str, mode: str) -> str:
        """
        A variable as it is, primed when it is a morphism in the mode
        ``"prime"``, or its image by a functor in the mode ``"image"``.
        """
        if mode == "prime" and kind == "arrow":
            return f"{name}'"
        if mode != "image":
            return name
        return {"arrow": f"(map {name})", "colour": f"(ob.ob {name})",
                "object": f"(ob.map {name})" if self.coloured
                else f"(ob {name})"}[kind]

    def render_object(self, term: Term, raw: bool, mode: str = "") -> str:
        """
        The Lean of an object: an element of ``C0`` when ``raw``, else,
        where the objects are coloured, a hom of the monoid they form.
        """
        if not self.coloured:
            return self.variable(term.symbol, "object", mode)
        if not term.applied:
            text = self.variable(term.symbol, "object", mode)
        elif term.symbol == "unit":
            colour = self.variable(self.name(term.args[0]), "colour", mode)
            objects = "C0'" if mode == "image" else "C0"
            text = f"(ColouredMonoid.unit {colour})"\
                if "tensor" in self.products\
                else f"(Category.id (C1 := {objects}) {colour})"
        else:
            text = "({} {} {})".format(self.products[term.symbol], *(
                self.render_object(arg, False, mode) for arg in term.args))
        return f"{text}.val" if raw else text

    def render(self, term: Term, qualify: bool = False, mode: str = "") -> str:
        """
        The Lean of a checked morphism, each operation qualified by the
        class that declares it when ``qualify``, i.e. outside that class.
        """
        if not term.applied:
            return self.variable(term.symbol, "arrow", mode)
        if term.symbol == "cast":
            arrow, sides = term.args
            proofs = [
                "rfl" if self.canonical(actual) == self.canonical(expected)
                else "(by simp)" for actual, expected in sides]
            inner = self.render(arrow, qualify, mode)
            if proofs == ["rfl", "rfl"]:
                return inner
            if not self.coloured:
                raise Unsupported(f"{arrow} has not the type its rule takes")
            return f"{wrap(inner)}.cast {' '.join(proofs)}"
        owner = operations(self.cls)[term.name]
        name = f"{owner.__name__}.{term.name}" if qualify else term.name
        arrows = [arg for arg in term.args if arg.sort == "Hom"]
        if qualify and not arrows:
            name += " (C1 := C1')" if mode == "image" else " (C1 := C1)"
        return " ".join([name, *(
            wrap(self.render(arg, qualify, mode)) if arg.sort == "Hom"
            else self.render_object(arg, bound(owner) is None, mode)
            for arg in term.args)])

    def value(self, term: Term, qualify: bool = False, mode: str = "") -> str:
        """ The raw morphism of a checked one, which a law compares. """
        return f"{wrap(self.render(term, qualify, mode))}.val"

    def relation(self, left, right) -> str:
        """
        The Lean proposition that two sides of a law are equal: ``=``
        between objects, which are equal on the nose, ``≈`` between raw
        morphisms, which are equal up to the ``Setoid`` of their category,
        componentwise on tuples.
        """
        if isinstance(left, tuple):
            return " ∧ ".join(map(self.relation, left, right))
        if left.sort == "Ob":
            return (f"{self.render_object(left, True)} = "
                    f"{self.render_object(right, True)}")
        return f"{self.value(left)} ≈ {self.value(right)}"

    def object_type(self, name: str) -> str:
        """ The Lean type of an object variable. """
        if not self.coloured:
            return "C0"
        dom, cod = self.colour(Term(name, sort="Ob"))
        return f"Hom C0 {self.name(dom)} {self.name(cod)}"

    def hom(self, dom: Term, cod: Term) -> str:
        """ The Lean type of the morphisms between two objects. """
        return (f"Hom C1 {self.render_object(dom, True)} "
                f"{self.render_object(cod, True)}")

    def binders(self, binders: list[tuple[str, str, bool]]) -> str:
        """
        Lean binders after those of the colours they and the statement
        mention, so call it once both are rendered.
        """
        colours = " ".join(self.names.values())
        return " ".join(filter(None, [
            f"{{{colours} : K}}" if colours else "", group(binders)]))


def summary(obj) -> str:
    """
    The first sentence of a docstring, on one line, its reStructuredText
    read as Markdown: it ends with its paragraph, e.g. before an example.

    >>> print(summary(abc.SpacialCategory))
    A spacial category is a `MonoidalCategory` where scalars slide: a \
scalar `s : I -> I` on the left of any morphism is the same scalar on its \
right, see `Selinger10`.
    >>> print(summary(abc.Precategory.whisker_left))
    Whiskering on the left: an arrow after a cell one dimension down.
    """
    paragraph = (inspect.getdoc(obj) or "").split("\n\n")[0]
    doc = " ".join(paragraph.split())
    doc = re.sub(r"`([^`<]*) <([^>]*)>`_", r"[\1](\2)", doc)
    doc = re.sub(r"(:[a-z:]+:)?``?([^`]*)``?", r"`\2`", doc)
    doc = doc.replace("`~", "`").replace("`t:`", "`")
    sentence = re.split(r"(?<=[a-z`)])\.\s+(?=[A-Z])", doc)[0]
    return sentence.rstrip(".") + "."


def parameters(cls: type, prime: str = "", out: bool = True) -> str:
    """
    The Lean binders of the types of a class, without its instances: the
    types its arrows determine are ``outParam`` unless ``out`` is false, as
    in its :func:`functor`.

    >>> print(parameters(abc.Category))
    (C0 : outParam (Type u)) (C1 : Type v)
    >>> print(parameters(abc.PRO), "|", parameters(abc.BraidedCategory, "'"))
    (C1 : Type v) | (K' : Type w') (C0' : Type u') (C1' : Type v')
    """
    universes = {"K": "w", "C0": "u", "C1": "v"}
    names = type_arguments(cls).split()
    return " ".join(
        ("({} : outParam (Type {}))" if out and not prime and name != "C1"
         else "({} : Type {})").format(name + prime, universes[name] + prime)
        for name in names)


def boundary(checker: Checker, rule: Compiled) -> tuple[Term, Term]:
    """
    The boundary a rule concludes, typed by a checker of the rule.

    >>> rule = typing_rule(abc.PremonoidalCategory, "tensor")
    >>> checker = Checker.of(abc.PremonoidalCategory, rule)
    >>> print(*boundary(checker, rule), sep=" | ")
    tensorOb A C | tensorOb B D
    """
    dom, cod = map(checker.object, rule.result)
    checker.parallel(dom, cod)
    return dom, cod


def premises(checker: Checker, compiled: Compiled, arguments=None,
             implicit: bool = False) -> list[tuple[str, str, bool]]:
    """
    The binders of a declaration: its objects, explicit when they are
    ``arguments`` of the operation it types, by default those no boundary
    mentions, then its morphisms.

    >>> rule = typing_rule(abc.Category, "comp")
    >>> for binder in premises(Checker.of(abc.Category, rule), rule):
    ...     print(*binder)
    A C0 False
    B C0 False
    C C0 False
    f Hom C1 A B True
    g Hom C1 B C True
    """
    if arguments is None:
        arguments = compiled.explicit
    return [(name, checker.object_type(name), name in arguments)
            for name in compiled.objects] + [
        (name, checker.hom(*checker.arrows[name]), not implicit)
        for name, _, _ in compiled.arrows]


def signature(cls: type, name: str) -> str:
    """
    The Lean field of an operation, typed by its rule: it takes and returns
    typed arrows, the objects no argument states implicit.

    >>> print(signature(abc.Category, "comp"))
    comp {A B C : C0} (f : Hom C1 A B) (g : Hom C1 B C) : Hom C1 A C
    >>> print(signature(abc.PremonoidalCategory, "tensor"))
    tensor {a b c : K} {A B : Hom C0 a b} {C D : Hom C0 b c} \
(f : Hom C1 A.val B.val) (g : Hom C1 C.val D.val) : \
Hom C1 (ColouredMonoid.tensor A C).val (ColouredMonoid.tensor B D).val
    """
    rule = typing_rule(cls, name)
    checker = Checker.of(cls, rule)
    result = checker.hom(*boundary(checker, rule))
    arguments = [arg.symbol for arg in rule.output.args]
    types = {binder[0]: binder for binder in premises(
        checker, rule, arguments)}
    binders = [types[x] for x in rule.objects if x not in arguments]\
        + [types[x] for x in arguments]
    return f"{name} {checker.binders(binders)} : {result}"


def congruence(cls: type, name: str) -> str | None:
    """
    The Lean field stating that an operation respects the equivalence of
    arrows, or :obj:`None` when it takes no arrow.

    >>> print(congruence(abc.Category, "comp"))
    comp_congruence {A B C : C0} {f f' : Hom C1 A B} {g g' : Hom C1 B C} :
        f.val ≈ f'.val → g.val ≈ g'.val → (comp f g).val ≈ (comp f' g').val
    """
    rule = typing_rule(cls, name)
    if not rule.arrows:
        return None
    checker = Checker.of(cls, rule)
    boundary(checker, rule)
    binders = [
        binder for name_, kind, _ in premises(checker, rule, ())
        for binder in [(name_, kind, False)] + (
            [(f"{name_}'", kind, False)] if name_ in checker.arrows else [])]
    statement = " → ".join(
        [f"{x}.val ≈ {x}'.val" for x, _, _ in rule.arrows] + [
            f"{checker.value(rule.output)} ≈ "
            f"{checker.value(rule.output, mode='prime')}"])
    return (f"{name}_congruence {checker.binders(binders)} :\n"
            f"    {statement}")


def law(cls: type, name: str, compiled: Compiled) -> str:
    """
    The Lean field of an axiom: its sides typed by the rules of their
    operations, their raw arrows compared up to the ``Setoid`` of the class.

    >>> compiled = declaration(abc.Category, abc.Category.associativity)
    >>> print(law(abc.Category, "associativity", compiled))
    associativity {A B C D : C0} (f : Hom C1 A B) (g : Hom C1 B C) \
(h : Hom C1 C D) :
        (comp (comp f g) h).val ≈ (comp f (comp g h)).val
    """
    checker = Checker.of(cls, compiled)
    terms = [checker.typed(term, compiled.result)
             for term in compiled.output.terms]
    binders = premises(checker, compiled)
    statement = " ∧ ".join(map(checker.relation, terms, terms[1:]))
    return f"{name} {checker.binders(binders)} :\n    {statement}"


PROOFS = {abc.MonoidalCategory: {
    "tensor_whiskering": "by\n  intro _ _ _ _ _ _ _ f g\n"
    "  exact Setoid.trans\n"
    "    (tensor_congruence (unitality f).2 (Setoid.symm (unitality g).1))\n"
    "    (Setoid.symm (interchanging f (id _) (id _) g))",
    "left_whiskering": "by\n  intro _ _ _ X _ _ _ f g\n"
    "  exact Setoid.trans (left_whisker_is_tensor X (comp f g))\n"
    "    (Setoid.trans (tensor_congruence\n"
    "      (Setoid.symm (unitality (id X.val)).1) (Setoid.refl _))\n"
    "    (Setoid.trans (Setoid.symm\n"
    "      (interchanging (id X.val) f (id X.val) g))\n"
    "      (comp_congruence (Setoid.symm (left_whisker_is_tensor X f))\n"
    "        (Setoid.symm (left_whisker_is_tensor X g)))))",
    "right_whiskering": "by\n  intro _ _ _ _ _ _ X f g\n"
    "  exact Setoid.trans (right_whisker_is_tensor X (comp f g))\n"
    "    (Setoid.trans (tensor_congruence\n"
    "      (Setoid.refl _) (Setoid.symm (unitality (id X.val)).1))\n"
    "    (Setoid.trans (Setoid.symm\n"
    "      (interchanging f (id X.val) g (id X.val)))\n"
    "      (comp_congruence (Setoid.symm (right_whisker_is_tensor X f))\n"
    "        (Setoid.symm (right_whisker_is_tensor X g)))))"}}
""" The Lean proofs of the laws a class declares admissible, written by hand
until they are compiled from :attr:`~discopy.testable.Axiom.proof`. """


def admissible(cls: type) -> dict[str, str | None]:
    """
    The laws a class proves from its own, i.e. the inherited laws it declares
    :meth:`~discopy.testable.Axiom.admissible`, with their Lean proofs: its
    :func:`structure` gives them as defaults rather than fields, and leaves
    out those with no Lean proof yet.

    >>> print(*admissible(abc.MonoidalCategory))
    tensor_whiskering left_whiskering right_whiskering
    >>> assert not admissible(abc.PremonoidalCategory)
    """
    return {name: PROOFS.get(cls, {}).get(name)
            for name, (decl, _) in declarations(cls).items()
            if isinstance(decl, Axiom) and decl.proof is not None
            and any(isinstance(vars(base).get(name), Axiom)
                    for base in cls.__mro__[1:])}


def structure(cls: type) -> str:
    """
    The Lean class of an abstract category on raw arrows ``C1``, typed
    extrinsically and compared up to a ``Setoid``, extending its bases:
    an operation for each rule that concludes one applied to its premises,
    taking and returning typed arrows, then a law for each axiom and for
    the congruence of each operation. A rule that concludes anything else,
    i.e. a definition, is not compiled yet.

    Parameters:
        cls : An abstract class, e.g. :class:`~discopy.abc.Category`.

    >>> print(structure(abc.DaggerCategory))
    /-- `discopy.abc.DaggerCategory`: A [dagger category]\
(https://ncatlab.org/nlab/show/dagger+category) is a `Category` with a \
method `dagger` for the identity-on-objects contravariant involution, i.e. \
such that `(f >> g).dagger() == g.dagger() >> f.dagger()` and \
`f.dagger().dagger() == f`. -/
    class DaggerCategory (C0 : outParam (Type u)) (C1 : Type v) \
extends Category C0 C1 where
      /-- The dagger rule: the dagger of a morphism. -/
      dagger {A B : C0} (f : Hom C1 A B) : Hom C1 B A
      /-- The dagger is involutive. -/
      dagger_involution {A B : C0} (f : Hom C1 A B) :
          (dagger (dagger f)).val ≈ f.val
      /-- The dagger reverses composition. -/
      dagger_contravariance {A B C : C0} (f : Hom C1 A B) (g : Hom C1 B C) :
          (dagger (comp f g)).val ≈ (comp (dagger g) (dagger f)).val
      /-- `dagger` respects the equivalence of arrows. -/
      dagger_congruence {A B : C0} {f f' : Hom C1 A B} :
          f.val ≈ f'.val → (dagger f).val ≈ (dagger f').val
    """
    name, declared = cls.__name__, declarations(cls)
    for rule, (decl, compiled) in declared.items():
        if isinstance(decl, Rule) and not is_pattern(compiled.output):
            raise Unsupported(f"{rule} concludes {compiled.output}")
    own = [operation for operation, owner in operations(cls).items()
           if owner is cls]
    fields = []
    for operation in own:
        rules = [decl for decl, compiled in declared.values()
                 if isinstance(decl, Rule) and is_pattern(compiled.output)
                 and compiled.output.name == operation]
        python = {lean: python for python, lean in LEAN_NAMES.items()}
        described = rules[0] if rules else vars(cls).get(
            python.get(operation, operation))
        fields.append((summary(described), signature(cls, operation)))
    proved = admissible(cls)
    fields += [(summary(decl), law(cls, law_name, compiled))
               for law_name, (decl, compiled) in declared.items()
               if isinstance(decl, Axiom) and law_name not in proved]
    fields += [(f"`{operation}` respects the equivalence of arrows.", text)
               for operation in own
               if (text := congruence(cls, operation)) is not None]
    fields += [(summary(declared[law_name][0].proof), f"{law_name} := {proof}")
               for law_name, proof in proved.items() if proof is not None]
    extends = ", ".join(
        f"{base.__name__} {type_arguments(base)}" for base in bases(cls))
    given = instances(cls).rsplit("[", 1)[0]
    lines = [f"class {name} {parameters(cls)} {given}".rstrip()
             + f" extends {extends or 'ExtrinsicQuiver C0 C1, Setoid C1'}"
             + (" where" if fields else "")]
    for doc, text in fields:
        lines += [f"  /-- {doc} -/", "  " + text.replace("\n", "\n  ")]
    return "\n".join([
        f"/-- `{cls.__module__}.{name}`: {summary(cls)} -/",
        *(specialise(cls, line) for line in lines)])


def functor(cls: type) -> str:
    """
    The Lean structure of the functors between two structures of a class:
    a map of objects and one of typed arrows that respects their equivalence
    and preserves each operation up to it. Where the objects are themselves
    arrows, the map of objects is a functor of the category they form, which
    preserves the tensor of a coloured monoid since that is its composition.

    Parameters:
        cls : An abstract class, e.g. :class:`~discopy.abc.Category`.

    >>> print(functor(abc.DaggerCategory))
    /-- A functor of `discopy.abc.DaggerCategory`. -/
    structure DaggerCategory.Functor (C0 : Type u) (C1 : Type v) \
(C0' : Type u') (C1' : Type v') [DaggerCategory C0 C1] \
[DaggerCategory C0' C1'] extends toCategory : \
Category.Functor C0 C1 C0' C1' where
      map_dagger {A B : C0} (f : Hom C1 A B) :
          (map (DaggerCategory.dagger f)).val ≈ \
(DaggerCategory.dagger (map f)).val
    """
    name, coloured = cls.__name__, bound(cls) is not None
    parents = [base for base in bases(cls)
               if (bound(base) is not None) == coloured]
    preserved = {operation for base in parents
                 for operation in operations(base)}
    fields = []
    if not parents and coloured:
        objects = "{a b : K} {A B : Hom C0 a b}"
        source, target = "Hom C1 A.val B.val", (
            "Hom C1' (ob.map A).val (ob.map B).val")
        fields.append(f"ob : {bound(cls).__name__}.Functor K C0 K' C0'")
    elif not parents:
        objects, source, target = (
            "{A B : C0}", "Hom C1 A B", "Hom C1' (ob A) (ob B)")
        fields.append("ob : C0 → C0'")
    if not parents:
        fields += [
            f"map {objects} (f : {source}) : {target}",
            f"map_congruence {objects} {{f f' : {source}}} :\n"
            "    f.val ≈ f'.val → (map f).val ≈ (map f').val"]
    for operation in operations(cls):
        if operation in preserved:
            continue
        rule = typing_rule(cls, operation)
        checker = Checker.of(cls, rule)
        boundary(checker, rule)
        binders = premises(checker, rule, [
            arg.symbol for arg in rule.output.args])
        statement = (
            f"(map {wrap(checker.render(rule.output, True))}).val ≈ "
            f"{checker.value(rule.output, True, 'image')}")
        fields.append(f"map_{operation} {checker.binders(binders)} :\n"
                      f"    {statement}")
    extends = ", ".join(
        f"to{base.__name__} : {base.__name__}.Functor {type_arguments(base)} "
        f"{type_arguments(base, chr(39))}" for base in parents)
    lines = [
        f"structure {name}.Functor {parameters(cls, out=False)} "
        f"{parameters(cls, chr(39))} {instances(cls)} "
        f"{instances(cls, chr(39))}"
        + (f" extends {extends}" if extends else "")
        + (" where" if fields else ""),
        *("  " + text.replace("\n", "\n  ") for text in fields)]
    return "\n".join([
        f"/-- A functor of `{cls.__module__}.{name}`. -/",
        *(specialise(cls, line) for line in lines)])


GENERATED = "Generated by `python -m discopy.lean`: do not edit."
""" The line that marks a Lean file as generated by :func:`generate`. """

OBJECTS_MODULE = "DisCoLean.ABC.Objects"
"""
The Lean module, written by hand, of the objects of a class bounded by a
coloured monoid: that they are equal on the nose, their unit and the laws
of their tensor as rewriting rules.
"""

EXTRINSIC = "DisCoLean.Mathlib.CategoryTheory.Extrinsic.Basic"
""" The Lean module of arrows with a typing judgement. """


def module(cls: type) -> str:
    """
    The Lean file of an abstract class: its :func:`structure` and its
    :func:`functor`, importing the files of its bases.

    Parameters:
        cls : An abstract class, e.g. :class:`~discopy.abc.Category`.

    >>> print(*module(abc.Precategory).splitlines()[:2], sep=", ")
    import DisCoLean.ABC.Category, import DisCoLean.ABC.Objects
    """
    imports = [f"DisCoLean.ABC.{base.__name__}" for base in bases(cls)]
    if bound(cls) is not None and not any(map(bound, bases(cls))):
        imports.append(OBJECTS_MODULE)
    return "\n".join([
        *(f"import {name}" for name in imports or [EXTRINSIC]),
        "", "/-!", f"# `{cls.__module__}.{cls.__name__}`",
        "", GENERATED, "-/", "",
        "namespace DisCoLean.ABC", "",
        "open CategoryTheory (ExtrinsicQuiver)",
        "open CategoryTheory.Extrinsic (Hom)", "",
        "universe w u v w' u' v'", "",
        structure(cls), "", functor(cls), "", "end DisCoLean.ABC", ""])


APPLICATIONS = (
    "drawing", "lambek", "neural", "peirce", "photonic", "python", "quantum",
    "tensor")
"""
The subpackages of DisCoPy that apply its free categories rather than add a
level to them, left out of :func:`free_categories`.
"""

MODULE_NAMES = {"copydiscard": "CopyDiscard"}
""" The Lean name of a part of a module's name that is not capitalised. """


def lean_module(name: str) -> str:
    """
    The Lean namespace of a module of DisCoPy, each part of its name
    capitalised.

    Parameters:
        name : The name of the module, without ``discopy.``.

    >>> lean_module("feedback.closed.copydiscard")
    'Feedback.Closed.CopyDiscard'
    """
    return ".".join(
        MODULE_NAMES.get(part, part.capitalize()) for part in name.split("."))


def free_categories(package=None) -> dict[str, type]:
    """
    The free category of each module of DisCoPy that defines one, i.e. its
    subclass of :class:`~discopy.cat.Arrow` named ``Arrow`` or ``Diagram``,
    by the name of the module without ``discopy.``, the
    :data:`APPLICATIONS` left out.

    Parameters:
        package : The package to search, DisCoPy itself by default.

    >>> free_categories()["closed.symmetric"]
    <class 'discopy.closed.symmetric.Diagram'>
    """
    import discopy
    from discopy import cat
    package = package or discopy
    result = {}
    for info in pkgutil.iter_modules(package.__path__, package.__name__ + "."):
        name = info.name.removeprefix("discopy.")
        if name.split(".")[0] in APPLICATIONS:
            continue
        module = importlib.import_module(info.name)
        for attr in ("Arrow", "Diagram"):
            cls = vars(module).get(attr)
            if isinstance(cls, type) and issubclass(cls, cat.Arrow)\
                    and cls.__module__ == info.name:
                result[name] = cls
        if info.ispkg:
            result.update(free_categories(module))
    return dict(sorted(result.items()))


def lattice() -> str:
    """
    The Lean file of the lattice of :func:`free_categories`: each module
    with the modules of the free categories its own extends, as Python's
    bases say, which ``Audit.lean`` fails unless each has a doctrine.

    >>> print(*[line for line in lattice().splitlines() if "Markov," in line])
      (`Markov, [`CopyDiscard]),
    """
    categories = free_categories()
    modules = {cls: name for name, cls in categories.items()}
    rows = [
        f"  (`{lean_module(name)}, ["
        + ", ".join(f"`{lean_module(modules[base])}" for base in cls.__bases__
                    if base in modules) + "]),"
        for name, cls in categories.items()]
    return "\n".join([
        "/-!", "# The lattice of the free categories of DisCoPy", "",
        GENERATED, "",
        "Each module of `discopy` that defines a free category, i.e. a",
        "subclass of `cat.Arrow` named `Arrow` or `Diagram`, by its namespace",
        "in `DisCoLean`, with the modules whose free categories its own",
        "extends, as Python's bases say. `Audit.lean` fails unless each has",
        "a doctrine.", "-/", "",
        "namespace DisCoLean", "",
        "/-- Each module of `discopy` with a free category, and its parents."
        " -/",
        "def lattice : List (Lean.Name × List Lean.Name) := [",
        *rows[:-1], rows[-1][:-1] + "]", "",
        "end DisCoLean", ""])


def generate() -> dict[str, str]:
    """
    The Lean files of the classes of :mod:`~discopy.abc`, then of the
    :data:`RIGS`, by their path in ``discolean/DisCoLean``:
    ``ABC/<Class>.lean`` for each class the compiler translates, see
    :func:`module`, and ``ABC.lean``, which imports
    them and lists the classes it does not translate with the reason, a
    class whose base it does not translate included, and ``Lattice.lean``,
    see :func:`lattice`. Run ``python -m
    discopy.lean discolean/DisCoLean`` to write them, see :func:`write`.

    >>> list(generate())[:3]
    ['ABC/Category.lean', 'ABC/DaggerCategory.lean', \
'ABC/Precategory.lean']
    """
    files, compiled, skipped = {}, set(), []
    for cls in [*vars(abc).values(), *RIGS]:
        if not compiles(cls):
            continue
        missing = [base.__name__ for base in bases(cls)
                   if base not in compiled]
        try:
            if missing:
                raise Unsupported(f"it extends {', '.join(missing)}")
            files[f"ABC/{cls.__name__}.lean"] = module(cls)
            compiled.add(cls)
        except Unsupported as reason:
            skipped.append(f"- `{cls.__name__}`: {reason}")
    files["ABC.lean"] = "\n".join([
        *(f"import DisCoLean.{path[:-5].replace('/', '.')}"
          for path in files), "", "/-!",
        f"# The categories of `{abc.__name__}`",
        "", GENERATED, "",
        "Each class of `discopy.abc`, and each of the rigs of `discopy.rig`,",
        "is a class on raw arrows `C1`, typed extrinsically by objects `C0`",
        "and compared up to a `Setoid`: its operations take and return typed",
        "arrows `Hom C1 A B`, and its laws compare the raw arrows. The",
        "objects of a `Precategory` are themselves the arrows of a",
        "`Category K C0`, equal on the nose, and those of a monoidal category",
        "the arrows of a `ColouredMonoid K C0`. The classes not compiled yet:",
        "", *skipped, "-/", ""])
    files["Lattice.lean"] = lattice()
    return files


def write(root: str) -> None:
    """
    Write the files of :func:`generate` under a directory, and delete the
    generated files there that it no longer generates.

    Parameters:
        root : The directory, e.g. ``discolean/DisCoLean``.

    >>> from tempfile import TemporaryDirectory
    >>> with TemporaryDirectory() as root:
    ...     write(root)
    ...     print(*sorted(path.name for path in Path(root).iterdir()))
    ...     assert Path(root, "ABC", "Category.lean").read_text(
    ...         encoding="utf-8") == generate()["ABC/Category.lean"]
    ABC ABC.lean Lattice.lean
    """
    files = generate()
    for path in Path(root, "ABC").glob("*.lean"):
        stale = f"ABC/{path.name}" not in files
        if stale and GENERATED in path.read_text(encoding="utf-8"):
            path.unlink()
    for name, text in files.items():
        path = Path(root, name)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")


KEYWORDS = {
    "Ob", "Hom", "Type", "Prop", "fun", "let", "have", "show", "from", "at",
    "by", "do", "then", "else", "if", "match", "with", "end", "where", "in",
    "def", "example", "theorem", "variable", "open", "import", "namespace",
    "_", "Sort", "axiom", "abbrev", "opaque", "structure", "class", "extends",
    "instance", "inductive", "coinductive", "deriving", "mutual", "section",
    "universe", "universes", "export", "prelude", "module", "public",
    "private", "initialize", "builtin_initialize", "set_option", "finally",
    "protected", "noncomputable", "partial", "unsafe", "local", "scoped",
    "syntax", "macro", "macro_rules", "elab", "elab_rules", "notation",
    "infix", "infixl", "infixr", "prefix", "postfix", "attribute",
    "as", "hiding", "renaming", "using", "forall", "exists", "for", "return",
    "unless", "while", "repeat", "break", "continue", "try", "catch",
    "sorry", "admit", "nomatch", "calc", "suffices", "include", "omit",
    "termination_by", "decreasing_by", "let_mut", "mut",
    "rfl", "congr", "congrArg", "Signature", "Layer", "Rewrite"}
""" The words a generated file does not give to a generator. """

STRUCTURE: ContextVar[tuple[str, str, str]] = ContextVar(
    "STRUCTURE", default=("cat", "C0", "C1"))
""" The identifiers of the structure the terms being built are in, of the
type of its objects and of the type of its arrows. """


def identifier(name: str) -> str:
    """
    A Lean identifier for a name, in guillemets unless it is one already.

    >>> print(identifier("f"), identifier("f g"), identifier("then"))
    f «f g» «then»
    """
    if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*'*", name)\
            and name not in KEYWORDS:
        return name
    return f"«{name}»"


@dataclass(frozen=True)
class Ty:
    """
    An object of the category of Lean terms :class:`Lean`: the expressions
    of the objects it is the tensor of, a type of a monoidal category
    ``Hom C0 () ()`` with one colour, see ``DisCoLean/ABC/Objects.lean``,
    nested on the right, which is the form ``by simp`` gives a type.

    Parameters:
        inside : The expressions of its objects.

    >>> x, y = Ty("x"), Ty("y")
    >>> print(x @ y @ x, "|", Ty())
    ColouredMonoid.tensor x (ColouredMonoid.tensor y x) \
| ColouredMonoid.unit ()
    """
    inside: tuple[str, ...]

    def __init__(self, *inside: str):
        object.__setattr__(self, "inside", inside)

    def tensor(self, *others: Ty) -> Ty:
        """ The tensor of objects, the concatenation of their lists. """
        return Ty(*self.inside, *(x for other in others for x in other.inside))

    def __matmul__(self, other):
        return other.whisker(left=self) if isinstance(other, Lean)\
            else self.tensor(other)

    def __str__(self):
        if not self.inside:
            return "ColouredMonoid.unit ()"
        *init, last = self.inside
        for expression in reversed(init):
            last = f"ColouredMonoid.tensor {wrap(expression)} {wrap(last)}"
        return last


@dataclass(frozen=True)
class Lean[category](abc.DaggerMonoidalCategory[Any, "Lean"], TestableGeneric):
    """
    A morphism of the category of Lean terms: the expression of a typed
    arrow ``Hom C1 X.val Y.val`` in the structure :data:`STRUCTURE`, with
    its domain and codomain. It is the codomain of :meth:`Scope.compiler`,
    which :func:`to_lean` applies: composition is ``cat.comp``, the tensor
    ``cat.tensor``, whiskering ``cat.whiskerLeft`` and ``cat.whiskerRight``,
    the dagger ``cat.dagger``, and an identity is left out of a composition
    and of a tensor, the unit out of a whiskering. A tensor or a whiskering
    whose types are not nested on the right, see :class:`Ty`, is cast to
    them ``by simp`` where it is composed, see :meth:`typed`.

    Parameters:
        expression : The Lean expression.
        dom : Its domain.
        cod : Its codomain.
        is_identity : Whether it is an identity, left out when composed.

    >>> x, y = Ty("x"), Ty("y")
    >>> C = Lean[monoidal.Diagram]
    >>> f, g = C("f", x, y), C("g", y, x)
    >>> print(C.id(x) >> f >> g, "|", (f @ g).dagger())
    cat.comp f g | cat.dagger (cat.tensor f g)
    >>> print((f @ y >> g @ y).typed())  # doctest: +NORMALIZE_WHITESPACE
    cat.comp ((cat.whiskerRight f y).cast (by simp) (by simp) :
              Hom C1 (ColouredMonoid.tensor x y).val
                     (ColouredMonoid.tensor y y).val)
             ((cat.whiskerRight g y).cast (by simp) (by simp) :
              Hom C1 (ColouredMonoid.tensor y y).val
                     (ColouredMonoid.tensor x y).val)
    """
    expression: str
    dom: Ty
    cod: Ty
    is_identity: bool = False
    given: tuple[str, ...] = ()

    ob = Ty

    @classmethod
    def checked_params(cls) -> tuple:
        """ None, Lean checks the generated files in their own scopes. """
        return ()

    def __str__(self):
        return self.expression

    @classmethod
    def raw(cls, ty: Ty) -> str:
        """ The raw object of a type, of the type ``C0`` of the structure,
        which a category with no tensor has as its objects. """
        if bound(structure_of(cls.category)) is None:
            return str(ty)
        return f"{wrap(str(ty))}.val"

    @classmethod
    def hom(cls, dom: Ty, cod: Ty) -> str:
        """ The Lean type of the arrows from a type to another.

        >>> print(Lean[monoidal.Diagram].hom(Ty("x"), Ty()))
        Hom C1 x.val (ColouredMonoid.unit ()).val
        >>> print(Lean[cat.Arrow].hom(Ty("x"), Ty("y")))
        Hom C1 x y
        """
        return f"Hom {STRUCTURE.get()[2]} {cls.raw(dom)} {cls.raw(cod)}"

    @property
    def types(self) -> tuple[str, ...]:
        """ The expressions of the types the operations of this term give
        it, its ``given`` ones unless they are those of its domain and
        codomain. """
        return self.given or (str(self.dom), str(self.cod))

    def typed(self) -> Lean:
        """
        This term cast to its domain and codomain from the types its
        operations give it, ``by simp`` for each side where they differ.

        >>> f = Lean[monoidal.Diagram]("f", Ty("x"), Ty("x"))
        >>> print((f @ Ty()).typed(), "|", (f @ Ty("y")).typed())
        ... # doctest: +NORMALIZE_WHITESPACE
        f | ((cat.whiskerRight f y).cast (by simp) (by simp) :
             Hom C1 (ColouredMonoid.tensor x y).val
                    (ColouredMonoid.tensor x y).val)
        """
        proofs = ["rfl" if expression == str(ty) else "(by simp)"
                  for expression, ty in zip(self.types, (self.dom, self.cod))]
        if proofs == ["rfl", "rfl"]:
            return replace(self, given=())
        return replace(self, given=(), expression=(
            f"({wrap(self.expression)}.cast {' '.join(proofs)} : "
            f"{self.hom(self.dom, self.cod)})"))

    def apply(self, name: str, *args, dom: Ty, cod: Ty,
              given: tuple[str, ...] = ()) -> Lean:
        """
        The term of an operation of the structure on this one and arguments,
        and the types it gives it if they are not ``dom`` and ``cod``.

        >>> print(Lean[cat.Arrow]("f", Ty("x"), Ty("x")).apply(
        ...     "delay", 1, dom=Ty("x"), cod=Ty("x")))
        cat.delay f 1
        """
        return type(self)(" ".join([f"{STRUCTURE.get()[0]}.{name}", *(
            wrap(str(arg)) for arg in (self, *args))]), dom, cod,
            given=given)

    @classmethod
    def id(cls, dom: Ty) -> Lean:
        return cls(f"{STRUCTURE.get()[0]}.id {cls.raw(dom)}", dom, dom, True)

    @classmethod
    def zero(cls, dom: Ty, cod: Ty) -> Lean:
        """ Only an additive Lean structure supplies ``zero`` and ``add``.

        >>> C = Lean[rig.CMonCategory]
        >>> print(C.zero(Ty("X"), Ty("Y")))
        cat.zero X Y
        """
        if not issubclass(structure_of(cls.category), rig.CMonCategory):
            raise Unsupported(f"{factory_name(cls.category)} has no Lean sum.")
        return cls(f"{STRUCTURE.get()[0]}.zero {cls.raw(dom)} "
                   f"{cls.raw(cod)}", dom, cod)

    def __add__(self, other):
        assert_isparallel(self, other)
        if not issubclass(structure_of(self.category), rig.CMonCategory):
            raise Unsupported(
                f"{factory_name(self.category)} has no Lean sum.")
        return self.typed().apply(
            "add", other.typed(), dom=self.dom, cod=self.cod)

    def then(self, *others: Lean) -> Lean:
        result = self
        for other in others:
            result = other if result.is_identity else result\
                if other.is_identity else result.typed().apply(
                    "comp", other.typed(), dom=result.dom, cod=other.cod)
        return result

    def tensor(self, *others: Lean) -> Lean:
        result = self
        for other in others:
            if other.is_identity:
                result = result.whisker(right=other.dom)
            elif result.is_identity:
                result = other.whisker(left=result.dom)
            else:
                result = result.apply(
                    "tensor", other, dom=result.dom @ other.dom,
                    cod=result.cod @ other.cod, given=tuple(
                        f"ColouredMonoid.tensor {wrap(x)} {wrap(y)}"
                        for x, y in zip(result.types, other.types)))
        return result

    def whisker(self, *, left: Ty | None = None,
                right: Ty | None = None) -> Lean:
        result = self
        if result.is_identity:
            return self.id((left or Ty()) @ result.dom @ (right or Ty()))
        if left is not None and left.inside:
            result = result.apply(
                "whiskerLeft", left, dom=left @ result.dom,
                cod=left @ result.cod, given=tuple(
                    f"Category.comp {wrap(str(left))} {wrap(x)}"
                    for x in result.types))
        if right is not None and right.inside:
            result = result.apply(
                "whiskerRight", right, dom=result.dom @ right,
                cod=result.cod @ right, given=tuple(
                    f"Category.comp {wrap(x)} {wrap(str(right))}"
                    for x in result.types))
        return result

    def __matmul__(self, other):
        return self.whisker(right=other) if isinstance(other, Ty)\
            else self.tensor(other)

    def dagger(self) -> Lean:
        return self.apply("dagger", dom=self.cod, cod=self.dom,
                          given=self.given[::-1])


SKIPPED = (abc.BubbleCategory, )
""" The classes of :mod:`~discopy.abc` that do not compile yet, which a
category compiles without: its arrows then compile but for the boxes their
rules conclude, e.g. a bubble raises :class:`Unsupported`, see
:meth:`Scope.compiler`. """


def structure_of(category: type) -> type:
    """
    The compiled class of :mod:`~discopy.abc` that a category is an
    instance of, the one extending the others, see :func:`compiles`.

    >>> from discopy import cat, symmetric
    >>> print(structure_of(cat.Arrow).__name__,
    ...       structure_of(monoidal.Diagram).__name__)
    DaggerCategory DaggerMonoidalCategory
    >>> structure_of(symmetric.Diagram)
    Traceback (most recent call last):
    ...
    discopy.lean.Unsupported: symmetric.Diagram is a SymmetricCategory, \
which does not compile.
    """
    found = [base for base in getattr(category, "__mro__", ())
             if (base.__module__ == abc.__name__ or base in RIGS)
             and issubclass(base, abc.Category) and base not in SKIPPED]
    for base in found:
        if base not in generated():
            raise Unsupported(f"{factory_name(category)} is a "
                              f"{base.__name__}, which does not compile.")
    joins = [base for base in found
             if all(issubclass(base, other) for other in found)]
    if not joins:
        raise Unsupported(f"no compiled class extends those of {category}.")
    return joins[0]


@cache
def generated() -> frozenset[type]:
    """
    The classes :func:`generate` compiles to a structure.

    >>> assert abc.MonoidalCategory in generated()
    >>> assert abc.SymmetricCategory not in generated()
    """
    result: set[type] = set()
    for cls in [*vars(abc).values(), *RIGS]:
        if compiles(cls) and set(bases(cls)) <= result:
            try:
                structure(cls)
            except Unsupported:
                continue
            result.add(cls)
    return frozenset(result)


@dataclass
class Scope:
    """
    The identifiers of a Lean file: those of the ``context``, a dictionary
    from DisCoPy objects to the identifiers they already have, and those it
    gives to the generators missing from it, which the file declares typed:
    a box ``f : Hom C1 X.val Y.val`` by its boundary. A category is a key
    too, its value the identifier of its structure, an instance of the
    class of :mod:`~discopy.abc` it compiles to, with the types of its
    objects and arrows ``C0`` and ``C1`` unless given, e.g.
    ``("cat", "D0", "D1")``. A monoidal category has one colour.

    Parameters:
        context : The objects already declared, by identifier.
        declared : The categories and generators declared, by identifier.
        hypotheses : The name and the statement of each hypothesis.

    >>> from discopy.monoidal import Box, Diagram, Ty
    >>> X = Ty("X")
    >>> scope = Scope({Diagram: "C", X: "X"})
    >>> print(scope.show(Diagram, Box("f", X, X) >> Box("g", X, X)))
    C.comp f g
    >>> for line in scope.variables():
    ...     print(line)
    variable (f g : Hom C1 X.val X.val)
    """
    context: dict
    declared: dict = field(default_factory=dict)
    hypotheses: list = field(default_factory=list)

    def taken(self) -> set[str]:
        """ The identifiers of the context and of the declarations. """
        result = set(KEYWORDS)
        for value in [*self.context.values(), *self.declared.values(),
                      *self.hypotheses]:
            result.update(value if isinstance(value, tuple) else (value, ))
        return result

    def fresh(self, name: str) -> str:
        """ An identifier for a name, primed until it is not taken. """
        result, taken = identifier(name), self.taken()
        while result in taken:
            result = result[:-1] + "'»" if result.endswith("»")\
                else result + "'"
        return result

    def structure(self, category: type) -> tuple[str, str, str]:
        """ The identifiers of the structure of a category, its objects and
        its morphisms, declared when missing. """
        value = self.context.get(category, self.declared.get(category))
        if value is None:
            primes = "'" * sum(isinstance(key, type) for key in self.declared)
            structure_of(category)
            value = self.declared[category] = (
                self.fresh("cat" + primes), "C0" + primes, "C1" + primes)
        return (value, "C0", "C1") if isinstance(value, str) else value

    def instance(self, category: type) -> str:
        """
        The Lean binders of the structure of a category, with one colour.

        >>> scope = Scope({})
        >>> print(scope.instance(monoidal.Diagram))
        {C0 C1 : Type} [ColouredMonoid Unit C0] [OnTheNose C0] \
[cat : DaggerMonoidalCategory Unit C0 C1]
        """
        cat_name = self.structure(category)[0]
        cls = structure_of(category)
        text = self.rename(
            category, re.sub(r"\bK\b", "Unit", instances(cls)))
        types = self.rename(category, type_arguments(cls)).split()
        head, _, last = text.rpartition("[")
        names = " ".join(x for x in types if x != "K")
        return f"{{{names} : Type}} {head}[{cat_name} : {last}"

    def rename(self, category: type, text: str) -> str:
        """ Lean text with ``C0`` and ``C1`` renamed to the types of the
        objects and arrows of a category, but for named arguments. """
        _, ob, hom = self.structure(category)
        text = re.sub(r"\bC0\b(?! :=)", ob, text)
        return re.sub(r"\bC1\b(?! :=)", hom, text)

    def type_of(self, category: type) -> str:
        """ The Lean type of the objects of a category: its types, of one
        colour, when it is monoidal. """
        _, ob, _ = self.structure(category)
        return f"Hom {ob} () ()" if bound(structure_of(category)) else ob

    def name(self, obj, sort: str, hint: str | None = None) -> str:
        """ The identifier of a generator, declared of a sort if missing,
        e.g. a functor, which is not hashable, by its ``id``. """
        if not isinstance(obj, Hashable):
            obj = id(obj)
        if obj in self.context:
            return self.context[obj]
        if obj not in self.declared:
            self.declared[obj] = (self.fresh(hint or (
                obj.name if isinstance(obj, cat.Box) else str(obj))), sort)
        return self.declared[obj][0]

    def assume(self, name: str, statement: str) -> str:
        """ The name of a hypothesis, added unless it is there. """
        for known, other in self.hypotheses:
            if other == statement:
                return known
        name = self.fresh(name)
        self.hypotheses.append((name, statement))
        return name

    def variables(self) -> list[str]:
        """ The ``variable`` lines of the declarations, then of the
        hypotheses on them. """
        lines, groups = [], {}
        for key, value in self.declared.items():
            if isinstance(key, type):
                head, _, last = self.instance(key).rpartition(" [")
                lines += [f"variable {head}", f"variable [{last}"]
            else:
                groups.setdefault(value[1], []).append(value[0])
        lines += [f"variable ({' '.join(names)} : {sort})"
                  for sort, names in groups.items()]
        return lines + [f"variable ({name} : {statement})"
                        for name, statement in self.hypotheses]

    def compiler(self, category: type, holes=None) -> Callable:
        """
        The functor sending the arrows of a category to :class:`Lean`,
        defined on its generators: an object or a box of the context is
        sent to its identifier, any other to one the scope declares typed by
        its boundary, and a box for which ``holes`` returns an image, e.g. a
        hole of a rewrite, to that image. A box a rule concludes and the
        functor does not fold, e.g. a bubble, see :data:`SKIPPED`, raises.

        >>> from discopy.monoidal import Box, Ty
        >>> Box("f", Ty("x"), Ty("x")).bubble().to_lean()
        Traceback (most recent call last):
        ...
        discopy.lean.Unsupported: the rule bubbling does not compile yet.

        Parameters:
            category : The category of the arrows, e.g.
                :class:`~discopy.monoidal.Diagram`, or an abstract one,
                e.g. :class:`~discopy.rig.CMonCategory`, for arrows of
                :class:`~discopy.cat.Arrow` in its structure.
            holes : A function from a box to its image or ``None``.
        """
        identifiers = self.structure(category)
        target = Lean[category]  # ty: ignore[invalid-type-form]

        def ob_map(x):
            return Ty(self.name(x, self.type_of(category)))

        def ar_map(box):
            image = holes and holes(box)
            if image is not None:
                return image
            dom, cod = functor(box.dom), functor(box.cod)
            if box in self.context:
                return target(self.context[box], dom, cod)
            if getattr(box, "rule", None) is not None:
                raise Unsupported(
                    f"the rule {box.rule.name} does not compile yet.")
            return target(self.name(box, target.hom(dom, cod)), dom, cod)

        functor = getattr(category, "Functor", cat.Functor)(
            ob_map, ar_map, dom=category if hasattr(category, "ob")
            else cat.Arrow, cod=target)

        def compiled(value):
            token = STRUCTURE.set(identifiers)
            try:
                if value in self.context:
                    return target(self.context[value], *map(
                        functor, (value.dom, value.cod)))\
                        if isinstance(value, cat.Arrow)\
                        else Ty(self.context[value])
                result = functor(value)
                return result.typed() if isinstance(result, Lean) else result
            finally:
                STRUCTURE.reset(token)
        return compiled

    def show(self, category: type, value) -> str:
        """ The expression of an object or an arrow of a category. """
        token = STRUCTURE.set(self.structure(category))
        try:
            return str(self.compiler(category)(value))
        finally:
            STRUCTURE.reset(token)

    def file(self, kind: str, term: str) -> str:
        """ A Lean file of the declarations and of a term of a kind, over
        ``DisCoLean.ABC`` or, for a rewrite,
        ``DisCoLean.Premonoidal.Rewrite``. """
        opens = ["open DisCoLean.Premonoidal"]\
            if "Signature" in self.declared\
            else ["open DisCoLean.ABC", "open CategoryTheory.Extrinsic (Hom)"]
        module = "Premonoidal.Rewrite" if "Signature" in self.declared\
            else "ABC"
        return "\n".join([f"import DisCoLean.{module}", "", *opens, "",
                          *self.variables(), "",
                          f"example : {kind} := {term}", ""])


def category_of(value) -> type:
    """
    The category of a DisCoPy object or arrow: its ``ar``, or for a type,
    the diagrams of its module.

    >>> from discopy.monoidal import Diagram, Ty
    >>> assert category_of(Ty("x")) is Diagram is category_of(Diagram.id())
    """
    if isinstance(value, cat.Arrow):
        return value.ar
    module = sys.modules[type(value).__module__]
    result = getattr(module, "Diagram", getattr(module, "Arrow", None))
    if not isinstance(result, type):
        raise Unsupported(f"{value!r} is in no category.")
    return result


def law_statement(axiom: Axiom, scope: Scope) -> tuple[str, str]:
    """
    The statement of a law and its proof: the field of the structure the
    law is in, see :func:`law`, stated for the arrows of the structure of
    its category, a variable named as the structure renamed.

    >>> from discopy.monoidal import Diagram
    >>> kind, proof = law_statement(Diagram.associativity,
    ...                             Scope({Diagram: "C"}))
    >>> print(kind, ":=", proof)  # doctest: +NORMALIZE_WHITESPACE
    ∀ {A B C' D : C0} (f : Hom C1 A B) (g : Hom C1 B C') (h : Hom C1 C' D),
    (C.comp (C.comp f g) h).val ≈ (C.comp f (C.comp g h)).val
    := C.associativity
    """
    category = axiom.category
    if category is None:
        raise Unsupported(f"{axiom.name} is not bound to a class.")
    if not axiom.applicable:
        raise Unsupported(f"{axiom.name} is inapplicable to "
                          f"{category.__name__}.")
    cat_name = scope.structure(category)[0]
    declaring = next((base for base in levels(structure_of(category))
                      if isinstance(vars(base).get(axiom.name), Axiom)), None)
    if declaring is None:
        raise Unsupported(f"{axiom.name} is not a law of "
                          f"{structure_of(category).__name__}.")
    compiled = declaration(declaring, vars(declaring)[axiom.name])
    binders, body = law(declaring, axiom.name, compiled)[
        len(axiom.name):].split(" :\n    ", 1)
    text = re.sub(r"\bK\b", "Unit", f"∀ {binders.strip()}, {body}"
                  if binders.strip() else body)
    text = re.sub(rf"(?<![.\w']){re.escape(cat_name)}(?![.\w'])",
                  cat_name + "'", text)
    names = "|".join(map(re.escape, operations(declaring)))
    text = re.sub(rf"(?<![.\w'])({names})(?![\w'])", rf"{cat_name}.\1", text)
    return scope.rename(category, text), f"{cat_name}.{axiom.name}"


def rewrite_signature(scope: Scope) -> tuple[str, str]:
    """
    The identifiers of the monoidal signature that rewrites are over and of
    the family of their steps, declared unless the context has them under
    the keys ``"Signature"`` and ``"Step"``, see :func:`to_lean`.

    >>> scope = Scope({})
    >>> print(*rewrite_signature(scope))
    S Step
    >>> print(*scope.variables(), sep="\\n")
    variable (S : Signature)
    variable (Step : List (Layer S) → List (Layer S) → Type)
    """
    S = scope.name("Signature", "Signature", hint="S")
    return S, scope.name(
        "Step", f"List (Layer {S}) → List (Layer {S}) → Type", hint="Step")


def wires(ty, scope: Scope) -> str:
    """ The list of the generating objects of a type, each of sort
    ``S.Ob``, see :func:`rewrite_signature`.

    >>> from discopy.monoidal import Ty
    >>> X = Ty("X")
    >>> print(wires(X @ Ty("Y") @ X, Scope({X: "X"})))
    [X, Y, X]
    """
    S, _ = rewrite_signature(scope)
    return f"[{', '.join(scope.name(x, f'{S}.Ob') for x in ty)}]"


def split(layer) -> tuple:
    """ The box of a layer of one box, and the wires on its left and on its
    right.

    >>> from discopy.monoidal import Box, Ty
    >>> X, Y = Ty("X"), Ty("Y")
    >>> print(*split((X @ Box("f", X, Y) @ Y).inside[0]), sep=" | ")
    f | X | Y
    """
    if len(layer.boxes_and_offsets) != 1:
        raise Unsupported(f"{layer} is not one box with wires.")
    (box, offset), = layer.boxes_and_offsets
    if any(list(rewrite.Layer.holes(arg)) for arg in getattr(box, "args", ())):
        raise Unsupported(f"{box} has a hole inside.")
    return box, layer.dom[:offset], layer.dom[offset + len(box.dom):]


def layer_list(layers, scope: Scope) -> str:
    """
    The layers of a diagram as a list, each a box with the wires on its left
    and on its right, the model of :class:`~discopy.monoidal.Layer` in
    ``DisCoLean/Premonoidal/Diagram.lean``, each box declared of sort ``S.Box``
    with its boundary as a hypothesis.

    >>> from discopy.monoidal import Box, Ty
    >>> X, Y = Ty("X"), Ty("Y")
    >>> scope = Scope({X: "X", Y: "Y"})
    >>> diagram = X @ Box("f", X, Y) >> Box("g", X @ Y, X)
    >>> print(layer_list(diagram, scope))
    [⟨[X], f, []⟩, ⟨[], g, []⟩]
    >>> print(scope.variables()[-1])
    variable (hg : S.dom g = [X, Y] ∧ S.cod g = [X])
    """
    if isinstance(layers, monoidal.Diagram):
        if not layers.inside and layers.dom:
            raise Unsupported("An empty layer list cannot record wires.")
        layers = layers.to_staircases().inside
    S, _ = rewrite_signature(scope)
    result = []
    for layer in layers:
        box, left, right = split(layer)
        name = scope.name(box, f"{S}.Box")
        scope.assume("h" + name.strip("«»"),
                     f"{S}.dom {name} = {wires(box.dom, scope)} ∧ "
                     f"{S}.cod {name} = {wires(box.cod, scope)}")
        result.append(f"⟨{wires(left, scope)}, {name}, "
                      f"{wires(right, scope)}⟩")
    return f"[{', '.join(result)}]"


def step_statement(step, scope: Scope) -> tuple[str, str]:
    """
    A step as data: a generator of the family ``Step`` from the layers of
    its domain to those of its codomain, see :func:`rewrite_signature`, and the
    dagger of a step as the dagger of the rewrite of that step.

    >>> from discopy.monoidal import Box, Ty
    >>> X = Ty("X")
    >>> f, g = Box("f", X, X), Box("g", X, X)
    >>> scope = Scope({X: "X", f: "f", g: "g"})
    >>> step = rewrite.Step("s", f, g)
    >>> print(*step_statement(step, scope), sep=" := ")
    Step [⟨[], f, []⟩] [⟨[], g, []⟩] := s
    >>> print(*step_statement(step.dagger(), scope), sep=" := ")
    ... # doctest: +NORMALIZE_WHITESPACE
    Rewrite (Rewrite.layers S) Step [⟨[], g, []⟩] [⟨[], f, []⟩]
    := (Rewrite.step (lv := Rewrite.layers S) {} s).dagger
    """
    if step.is_dagger:
        return rewrite_statement(step, scope)
    _, Step = rewrite_signature(scope)
    dom, cod = layer_list(step.dom, scope), layer_list(step.cod, scope)
    kind = f"{Step} {dom} {cod}"
    return kind, scope.name(step, kind, hint=re.sub(r"\W.*", "", step.name))


def step_term(layer, j: int, scope: Scope) -> str:
    """
    The rewrite of the ``j``-th step of a layer of a rewrite: the step in
    its frame, the layers of the context before and after its hole, the
    holes before it filled with the codomains of their steps and those
    after with the domains, and the wires on either side of its hole.

    >>> from discopy.monoidal import Box, Interchanging, Ty
    >>> X = Ty("X")
    >>> f, g = Box("f", X, X), Box("g", X, X)
    >>> step = Interchanging(f, g)
    >>> layer, = step.whisker(right=f @ X).inside
    >>> scope = Scope({X: "X", f: "f", g: "g", step: "p"})
    >>> print(step_term(layer, 0, scope))
    Rewrite.step (lv := Rewrite.layers S) { post := [⟨[], f, [X]⟩] } p
    """
    steps, (S, _) = layer.steps, rewrite_signature(scope)
    before, after, k = [], [], 0
    hole: tuple = ()
    for inner in layer.context.to_staircases().inside:
        box, left, right = split(inner)
        if not isinstance(box.data, rewrite.Step):
            (after if hole else before).append(inner)
            continue
        if k == j:
            hole = left, right
        else:
            filled = steps[k].cod if k < j else steps[k].dom
            (after if hole else before).extend(
                (left @ filled @ right).to_staircases().inside)
        k += 1
    fields = [f"{key} := {value}" for key, value in [
        ("pre", layer_list(before, scope)),
        ("left", wires(hole[0], scope)), ("right", wires(hole[1], scope)),
        ("post", layer_list(after, scope))] if value != "[]"]
    frame = f"{{ {', '.join(fields)} }}" if fields else "{}"
    step = steps[j]
    name = step_statement(step.dagger() if step.is_dagger else step, scope)[1]
    term = f"Rewrite.step (lv := Rewrite.layers {S}) {frame} {name}"
    return f"({term}).dagger" if step.is_dagger else term


def rewrite_statement(value, scope: Scope) -> tuple[str, str]:
    """
    A rewrite as data, a term of the family ``Rewrite`` of
    ``DisCoLean/Premonoidal/Rewrite.lean`` from the layers of its domain to
    those of its codomain: each step of each layer in its frame, see
    :func:`step_term`, composed with ``Rewrite.comp``, so that Lean checks
    that each step starts where the one before it ends.

    >>> from discopy.monoidal import Box, Diagram, Rewrite, Ty
    >>> X = Ty("X")
    >>> f = Box("f", X, X)
    >>> print(*rewrite_statement(Rewrite.id(f), Scope({X: "X", f: "f"})))
    ... # doctest: +NORMALIZE_WHITESPACE
    Rewrite (Rewrite.layers S) Step [⟨[], f, []⟩] [⟨[], f, []⟩]
    Rewrite.id (lv := Rewrite.layers S) (Step := Step) [⟨[], f, []⟩]
    """
    if isinstance(value.category, type)\
            and issubclass(value.category, rewrite.Rewrite):
        raise Unsupported("rewrites of rewrites do not compile yet.")
    S, Step = rewrite_signature(scope)
    dom, cod = layer_list(value.dom, scope), layer_list(value.cod, scope)
    terms = [step_term(layer, j, scope)
             for layer in value.inside for j in range(len(layer.steps))]
    term = terms[0] if terms else\
        f"Rewrite.id (lv := Rewrite.layers {S}) (Step := {Step}) {dom}"
    for other in terms[1:]:
        term = f"Rewrite.comp ({term}) ({other})"
    return f"Rewrite (Rewrite.layers {S}) {Step} {dom} {cod}", term


def to_lean(value, context: dict | None = None) -> str:
    """
    The Lean term of a DisCoPy object, a category, a type, a box, a diagram,
    a functor, a law, a step or a rewrite, as the image of a functor into
    :class:`Lean` defined on the generators, see :meth:`Scope.compiler`.

    Without a ``context``, a Lean file checking the term: what it imports
    and opens, a ``variable`` for the instance of the class of
    ``DisCoLean/ABC/`` the term is in, see :func:`structure_of`, and for
    each generator, typed by its boundary, then the term as an ``example``,
    which Lean checks is typed by the boundary of the diagram. With one, a
    dictionary from DisCoPy objects to the identifiers they already have,
    the term alone, after a ``variable`` for each generator missing from it.

    A law is the field of its class that states it, see
    :func:`law_statement`. A step and a rewrite are data, not proofs: they are
    over the layer lists of ``DisCoLean/Premonoidal/Rewrite.lean``, a step a
    generator of a family ``Step`` and a rewrite a term of ``Rewrite``,
    whose type Lean checks, i.e. that each step starts where the one before
    it ends, see :func:`rewrite_statement`. Only steps and rewrites between
    diagrams compile, not rewrites of rewrites. Layers with several boxes
    expand to staircases. A frame can surround a hole with layers and wires,
    but cannot put it inside a box argument such as a bubble. An empty list
    of layers can only represent the identity on the unit.

    Parameters:
        value : The DisCoPy object.
        context : The objects already declared, by identifier, a category
            by the identifier of its structure, see :class:`Scope`, and the
            signature and the family of steps of a rewrite under the keys
            ``"Signature"`` and ``"Step"``, see :func:`rewrite_signature`.

    Example
    -------
    >>> from discopy.monoidal import Box, Ty
    >>> x, y = Ty("x"), Ty("y")
    >>> f, g = Box("f", x, y), Box("g", y, x)
    >>> print(to_lean(f >> g))
    import DisCoLean.ABC
    <BLANKLINE>
    open DisCoLean.ABC
    open CategoryTheory.Extrinsic (Hom)
    <BLANKLINE>
    variable {C0 C1 : Type} [ColouredMonoid Unit C0] [OnTheNose C0]
    variable [cat : DaggerMonoidalCategory Unit C0 C1]
    variable (x y : Hom C0 () ())
    variable (f : Hom C1 x.val y.val)
    variable (g : Hom C1 y.val x.val)
    <BLANKLINE>
    example : Hom C1 x.val x.val := cat.comp f g
    <BLANKLINE>

    A rewrite is a term of the family of rewrites, its steps generators:

    >>> from discopy.monoidal import Interchanging
    >>> X = Ty("X")
    >>> h, k = Box("h", X, X), Box("k", X, X)
    >>> print(Interchanging(h, k).whisker(right=h @ X).to_lean())
    ... # doctest: +NORMALIZE_WHITESPACE
    import DisCoLean.Premonoidal.Rewrite
    <BLANKLINE>
    open DisCoLean.Premonoidal
    <BLANKLINE>
    variable (S : Signature)
    variable (Step : List (Layer S) → List (Layer S) → Type)
    variable (h k : S.Box)
    variable (X : S.Ob)
    variable (Interchanging : Step [⟨[X], h, []⟩, ⟨[], k, [X]⟩]
                                   [⟨[], k, [X]⟩, ⟨[X], h, []⟩])
    variable (hh : S.dom h = [X] ∧ S.cod h = [X])
    variable (hk : S.dom k = [X] ∧ S.cod k = [X])
    <BLANKLINE>
    example : Rewrite (Rewrite.layers S) Step
        [⟨[X], h, []⟩, ⟨[], k, [X]⟩, ⟨[], h, [X]⟩]
        [⟨[], k, [X]⟩, ⟨[X], h, []⟩, ⟨[], h, [X]⟩]
        := Rewrite.step (lv := Rewrite.layers S)
           { post := [⟨[], h, [X]⟩] } Interchanging
    <BLANKLINE>

    With a context, only what is missing from it is declared. A whiskering
    is cast to its types nested on the right, see :meth:`Lean.typed`:

    >>> context = {monoidal.Diagram: "cat", x: "x", y: "y", f: "f"}
    >>> print(to_lean(f >> g, context), "|", to_lean(x @ g[::-1], context))
    ... # doctest: +NORMALIZE_WHITESPACE
    variable (g : Hom C1 y.val x.val)
    cat.comp f g |
    variable (g : Hom C1 y.val x.val)
    ((cat.whiskerLeft (cat.dagger g) x).cast (by simp) (by simp) :
     Hom C1 (ColouredMonoid.tensor x x).val (ColouredMonoid.tensor x y).val)
    """
    scope = Scope(dict(context or {}))
    kind, term = statement(value, scope)
    if context is None:
        return scope.file(kind, term)
    is_plain = isinstance(value, (cat.Ob, cat.Arrow))\
        and not isinstance(value, rewrite.Rewrite)
    return "\n".join([*scope.variables(),
                      term if is_plain else f"({term} : {kind})"])


def statement(value, scope: Scope) -> tuple[str, str]:
    """
    The kind of the term of a DisCoPy object and the term, see
    :func:`to_lean`.

    >>> from discopy.monoidal import Diagram, Ty
    >>> X = Ty("X")
    >>> print(statement(X @ X, Scope({Diagram: "C", X: "X"})))
    ('Hom C0 () ()', 'ColouredMonoid.tensor X X')
    """
    if isinstance(value, Axiom):
        return law_statement(value, scope)
    if isinstance(value, rewrite.Step):
        return step_statement(value, scope)
    if isinstance(value, rewrite.Rewrite):
        return rewrite_statement(value, scope)
    if isinstance(value, cat.Functor):
        return functor_statement(value, scope)
    if isinstance(value, type):
        cls = structure_of(value)
        kind = scope.rename(value, re.sub(
            r"\bK\b", "Unit", f"{cls.__name__} {type_arguments(cls)}"))
        return kind, scope.structure(value)[0]
    category = category_of(value)
    token = STRUCTURE.set(scope.structure(category))
    try:
        term = scope.compiler(category)(value)
        kind = term.hom(term.dom, term.cod) if isinstance(term, Lean)\
            else scope.type_of(category)
    finally:
        STRUCTURE.reset(token)
    return kind, str(term)


def functor_statement(functor: cat.Functor, scope: Scope) -> tuple[str, str]:
    """
    A functor between two categories compiled to the same structure, with
    its image of each generator as a hypothesis, on raw objects and arrows:
    a functor of monoidal categories sends types with its functor ``ob`` of
    coloured monoids.

    >>> from discopy.monoidal import Box, Diagram, Functor, Ty
    >>> X = Ty("X")
    >>> scope = Scope({Diagram: "C", X: "X"})
    >>> print(functor_statement(Functor({X: X @ X}, {}), scope))
    ('DaggerMonoidalCategory.Functor Unit C0 C1 Unit C0 C1', 'F')
    >>> print(scope.variables()[-1])
    variable (F_X : (F.ob.map X).val = (ColouredMonoid.tensor X X).val)

    >>> f = Box("f g", X, X)
    >>> print(Functor({X: X}, {f: f >> f}).to_lean())
    ... # doctest: +NORMALIZE_WHITESPACE
    import DisCoLean.ABC
    <BLANKLINE>
    open DisCoLean.ABC
    open CategoryTheory.Extrinsic (Hom)
    <BLANKLINE>
    variable {C0 C1 : Type} [ColouredMonoid Unit C0] [OnTheNose C0]
    variable [cat : DaggerMonoidalCategory Unit C0 C1]
    variable (F : DaggerMonoidalCategory.Functor Unit C0 C1 Unit C0 C1)
    variable (X : Hom C0 () ())
    variable («f g» : Hom C1 X.val X.val)
    variable (F_X : (F.ob.map X).val = X.val)
    variable («F_f g» : (F.map («f g»)).val
                      = (cat.comp («f g») («f g»)).val)
    <BLANKLINE>
    example : DaggerMonoidalCategory.Functor Unit C0 C1 Unit C0 C1 := F
    <BLANKLINE>
    """
    kind = structure_of(functor.dom)
    if structure_of(functor.cod) is not kind:
        raise Unsupported(f"{factory_name(functor.dom)} and "
                          f"{factory_name(functor.cod)} are not compiled to "
                          "the same structure.")
    maps = functor.ob_map.mapping, functor.ar_map.mapping
    if not all(isinstance(mapping, Mapping) for mapping in maps):
        raise Unsupported("its maps are functions.")
    arguments = re.sub(r"\bK\b", "Unit", type_arguments(kind))
    sort = f"{kind.__name__}.Functor " + " ".join(
        scope.rename(c, arguments) for c in (functor.dom, functor.cod))
    name = scope.name(functor, sort, hint="F")
    is_monoidal = bound(kind) is not None
    for projection, mapping in zip(("ob", "map"), maps):
        for key in mapping:
            term = scope.show(functor.dom, key)
            hint = term.replace("«", "").replace("»", "")
            image = scope.show(functor.cod, functor(key))
            if projection == "ob" and not is_monoidal:
                statement = f"{name}.ob {wrap(term)} = {image}"
            else:
                applied = f"{name}.ob.map" if projection == "ob"\
                    else f"{name}.map"
                statement = f"({applied} {wrap(term)}).val = "\
                    f"{wrap(image)}.val"
            scope.assume(f"{name}_{hint}", statement)
    return sort, name


if __name__ == "__main__":
    write(*sys.argv[1:])
