# -*- coding: utf-8 -*-

"""
Higher-order matching: the terms that a lexicon sends to a given term, i.e.
a lexicon run backwards, see :meth:`Lexicon.preimage
<discopy.lambek.abstract.Lexicon.preimage>`.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Tree
    Bound
    Hole
    Spine
    Word
    Problem
    Matching

.. admonition:: Functions

    .. autosummary::
        :template: function.rst
        :nosignatures:
        :toctree:

        arguments
        evaluate
        long

The term is built from its root down. A :class:`Hole` stands for a subterm
not known yet, applied to the variables in its scope. The image of a term with
holes is reduced until its head is a constant, a variable or a hole, and
compared with the target: two different heads refute the term, equal ones leave
their arguments to compare, and a hole is filled with each word or variable of
its type in turn.

Every word whose image has a constant uses one up, so that there are finitely
many linear terms to try, but for the words whose image has none, e.g. the
copula *is* before an adjective, sent to the identity: these are allowed only
as many times as asked. When a variable may be repeated there can be
infinitely many terms, e.g. ``w(lambda f: f(f(c)))`` with any number of ``f``
when ``w`` applies its argument to the identity.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from functools import cache, cached_property
from itertools import product
from typing import Callable, Iterator, NamedTuple

from discopy.closed.copydiscard import Term, Ty


@dataclass(frozen=True)
class Tree:
    """
    A term in beta normal eta long form: the number of variables it binds,
    its head, a variable as its level or a constant as its ``repr``, and the
    trees of its arguments.

    Parameters:
        bound : The number of variables bound.
        head : The head.
        args : The arguments of the head.

    >>> tree = Tree(1, "f", (Tree(0, 0), ))
    >>> assert tree.constants == {"f": 1}
    """
    bound: int
    head: int | str
    args: tuple[Tree, ...] = ()

    @cached_property
    def constants(self) -> Counter:
        """
        The constants of the tree with their multiplicity.
        """
        own = Counter([self.head] if isinstance(self.head, str) else [])
        return sum((arg.constants for arg in self.args), own)


@dataclass(frozen=True, eq=False)
class Bound:
    """
    A variable of the term searched for, equal to itself only.

    Parameters:
        typ : The type of the variable.

    >>> x = Bound(Ty("x"))
    >>> assert x == x != Bound(Ty("x"))
    """
    typ: Ty


@dataclass(frozen=True, eq=False)
class Hole:
    """
    A subterm not known yet, in a scope of variables, equal to itself only.

    Parameters:
        typ : The type of the subterm.
        outer : The variables in scope.

    >>> x, y, z = map(Ty, "xyz")
    >>> hole = Hole(x >> (y >> x), (Bound(z), ))
    >>> assert [var.typ for var in hole.bound] == [x, y]
    >>> assert hole.scope == hole.outer + hole.bound
    """
    typ: Ty
    outer: tuple[Bound, ...] = ()

    @cached_property
    def bound(self) -> tuple[Bound, ...]:
        """
        A variable for each argument that the type of the subterm takes.
        """
        return tuple(map(Bound, arguments(self.typ)[0]))

    @cached_property
    def scope(self) -> tuple[Bound, ...]:
        """
        The variables in scope at the head of the subterm.
        """
        return self.outer + self.bound


class Spine(NamedTuple):
    """
    The value of a head applied to values, a function being a Python function
    of values: calling a spine appends an argument.

    Parameters:
        head : A constant, the level of a variable or a :class:`Hole`.
        args : The values it is applied to.

    >>> assert Spine("f")(Spine(0)) == Spine("f", (Spine(0), ))
    """
    head: int | str | Hole
    args: tuple = ()

    def __call__(self, value) -> Spine:
        return Spine(self.head, self.args + (value, ))


Value = Spine | Callable


class Word(NamedTuple):
    """
    The constants of one type and one image.

    Parameters:
        names : The constants.
        typ : Their type.
        value : The value of their image.
        constants : The constants of their image.

    >>> from discopy.lambek.abstract import Lexicon, Ty
    >>> x, y = Ty("x"), Ty("y")
    >>> car, automobile = x("car"), x("automobile")
    >>> F = Lexicon({x: y}, {car: y("CAR"), automobile: y("CAR")})
    >>> word, = Matching(F, [car, automobile]).words["x"]
    >>> assert word.names == [car, automobile]
    """
    names: list[Term]
    typ: Ty
    value: Value
    constants: Counter


class Problem(NamedTuple):
    """
    A value to match with a tree under ``depth`` variables of the target,
    those that the tree binds included once ``opened``.

    Parameters:
        tree : The tree.
        value : The value.
        depth : The number of variables in scope.
        opened : Whether the value is applied to those that the tree binds.

    Comparing heads refutes a problem or leaves those with a hole at the head:

    >>> x = Ty("x")
    >>> matching, hole = Matching(lambda term: term, []), Spine(Hole(x))
    >>> tree = Tree(0, "f", (Tree(0, "a"), ))
    >>> assert matching.simplify([Problem(tree, Spine("g"))], {}) is None
    >>> left, = matching.simplify([Problem(tree, Spine("f", (hole, )))], {})
    >>> assert left.tree == Tree(0, "a") and left.value == hole
    """
    tree: Tree
    value: Value
    depth: int = 0
    opened: bool = False


@cache
def arguments(typ: Ty) -> tuple[tuple[Ty, ...], str]:
    """
    The types of the arguments of a type, then the name of the atom it ends in.

    >>> x, y = Ty("x"), Ty("y")
    >>> assert arguments(x >> (y >> x)) == ((x, y), "x")
    """
    result = []
    while typ.is_exp:
        result, typ = result + [typ.exponent], typ.base
    return tuple(result), str(typ)


def evaluate(term: Term, scope: tuple = ()) -> Callable[[tuple], Value]:
    """
    The value of a term as a function of those of the variables in scope.

    >>> x = Ty("x")
    >>> f = (x >> x)("f")
    >>> twice = x(lambda y: f(f(y))).nested()
    >>> value = evaluate(twice)(())(Spine(0))
    >>> assert value.head == repr(f) and value.args[0].args == (Spine(0), )
    """
    factory = term.ob
    if isinstance(term, factory.Application):
        function = evaluate(term.function, scope)
        argument = evaluate(term.argument, scope)
        return lambda env: function(env)(argument(env))
    if isinstance(term, factory.Lambda):
        body = evaluate(term.body, scope + (term.var, ))
        return lambda env: lambda value: body(env + (value, ))
    if isinstance(term, factory.Variable):
        index = len(scope) - 1 - scope[::-1].index(term)
        return lambda env: env[index]
    if isinstance(term, factory.Constant):
        value = Spine(repr(term))
        return lambda env: value
    raise TypeError(f"Expected a lambda term, got {term!r}.")


def long(term: Term) -> Tree:
    """
    The eta long normal form of a closed term.

    >>> x = Ty("x")
    >>> f = (x >> x)("f")
    >>> assert long(f) == Tree(1, repr(f), (Tree(0, 0), ))
    """
    types = {repr(constant): constant.cod for constant in term.constants}

    def read(value, typ, scope):
        bound, _ = arguments(typ)
        for var in bound:
            value, scope = value(Spine(len(scope))), scope + (var, )
        head = value.head
        inputs, _ = arguments(
            types[head] if isinstance(head, str) else scope[head])
        return Tree(len(bound), head, tuple(
            read(arg, dom, scope) for arg, dom in zip(value.args, inputs)))
    return read(evaluate(term)(()), term.cod, ())


@dataclass
class Matching:
    """
    The search for the terms over some constants that a functor sends to a
    target, up to beta and eta.

    Parameters:
        functor : The functor, from terms to terms.
        constants : The constants a term is made of.
        linear : Whether a variable occurs exactly once, else any number of
            times.

    Example
    -------
    >>> from discopy.lambek.abstract import Lexicon, Ty
    >>> x, y = Ty("x"), Ty("y")
    >>> f, g = (x >> x)("f"), (y >> y)("g")
    >>> F = Lexicon({x: y}, {f: y(lambda z: g(g(z))), x("a"): y("b")})
    >>> matching = Matching(F, [f, x("a")])
    >>> print(*matching(g(g(g(g(y("b"))))), x))
    f(f(a))
    >>> assert not list(matching(g(y("b")), x))
    """
    functor: Callable
    constants: list[Term]
    linear: bool = True

    def __post_init__(self):
        classes: dict[tuple, Word] = {}
        for constant in dict.fromkeys(self.constants):
            image = self.functor(constant).nested()
            tree = long(image)
            classes.setdefault((constant.cod, tree), Word(
                [], constant.cod, evaluate(image)(()), tree.constants)
                ).names.append(constant)
        self.words: dict[str, list[Word]] = {}
        for word in classes.values():
            self.words.setdefault(
                arguments(word.typ)[1], []).append(word)

    def __call__(self, target: Term, typ: Ty,
                 silent: int = 0) -> Iterator[Term]:
        """
        The terms of a type that the functor sends to the target.

        Parameters:
            target : The term to match.
            typ : The type of the terms.
            silent : The largest number of words with no constant in their
                image.
        """
        tree, root = long(target.nested()), Hole(typ)
        for solution in self.solve(
                [Problem(tree, Spine(root))], {}, (root, ),
                tree.constants, silent):
            words = {hole: head.names for hole, (head, _) in solution.items()
                     if isinstance(head, Word)}
            for names in product(*words.values()):
                yield self.read(root, solution, dict(zip(words, names)))

    def force(self, value: Value, solution: dict) -> Value:
        """
        A value with the solved hole at its head, if any, replaced.

        Parameters:
            value : The value.
            solution : The head and the holes of each solved hole.
        """
        while isinstance(value, Spine) and value.head in solution:
            hole, args = value.head, value.args
            head, holes = solution[hole]
            scope = args[:len(hole.scope)]
            value = head.value if isinstance(head, Word) else scope[head]
            for hole in holes:
                value = self.force(value, solution)(Spine(hole, scope))
            for argument in args[len(scope):]:
                value = self.force(value, solution)(argument)
        return value

    def simplify(self, problems: list[Problem], solution: dict
                 ) -> list[Problem] | None:
        """
        The problems with an unsolved hole at the head that are left after
        comparing heads, or ``None`` when two of them differ.

        Parameters:
            problems : The problems to simplify.
            solution : The head and the holes of each solved hole.
        """
        todo, result = list(problems), []
        while todo:
            tree, value, depth, opened = todo.pop()
            for _ in range(0 if opened else tree.bound):
                value = self.force(value, solution)(Spine(depth))
                depth += 1
            value = self.force(value, solution)
            if isinstance(value.head, Hole):
                result.append(Problem(tree, value, depth, True))
            elif value.head != tree.head:
                return None
            else:
                todo += [Problem(arg, x, depth)
                         for arg, x in zip(tree.args, value.args)]
        return result

    # pylint: disable-next=too-many-arguments,too-many-locals,R0917
    def solve(self, problems: list[Problem], solution: dict,
              holes: tuple[Hole, ...], budget: Counter, silent: int,
              unused: frozenset = frozenset()) -> Iterator[dict]:
        """
        The solutions of some problems, as the head and the holes of each
        hole, that extend a solution.

        Parameters:
            problems : The problems to solve.
            solution : The head and the holes of each solved hole.
            holes : The unsolved holes.
            budget : The constants of the target that no word has used.
            silent : The number of words with no constant still allowed.
            unused : The variables that have not occurred.
        """
        left = self.simplify(problems, solution)
        if left is None:
            return
        if not left:
            if not holes and not unused:
                yield solution
            return
        options: dict = {}
        for tree, value, *_ in left:
            hole, constants = value.head, tree.constants
            if hole not in options:
                options[hole] = self.options(hole, budget, silent, unused)
            options[hole] = [
                head for head in options[hole]
                if isinstance(head, int) or head.constants <= constants]
        hole = min(options, key=lambda hole: len(options[hole]))
        rest = tuple(x for x in holes if x is not hole)
        for head in options[hole]:
            variable = isinstance(head, int)
            typ = hole.scope[head].typ if variable else head.typ
            new = tuple(Hole(x, hole.scope) for x in arguments(typ)[0])
            pending = unused
            if self.linear:
                pending = unused.union(hole.bound).difference(
                    [hole.scope[head]] if variable else [])
                if not pending.issubset(
                        x for y in new + rest for x in y.scope):
                    continue
            used = Counter() if variable else head.constants
            yield from self.solve(
                left, {**solution, hole: (head, new)}, new + rest,
                budget - used, silent - (not variable and not used),
                pending)

    def options(self, hole: Hole, budget: Counter, silent: int,
                unused: frozenset) -> list[int | Word]:
        """
        The heads that a hole may have: a variable as its index in scope, or
        a word.

        Parameters:
            hole : The hole.
            budget : The constants of the target that no word has used.
            silent : The number of words with no constant still allowed.
            unused : The variables that have not occurred.
        """
        _, atom = arguments(hole.typ)
        return [
            word for word in self.words.get(atom, [])
            if (word.constants <= budget if word.constants else silent)] + [
            i for i, var in enumerate(hole.scope)
            if arguments(var.typ)[1] == atom and (
                not self.linear or var in hole.bound or var in unused)]

    def read(self, hole: Hole, solution: dict, names: dict,
             variables: tuple = ()) -> Term:
        """
        The term of a solved hole, in eta short form.

        Parameters:
            hole : The hole.
            solution : The head and the holes of each hole.
            names : The constant at the head of each hole that has one.
            variables : The variables in scope.
        """
        head, holes = solution[hole]
        bound = [typ.Variable(f"x{len(variables) + i}", typ)
                 for i, typ in enumerate(arguments(hole.typ)[0])]
        variables += tuple(bound)
        term = names[hole] if isinstance(head, Word) else variables[head]
        for argument in holes:
            term = term(self.read(argument, solution, names, variables))
        while bound and isinstance(term, term.ob.Application)\
                and term.argument == bound[-1]\
                and bound[-1] not in term.function.freevars:
            term, bound = term.function, bound[:-1]
        for var in reversed(bound):
            term = var.cod.Lambda(var, term)
        return term
