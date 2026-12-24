# -*- coding: utf-8 -*-

"""
Montague semantics: a :class:`Lexicon` from the abstract vocabulary of a
categorial grammar to the formulas of higher-order logic,
:class:`~discopy.peirce.beta.Formula`, i.e. a functor of free closed
categories, after Montague's `The proper treatment of quantification in
ordinary English (1973) <https://doi.org/10.1007/978-94-010-2506-5_10>`_ and
de Groote's abstract categorial grammars, see
:mod:`~discopy.lambek.abstract`.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Lexicon
    Tree

.. admonition:: Functions

    .. autosummary::
        :template: function.rst
        :nosignatures:
        :toctree:

        proper_noun
        common_noun
        adjective
        determiner
        intransitive_verb
        verb
        transitive_verb
        preposition
        intensional_verb
        copula
        negation
        coordinator
        pairing
        relative_pronoun
        auxiliary
        english
        eta
        surface_order
        to_surface
        to_pairs
        to_each
        to_term

.. autodata:: E
.. autodata:: Predicate
.. autodata:: Quantifier
.. autodata:: Relation
.. autodata:: COLLECTIVE

Thetis loves a mortal
---------------------

A noun phrase is a :data:`Quantifier`, a set of sets of individuals, a noun a
:data:`Predicate` and a sentence a :data:`~discopy.peirce.beta.Prop`. A
lexicon sends each word of a parse to a formula of the image of its type and
gives the normal form of the image of the parse, here of the derivation of
the ACT 2019 tutorial, which a CCG parser such as
:mod:`~discopy.lambek.bobcat` writes as a tree in the JSON format of depccg:

>>> thetis = {"type": "ba", "cat": "S[dcl]", "children": [
...     {"word": "Thetis", "cat": "NP"},
...     {"type": "fa", "cat": r"S[dcl]\\NP", "children": [
...         {"word": "loves", "cat": r"(S[dcl]\\NP)/NP"},
...         {"type": "fa", "cat": "NP", "children": [
...             {"word": "a", "cat": "NP/N"},
...             {"word": "mortal", "cat": "N"}]}]}]}
>>> L = Lexicon(ar_map={"a": determiner("exists", var="z")})
>>> formula = L(thetis)
>>> print(formula)
E.exists(lambda z: mortal(z) & loves(Thetis, z))
>>> print(formula.to_latex())
\\exists z.\\, \\mathrm{mortal}(z) \\wedge \\mathrm{loves}(\\mathrm{Thetis}, z)

:meth:`Lexicon.tree` annotates every node of the derivation with the
formula of its span, drawn with :meth:`Tree.draw`:

>>> tree = L.tree(thetis)
>>> print(tree.children[1].formula.to_latex())
\\lambda S.\\, S(\\lambda x.\\, \\exists z.\\, \\mathrm{mortal}(z) \\wedge \
\\mathrm{loves}(x, z))
>>> tree.draw(doctest="docs/_static/montague/thetis-loves-a-mortal.svg")

.. image:: /_static/montague/thetis-loves-a-mortal.svg
    :align: center

or as a DisCoPy diagram, :meth:`Tree.to_diagram`, a box for each word and
each rule:

>>> tree.to_diagram().draw(
...     figsize=(12, 5), fontsize_types=9,
...     doctest="docs/_static/montague/thetis-derivation.svg")

.. image:: /_static/montague/thetis-derivation.svg
    :align: center

The formula compiles to a beta graph, :meth:`Formula.to_diagram
<discopy.peirce.beta.Formula.to_diagram>`, and both evaluate in a model
to the same truth value, here with Thetis the first of two individuals, who
loves the second, mortal:

>>> from discopy.peirce import beta
>>> diagram = formula.to_diagram()
>>> print(diagram)
Spider(0, 1, E) >> Spider(1, 2, E) >> mortal @ E >> Thetis @ E >> loves
>>> diagram.draw(doctest="docs/_static/montague/thetis-beta.svg")

.. image:: /_static/montague/thetis-beta.svg
    :align: center

>>> M = beta.Model(ob={"E": 2}, ar={
...     "Thetis": [1, 0], "mortal": [0, 1], "loves": [0, 1, 0, 0]})
>>> assert formula.eval(M) == M(diagram) and M(diagram).array.all()

Conjunction and tuples
----------------------

*And* has two entries. It is a conjunction, pointwise, see
:func:`coordinator`: *Alice and Bob sleep* says it of each, and so does *every
map and comap holds*, see :func:`to_each`. Where the word
that takes the coordination asks for two things at once, see
:data:`COLLECTIVE`, it is a tuple, the constant ``and_pair`` of the same type,
see :func:`to_pairs`: *between Alice and Bob* is about the pair of them, not
about one thing that is both. The lexicon gives each constant one meaning, so
:func:`to_pairs` then :func:`to_each` choose before it: on a categorial parse,
e.g. Bobcat's, the lexicon runs them, while an abstract term is read as it is.

>>> from discopy.lambek.abstract import Ty
>>> np, s = Ty("NP"), Ty("S")
>>> and_ = (np >> (np >> np))("and")
>>> both = and_(np("Alice"))(np("Bob"))
>>> print(Lexicon()((np >> s)("sleep")(both)))
sleep(Alice) & sleep(Bob)
>>> n = Ty("N")
>>> between, a = (n >> (np >> n))("between"), (n >> np)("a")
>>> term = (np >> s)("sleeps")(a(between(n("point"))(both)))
>>> print(Lexicon()(to_pairs(term)))
E.exists(lambda y: point(y) & between(y, pair_of(Alice, Bob)) & sleeps(y))

Scope and intension
-------------------

A transitive verb takes its object either inside the scope of its subject,
the surface reading, or outside it, the inverse one, see
:func:`transitive_verb`, and *seeks* is *wants to find* with its object
either outside *wants*, de re, or inside it, de dicto, see
:func:`intensional_verb`. :meth:`Lexicon.readings` gives the distinct ones:

>>> student = {"type": "ba", "cat": "S[dcl]", "children": [
...     {"type": "fa", "cat": "NP", "children": [
...         {"word": "Every", "cat": "NP/N"},
...         {"word": "student", "cat": "N"}]},
...     {"type": "fa", "cat": r"S[dcl]\\NP", "children": [
...         {"word": "read", "cat": r"(S[dcl]\\NP)/NP"},
...         {"type": "fa", "cat": "NP", "children": [
...             {"word": "a", "cat": "NP/N"},
...             {"word": "book", "cat": "N"}]}]}]}
>>> print(*Lexicon().readings(student), sep="\\n")
E.forall(lambda x: student(x) <= E.exists(lambda y: book(y) & read(x, y)))
E.exists(lambda y: book(y) & E.forall(lambda x: student(x) <= read(x, y)))

>>> from discopy.lambek.abstract import Ty
>>> n, np, s = Ty("n"), Ty("np"), Ty("s")
>>> John, seeks = np("John"), (np >> (np >> s))("seeks")
>>> a, unicorn = (n >> np)("a"), n("unicorn")
>>> print(*Lexicon().readings(seeks(John)(a(unicorn))), sep="\\n")
E.exists(lambda y: unicorn(y) & wants(John, find(John, y)))
wants(John, E.exists(lambda y: unicorn(y) & find(John, y)))
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import partial
from itertools import count, product
from typing import Callable

from discopy import monoidal
from discopy.lambek import abstract, categorial
from discopy.peirce.beta import (
    Eq, Exists, Forall, Formula, Prop, Sort, Syntax)

E = Sort("E")
""" The sort of individuals, Montague's ``e``. """

Predicate = E >> Prop
""" The sort of predicates, sets of individuals, e.g. a noun. """

Quantifier = Predicate >> Prop
""" The sort of quantifiers, sets of predicates, e.g. a noun phrase. """

Relation = E >> (E >> Prop)
""" The sort of binary relations, e.g. a transitive verb's. """

Meaning = Formula | Callable[[Sort], "Formula | None"]
""" A formula, or a function from the semantic type to one or ``None``. """

NAMES = ["S", "O", "I"]
""" The names of the arguments of a word in the order they are said, e.g.
the subject, object and indirect object of a verb. """

PUNCTUATION = frozenset({
    ",", ".", ":", ";", "LRB", "RRB", "LQU", "RQU", "?", "!"})
""" The atoms of punctuation, which a rule of a parser drops. """


def bind(var: str, typ: Sort, body: Callable) -> Formula:
    """
    The abstraction of a variable named ``var`` of sort ``typ`` in a body,
    a Python function of it.

    >>> print(bind("z", E, lambda z: Predicate("mortal")(z)))
    E(lambda z: mortal(z))
    """
    variable = Sort.Variable(var, typ)
    return Sort.Kappa(variable, body(variable))


def proper_noun(name: str) -> Formula:
    """
    A proper noun as the quantifier of the individual it names,
    ``λP. P(name)``.

    >>> print(proper_noun("Thetis"))
    (E >> Prop)(lambda P: P(Thetis))
    """
    return Predicate(lambda P: P(E(name)))


def common_noun(name: str) -> Formula:
    """
    A common noun as a predicate.

    >>> assert common_noun("mortal") == Predicate("mortal")
    """
    return Predicate(name)


def adjective(name: str) -> Formula:
    """
    An intersective adjective, ``λP x. name(x) ∧ P(x)``.

    >>> print(adjective("big"))
    (E >> Prop)(lambda P: E(lambda x: big(x) & P(x)))
    """
    return Predicate(lambda P: E(lambda x: Predicate(name)(x) & P(x)))


def determiner(kind: str = "exists", var: str | None = None) -> Formula:
    """
    A determiner, from the predicate of its noun to a quantifier: ``exists``
    (*a*), ``forall`` (*every*), ``no`` or ``the``, Russell's: there is
    exactly one. The variable it binds is ``var``, ``y`` for an existential
    and ``x`` otherwise by default.

    >>> print(determiner("forall"))
    (E >> Prop)(lambda P: (E >> Prop)(lambda Q: E.forall(\
lambda x: P(x) <= Q(x))))
    >>> print(determiner("the").to_latex())
    \\lambda P.\\, \\lambda Q.\\, \\exists x.\\, P(x) \\wedge (\\forall u.\\, \
P(u) \\to u = x) \\wedge Q(x)
    """
    var = var or ("y" if kind == "exists" else "x")
    bodies = {
        "exists": lambda P, Q: Exists(E)(bind(var, E, lambda x: P(x) & Q(x))),
        "forall": lambda P, Q: Forall(E)(bind(var, E, lambda x: P(x) <= Q(x))),
        "no": lambda P, Q: ~Exists(E)(bind(var, E, lambda x: P(x) & Q(x))),
        "the": lambda P, Q: Exists(E)(bind(var, E, lambda x: P(x) & Forall(E)(
            lambda u: P(u) <= Eq(u, x)) & Q(x)))}
    if kind not in bodies:
        raise ValueError(f"Expected one of {list(bodies)}, got {kind}.")
    return Predicate(lambda P: Predicate(lambda Q: bodies[kind](P, Q)))


def intransitive_verb(name: str) -> Formula:
    """
    An intransitive verb, from the quantifier of its subject to a sentence,
    ``λS. S(λx. name(x))``.

    >>> print(intransitive_verb("sleeps"))
    ((E >> Prop) >> Prop)(lambda S: S(lambda x: sleeps(x)))
    """
    return Quantifier(lambda S: S(lambda x: Predicate(name)(x)))


def verb(name: str, arity: int = 2, scope: str = "surface") -> Formula:
    """
    A verb of ``arity`` noun phrases, from their quantifiers in the order
    they are said, subject first, to a sentence: each takes scope over the
    next on the ``"surface"``, ``λS O. S(λx. O(λy. name(x, y)))`` for two,
    and under it in the ``"inverse"`` reading,
    ``λS O. O(λy. S(λx. name(x, y)))``.

    >>> print(verb("gave", 3, "inverse").to_latex())
    \\lambda S.\\, \\lambda O.\\, \\lambda I.\\, I(\\lambda z.\\, \
O(\\lambda y.\\, S(\\lambda x.\\, \\mathrm{gave}(x, y, z))))
    """
    if scope not in ("surface", "inverse"):
        raise ValueError(f"Expected 'surface' or 'inverse', got {scope}.")
    relation = Prop
    for _ in range(arity):
        relation = E >> relation
    quantifiers = [Sort.Variable(q, Quantifier) for q in (
        NAMES + [f"Q{i}" for i in range(len(NAMES), arity)])[:arity]]
    individuals = [Sort.Variable(x, E) for x in (
        ["x", "y", "z"] + [f"x{i}" for i in range(3, arity)])[:arity]]
    body = relation(name)(*individuals)
    order = range(arity) if scope == "surface" else range(arity)[::-1]
    for i in reversed(order):
        body = quantifiers[i](Sort.Kappa(individuals[i], body))
    for quantifier in reversed(quantifiers):
        body = Sort.Kappa(quantifier, body)
    return body


def transitive_verb(name: str, scope: str = "surface") -> Formula:
    """
    A transitive verb, from the quantifiers of its subject then its object
    to a sentence, see :func:`verb`.

    >>> print(transitive_verb("loves", "inverse"))
    ((E >> Prop) >> Prop)(lambda S: ((E >> Prop) >> Prop)(lambda O: \
O(lambda y: S(lambda x: loves(x, y)))))
    """
    return verb(name, 2, scope)


def preposition(name: str) -> Formula:
    """
    A preposition on a noun, *cat on the mat*, from the predicate of the
    noun then the quantifier of its object to a predicate,
    ``λP O x. P(x) ∧ O(λy. name(x, y))``.

    >>> print(preposition("on"))
    (E >> Prop)(lambda P: ((E >> Prop) >> Prop)(lambda O: E(\
lambda x: P(x) & O(lambda y: on(x, y)))))
    """
    return Predicate(lambda P: Quantifier(lambda O: E(
        lambda x: P(x) & O(lambda y: Relation(name)(x, y)))))


def intensional_verb(reading: str = "de_re", wants: str = "wants",
                     find: str = "find") -> Formula:
    """
    An intensional verb, Montague's *seeks*, as *wants to find*, with
    ``wants : E >> (Prop >> Prop)`` and ``find : E >> (E >> Prop)``: its
    object takes scope over *wants* ``"de_re"``, there is something the
    subject wants to find, and under it ``"de_dicto"``, the subject wants
    there to be something they find.

    >>> print(intensional_verb("de_dicto"))
    ((E >> Prop) >> Prop)(lambda S: ((E >> Prop) >> Prop)(lambda O: \
S(lambda x: wants(x, O(lambda y: find(x, y))))))
    """
    want, found = (E >> (Prop >> Prop))(wants), Relation(find)
    if reading == "de_re":
        return Quantifier(lambda S: Quantifier(lambda O: S(
            lambda x: O(lambda y: want(x, found(x, y))))))
    if reading == "de_dicto":
        return Quantifier(lambda S: Quantifier(lambda O: S(
            lambda x: want(x, O(lambda y: found(x, y))))))
    raise ValueError(f"Expected 'de_re' or 'de_dicto', got {reading}.")


def copula() -> Formula:
    """
    The copula of two noun phrases, *is*, as equality,
    ``λS O. S(λx. O(λy. x = y))``.

    >>> print(copula())
    ((E >> Prop) >> Prop)(lambda S: ((E >> Prop) >> Prop)(lambda O: \
S(lambda x: O(lambda y: Eq(x, y)))))
    """
    return Quantifier(lambda S: Quantifier(lambda O: S(
        lambda x: O(lambda y: Eq(x, y)))))


def negation(typ: Sort = Prop) -> Formula | None:
    """
    Negation of a sort that ends in :data:`~discopy.peirce.beta.Prop`,
    pointwise, or ``None`` for any other sort.

    >>> print(negation(Prop))
    Prop(lambda p: ~p)
    >>> print(negation(Predicate))
    (E >> Prop)(lambda p: E(lambda u: ~p(u)))
    """
    if typ == Prop:
        return Prop(lambda p: ~p)
    if not typ.is_exp or (inner := negation(typ.base)) is None:
        return None
    return typ(lambda p: typ.exponent(lambda u: inner(p(u)).normal_form()))


def coordinator(kind: str = "and", typ: Sort = Prop) -> Formula | None:
    """
    Generalised coordination of a sort that ends in
    :data:`~discopy.peirce.beta.Prop`, ``"and"`` or ``"or"`` pointwise,
    or ``None`` for any other sort. A verb phrase, from the noun phrase of
    its subject to a sentence, is coordinated under its subject, as
    Montague does, so that both conjuncts are of one individual: *a man
    sleeps and runs* is not *a man sleeps and a man runs*.

    >>> vp = Quantifier >> Prop
    >>> sleeps, runs = (vp(name) for name in ("sleeps", "runs"))
    >>> sentence = coordinator("and", vp)(sleeps)(runs)(Quantifier("a_man"))
    >>> print(sentence.normal_form())
    a_man(lambda y: sleeps(lambda P: P(y)) & runs(lambda P: P(y)))

    >>> print(coordinator("or"))
    Prop(lambda p: Prop(lambda q: p | q))
    >>> print(coordinator("and", Predicate))
    (E >> Prop)(lambda p: (E >> Prop)(lambda q: E(lambda u: p(u) & q(u))))
    """
    if typ == Prop:
        if kind not in ("and", "or"):
            raise ValueError(f"Expected 'and' or 'or', got {kind}.")
        return Prop(lambda p: Prop(
            lambda q: p & q if kind == "and" else p | q))
    if typ == Quantifier >> Prop and (conjoin := coordinator(kind)):
        lift = lambda y: Predicate(lambda P: P(y))
        return typ(lambda p: typ(lambda q: Quantifier(lambda S: S(E(
            lambda y: conjoin(p(lift(y)))(q(lift(y))))))))
    if not typ.is_exp or (inner := coordinator(kind, typ.base)) is None:
        return None
    return typ(lambda p: typ(lambda q: typ.exponent(
        lambda u: inner(p(u), q(u)).normal_form())))


def pairing(typ: Sort = Quantifier) -> Formula | None:
    """
    The tuple of two noun phrases or of two nouns, the other entry of *and*,
    or ``None`` for any other sort. The pair of individuals ``x`` and ``y`` is
    the individual ``pair_of(x, y)``: two noun phrases give the quantifier over
    such pairs, two nouns the predicate of being one.

    >>> print(pairing(Quantifier).to_latex())
    \\lambda p.\\, \\lambda q.\\, \\lambda P.\\, \
p(\\lambda x.\\, q(\\lambda y.\\, P(\\mathrm{pair\\_of}(x, y))))
    >>> print(pairing(Predicate))
    (E >> Prop)(lambda p: (E >> Prop)(lambda q: E(lambda z: \
E.exists(lambda a: E.exists(lambda b: p(a) & q(b) & Eq(z, pair_of(a, b)))))))
    >>> assert pairing(Prop) is None
    """
    pair_of = (E >> (E >> E))("pair_of")
    if typ == Quantifier:
        return typ(lambda p: typ(lambda q: Predicate(lambda P: p(
            E(lambda x: q(E(lambda y: P(pair_of(x, y)))))))))
    if typ == Predicate:
        return typ(lambda p: typ(lambda q: E(lambda z: E.exists(
            lambda a: E.exists(
                lambda b: p(a) & q(b) & Eq(z, pair_of(a, b)))))))
    return None


def relative_pronoun() -> Formula:
    """
    A relative pronoun, *who*, from the noun it follows then a verb phrase
    to a noun, ``λP V x. P(x) ∧ V(λQ. Q(x))``.

    >>> print(relative_pronoun())
    (E >> Prop)(lambda P: (((E >> Prop) >> Prop) >> Prop)(lambda V: \
E(lambda x: P(x) & V(lambda Q: Q(x)))))
    """
    return Predicate(lambda P: (Quantifier >> Prop)(lambda V: E(
        lambda x: P(x) & V(lambda Q: Q(x)))))


def auxiliary(name: str) -> Formula:
    """
    An auxiliary verb, e.g. *will* or *does*, from its subject then a verb
    phrase to a sentence, as a higher-order constant ``name`` of sort
    ``Predicate >> Predicate`` applied to the predicate of the verb phrase,
    ``λS V. S(λx. name(λy. V(λP. P(y)), x))``.

    >>> print(auxiliary("will"))
    ((E >> Prop) >> Prop)(lambda S: (((E >> Prop) >> Prop) >> Prop)(\
lambda V: S(lambda x: will(lambda y: V(lambda P: P(y)), x))))
    """
    modal = (Predicate >> Predicate)(name)
    return Quantifier(lambda S: (Quantifier >> Prop)(lambda V: S(
        lambda x: modal(lambda y: V(lambda P: P(y)), x))))


def eta(term: Formula) -> Formula:
    """
    The eta normal form of a formula: ``λx. f(x)`` is ``f`` when ``x`` is
    not free in ``f``.

    >>> sleeps = Predicate("sleeps")
    >>> assert eta(E(lambda x: sleeps(x)).nested()) == sleeps
    """
    if isinstance(term, Sort.Lambda):
        body = eta(term.body)
        if isinstance(body, Sort.Application) and body.argument == term.var\
                and term.var not in body.function.freevars:
            return body.function
        return Sort.Lambda(term.var, body)
    if isinstance(term, Sort.Application):
        return eta(term.function)(eta(term.argument))
    return term


AUXILIARIES = (
    "do", "does", "did", "will", "would", "shall", "should", "can", "could",
    "may", "might", "must", "has", "have", "had")
""" The auxiliary verbs of English, each a constant, see :func:`auxiliary`. """


COLLECTIVE = {
    "preposition": ("among", "between"),
    "noun": (
        "adjunction", "combination", "composition", "connection",
        "correspondence", "difference", "distinction", "duality",
        "equilibrium", "equivalence", "identity", "interaction", "interplay",
        "intersection", "mixture", "opposite", "opposites", "opposition",
        "pair", "product", "relation", "relationship", "sum", "synthesis",
        "unification", "union", "unity"),
    "predicate": (
        "adjoint", "different", "disjoint", "distinct", "dual", "equal",
        "equivalent", "identical", "inverse", "isomorphic", "one",
        "opposite", "same", "similar", "united"),
    "verb": ("agree", "coincide", "commute", "constitute", "form", "interact")}
""" The words of English that take two things at once, so that the *and*
which gives them is a tuple, see :func:`to_pairs`: a preposition of its
object, a noun, singular or plural, of the object of *of*, a predicate of the
subject of a copula, a verb of its subject, and so is the subject of *have the
same*. A listed word is not always collective: *positions and directions always
form sets* says it of each, and is wrongly read as a pair. """


def _spine(term: abstract.Term) -> tuple[abstract.Term, list]:
    """ The head of a term and the arguments it is applied to, in order. """
    head, args = term, []
    while isinstance(head, abstract.Ty.Application):
        head, args = head.function, [head.argument] + args
    return head, args


def _apply(head: abstract.Term, args: list) -> abstract.Term:
    """ The inverse of :func:`_spine`. """
    for arg in args:
        head = head(arg)
    return head


def _word(term: abstract.Term) -> str | None:
    """ The word of a constant in lower case. """
    constant = isinstance(term, abstract.Ty.Constant)
    return term.name.lower() if constant else None


def _determined(term: abstract.Term) -> bool:
    """ Whether a term is a determiner applied to a noun. """
    return isinstance(term, abstract.Ty.Application)\
        and isinstance(term.function, abstract.Ty.Constant)\
        and OB_MAP.get(term.argument.cod) == Predicate\
        and OB_MAP.get(term.cod) == Quantifier


def _nominal(typ: abstract.Ty) -> bool:
    """
    Whether a type is that of a noun, maybe of its complements, e.g.
    ``PP >> N``, but not of an adjective ``N >> N``.
    """
    while typ.is_exp:
        if OB_MAP.get(typ.exponent) == Predicate:
            return False
        typ = typ.base
    return OB_MAP.get(typ) == Predicate


def _coordination(term: abstract.Term) -> str | None:
    """ The *and* or *or* of a coordination or of its list, if one. """
    head, args = _spine(term)
    if len(args) < 2:
        return None
    name = _word(head)
    if name in (",", ";"):
        return _coordination(args[1])
    return name if name in ("and", "or") else None


def _conjuncts(term: abstract.Term, listed: bool = False) -> tuple | None:
    """
    The two conjuncts of an *and*, of two noun phrases or of two nouns, or
    ``None``. The *and* of two nouns may be under their modifiers, which each
    conjunct then has: ``big(and(cats)(dogs))`` gives ``big(cats)`` and
    ``big(dogs)``. A comma of a list is an *and* too, and so is one of the
    left conjunct of a list, ``listed``.
    """
    head, args = _spine(term)
    name = _word(head)
    if name in ("and", "or", ",", ";", "and_pair"):
        if len(args) < 2 or not (listed and name in (",", ";")
                                 or _coordination(term) == "and"):
            return None
        left, right = args[:2]
        if _apply(head, args[:2]).cod != left.cod:
            return None
        if _nominal(left.cod)\
                or len(args) == 2 and OB_MAP.get(left.cod) == Quantifier:
            return _apply(left, args[2:]), _apply(right, args[2:])
        return None
    if not _nominal(term.cod):
        return None
    for i, arg in enumerate(args):
        if _nominal(arg.cod) and (found := _conjuncts(arg)):
            return tuple(
                _apply(head, args[:i] + [x] + args[i + 1:]) for x in found)
    return None


def to_pairs(term: abstract.Term) -> abstract.Term:
    """
    The abstract term with the constant ``and`` of nouns or noun phrases
    renamed ``and_pair`` where a word of :data:`COLLECTIVE` takes it, maybe
    under determiners and modifiers, which each noun of the tuple then has: the
    word asks for a tuple. So do the commas and semicolons of its list, *A, B
    and C*, but not one after the *and*, which may set an apposition. A verb
    or a copula may be under *not* or an adverb of its verb phrase.

    Parameters:
        term : An abstract term in normal form, its words taking their
            arguments in the order they are said, see :func:`to_surface`.

    >>> from discopy.lambek.abstract import Ty
    >>> n, np = Ty("N"), Ty("NP")
    >>> space_time = (n >> (n >> n))("and")(n("space"))(n("time"))
    >>> the, of = (n >> np)("the"), (n >> (np >> n))("of")
    >>> u = (n >> np)("u")
    >>> print(to_pairs(the(of(n("unity"))(u(space_time)))))
    the(of(unity)(u(and_pair(space)(time))))
    >>> print(to_pairs(the(of(n("history"))(u(space_time)))))
    the(of(history)(u(and(space)(time))))

    A predicate asks its subject for a tuple, unless it takes an object, as in
    *equivalent to*:

    >>> pp, s = Ty("PP"), Ty("S")
    >>> alice_bob = (np >> (np >> np))("and")(np("Alice"))(np("Bob"))
    >>> are = (np >> (n >> s))("are")
    >>> print(to_pairs(are(alice_bob)(n("equal"))))
    are(and_pair(Alice)(Bob))(equal)
    >>> between, comma = (np >> (np >> np))("between"), (
    ...     np >> (np >> np))(",")
    >>> bob_carol = (np >> (np >> np))("and")(np("Bob"))(np("Carol"))
    >>> print(to_pairs(between(np("Dan"))(comma(np("Alice"))(bob_carol))))
    between(Dan)(and_pair(Alice)(and_pair(Bob)(Carol)))
    >>> to_carol = (np >> pp)("to")(np("Carol"))
    >>> print(to_pairs(are(alice_bob)((pp >> n)("equal")(to_carol))))
    are(and(Alice)(Bob))(equal(to(Carol)))
    """
    ty = abstract.Ty
    nominal = (Predicate, Quantifier)

    def collective_noun(name):
        if not name:
            return False
        singular = name[:-3] + "y" if name.endswith("ies")\
            else name.removesuffix("s")
        return not {name, singular}.isdisjoint(COLLECTIVE["noun"])

    def pair_up(term, listed=False):
        """ A comma of the left conjunct of a list, ``listed``, pairs too. """
        if _determined(term):
            return term.function(pair_up(term.argument))
        if OB_MAP.get(term.cod) not in nominal\
                or (found := _conjuncts(term, listed)) is None:
            return term
        typ = term.cod
        return (typ >> (typ >> typ))("and_pair")(
            pair_up(found[0], listed=True))(pair_up(found[1]))

    def relational(term):
        """ Whether the noun under some modifiers asks for a tuple. """
        while isinstance(term, ty.Application):
            head, args = _spine(term)
            if len(args) != 1:
                return collective_noun(_word(head))
            if collective_noun(_word(head)):
                return True
            term = term.argument
        return collective_noun(_word(term))

    def predicate(term, words=COLLECTIVE["predicate"]):
        """ Whether a complement is a collective predicate with no object. """
        if isinstance(term, ty.Lambda):
            head, args = _spine(term.body)
            heads = [_word(head)] + [_word(_spine(arg)[0]) for arg in args]
            return {"to", "with", "from"}.isdisjoint(heads) and (
                heads[0] in words or any(
                    OB_MAP.get(arg.cod) != Quantifier
                    and predicate(arg, words)
                    for arg in args if arg != term.var))
        if _determined(term):
            term = term.argument
        head, args = _spine(term)
        return _word(head) in words and all(
            OB_MAP.get(arg.cod) == Predicate for arg in args)

    def collective(name, args):
        """ Whether a verb or a copula takes its subject as a tuple. """
        if name in COLLECTIVE["verb"]:
            return True
        if len(args) < 2:
            return False
        return name in ("is", "are", "was", "were") and predicate(args[1])\
            or name in ("has", "have", "share")\
            and predicate(args[1], ("same", ))

    def verb_phrase(phrase):
        """ Whether a verb phrase, under adverbs or *not*, is collective. """
        head, args = _spine(phrase.body)
        if not args or args[0] != phrase.var:
            return False
        return collective(_word(head), args) or len(args) == 2\
            and isinstance(args[1], ty.Lambda) and verb_phrase(args[1])

    if isinstance(term, ty.Lambda):
        return ty.Lambda(term.var, to_pairs(term.body))
    if not isinstance(term, ty.Application):
        return term
    head, args = _spine(term)
    name, args = _word(head), [to_pairs(arg) for arg in args]
    if name in COLLECTIVE["preposition"]:
        args[-1] = pair_up(args[-1])
    elif name == "of" and len(args) > 1 and relational(args[0]):
        args[1] = pair_up(args[1])
    elif collective_noun(name):
        args = [
            arg.function(pair_up(arg.argument))
            if isinstance(arg, ty.Application) and _word(arg.function) == "of"
            else arg for arg in args]
    elif collective(name, args) or len(args) == 2\
            and isinstance(args[1], ty.Lambda) and verb_phrase(args[1]):
        args[0] = pair_up(args[0])
    result = to_pairs(head) if isinstance(head, ty.Lambda) else head
    return _apply(result, args)


def to_each(term: abstract.Term) -> abstract.Term:
    """
    The abstract term with the *and* of two nouns made one of two noun
    phrases, each with the determiner and the modifiers of the nouns, so that
    the claim is made of each: ``d(M(and(A)(B)))`` is
    ``and(d(M(A)))(d(M(B)))``. The *or* of two nouns is left, being their
    union already, and so are two adjectives, which may be of one thing.

    The tuples come first, see :func:`to_pairs`, whose ``and_pair`` is left.

    Parameters:
        term : An abstract term in normal form.

    >>> from discopy.lambek.abstract import Ty
    >>> n, np, s = Ty("N"), Ty("NP"), Ty("S")
    >>> and_, every = (n >> (n >> n))("and"), (n >> np)("every")
    >>> big, hold = (n >> n)("big"), (np >> s)("hold")
    >>> term = hold(every(big(and_(n("map"))(n("comap")))))
    >>> print(to_each(term))
    hold(and(every(big(map)))(every(big(comap))))
    >>> print(Lexicon()(to_each(term)))
    E.forall(lambda x: big(x) & map(x) <= hold(x)) \
& E.forall(lambda x: big(x) & comap(x) <= hold(x))
    """
    ty = abstract.Ty

    def distribute(determiner, noun, listed=False):
        if (found := _conjuncts(noun, listed)) is None:
            return determiner(to_each(noun))
        typ = determiner.cod.base
        return (typ >> (typ >> typ))("and")(
            distribute(determiner, found[0], listed=True))(
                distribute(determiner, found[1]))

    if isinstance(term, ty.Lambda):
        return ty.Lambda(term.var, to_each(term.body))
    if not isinstance(term, ty.Application):
        return term
    if _determined(term):
        return distribute(term.function, term.argument)
    return to_each(term.function)(to_each(term.argument))


def english(reading: str = "de_re") -> dict[str, list[Meaning]]:
    """
    The meanings of the closed-class words of English, by word in lower case,
    each a list of candidates of which a lexicon takes the first of the
    semantic type it wants, see :meth:`Lexicon.meaning`. An auxiliary, e.g.
    *will* or *does*, is a higher-order constant, see :func:`auxiliary`, the
    infinitive *to* is the identity, and so is *is* before an adjective,
    applying its verb phrase to its subject, and the unary rules
    ``u`` and ``lex`` of Bobcat and depccg that make a noun phrase of a bare
    noun, e.g. *dogs* in *dogs bark*, are existential. *And* is a conjunction
    and ``and_pair``, its entry where a word asks for a tuple, see
    :func:`to_pairs`, a :func:`pairing`. A semicolon between two sentences is
    their conjunction.

    >>> words = english()
    >>> assert words["every"] == [determiner("forall")]
    >>> assert words["seeks"] == [intensional_verb("de_re")]
    """
    def identity(typ):
        if typ.is_exp and typ.exponent == typ.base:
            return typ.exponent(lambda x: x)
        if typ.is_exp and typ.base.is_exp\
                and typ.base.exponent == typ.exponent >> typ.base.base:
            return typ.exponent(lambda a: typ.base.exponent(lambda f: f(a)))
        return None

    def binary(meaning):
        return lambda typ: meaning(typ.exponent)\
            if typ.is_exp and typ.base.is_exp\
            and typ.exponent == typ.base.exponent == typ.base.base else None
    vp = Quantifier >> Prop
    meanings = {
        "a an some u lex": (determiner("exists"), ),
        "every all each": (determiner("forall"), ),
        "no": (determiner("no"), ), "the": (determiner("the"), ),
        "is are was were be": (copula(), identity),
        "to": (identity, ),
        "not n't": (Quantifier(lambda S: vp(lambda V: ~V(S))), negation),
        "and": (binary(partial(coordinator, "and")), ),
        "and_pair": (binary(pairing), ),
        "or": (binary(partial(coordinator, "or")), ),
        ";": (lambda typ: coordinator("and")
              if typ == Prop >> (Prop >> Prop) else None, ),
        "who that which": (relative_pronoun(), ),
        "seeks": (intensional_verb(reading), )}
    words = {word: list(value) for names, value in meanings.items()
             for word in names.split()}
    for word in AUXILIARIES:
        words[word] = [lambda typ, word=word: auxiliary(word)
                       if typ == Quantifier >> (vp >> Prop) else None]
    return words


def surface_order(typ: categorial.Ty) -> list[int]:
    r"""
    The arguments of a categorial type in the order they are said, by their
    positions in the order it takes them: those on its left, the last it
    takes first, then those on its right.

    >>> NP, S = categorial.Ty("NP"), categorial.Ty("S")
    >>> surface_order((NP >> S) << NP)
    [1, 0]
    >>> surface_order(((NP >> S) << NP) << NP)
    [2, 0, 1]
    """
    left, right, position = [], [], 0
    while len(typ) == 1 and typ.is_exp:
        (right if typ.is_over else left).append(position)
        typ, position = typ.base, position + 1
    return left[::-1] + right


def to_surface(term: abstract.Term, words: list) -> abstract.Term:
    """
    The abstract term of a parse with each word of a categorial type taking
    its arguments in the order they are said, see :func:`surface_order`: a
    word ``w`` taking them in another order is the abstraction of a variable
    for each, in that order, of ``w`` applied to them as they are said.

    Parameters:
        term : The abstract term of a categorial parse.
        words : The boxes of the words of the parse, of categorial type.

    >>> NP, S = categorial.Ty("NP"), categorial.Ty("S")
    >>> loves = ((NP >> S) << NP)("loves")
    >>> term = NP("Alice")(loves(NP("Bob")), left=True).to_abstract()
    >>> print(term, to_surface(term, [loves.box]).normal_form(), sep="\\n")
    loves(Bob)(Alice)
    loves(Alice)(Bob)
    """
    images = {}
    for box in words:
        order = surface_order(box.cod)
        if box.dom or order == sorted(order):
            continue
        typ = abstract.Ty.from_categorial(box.cod)
        args = []
        while len(args) < len(order):
            args, typ = args + [typ.exponent], typ.base
        names = NAMES + [f"Q{i}" for i in range(len(NAMES), len(order))]
        variables = [None] * len(order)
        for name, i in zip(names, order):
            variables[i] = abstract.Ty.Variable(name, args[i])
        for i in reversed(order):
            typ = args[i] >> typ
        body = typ(box.name)
        for i in order:
            body = body(variables[i])
        for var in reversed(variables):
            body = abstract.Ty.Lambda(var, body)
        images[abstract.Ty.from_categorial(box.cod)(box.name)] = body
    return abstract.Lexicon(ar_map=images)(term) if images else term


def to_term(diagram: abstract.Diagram) -> abstract.Term:
    """
    The term of an abstract diagram of words, e.g. a derivation of a
    categorial grammar, see
    :meth:`~discopy.lambek.abstract.Diagram.from_categorial`, read off its
    boxes in order: a word is a constant, an evaluation an application, a
    curry an abstraction and a permutation permutes. Any other box, e.g. a
    rule of a parser, is the application of whichever of its inputs takes
    the other, else their composition, else the one input that is not
    punctuation, else a constant named after it.

    >>> n, s = abstract.Ty("n"), abstract.Ty("s")
    >>> d = abstract.Box("Alice", abstract.Ty(), n)\\
    ...     @ abstract.Box("runs", abstract.Ty(), n >> s)\\
    ...     >> abstract.Diagram.ba(n, s)
    >>> print(to_term(d))
    runs(Alice)

    An open diagram is read on a variable for each wire of its domain:

    >>> print(to_term(abstract.Box("f", n, n)))
    f(x0)
    >>> to_term(abstract.Box("g", n, n @ n))
    Traceback (most recent call last):
    ...
    ValueError: Expected a diagram with one output, got n @ n.
    """
    names = count()

    def fresh(typ):
        return abstract.Ty.Variable(f"x{next(names)}", typ)
    if len(diagram.cod) != 1:
        raise ValueError(
            f"Expected a diagram with one output, got {diagram.cod}.")
    return read(diagram, [fresh(x) for x in diagram.dom], fresh)[0]


def read(diagram: abstract.Diagram, inputs: list, fresh: Callable) -> list:
    """
    The terms out of a diagram on the terms ``inputs``, a variable of each
    wire a curry abstracts given by ``fresh``, see :func:`to_term`.

    >>> x = abstract.Ty("x")
    >>> f = abstract.Box("f", x, x)
    >>> print(*read(f >> f, [x("a")], None))
    f(f(a))
    """
    D, wires = abstract.Diagram, list(inputs)
    for box, offset in zip(diagram.boxes, diagram.offsets):
        ins = wires[offset:offset + len(box.dom)]
        if isinstance(box, D.Eval):
            function, argument = ins if box.left else ins[::-1]
            outs = [function(argument)]
        elif isinstance(box, D.Curry):
            arg, n = box.args[0], box.n
            variables = [fresh(x) for x in (
                arg.dom[len(arg.dom) - n:] if box.left else arg.dom[:n])]
            body, = read(arg, ins + variables if box.left
                         else variables + ins, fresh)
            for var in reversed(variables):
                body = abstract.Ty.Lambda(var, body)
            outs = [body]
        elif isinstance(box, D.Permutation):
            outs = [ins[i] for i in box.perm]
        else:
            outs = [rule(box, ins)]
        wires[offset:offset + len(box.dom)] = outs
    return wires


def rule(box: abstract.Diagram, ins: list) -> abstract.Term:
    """
    The term of a word or a rule of a parser on the terms of its inputs, see
    :func:`to_term`: a unary rule is a constant applied to its input.

    >>> n, np = abstract.Ty("N"), abstract.Ty("NP")
    >>> print(rule(abstract.Box("u", n, np), [n("dogs")]))
    u(dogs)
    """
    if len(ins) == 2:
        for f, x in (ins, ins[::-1]):
            if f.cod.is_exp and f.cod.exponent == x.cod:
                return f(x)
        for f, x in (ins, ins[::-1]):
            if str(f.cod) == "conj" and isinstance(f, abstract.Constant):
                conj = (x.cod >> (x.cod >> x.cod))(f.name)
                return x.cod(lambda y: conj(y)(x)).nested()
        for f, g in (ins, ins[::-1]):
            if f.cod.is_exp and g.cod.is_exp\
                    and f.cod.base == g.cod.exponent:
                return f.cod.exponent(lambda x: g(f(x)))
        for x, y in (ins, ins[::-1]):
            if str(y.cod) in PUNCTUATION:
                return x
    typ = box.cod
    for x in reversed(ins):
        typ = x.cod >> typ
    result = typ(box.name)
    for x in ins:
        result = result(x)
    return result


OB_MAP = {abstract.Ty(name): typ for names, typ in [
    ("S s", Prop), ("N n", Predicate), ("NP np PP pp p", Quantifier)]
    for name in names.split()}
""" The semantic type of each atom of CCGbank and of the Lambek examples: a
sentence is a :data:`~discopy.peirce.beta.Prop`, a noun a
:data:`Predicate`, a noun phrase a :data:`Quantifier`, and so is a
prepositional phrase, the noun phrase it marks. """


class Lexicon(abstract.Lexicon):
    """
    A Montague lexicon, from abstract terms to formulas of higher-order
    logic, normalised: a functor between free closed categories, see
    :class:`~discopy.lambek.abstract.Lexicon`, with a default ``ob_map``,
    :data:`OB_MAP`, and the meaning of a word given by :meth:`meaning`.

    It takes a parse in any of the forms DisCoPy's parsers give, from SPINDLE
    an abstract term, from Bobcat a :class:`~discopy.lambek.bobcat.Derivation`,
    its tree as depccg writes it or its categorial diagram, and categorial
    terms, see :meth:`__call__`. A word takes its arguments in the order
    they are said, subject first, e.g. ``loves(Alice)(Bob)``. An abstract
    term or diagram, e.g. SPINDLE's, is read in the order it gives its
    arguments in, whereas a categorial diagram or term, a Bobcat
    :class:`~discopy.lambek.bobcat.Derivation` or its tree is reordered by
    the slashes of its words to the order they are said, see
    :func:`to_surface`.

    Parameters:
        ob_map : The semantic type of each atom, added to :data:`OB_MAP`.
        ar_map : The meaning of each word, keyed by its name or its abstract
            constant: a formula, or a function from the semantic type the
            word has to one or ``None``.
        scope : Whether the subject of an open-class transitive verb takes
            scope over its object, ``"surface"``, or under it,
            ``"inverse"``, see :func:`transitive_verb`.
        reading : The reading of *seeks*, ``"de_re"`` or ``"de_dicto"``, see
            :func:`intensional_verb`.
        closed_class : Whether to give the closed-class words of
            :func:`english` their meaning.

    Example
    -------
    >>> from discopy.lambek.abstract import Ty
    >>> n, np, s = Ty("n"), Ty("np"), Ty("s")
    >>> big, man, sleeps = (n >> n)("big"), n("man"), (np >> s)("sleeps")
    >>> every = (n >> np)("every")
    >>> print(Lexicon()(sleeps(every(big(man)))))
    E.forall(lambda x: big(x) & man(x) <= sleeps(x))
    """
    cod = Syntax

    def __init__(  # pylint: disable=too-many-arguments
            self, ob_map: dict | None = None, ar_map: dict | None = None,
            scope: str = "surface", reading: str = "de_re",
            closed_class: bool = True):
        self.words, self.closed_class = dict(ar_map or {}), closed_class
        self.scope, self.reading = scope, reading
        self.english = english(reading) if closed_class else {}
        ob_map = OB_MAP | {abstract.Ty(key) if isinstance(key, str) else key:
                           value for key, value in (ob_map or {}).items()}
        super().__init__(ob_map=ob_map, ar_map=self.meaning, cod=Syntax)

    def __repr__(self):
        return f"montague.Lexicon(ob_map={self.ob_map!r}, "\
            f"ar_map={self.words!r}, scope={self.scope!r}, "\
            f"reading={self.reading!r}, closed_class={self.closed_class!r})"

    def meaning(self, box: abstract.Diagram) -> Formula:
        """
        The meaning of a word, the box of an abstract constant: its entry in
        the ``ar_map``, else the first meaning of its semantic type in
        :func:`english`, else that of an open-class word of its type: a
        :func:`proper_noun` for a :data:`Quantifier`, a :func:`common_noun`
        for a :data:`Predicate`, an :func:`adjective`, an
        :func:`intransitive_verb`, a :func:`verb` of several noun phrases, a
        :func:`preposition` and otherwise a constant of its type, named after
        the word. Its arguments come in the order they are said, see
        :func:`surface_order`.

        >>> from discopy.lambek.abstract import Ty
        >>> np, s = Ty("NP"), Ty("S")
        >>> L = Lexicon()
        >>> print(L.meaning(np("Alice").box))
        (E >> Prop)(lambda P: P(Alice))
        >>> print(L.meaning((np >> (s >> s))("because").box).cod)
        (((E >> Prop) >> Prop) >> (Prop >> Prop))
        """
        typ, name = self(box.cod), box.name
        for key in (box.cod(name), name):
            if key in self.words:
                value = self.words[key]
                value = value if isinstance(value, Formula) else value(typ)
                if value is not None:
                    return value
        for value in self.english.get(name.lower(), []):
            value = value if isinstance(value, Formula) else value(typ)
            if value is not None and value.nested().cod == typ:
                return value
        arity, result = 0, typ
        while result.is_exp and result.exponent == Quantifier:
            arity, result = arity + 1, result.base
        if arity > 1 and result == Prop:
            return verb(name, arity, self.scope)
        open_class = {
            Quantifier: proper_noun, Predicate: common_noun,
            Predicate >> Predicate: adjective,
            Predicate >> (Quantifier >> Predicate): preposition,
            Quantifier >> Prop: intransitive_verb}
        return open_class.get(typ, typ)(name)

    def __call__(self, other):
        """
        The image of a type, or the normal form of the image of a parse: an
        abstract term, e.g. SPINDLE's ``net.to_term()``, an abstract diagram,
        read by :func:`to_term`, a categorial diagram or term, e.g. Bobcat's
        ``parser(sentence)``, forgetting planarity but for the order its words
        take their arguments in, see :func:`to_surface`, or a Bobcat
        :class:`~discopy.lambek.bobcat.Derivation` or its tree, read by
        :func:`~discopy.lambek.categorial.tree2diagram`.

        The categorial forms are parses, whose *and* :func:`to_pairs` makes a
        tuple where a word asks for one and :func:`to_each` otherwise makes a
        claim of each noun, before the lexicon gives each word its meaning.
        An abstract term or diagram is read word by word.

        >>> from discopy.lambek import categorial
        >>> np, s = categorial.Ty("NP"), categorial.Ty("S")
        >>> Alice, runs = np("Alice"), (np >> s)("runs")
        >>> print(Lexicon()(Alice(runs, left=True)))
        runs(Alice)
        """
        words = None
        if isinstance(other, dict) or hasattr(other, "children"):
            other = categorial.tree2diagram(
                other if isinstance(other, dict) else other.to_tree())
        if isinstance(other, categorial.TermBase):
            words, other = other.eval().boxes, other.to_abstract()
        elif isinstance(other, categorial.Diagram):
            words = other.boxes
            other = abstract.Diagram.from_categorial(other)
        if isinstance(other, abstract.Diagram):
            other = to_term(other)
        if words is not None:
            other = to_surface(other, words)
            if self.closed_class:
                other = to_each(to_pairs(other.normal_form()))
        result = super().__call__(other)
        return eta(result.normal_form()) if isinstance(result, Formula)\
            else result

    def with_readings(self, scope: str, reading: str) -> Lexicon:
        """
        The lexicon with another scope and reading.

        >>> assert Lexicon().with_readings("inverse", "de_re").scope\\
        ...     == "inverse"
        """
        return type(self)(self.ob_map.mapping, self.words, scope, reading,
                          self.closed_class)

    def readings(self, parse) -> list[Formula]:
        """
        The distinct formulas of a parse, up to the names of their bound
        variables, under each scope then each reading of *seeks*: the surface
        then the inverse scope, de re then de dicto.

        >>> from discopy.lambek.abstract import Ty
        >>> np, s = Ty("NP"), Ty("S")
        >>> print(*Lexicon().readings((np >> s)("runs")(np("Alice"))))
        runs(Alice)
        """
        result: list[Formula] = []
        for scope, reading in product(
                ("surface", "inverse"), ("de_re", "de_dicto")):
            formula = self.with_readings(scope, reading)(parse)
            if not any(formula.alpha_eq(other) for other in result):
                result.append(formula)
        return result

    def tree(self, parse) -> Tree:
        """
        A derivation, a Bobcat :class:`~discopy.lambek.bobcat.Derivation` or
        its tree as depccg writes it, with the formula of each node.

        >>> tree = Lexicon().tree({"word": "Alice", "cat": "NP"})
        >>> print(tree.cat, tree.formula.to_latex())
        NP \\lambda P.\\, P(\\mathrm{Alice})
        """
        tree = parse if isinstance(parse, dict) else parse.to_tree()
        return Tree(tree["cat"], self(tree), tree.get("word"), tuple(
            self.tree(child) for child in tree.get("children", ())),
            tree.get("type"))


@dataclass(frozen=True)
class Tree:
    """
    A derivation with the formula of the span of each node, given by
    :meth:`Lexicon.tree`, which :meth:`draw` draws.

    Parameters:
        cat : The category of the node, as a parser writes it.
        formula : The formula of its span.
        word : The word of a leaf.
        children : The derivations it combines.
        rule : The rule that combines them.

    Example
    -------
    >>> tree = Lexicon().tree({"type": "ba", "cat": "S[dcl]", "children": [
    ...     {"word": "Alice", "cat": "NP"},
    ...     {"word": "runs", "cat": r"S[dcl]\\NP"}]})
    >>> print(tree.formula, *(leaf.word for leaf in tree.leaves))
    runs(Alice) Alice runs
    >>> tree.draw(show=False)
    """
    cat: str
    formula: Formula
    word: str | None = None
    children: tuple[Tree, ...] = ()
    rule: str | None = None

    @property
    def leaves(self) -> list[Tree]:
        """
        The leaves of the tree, from left to right.

        >>> tree = Lexicon().tree({"word": "Alice", "cat": "NP"})
        >>> assert tree.leaves == [tree]
        """
        if not self.children:
            return [self]
        return [leaf for child in self.children for leaf in child.leaves]

    @property
    def label(self) -> str:
        """
        The label of the node: its word, its category and its formula.

        >>> print(Lexicon().tree({"word": "man", "cat": "N"}).label)
        man
        N
        $\\mathrm{man}$
        """
        word = [] if self.word is None else [self.word]
        return "\n".join(word + [self.cat, f"${self.formula.to_latex()}$"])

    def to_diagram(self) -> monoidal.Diagram:
        """
        The tree as a monoidal diagram: a box for each word and each rule,
        the wire out of each labelled with the category and the formula of
        its span, folded so that the words come first, see
        :meth:`~discopy.monoidal.Diagram.foliation`.

        >>> tree = Lexicon().tree({"word": "Alice", "cat": "NP"})
        >>> print(tree.to_diagram())
        Alice
        """
        cod = monoidal.Ty(f"{self.cat}: ${self.formula.to_latex()}$")
        if not self.children:
            return monoidal.Box(self.word, monoidal.Ty(), cod)
        children = [child.to_diagram() for child in self.children]
        dom = monoidal.Ty().tensor(*(child.cod for child in children))
        return (monoidal.Id().tensor(*children)
                >> monoidal.Box(self.rule, dom, cod)).foliation()

    def draw(self, path: str | None = None, doctest: str | None = None,
             show: bool = True, fontsize: int = 10, height: float = 1.):
        """
        Draw the tree with matplotlib, its root on top and its words at the
        bottom, each node labelled with its category and its formula.

        Parameters:
            path : Where to save the drawing.
            doctest : The baseline to compare the drawing with, see
                :func:`~discopy.drawing.backend.savefig`.
            show : Whether to show the drawing.
            fontsize : The size of the labels.
            height : The distance between two levels, in inches.
        """
        from discopy.drawing.backend import (
            doctest_or_path, matplotlib_context, plt, savefig)
        from discopy.utils import text_width
        xs, ys, depth = {}, {}, {}

        def walk(tree):
            yield tree
            for child in tree.children:
                yield from walk(child)

        def place(tree, start=0., level=0):
            depth[id(tree)], end = level, start
            for child in tree.children:
                end = place(child, end, level + 1)
            xs[id(tree)] = sum(xs[id(child)] + shifts[id(child)]
                               for child in tree.children) / len(
                tree.children) if tree.children else start
            half = (max(text_width(line, fontsize)
                        for line in tree.label.split("\n")) + .3) / 2
            shifts[id(tree)] = max(0., start + half - xs[id(tree)])
            return max(end, xs[id(tree)] + half) + shifts[id(tree)]

        def settle(tree, shift=0.):
            shift += shifts[id(tree)]
            xs[id(tree)] += shift
            for child in tree.children:
                settle(child, shift)
        shifts: dict[int, float] = {}
        total = place(self)
        settle(self)
        levels = max(depth.values()) + 1
        with matplotlib_context():
            figure, axis = plt.subplots(figsize=(total, levels * height))
            figure.subplots_adjust(left=0, right=1, bottom=0, top=1)
            for tree in walk(self):
                ys[id(tree)] = (levels - depth[id(tree)] - .5) * height
            for tree in walk(self):
                for child in tree.children:
                    axis.plot([xs[id(tree)], xs[id(child)]],
                              [ys[id(tree)], ys[id(child)]],
                              color="black", linewidth=1, zorder=1)
                axis.text(xs[id(tree)], ys[id(tree)], tree.label,
                          ha="center", va="center", fontsize=fontsize,
                          zorder=2, bbox={"facecolor": "white",
                                          "edgecolor": "none"})
            axis.set_xlim(0, total)
            axis.set_ylim(0, levels * height)
            axis.axis("off")
            path, compare = doctest_or_path(path, doctest)
            if path is not None:
                try:
                    savefig(path, compare=compare)
                finally:
                    plt.close(figure)
            elif show:
                plt.show()
            else:
                plt.close(figure)
