# -*- coding: utf-8 -*-

"""
A categorial grammar is a free biclosed category with words as boxes.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Ty
    Over
    Under
    Renaming
    TermBase
    Constant
    Label
    Variable
    Lambda
    FA
    BA
    TypeRaising
    FTR
    BTR
    BinaryTerm
    FC
    BC
    FX
    BX
    Diagram
    Box
    Eval
    Curry
    Word
    ForwardCrossedComposition
    BackwardCrossedComposition
    Functor
    Map

.. admonition:: Functions

    .. autosummary::
        :template: function.rst
        :nosignatures:
        :toctree:

        cat2ty
        tree2diagram
        combine
        parse
"""

from __future__ import annotations

import re
from collections.abc import Mapping
from typing import ClassVar

from discopy import closed, combinatorial, messages
from discopy.cat import category
from discopy.lambek import thue
from discopy.utils import (
    export,
    BinaryBoxConstructor,
    AxiomError,
    factory_key,
    factory_name,
    from_tree,
    get_origin,
)


@category
class Ty(closed.monoidal.Ty):
    "Base class for categorial grammar types."
    Variable: ClassVar[type["Variable"]]
    Constant: ClassVar[type["Constant"]]
    Lambda: ClassVar[type["Lambda"]]
    Over: ClassVar[type["Over"]]
    Under: ClassVar[type["Under"]]


@Ty.extend
class Over(closed.monoidal.Over):
    "Categorial grammar type ``base << exponent``."

    ob = Ty


@Ty.extend
class Under(closed.monoidal.Under):
    "Categorial grammar type ``exponent >> base``."

    ob = Ty


@category
class Diagram(closed.monoidal.Diagram):
    """
    A categorial diagram is a biclosed diagram with rules and words as boxes.
    """
    Box: ClassVar[type["closed.monoidal.Box"]]
    Functor: ClassVar[type["Functor"]]
    Curry: ClassVar[type["closed.monoidal.Curry"]]
    Eval: ClassVar[type["closed.monoidal.Eval"]]
    ob = Ty

    def to_pregroup(self):
        from discopy.lambek import pregroup

        return Functor(
            ob_map=lambda x: pregroup.Ty(x.inside[0].name),
            ar_map=lambda f: pregroup.Box(f.name,
                                          Diagram.to_pregroup(f.dom),
                                          Diagram.to_pregroup(f.cod)),
            cod=pregroup.Diagram)(self)

    @staticmethod
    def fa(left, right):
        """ Forward application. """
        return Diagram.Eval(left << right)

    @staticmethod
    def ba(left, right):
        """ Backward application. """
        return Diagram.Eval(left >> right)

    @staticmethod
    def fc(left, middle, right):
        """ Forward composition. """
        return (
            (left << middle) @ Diagram.Eval(middle << right)
            >> Diagram.Eval(left << middle)
        ).curry(n=len(right), left=True)

    @staticmethod
    def bc(left, middle, right):
        """ Backward composition. """
        return (
            Diagram.Eval(left >> middle) @ (middle >> right)
            >> Diagram.Eval(middle >> right)
        ).curry(n=len(left), left=False)

    @staticmethod
    def fx(left, middle, right):
        """ Forward crossed composition. """
        return ForwardCrossedComposition(left << middle, right >> middle)

    @staticmethod
    def bx(left, middle, right):
        """ Backward crossed composition. """
        return BackwardCrossedComposition(middle << left, middle >> right)


class Word(thue.Word, Diagram.Box):
    """
    A categorial word is a rule with a ``name``, a grammatical type as ``cod``
    and an optional domain ``dom``.

    Parameters:
        name (str) : The name of the word.
        cod (closed.monoidal.Ty) : The grammatical type of the word.
        dom (closed.monoidal.Ty) :
            An optional domain for the word, empty by default.
    """


class ForwardCrossedComposition(BinaryBoxConstructor, Diagram.Box):
    """
    Forward crossed composition ``(X << Y) @ (Z >> Y) -> Z >> X``, a
    primitive generator of a combinatory categorial grammar: the free
    biclosed category has no swap, so it is not derived there, and a functor
    sends it only through ``ar_map``, otherwise to a box of its name, or to
    itself on the image of its types in a categorial codomain, see
    :meth:`~discopy.cat.Functor.default`. Its image in a closed symmetric
    codomain is opt-in, see :meth:`symmetric_image`.

    Parameters:
        left : The function ``X << Y``.
        right : The function ``Z >> Y``.
    """
    has_dagger = False
    serialised_attrs = ("left", "right")

    def __init__(self, left, right):
        assert left.is_over
        assert right.is_under
        if left.exponent != right.base:
            raise AxiomError(messages.NOT_COMPOSABLE.format(
                left, right, left.exponent, right.base))
        name = f"ForwardCrossedComposition({left}, {right})"
        dom, cod = left @ right, right.exponent >> left.base
        Diagram.Box.__init__(self, name, dom, cod)
        BinaryBoxConstructor.__init__(self, left, right)

    def dagger(self):
        """
        A crossed composition has no dagger, as no combinator goes back from
        its codomain to its domain, see :meth:`Curry.dagger`.

        >>> x, y, z = map(Ty, "xyz")
        >>> ForwardCrossedComposition(x << y, z >> y).dagger()
        Traceback (most recent call last):
        ...
        discopy.utils.AxiomError: A crossed composition has no dagger...
        """
        raise AxiomError(messages.COMBINATOR_HAS_NO_DAGGER)

    def symmetric_image(self, functor, term=False):
        """
        The image of the crossed composition under a functor into a closed
        symmetric category, an entry its ``ar_map`` may give it: the
        composition of the two functions, with the input ``Z`` crossing the
        function ``X << Y``, or, for a functor on terms, the term
        ``lambda x: f(g(x))`` in two free variables, which the images of the
        two sides are substituted for, see :class:`FX`.

        Parameters:
            functor : A functor into a closed symmetric category.
            term : Whether to give the image as a term.

        Example
        -------
        >>> from discopy import python
        >>> x, y, z = map(Ty, "xyz")
        >>> box = ForwardCrossedComposition(x << y, z >> y)
        >>> ob = {x: python.Ty(str), y: python.Ty(int), z: python.Ty(list)}
        >>> F = Functor(ob, {}, cod=python.Function)
        >>> G = Functor(ob, {box: box.symmetric_image(F)},
        ...             cod=python.Function)
        >>> assert G(box)(str, len)([1, 2, 3]) == "3"
        """
        X, Y = functor(self.left.base), functor(self.left.exponent)
        Z, C = functor(self.right.exponent), functor.cod
        f, g = X << Y, Z >> Y
        if term:
            x = C.ob.Variable("x", Z)
            return C.ob.Lambda(
                x, C.ob.Variable("f", f)(C.ob.Variable("g", g)(x)))
        return (C.swap(Z, f) @ C.id(g)
                >> C.id(f) @ C.ev(Y, Z, left=False)
                >> C.ev(X, Y)).curry(len(Z), left=False)


class BackwardCrossedComposition(BinaryBoxConstructor, Diagram.Box):
    """
    Backward crossed composition ``(Y << X) @ (Y >> Z) -> Z << X``, the
    mirror image of :class:`ForwardCrossedComposition`.

    Parameters:
        left : The function ``Y << X``.
        right : The function ``Y >> Z``.
    """
    has_dagger = False
    serialised_attrs = ("left", "right")

    def __init__(self, left, right):
        assert left.is_over
        assert right.is_under
        if left.base != right.exponent:
            raise AxiomError(messages.NOT_COMPOSABLE.format(
                left, right, left.base, right.exponent))
        name = f"BackwardCrossedComposition({left}, {right})"
        dom, cod = left @ right, right.base << left.exponent
        Diagram.Box.__init__(self, name, dom, cod)
        BinaryBoxConstructor.__init__(self, left, right)

    dagger = ForwardCrossedComposition.dagger

    def symmetric_image(self, functor, term=False):
        """
        The image of the crossed composition under a functor into a closed
        symmetric category, see
        :meth:`ForwardCrossedComposition.symmetric_image`, or the term
        ``lambda x: g(f(x))`` in two free variables.

        Parameters:
            functor : A functor into a closed symmetric category.
            term : Whether to give the image as a term.

        Example
        -------
        >>> from discopy import python
        >>> x, y, z = map(Ty, "xyz")
        >>> box = BackwardCrossedComposition(y << x, y >> z)
        >>> ob = {x: python.Ty(list), y: python.Ty(int), z: python.Ty(str)}
        >>> F = Functor(ob, {}, cod=python.Function)
        >>> G = Functor(ob, {box: box.symmetric_image(F)},
        ...             cod=python.Function)
        >>> assert G(box)(len, str)([1, 2, 3]) == "3"
        """
        X, Y = functor(self.left.exponent), functor(self.left.base)
        Z, C = functor(self.right.base), functor.cod
        f, g = Y << X, Y >> Z
        if term:
            x = C.ob.Variable("x", X)
            return C.ob.Lambda(
                x, C.ob.Variable("g", g)(C.ob.Variable("f", f)(x)))
        return (C.id(f) @ C.swap(g, X)
                >> C.ev(Y, X) @ C.id(g)
                >> C.ev(Z, Y, left=False)).curry(len(X))


@Diagram.extend
class Functor(closed.monoidal.Functor):
    """
    A categorial functor is a biclosed functor, which sends a crossed
    composition, a primitive generator, through its ``ar_map`` like any
    other box, see :class:`ForwardCrossedComposition`.

    Parameters:
        ob_map (Mapping[Ty, Ty]) :
            Map from atomic :class:`Ty` to :code:`cod.ob`.
        ar_map (Mapping[Box, Diagram]) : Map from :class:`Box` to :code:`cod`.
        cod (~discopy.abc.Category) : The codomain of the functor.
    """
    dom = cod = Diagram


class Renaming(Functor):
    """
    The functor that renames the constants of a categorial term to a
    :class:`Label` each, and appends underscores to the name of a variable
    until it is none of theirs, nor that of another variable in scope. It
    keeps the type raisings and compositions of a derivation, which a
    functor simplifies.

    Parameters:
        names : The new name of each constant, given its name and type.

    Example
    -------
    >>> X, Y, Z = map(Ty, "XYZ")
    >>> f, g = (X << Y)("f"), (Y << Z)("g")
    >>> names = {("f", X << Y): "f_1", ("g", Y << Z): "f_2"}
    >>> print(Renaming(names).map_term(FC(f, g)))
    FC(f_1, f_2)
    """
    def __init__(self, names: dict[tuple[str, Ty], str]):
        self.names = names
        super().__init__(
            ob_map=lambda x: x,
            ar_map=lambda box: Label(names[box.name, box.cod], box.cod))

    def map_variable(self, variable, context):
        name, taken = variable.name, {*self.names.values(), *(
            x.name for image in context.values() for x in image.freevars)}
        while name in taken:
            name += "_"
        return self.cod.ob.Variable(name, variable.cod)

    def map_term(self, term, context=None):
        if context is None:
            context = {}
            for variable in term.freevars:
                context[variable] = self.map_variable(variable, context)
        context = {x: context[x] for x in term.freevars}
        if isinstance(term, TypeRaising):
            return type(term)(term.base, self.map_term(term.child, context))
        if isinstance(term, BinaryTerm):
            return type(term)(*(
                self.map_term(x, context) for x in (term.left, term.right)))
        return closed.monoidal.Functor.map_term(self, term, context)


Map = combinatorial.Map[Diagram]


class TermBase(closed.monoidal.TermBase):
    """
    A term in the internal language of a categorial grammar, which
    evaluates to a derivation, see :meth:`eval`.
    """
    functor, ob = Functor.id(Diagram), Ty
    renaming = Renaming
    freevars = None

    def __call__(self, other, left=False):
        return BA(self, other) if left else FA(self, other)

    def to_abstract(self):
        """
        The abstract term of a categorial term, dropping planarity,
        see :meth:`~discopy.lambek.abstract.Diagram.from_categorial`.
        """
        from discopy.lambek.abstract import Diagram
        return Diagram.from_categorial(self)

    def judgement(self) -> str:
        """
        The typing judgement of the term, i.e. the term and its type under
        its context: the part of the lexicon it uses, with a line for each
        type and each constant listed once, in order of occurrence. A
        constant prints as its name, quoted if it has a comma or a colon,
        where the string of the term repeats its type.

        Example
        -------
        >>> NP, S = Ty("NP"), Ty("S")
        >>> Alice, Bob = NP("Alice"), NP("Bob")
        >>> loves = ((NP >> S) << NP)("loves")
        >>> print(Alice(loves(Bob), left=True).judgement())
        Alice, Bob: NP
        loves: (NP >> S) << NP
        ⊢ Alice(loves(Bob), left=True): S

        Constants of one name and two types are numbered, here two types
        that :meth:`to_abstract` makes one:

        >>> before, after = ((S << S) << NP)("by"), ((S >> S) << NP)("by")
        >>> term = before(Bob)(S("snow")(after(Alice), left=True))
        >>> print(term.judgement())
        by_1: (S << S) << NP
        Bob, Alice: NP
        snow: S
        by_2: (S >> S) << NP
        ⊢ by_1(Bob)(snow(by_2(Alice), left=True)): S
        """
        types: dict[str, list[Ty]] = {}
        for constant in dict.fromkeys(self.constants):
            types.setdefault(constant.name, []).append(constant.cod)
        names = {}
        for name, cods in types.items():
            for i, cod in enumerate(cods := dict.fromkeys(cods), 1):
                label = name if len(cods) == 1 else f"{name}_{i}"
                while label != name and label in types:
                    label += "_"
                names[name, cod] = repr(label)\
                    if set(",:") & set(label) else label
        term = self.renaming(names).map_term(self)
        context: dict[Ty, dict[str, None]] = {}
        for x in term.freevars + term.constants:
            context.setdefault(x.cod, {})[x.name] = None
        lines = [(", ".join(xs), typ) for typ, xs in context.items()]
        lines.append((f"⊢ {term.inner()}", term.nested().cod))
        return "\n".join(
            f"{left}: " + (str(typ).removeprefix("(").removesuffix(")")
                           if typ.is_exp else str(typ))
            for left, typ in lines)


@Ty.extend
class Constant(TermBase, closed.monoidal.Constant):
    serialised_attrs = ("name", "cod")

    def simplify(self):
        return self


class Label(Constant):
    """
    A constant that prints as its bare name, its type being given by the
    context, see :meth:`TermBase.judgement`.

    >>> print(Label("Alice", Ty("NP")))
    Alice
    """
    def __str__(self):
        return self.name


@Ty.extend
class Variable(TermBase, closed.monoidal.Variable):
    serialised_attrs = closed.monoidal.Variable.serialised_attrs

    def simplify(self):
        return self


@Ty.extend
class Lambda(TermBase, closed.monoidal.Lambda):
    """
    The abstraction of a variable in a categorial term.

    >>> X, Y = Ty("X"), Ty("Y")
    >>> assert isinstance(Ty()(lambda: X(lambda x: (Y << X)("f")(x))), Lambda)
    """
    serialised_attrs = closed.monoidal.Lambda.serialised_attrs
    var: Variable
    body: Term
    left: bool = False

    def simplify(self):
        return type(self)(self.var, self.body.simplify(), self.left)


@Ty.extend
class Kappa(TermBase):
    """
    The outermost abstraction of a variable in a categorial term.

    >>> X, Y = Ty("X"), Ty("Y")
    >>> assert isinstance(X(lambda x: (Y << X)("f")(x)), Kappa)
    """


class FA(TermBase, closed.monoidal.Application):
    "Application of type ``Y`` with subterms of type ``Y << X`` and ``X``."
    serialised_attrs = ("function", "argument")

    def __init__(self, function, argument):
        closed.monoidal.Application.__init__(
            self, function, argument, left=False)

    def simplify(self):
        return self.function.simplify()(self.argument.simplify())

    @classmethod
    def from_tree(cls, tree):
        return cls(*cls.subtrees(tree))


class BA(TermBase, closed.monoidal.Application):
    "Application of type ``Y`` with subterms of type ``X`` and ``X >> Y``."
    serialised_attrs = ("argument", "function")

    def __init__(self, argument, function):
        closed.monoidal.Application.__init__(
            self, function, argument, left=True)

    def simplify(self):
        return self.argument.simplify()(self.function.simplify(), left=True)

    @classmethod
    def from_tree(cls, tree):
        return cls(*cls.subtrees(tree)[::-1])

    def __repr__(self):
        return factory_name(type(self))\
            + f"({self.argument!r}, {self.function!r})"


class TypeRaising(TermBase):
    "Abstract superclass of :class:`FTR` and :class:`BTR`."
    serialised_attrs = ("base", "child", "cod")
    base: Ty
    child: Term

    def __init__(self, base, child, cod):
        name = f"{type(self).__name__}({base}, {child})"
        self.base, self.child, self.freevars = base, child, child.freevars
        super().__init__(name, child.dom, cod)

    def eval(self, functor=None):
        return self.simplify().eval(functor)

    def alpha_eq_under(self, scopes, others, depth=0):
        """ Type raisings of one base with alpha-equivalent children. """
        if any(type(other) is not type(self) or other.base != self.base
               for other in others):
            return False
        return self.child.alpha_eq_under(
            scopes, [other.child for other in others], depth)

    def map(self, functor, context):
        return functor.map_term(self.simplify(), context)

    def __repr__(self):
        return factory_name(type(self)) + f"({self.base!r}, {self.child!r})"

    def to_tree(self):
        return dict(factory=factory_name(type(self)), base=self.base.to_tree(),
                    child=self.child.to_tree())

    @classmethod
    def from_tree(cls, tree):
        return cls(*map(from_tree, (tree["base"], tree["child"])))

    @property
    def constants(self):
        return self.child.constants


class FTR(TypeRaising):
    "Forward type raising ``Y << (X >> Y)`` with base ``Y`` and child ``X``."
    serialised_attrs = ("base", "child")

    def __init__(self, base, child):
        super().__init__(base, child, base << (child.cod >> base))

    def simplify(self):
        child = self.child.simplify()
        f = Variable.fresh(
            "f", self.child.cod >> self.base, child)
        return Lambda(f, child(f, left=True))


class BTR(TypeRaising):
    "Backward type raising ``(Y << X) >> Y`` with base ``Y`` and child ``X``."
    serialised_attrs = ("base", "child")

    def __init__(self, base, child):
        super().__init__(base, child, (base << child.cod) >> base)

    def simplify(self):
        child = self.child.simplify()
        f = Variable.fresh(
            "f", self.base << self.child.cod, child)
        return Lambda(f, f(child), left=True)


class BinaryTerm(TermBase):
    "Abstract superclass of :class:`FC`, :class:`BC`, :class:`FX`, :class:`BX`"
    serialised_attrs = ("left", "right")
    left: Term
    right: Term

    def __init__(self, left, right, cod):
        if set(left.freevars).intersection(right.freevars):
            raise ValueError("Expected disjoint free variables.")
        name = f"{type(self).__name__}({left}, {right})"
        self.left, self.right = left, right
        self.freevars = left.freevars + right.freevars
        super().__init__(name, left.dom @ right.dom, cod)

    def simplify(self):
        return type(self)(  # ty: ignore[missing-argument]
            self.left.simplify(), self.right.simplify())

    def eval(self, functor=None):
        return self.simplify().eval(functor)

    def alpha_eq_under(self, scopes, others, depth=0):
        """ Compositions of one kind with alpha-equivalent sides. """
        if any(type(other) is not type(self) for other in others):
            return False
        return self.left.alpha_eq_under(
            scopes, [other.left for other in others], depth)\
            and self.right.alpha_eq_under(
                scopes, [other.right for other in others], depth)

    def map(self, functor, context):
        return functor.map_term(self.simplify(), context)

    def setoid(self):
        """
        Binary terms are equal when their kinds and sides are, see
        :meth:`~discopy.closed.monoidal.Application.setoid`.
        """
        return factory_key(type(self)), self.left, self.right

    @property
    def constants(self):
        return self.left.constants + self.right.constants

    def __repr__(self):
        return factory_name(type(self)) + f"({self.left!r}, {self.right!r})"

    def to_tree(self):
        return dict(factory=factory_name(type(self)), left=self.left.to_tree(),
                    right=self.right.to_tree())

    @classmethod
    def from_tree(cls, tree):
        return cls(*map(from_tree, (tree["left"], tree["right"])))


class FC(BinaryTerm):
    "Forward composition ``A << C`` with subterms ``A << B`` and ``B << C``. "
    def __init__(self, left, right):
        assert left.cod.is_over
        assert right.cod.is_over
        if right.cod.base != left.cod.exponent:
            raise AxiomError(messages.NOT_COMPOSABLE.format(
                left.cod, right.cod, left.cod.exponent, right.cod.base))
        super().__init__(left, right, left.cod.base << right.cod.exponent)

    def simplify(self):
        f, g = self.left.simplify(), self.right.simplify()
        x = Variable.fresh(
            "x", self.right.cod.exponent, f, g)
        return Lambda(x, f(g(x)))


class BC(BinaryTerm):
    "Backward composition ``A >> C`` with subterms ``A >> B`` and ``B >> C``."
    def __init__(self, left, right):
        assert left.cod.is_under
        assert right.cod.is_under
        if left.cod.base != right.cod.exponent:
            raise AxiomError(messages.NOT_COMPOSABLE.format(
                left.cod, right.cod, left.cod.base, right.cod.exponent))
        super().__init__(left, right, left.cod.exponent >> right.cod.base)

    def simplify(self):
        f, g = self.left.simplify(), self.right.simplify()
        x = Variable.fresh(
            "x", self.left.cod.exponent, f, g)
        return Lambda(x, x(f, left=True)(g, left=True), left=True)


class CrossedTerm(BinaryTerm):
    """
    Abstract superclass of :class:`FX` and :class:`BX`: the application of
    a crossed composition, a primitive generator, to two subterms, which a
    functor maps through the image of the generator, see
    :class:`ForwardCrossedComposition`.

    Example
    -------
    >>> x, y, z = map(Ty, "xyz")
    >>> term = FX((x << y)("f"), (z >> y)("g"))
    >>> assert term.box == ForwardCrossedComposition(x << y, z >> y)
    >>> assert term.eval() == term.left.eval() @ term.right.eval() >> term.box
    """
    generator: ClassVar[type]

    def __init__(self, left, right):
        box = self.generator(left.cod, right.cod)
        super().__init__(left, right, box.cod)

    @property
    def box(self):
        """ The crossed composition this term applies. """
        return self.generator(self.left.cod, self.right.cod)

    def eval(self, functor=None):
        functor = functor or self.functor
        f, g = self.left.eval(functor), self.right.eval(functor)
        return f @ g >> functor(self.box)

    def map(self, functor, context):
        """
        The image of the term: the image of its :attr:`box` in ``ar_map``, a
        term in the free variables ``f`` and ``g``, which the images of the
        left and right subterms are substituted for, see
        :meth:`ForwardCrossedComposition.symmetric_image`, or the same
        crossed term in a categorial codomain.
        """
        sides = [functor.map_term(term, context)
                 for term in (self.left, self.right)]
        mapping = functor.ar_map.mapping
        if isinstance(mapping, Mapping) and self.box not in mapping:
            if issubclass(functor.cod, Diagram):
                return type(self)(*sides)
            raise AxiomError(messages.NO_CROSSED_IMAGE.format(self.box))
        image = functor.ar_map[self.box]
        names = sorted(x.name for x in getattr(image, "freevars", ()))
        if names != ["f", "g"]:
            raise AxiomError(messages.NO_CROSSED_IMAGE.format(self.box))
        identity = functor.cod.Functor(lambda x: x, {})
        return identity.map_term(image, {
            x: sides[x.name == "g"] for x in image.freevars})


class FX(CrossedTerm):
    "Forward crossing ``A >> C`` with subterms ``C << B`` and ``A >> B``."
    generator = ForwardCrossedComposition


class BX(CrossedTerm):
    "Backward crossing ``A << C`` with subterms ``B << C`` and ``B >> A``."
    generator = BackwardCrossedComposition


type Term = (
    Constant | Variable | Lambda | FTR | BTR
    | FA | BA | FC | BC | FX | BX)


def cat2ty(string: str) -> Ty:
    r"""
    Translate the string representation of a CCG category into DisCoPy.

    A category is either an atom, a bracketed category or two categories
    around a slash, which associates to the left as in Steedman's
    `The Syntactic Process (2000) <https://mitpress.mit.edu/9780262527446>`_.
    The features that CCGbank writes in square brackets, e.g. the ``[dcl]`` of
    ``S[dcl]``, are ignored: they refine an atom rather than change it.

    Parameters:
        string : The string with slashes representing a CCG category.

    Example
    -------
    >>> print(cat2ty(r"(S[dcl]\NP)/NP"))
    ((NP >> S) << NP)
    >>> assert cat2ty(r"S\NP/NP") == cat2ty(r"(S\NP)/NP")
    >>> assert cat2ty(r"(S\NP)\(S\NP)[conj]") == cat2ty(r"(S\NP)\(S\NP)")
    """
    def split(string):
        par_count = 0
        for i, char in reversed(list(enumerate(string))):
            if char == ")":
                par_count += 1
            elif char == "(":
                par_count -= 1
            elif char in ["\\", "/"] and par_count == 0:
                return string[:i], char, string[i + 1:]
        return string, None, None

    string = re.sub(r"\[[^]]*\]", "", string)
    left, slash, right = split(string)
    if slash == "\\":
        return cat2ty(right) >> cat2ty(left)
    if slash == "/":
        return cat2ty(left) << cat2ty(right)
    if string.startswith("(") and string.endswith(")"):
        return cat2ty(string[1:-1])
    return Ty(string)


def tree2diagram(tree: dict, dom=Ty()) -> Diagram:
    """
    Translate a depccg.Tree in JSON format into DisCoPy: application
    ``"fa"`` and ``"ba"``, composition ``"fc"`` and ``"bc"``, crossed
    composition ``"fx"`` and ``"bx"`` and type raising ``"tr"`` are the
    rules of :class:`Diagram`, any other type a box of that name.

    Parameters:
        tree : The tree to translate.
        dom : The domain for the word boxes, empty by default.
    """
    if "word" in tree:
        return Word(tree["word"], cat2ty(tree["cat"]), dom=dom)
    children = [tree2diagram(child, dom) for child in tree["children"]]
    dom = Ty().tensor(*[child.cod for child in children])
    cod = cat2ty(tree["cat"])
    if tree["type"] == "ba":
        rule = Diagram.ba(dom[:1], dom.inside[1].base)
    elif tree["type"] == "fa":
        rule = Diagram.fa(dom.inside[0].base, dom[1:])
    elif tree["type"] == "fc":
        rule = Diagram.fc(
            dom.inside[0].base,
            dom.inside[0].exponent,
            dom.inside[1].exponent)
    elif tree["type"] == "bc":
        rule = Diagram.bc(
            dom.inside[0].exponent,
            dom.inside[0].base,
            dom.inside[1].base)
    elif tree["type"] == "fx":
        rule = Diagram.fx(
            dom.inside[0].base,
            dom.inside[0].exponent,
            dom.inside[1].exponent)
    elif tree["type"] == "bx":
        rule = Diagram.bx(
            dom.inside[0].exponent,
            dom.inside[0].base,
            dom.inside[1].base)
    elif tree["type"] == "tr" and cod.is_over:
        rule = Diagram.ba(dom, cod.base).curry(left=True)
    elif tree["type"] == "tr":
        rule = Diagram.fa(cod.base, dom).curry(left=False)
    else:
        rule = Diagram.Box(tree["type"], dom, cod)
    return Id().tensor(*children) >> rule


def combine(left: Term, right: Term) -> list[Term]:
    """
    The terms of two adjacent terms by forward and backward application and
    composition, in Eisner's normal form: a composition is not the functor
    of the next rule in its direction (Eisner, `Efficient normal-form
    parsing for combinatory categorial grammar (1996)
    <https://aclanthology.org/P96-1011/>`_), so that the terms of one
    meaning are combined once.

    Parameters:
        left : The term on the left.
        right : The term on the right.

    Example
    -------
    >>> x, y, z = map(Ty, "xyz")
    >>> f, g, a = (x << y)("f"), (y << z)("g"), z("a")
    >>> print(*combine(f, g))
    FC((x << y)('f'), (y << z)('g'))
    >>> assert combine(combine(f, g)[0], a) == []
    """
    x, y, result = left.cod, right.cod, []
    if x.is_over and not isinstance(left, FC):
        if x.exponent == y:
            result.append(FA(left, right))
        if y.is_over and x.exponent == y.base:
            result.append(FC(left, right))
    if y.is_under and not isinstance(right, BC):
        if y.exponent == x:
            result.append(BA(left, right))
        if x.is_under and x.base == y.exponent:
            result.append(BC(left, right))
    return result


def parse(sentence, k: int = 1, goal: Ty | None = None
          ) -> list[tuple[Term, float]]:
    """
    The ``k`` best terms of a sentence with their score, the sum of the
    scores of their words, by the CKY algorithm over the rules of
    :func:`combine`: the chart keeps the ``k`` best terms of each type
    for each span of words (Lewis and Steedman, `A* CCG parsing with a
    supertag-factored model (2014) <https://aclanthology.org/D14-1107/>`_).

    Parameters:
        sentence : The candidate constants of each word with their score,
            e.g. the log-probabilities of a supertagger.
        k : The number of terms.
        goal : The type of the terms, any type by default.

    Example
    -------
    >>> n, s = Ty("n"), Ty("s")
    >>> Alice, Bob = n("Alice"), n("Bob")
    >>> loves, lovely = ((n >> s) << n)("loves"), (n << n)("loves")
    >>> sentence = [[(Alice, 0.)], [(lovely, -.5), (loves, -1.)], [(Bob, 0.)]]
    >>> for term, score in parse(sentence, k=2):
    ...     print(term.cod, score)
    s -1.0
    >>> (term, _), = parse(sentence, goal=s)
    >>> assert term == Alice(loves(Bob), left=True)
    """
    def best(items):
        return sorted(items, key=lambda item: -item[1])[:k]

    def cell(items):
        result = {}
        for term, score in items:
            result.setdefault(term.cod, []).append((term, score))
        return {cod: best(terms) for cod, terms in result.items()}

    chart = {(i, i + 1): cell(candidates)
             for i, candidates in enumerate(sentence)}
    for width in range(2, len(sentence) + 1):
        for i in range(len(sentence) - width + 1):
            chart[i, i + width] = cell(
                (term, a + b)
                for middle in range(i + 1, i + width)
                for lefts in chart[i, middle].values()
                for left, a in lefts
                for rights in chart[middle, i + width].values()
                for right, b in rights
                for term in combine(left, right))
    return best(
        item for cod, items in chart.get((0, len(sentence)), {}).items()
        if goal is None or cod == goal for item in items)


Id = Diagram.id

Ty.Application =\
    lambda func, args, left=False: BA(args, func) if left else FA(func, args)


Bubble = Diagram.Box.from_args


export(__name__)
