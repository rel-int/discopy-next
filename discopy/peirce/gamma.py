"""
Peirce's gamma graphs: the beta graphs of :mod:`~discopy.peirce.beta` with a
bubble for each modality of each agent, belief :class:`Bel` and desire
:class:`Des`. As a :class:`~discopy.peirce.alpha.Cut` is the complement, a
map from each homset ``Hom(x, y)`` to itself, so is a modality: ``Bel(a, d)``
is "agent ``a`` believes ``d``", with the boundary of ``d``, and "John
believes" and "Mary wants" are different bubbles.

A :class:`Model` reads a diagram in Rel over a set of worlds, by Kripke
semantics: its :meth:`Diagram.to_beta` threads a line of identity for the
current world through every box, and sends ``Bel(a, d)`` to the beta diagram
``~(Bel_a >> ~d)`` that holds at a world when ``d`` holds at every world the
box ``Bel_a``, the accessibility relation of the beliefs of ``a``, reaches
from it. Cuts and lines of identity are then those of beta, see
:class:`beta.Model <discopy.peirce.beta.Model>`. Belief obeys the laws of
KD45 and desire those of KD, each a law of :class:`Model`.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Diagram
    Box
    Modality
    Bel
    Des
    Functor
    Model

Example
-------
John believes that it rains and Mary wants it to, in a model of two worlds,
rain falling only in the second. John believes it at both, his beliefs seeing
only the second from either, and Mary wants it at neither, her desires
seeing the first from both:

>>> rain = Box("rain", Ty(), Ty())
>>> john, mary = Bel("John", rain), Des("Mary", rain)
>>> print(john, "|", ~mary)
Bel('John', rain) | ~(Des('Mary', rain))
>>> M = Model(ob={"W": 2}, ar={
...     "rain": [0, 1], "Bel_John": [[0, 1], [0, 1]],
...     "Des_Mary": [[1, 0], [1, 1]]})
>>> for d in (rain, john, mary, john & ~mary):
...     print(M(d).array.astype(int).tolist())
[0, 1]
[1, 1]
[0, 0]
[1, 1]
>>> (john @ mary).draw(doctest="docs/_static/peirce/gamma.svg")

.. image:: /_static/peirce/gamma.svg
    :align: center

The bubble of each modality is the box of its accessibility relation in the
beta diagram of a gamma diagram, on the wire ``W`` of the worlds:

>>> print(Bel("John", rain).to_beta())
~(Bel_John >> ~rain)

John wants to find a unicorn
----------------------------
Desire is Hintikka's "wants": John wants ``d`` when ``d`` holds in every
world compatible with what John wants, as the entry of *wants* in the
interaction nets of the wiki reads it (rel-int/wiki#276). The two readings of
"John wants to find a unicorn" are two places of the existential, the line
of identity of the unicorn. De dicto, John wants that there be a unicorn he
finds, the line starts inside the bubble; de re, there is a unicorn that John
wants to find, the line starts outside and crosses into it:

>>> e = Ty("e")
>>> John = Box("John", Ty(), e)
>>> unicorn, find = Box("unicorn", e, Ty()), Box("find", e @ e, Ty())
>>> some = Spider(0, 1, e) >> Spider(1, 2, e)
>>> de_dicto = Des("John", John @ some >> find @ unicorn)
>>> de_re = some >> unicorn @ Des("John", John @ e >> find)

In a model of one individual where John wants only the second world, a
unicorn there that he finds and none in the first, John wants to find a
unicorn de dicto at the first world, and not de re:

>>> M = Model(ob={"W": 2, "e": 1}, ar={
...     "John": [[1], [1]], "unicorn": [[0], [1]], "find": [[0], [1]],
...     "Des_John": [[0, 1], [0, 1]]})
>>> M(de_dicto).array.astype(int).tolist()
[1, 1]
>>> M(de_re).array.astype(int).tolist()
[0, 1]
>>> de_dicto.draw(doctest="docs/_static/peirce/de-dicto.svg")

.. image:: /_static/peirce/de-dicto.svg
    :align: center

>>> de_re.draw(doctest="docs/_static/peirce/de-re.svg")

.. image:: /_static/peirce/de-re.svg
    :align: center

Read back as a formula of the worlds, see
:meth:`~discopy.peirce.alpha.Diagram.to_formula`, the de re reading binds
the unicorn outside the quantifier of the worlds and the de dicto one inside:

>>> print(de_re.to_beta().to_formula())
W(lambda x0: e.exists(lambda x1: unicorn(x0, x1) \
& ~W.exists(lambda x2: Des_John(x0, x2) \
& ~e.exists(lambda x3: John(x2, x3) & find(x2, x3, x1)))))
>>> print(de_dicto.to_beta().to_formula())
W(lambda x0: ~W.exists(lambda x1: Des_John(x0, x1) \
& ~e.exists(lambda x2: e.exists(lambda x3: John(x1, x2) \
& find(x1, x2, x3) & unicorn(x1, x3)))))

Axioms
------
The laws of KD45 for belief and of KD for desire are stated on
:class:`Model`, each one a cell of the property matrix, on the boxes ``a``
and ``b`` of type ``x → x`` and the agent :data:`AGENT`: distribution (K),
necessitation and consistency (D) for both, positive (4) and negative (5)
introspection for belief. They hold in a Kripke model exactly when the
accessibility relation of belief is serial, transitive and euclidean and that
of desire serial, which is how :meth:`Model.strategy` draws them. The axioms
of NPR are inherited from :class:`beta.Model <discopy.peirce.beta.Model>`,
and hold at each world.
"""

from __future__ import annotations

from typing import Self

from discopy.peirce import alpha, beta
# pylint: disable-next=unused-import  # the region a string names
from discopy.peirce.alpha import white  # noqa: F401
from discopy.tensor import Tensor
from discopy.testable import Equation, Inequation, axiom
from discopy.utils import (
    AxiomError, category, classproperty, export, factory_name)

WORLD = "W"
""" The name of the wire of the worlds in the beta diagram of a gamma one,
see :meth:`Diagram.to_beta`. """


@category
class Diagram(beta.Diagram):
    """
    A gamma diagram is a beta diagram with bubbles for the modalities of
    agents, see :class:`Modality`.

    >>> x = Ty("x")
    >>> R = Box("R", x, x)
    >>> assert Bel("John", R).negative() == Bel("John", R.negative())
    """
    @classmethod
    def generator_strategy(cls, *, dom=None, cod=None, **params):
        """
        Generate the boxes of a region, their cuts and their modalities,
        nested at most twice.

        >>> from hypothesis import find
        >>> bubble = find(Diagram.generator_strategy(),
        ...               lambda f: isinstance(f.boxes[0], Modality))
        >>> assert bubble.colour == bubble.boxes[0].arg.colour
        """
        from hypothesis import strategies as st

        def bubbles(inner):
            return st.one_of(
                st.tuples(st.sampled_from((Bel, Des)), inner).map(
                    lambda pair: pair[0](AGENT, pair[1])),
                inner.map(Nec), inner.map(Pos))
        return st.recursive(
            super().generator_strategy(dom=dom, cod=cod, **params),
            bubbles, max_leaves=2)

    def to_beta(self) -> beta.Diagram:
        """
        The standard translation of a diagram into beta, from the wire ``W``
        of the worlds and its domain to its codomain: each box ``R`` from
        ``x`` to ``y`` is the box from ``W @ x`` to ``y`` of the same name,
        the world it holds at copied to every box, and a modality
        ``Bel(a, d)`` is ``~(Bel_a @ x >> ~d)``, the box ``Bel_a`` from ``W``
        to ``W`` its accessibility relation. Spiders, swaps, cups and caps
        hold at every world and cuts are those of beta.

        The translation reads any alpha or beta diagram too, with no
        modality.

        >>> x = Ty("x")
        >>> R = Box("R", x, x)
        >>> print(R[::-1].to_beta())
        W @ R[::-1] >> Spider(2, 0, W) @ x
        >>> print((R >> R).to_beta())
        Spider(1, 2, W) @ x >> W @ R >> R
        >>> print(Diagram.to_beta(beta.Box("p", beta.Ty(), beta.Ty())))
        p
        """
        D, colour = beta.Diagram, self.colour
        world = beta.Ty(beta.Wire(WORLD, dom=colour))
        typ, steps = cast(self.dom), list(zip(self.boxes, self.offsets))
        result = D.id(world @ typ)
        for i, (box, offset) in enumerate(steps):
            left, right = typ[:offset], typ[offset + len(box.dom):]
            keep = world if i < len(steps) - 1 else beta.Ty(dom=colour)
            if keep:
                result = result >> D.spiders(1, 2, world) @ typ
            result = result\
                >> keep @ D.swap(world, left) @ cast(box.dom) @ right\
                >> keep @ left @ translate(box, world) @ right
            typ = left @ cast(box.cod) @ right
        return result if steps else result >> D.spiders(1, 0, world) @ typ


def cast(typ: beta.Ty) -> beta.Ty:
    """
    The beta type with the wires of a type.

    >>> assert cast(Ty("x")) == beta.Ty("x") != Ty("x")
    """
    return beta.Ty(*typ.inside) if typ.inside else beta.Ty(dom=typ.dom)


def translate(box: beta.Diagram, world: beta.Ty) -> beta.Diagram:
    """
    The beta diagram of a box from the wire of the worlds ``world`` and its
    domain to its codomain, see :meth:`Diagram.to_beta`.

    >>> x = Ty("x")
    >>> print(translate(Box("R", x, x), beta.Ty("W")))
    R
    """
    D, dom, cod = beta.Diagram, cast(box.dom), cast(box.cod)
    if isinstance(box, Pos):
        return box.access(world) @ dom >> Diagram.to_beta(box.arg)
    if isinstance(box, Modality):
        return ~(box.access(world) @ dom >> ~Diagram.to_beta(box.arg))
    if isinstance(box, alpha.Cut):
        return beta.Cut(Diagram.to_beta(box.arg), name=box.name)
    if isinstance(box, D.structural_boxes):
        functor = beta.Functor(  # pylint: disable=no-member
            cast, lambda _: None, dom=type(box).ar, cod=D)
        return D.spiders(1, 0, world) @ functor(box)
    if box.is_dagger:
        return world @ beta.Box(box.name, world @ cod, dom).dagger()\
            >> D.spiders(2, 0, world) @ cod
    return beta.Box(box.name, world @ dom, cod)


@Diagram.extend
class Box(beta.Box, Diagram):
    """
    A gamma box is a relation symbol, whose relation depends on the world.

    >>> x = Ty("x")
    >>> assert Box("R", x, x).to_beta().dom == beta.Ty(WORLD, "x")
    """


@Diagram.factory
class Modality(Box):
    """
    A modality is a bubble around a diagram of the same colour, with its
    boundary by default, named after its :attr:`mode` and its ``agent``, if
    it has one. As a box of an accessibility relation, it commutes with the
    converse, so the dagger of a modality is the modality of the dagger.

    Parameters:
        agent : The name of the agent, ``None`` for :class:`Nec` and
            :class:`Pos`.
        arg : The diagram inside the bubble.
        dom : The domain, that of ``arg`` by default.
        cod : The codomain, that of ``arg`` by default.

    >>> x = Ty("x")
    >>> R = Box("R", x, x)
    >>> assert Bel("John", R).name == "Bel_John" != Bel("Mary", R).name
    >>> assert Bel("John", R).dagger() == Bel("John", R.dagger())
    >>> assert Bel("John", R) != Des("John", R)
    >>> Bel("John", R.negative(), dom=x, cod=x)
    Traceback (most recent call last):
    ...
    discopy.utils.AxiomError: A modality keeps the colour of its region, \
got black inside white.
    """
    mode: str
    """ The name of the modality, e.g. ``"Bel"`` for belief. """

    relation: str = ""
    """ The name of the accessibility relation, that of the modality if
    empty. """

    serialised_attrs = classproperty(lambda cls: (
        "agent", "arg") + tuple(
            attr for attr in cls.ar.Box.serialised_attrs
            if attr not in ("name", "*", "args", "method", "is_dagger")))

    def __init__(self, agent: str | None, arg: Diagram, dom=None, cod=None,
                 **params):
        dom = arg.dom if dom is None else dom
        cod = arg.cod if cod is None else cod
        if arg.colour != dom.dom:
            raise AxiomError(
                "A modality keeps the colour of its region, "
                f"got {arg.colour.name} inside {dom.dom.name}.")
        for key, value in (("method", "bubble"), ("is_dagger", False)):
            if params.pop(key, value) != value:
                raise ValueError(
                    "A modality is a bubble that commutes with the dagger.")
        params.pop("name", None)
        self.agent = agent
        name = self.mode if agent is None else f"{self.mode}_{agent}"
        params.setdefault("drawing_name", name)
        super().__init__(name, dom, cod, args=(arg, ), **params)

    @property
    def arg(self) -> Diagram:
        """
        The diagram inside the bubble.

        >>> R = Box("R", Ty("x"), Ty("x"))
        >>> assert Des("Mary", R).arg == R
        """
        return self.args[0]

    def rebuild(self, **changes) -> Modality:
        """
        The modality with some fields changed, its one arg given as ``arg``
        or as the ``args`` of a bubble.

        >>> R, S = Box("R", Ty("x"), Ty("x")), Box("S", Ty("x"), Ty("x"))
        >>> assert Bel("John", R).rebuild(args=(S, )) == Bel("John", S)
        """
        if "args" in changes:
            changes["arg"], = changes.pop("args")
        changes.pop("name", None)
        return super().rebuild(**changes)

    def dagger(self) -> Modality:
        """
        The modality of the dagger of the arg, its boundary reversed.

        >>> R = Box("R", Ty("x"), Ty("x"))
        >>> assert Nec(R).dagger() == Nec(R[::-1])
        """
        return self.rebuild(
            arg=self.arg.dagger(), dom=self.cod, cod=self.dom)

    def access(self, world: beta.Ty) -> beta.Diagram:
        """
        The box of the accessibility relation of the modality, on the wire
        of the worlds ``world``, see :meth:`Diagram.to_beta`.

        >>> W = beta.Ty("W")
        >>> assert Pos(Box("p", Ty(), Ty())).access(W) == beta.Box("Nec", W, W)
        """
        return beta.Box(self.relation or self.name, world, world)

    def __str__(self):
        agent = "" if self.agent is None else f"{self.agent!r}, "
        return f"{self.mode}({agent}{self.arg})"

    def __repr__(self):
        agent = "" if self.agent is None else f"{self.agent!r}, "
        return f"{factory_name(type(self))}({agent}{self.arg!r})"


class Bel(Modality):
    """
    The belief of an agent: ``Bel(a, d)`` holds at a world when ``d`` holds
    at every world ``a`` believes possible from it.

    >>> p = Box("p", Ty(), Ty())
    >>> M = Model(ob={"W": 2}, ar={"p": [0, 1], "Bel_a": [[0, 1], [0, 1]]})
    >>> assert M(Bel("a", p)).array.all()
    """
    mode = "Bel"


class Des(Modality):
    """
    The desire of an agent: ``Des(a, d)`` holds at a world when ``d`` holds
    at every world compatible with what ``a`` wants there.

    >>> p = Box("p", Ty(), Ty())
    >>> M = Model(ob={"W": 2}, ar={"p": [0, 1], "Des_a": [[1, 1], [0, 1]]})
    >>> M(Des("a", p)).array.astype(int).tolist()
    [0, 1]
    """
    mode = "Des"


class Nec(Modality):
    """
    Necessity, a modality of no agent: ``Nec(d)`` holds at a world when
    ``d`` holds at every world the relation ``Nec`` reaches from it.

    Parameters:
        arg : The diagram inside the bubble.

    >>> p = Box("p", Ty(), Ty())
    >>> M = Model(ob={"W": 2}, ar={"p": [0, 1], "Nec": [[1, 1], [0, 1]]})
    >>> M(Nec(p)).array.astype(int).tolist()
    [0, 1]
    """
    mode = "Nec"
    serialised_attrs = classproperty(lambda cls: tuple(
        attr for attr in Modality.serialised_attrs if attr != "agent"))

    def __init__(self, arg: Diagram, dom=None, cod=None, **params):
        params.pop("agent", None)
        super().__init__(None, arg, dom, cod, **params)


class Pos(Nec):
    """
    Possibility, Peirce's broken cut: ``Pos(d)`` holds at a world when
    ``d`` holds at some world the relation ``Nec`` of necessity reaches
    from it, so that it is the cut of the necessity of the cut, see
    :meth:`Model.possibility_duality`.

    Parameters:
        arg : The diagram inside the bubble.

    >>> p = Box("p", Ty(), Ty())
    >>> M = Model(ob={"W": 2}, ar={"p": [0, 1], "Nec": [[1, 1], [0, 1]]})
    >>> M(Pos(p)).array.astype(int).tolist()
    [1, 1]
    >>> print(Pos(p), "|", Pos(p).to_beta())
    Pos(p) | Nec >> p
    """
    mode, relation = "Pos", "Nec"


@Diagram.extend
# pylint: disable-next=no-member,too-few-public-methods  # built by extend
class Functor(beta.Functor):
    """
    A gamma functor is a beta functor that sends a modality to the modality
    of the same agent around the image of its arg, into gamma diagrams, and
    to a bubble of the same name into any other category of diagrams.

    >>> x = Ty("x")
    >>> R, S = Box("R", x, x), Box("S", x, x)
    >>> F = Functor({x: x}, {R: S >> S}, dom=Diagram, cod=Diagram)
    >>> assert F(Des("Mary", R)) == Des("Mary", S >> S)
    """
    def __call__(self, other):
        if isinstance(other, Modality) and issubclass(self.cod, Diagram):
            return other.rebuild(arg=self(other.arg), dom=self(other.dom),
                                 cod=self(other.cod))
        return super().__call__(other)


Ty, Spider = Diagram.ob, Diagram.Spider
Id = Diagram.id

AGENT = "i"
""" The agent the laws of :class:`Model` are stated on. """

x = Ty("x")
""" The sort the laws are stated on. """

a, b = (Box(name, x, x) for name in "ab")
""" The boxes the laws are stated on. """

top = Diagram.blank(x, x)
""" The full relation on ``x``. """


class Model(beta.Model):
    """
    A gamma model is a Kripke model: a set of worlds, the size of the wire
    ``W``, a beta model at each world, each box a relation with the world as
    its first wire, and the accessibility relation of each modality of each
    agent, ``Bel_a`` and ``Des_a`` from ``W`` to ``W``. A diagram is read as
    its beta diagram, see :meth:`Diagram.to_beta`, from ``W`` and its
    domain to its codomain.

    >>> M = Model(ob={"W": 1, "x": 1}, ar=dict.fromkeys(
    ...     ("a", "b", "Bel_i", "Des_i"), [1]))
    >>> assert Model.belief_positive_introspection(M)
    >>> from discopy import peirce
    >>> assert eval(repr(M)) == M
    """
    # pylint: disable=unused-argument  # a law quantifies over models
    diagram = Diagram

    def __call__(self, diagram: alpha.Diagram) -> Tensor:
        return super().__call__(Diagram.to_beta(diagram))

    @classmethod
    def strategy(cls, sizes: tuple[int, ...] = (1, 2),
                 worlds: tuple[int, ...] = (1, 2, 3)):
        """
        Generate a Kripke model of a number of worlds in ``worlds`` and of
        the sort ``x`` of a size in ``sizes``, the boxes of the laws of beta
        and gamma relations of ``x`` at each world, the beliefs of
        :data:`AGENT` serial, transitive and euclidean, its desires serial,
        and necessity any relation that :meth:`believes_possible` holds of,
        each pair of worlds it misses added, see :func:`frame`.

        >>> from hypothesis import find
        >>> M = find(Model.strategy(sizes=(2, ), worlds=(3, )),
        ...          lambda _: True)
        >>> assert M.ob == {"W": 3, "x": 2}
        >>> assert sorted(M.ar) == [
        ...     "Bel_i", "Des_i", "Nec", "a", "b", "c", "d"]
        >>> assert M.believes_possible(AGENT)
        """
        from hypothesis import strategies as st

        def models(sizes):
            n, w = sizes
            relation = st.lists(
                st.booleans(), min_size=w * n * n, max_size=w * n * n)
            serial = st.lists(st.lists(
                st.booleans(), min_size=w, max_size=w).filter(any),
                min_size=w, max_size=w)
            square = st.lists(st.lists(
                st.booleans(), min_size=w, max_size=w),
                min_size=w, max_size=w)
            boxes = dict.fromkeys("abcd", relation)
            return st.fixed_dictionaries({
                **boxes, f"Bel_{AGENT}": kd45(w), f"Des_{AGENT}": serial,
                "Nec": square}).map(
                    lambda ar: cls(ob={WORLD: w, "x": n}, ar=frame(ar)))
        return st.tuples(
            st.sampled_from(sizes), st.sampled_from(worlds)).flatmap(models)

    def believes_possible(self, agent: str) -> Inequation[Tensor]:
        """
        The inclusion of relations on the worlds ``R_B ⊆ R_D ; R^op``, with
        ``R_B`` the beliefs of ``agent``, ``R_D`` its desires and ``R`` the
        relation of necessity: whenever ``w R_B v``, some ``u`` has ``w R_D
        u`` and ``v R u``. It holds exactly when the model validates
        :meth:`desire_belief_possibility` at every world, for every relation.

        Parameters:
            agent : The name of the agent.

        >>> M = Model(ob={"W": 2}, ar={
        ...     "Bel_j": [[0, 1], [0, 1]], "Des_j": [[1, 0], [0, 1]],
        ...     "Nec": [[1, 0], [1, 1]]})
        >>> assert M.believes_possible("j")
        >>> M.ar["Nec"] = [[0, 1], [0, 1]]
        >>> assert not M.believes_possible("j")
        >>> p = Box("p", Ty(), Ty())
        >>> M.ar["p"] = [1, 0]
        >>> M(Des("j", p)).array.astype(int).tolist()
        [1, 0]
        >>> M(Bel("j", Pos(p))).array.astype(int).tolist()
        [0, 0]
        """
        W = beta.Ty(WORLD)
        B, D, R = (beta.Box(name, W, W) for name in (
            f"Bel_{agent}", f"Des_{agent}", "Nec"))
        M = beta.Model(self.ob, self.ar)
        return Inequation(M(B), M(D >> R[::-1]))

    # Belief, KD45.
    @axiom
    def belief_distribution(cls, model: Self) -> Inequation[Tensor]:
        """
        K: belief is closed under implication, ``Bel(i, a <= b) & Bel(i, a)
        ⊸ Bel(i, b)``, the implication written ``~(a & ~b)``.
        """
        return Inequation(
            model(Bel(AGENT, ~(a & ~b)) & Bel(AGENT, a)),
            model(Bel(AGENT, b)))

    @axiom
    def belief_necessitation(cls, model: Self) -> Equation[Tensor]:
        """
        N: what holds everywhere is believed, ``Bel(i, top) == top``.
        """
        return Equation(model(Bel(AGENT, top)), model(top))

    @axiom
    def belief_consistency(cls, model: Self) -> Inequation[Tensor]:
        """
        D: what is believed, its negation is not, ``Bel(i, a) ⊸
        ~Bel(i, ~a)``, on a serial relation.
        """
        return Inequation(model(Bel(AGENT, a)), model(~Bel(AGENT, ~a)))

    @axiom
    def belief_positive_introspection(cls, model: Self) -> Inequation[Tensor]:
        """
        4: ``Bel(i, a) ⊸ Bel(i, Bel(i, a))``, on a transitive relation.
        """
        return Inequation(
            model(Bel(AGENT, a)), model(Bel(AGENT, Bel(AGENT, a))))

    @axiom
    def belief_negative_introspection(cls, model: Self) -> Inequation[Tensor]:
        """
        5: ``~Bel(i, a) ⊸ Bel(i, ~Bel(i, a))``, on a euclidean relation.
        """
        return Inequation(
            model(~Bel(AGENT, a)), model(Bel(AGENT, ~Bel(AGENT, a))))

    # Desire, KD.
    @axiom
    def desire_distribution(cls, model: Self) -> Inequation[Tensor]:
        """
        K: desire is closed under implication, ``Des(i, a <= b) & Des(i, a)
        ⊸ Des(i, b)``.
        """
        return Inequation(
            model(Des(AGENT, ~(a & ~b)) & Des(AGENT, a)),
            model(Des(AGENT, b)))

    @axiom
    def desire_necessitation(cls, model: Self) -> Equation[Tensor]:
        """
        N: what holds everywhere is desired, ``Des(i, top) == top``.
        """
        return Equation(model(Des(AGENT, top)), model(top))

    @axiom
    def desire_consistency(cls, model: Self) -> Inequation[Tensor]:
        """
        D: what is desired, its negation is not, ``Des(i, a) ⊸
        ~Des(i, ~a)``, on a serial relation.
        """
        return Inequation(model(Des(AGENT, a)), model(~Des(AGENT, ~a)))

    # Necessity and possibility.
    @axiom
    def possibility_duality(cls, model: Self) -> Equation[Tensor]:
        """
        Possibility is the cut of the necessity of the cut, ``Pos(a) ==
        ~Nec(~a)``, in every Kripke model.
        """
        return Equation(model(Pos(a)), model(~Nec(~a)))

    @axiom
    def desire_belief_possibility(cls, model: Self) -> Inequation[Tensor]:
        """
        If an agent wants ``a``, it believes ``a`` possible: ``Des(i, a)
        ⊸ Bel(i, Pos(a))``. Its semantic counterpart is the inclusion of
        relations ``R_B ⊆ R_D ; R^op`` of :meth:`believes_possible`, which
        a frame satisfies exactly when it validates the law for every
        ``a``, the case of no desired world being ruled out by
        :meth:`desire_consistency`.
        """
        return Inequation(
            model(Des(AGENT, a)), model(Bel(AGENT, Pos(a))))


def frame(ar: dict) -> dict:
    """
    The relations of a model with ``(v, u)`` added to necessity ``Nec``
    whenever the beliefs of :data:`AGENT` see ``v`` from a world ``w``
    whose first desired world is ``u`` and ``Nec`` has no ``(v, u')`` for
    any desired ``u'``, so that :meth:`Model.believes_possible` holds.

    >>> ar = frame({"Bel_i": [[0, 1], [0, 1]], "Des_i": [[1, 0], [0, 1]],
    ...             "Nec": [[0, 0], [0, 0]]})
    >>> ar["Nec"]
    [[False, False], [True, True]]
    """
    B, D = ar[f"Bel_{AGENT}"], ar[f"Des_{AGENT}"]
    R = [[bool(r) for r in row] for row in ar["Nec"]]
    for w, row in enumerate(B):
        desired = [u for u, d in enumerate(D[w]) if d]
        for v, believed in enumerate(row):
            if believed and desired and not any(R[v][u] for u in desired):
                R[v][desired[0]] = True
    return {**ar, "Nec": R}


def kd45(worlds: int):
    """
    Generate a serial, transitive and euclidean relation on a number of
    worlds, as a list of rows: some worlds fall into clusters, each of
    which sees exactly itself, and every other world sees one cluster.

    >>> from hypothesis import find
    >>> R = find(kd45(3), lambda R: sum(map(sum, R)) > 3)
    >>> assert all(any(row) for row in R)
    """
    from hypothesis import strategies as st

    def relation(drawn):
        labels, members = drawn
        members = [m or not any(members) and i == 0
                   for i, m in enumerate(members)]
        clusters = {label: [w for w in range(worlds)
                            if members[w] and labels[w] == label]
                    for label in labels}
        clusters = {k: v for k, v in clusters.items() if v}
        first = next(iter(clusters.values()))
        return [[v in clusters.get(labels[w], first)
                 for v in range(worlds)] for w in range(worlds)]
    return st.tuples(
        st.lists(st.integers(0, worlds - 1),
                 min_size=worlds, max_size=worlds),
        st.lists(st.booleans(), min_size=worlds, max_size=worlds)).map(
            relation)


export(__name__)
