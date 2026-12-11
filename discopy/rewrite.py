# -*- coding: utf-8 -*-

"""
Rewrites, i.e. the 2-cells between diagrams, composed from steps.

A :class:`Rewrite` is parametrised by the class of its diagrams, as
:class:`~discopy.cmap.CMap` is, and each level of the hierarchy has its own,
e.g. ``monoidal.Rewrite = Rewrite[monoidal.Diagram]``, with the steps of its
axioms defined in its module.

The objects of the category :class:`Rewrite` are diagrams and its arrows are
sequences of :class:`Layer`, each a diagram with holes, its ``context``,
where every hole is filled by a :class:`Step`, a generating 2-cell, e.g. an
:class:`~discopy.monoidal.Interchanging` or a
:class:`~discopy.braided.Crossing` of a box through a braid. Each step
of a layer happens at once, so that a rewrite can rewrite in parallel.

Rewrites form a sesquicategory :cite:p:`Street96`: they compose vertically
with ``>>``, as in :mod:`~discopy.cat`, and they are whiskered by diagrams
(:meth:`Rewrite.whisker`) and tensored (:meth:`Rewrite.tensor`), but they do
not satisfy the interchange law of a 2-category. Their equality is strict:
two rewrites are equal when their layers are, so the two orders in which two
steps can happen one after the other differ, as do both and doing them at
once. The axioms of the free monoidal 2-category, e.g. the naturality of the
interchanger, are not checked.

Drawing a rewrite is a pseudofunctor into animations, see
:meth:`Rewrite.to_gif`: the frame of a layer at time ``t`` is the drawing of
its context with each hole drawn by the frame of its step at time ``t``, see
:meth:`Step.frame`. The last frame of a layer and the first of the next are
both drawings of the same diagram, laid out around different holes, so they
need not be equal: the animation plays the laxator from one to the other,
see :meth:`~discopy.drawing.Drawing.interpolate`.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Rewrite
    Layer
    Step

Example
-------
Two interchangers take one scalar round the other: the side each one goes
is an argument of the step, since both interchangers of two scalars have the
same domain and codomain.

>>> from discopy.monoidal import Box, Interchanging, Ty
>>> s0, s1 = Box("s0", Ty(), Ty()), Box("s1", Ty(), Ty())
>>> loop = Interchanging(s0, s1, left=True) >> Interchanging(s1, s0, left=True)
>>> print(loop)
Interchanging(s0, s1, left=True) >> Interchanging(s1, s0, left=True)
>>> assert loop.dom == s0 >> s1 == loop.cod
>>> assert Interchanging(s0, s1).dom == Interchanging(s0, s1, left=True).dom
>>> _ = loop.to_gif(tween=12, timestep=60, loop=True,
...     doctest="docs/_static/rewrite/eckmann-hilton.gif")

.. image:: /_static/rewrite/eckmann-hilton.gif
    :align: center

The steps that normalise a diagram are a rewrite, and so is the way from one
diagram to another through their normal form:

>>> X = Ty("X")
>>> f, g, h = Box("f", X, X), Box("g", X @ X, X), Box("h", X, X @ X)
>>> source = f @ X @ X >> X @ g >> X @ h
>>> target = X @ g >> X @ h >> f @ X @ X
>>> rewrite = source.normalization() >> target.normalization().dagger()
>>> for layer in rewrite.inside: print(layer)
Interchanging(f, g, left=True) >> X @ h
X @ g >> Interchanging(f, h, left=True)
>>> _ = rewrite.to_gif(tween=8, timestep=80, loop=True,
...     doctest="docs/_static/rewrite/planar-isotopy.gif")

.. image:: /_static/rewrite/planar-isotopy.gif
    :align: center
"""

from __future__ import annotations

from collections.abc import Callable
from functools import cached_property
from typing import TYPE_CHECKING

from discopy import cat, messages, testable
from discopy.drawing import Drawing, tweened, to_gif
from discopy.testable import TestableGeneric
from discopy.utils import (
    AxiomError, assert_isinstance, classproperty, category)

if TYPE_CHECKING:
    import sympy

    from discopy import monoidal


class Layer[category](cat.Box, TestableGeneric):
    """
    A layer of a rewrite of diagrams of the ``category``, taken from the
    ``context`` when not given: a diagram in which each box with
    a :class:`Step` as ``data`` is a hole, the :attr:`Step.hole` of that
    step. Its domain is the context with each hole replaced by the domain of
    its step and its codomain the same with their codomains.

    Parameters:
        context : The diagram with holes.

    Example
    -------
    >>> from discopy.monoidal import Box, Diagram, Interchanging, Ty
    >>> X = Ty("X")
    >>> f, g = Box("f", X, X), Box("g", X, X)
    >>> step = Interchanging(f, g)
    >>> layer = Layer(f @ X >> step.hole)
    >>> assert type(layer) is Layer[Diagram]
    >>> print(layer, "|", layer.dom, "|", layer.cod)
    f @ X >> Interchanging(f, g) | f @ X >> X @ f >> g @ X \
| f @ X >> g @ X >> X @ f
    >>> assert layer.steps == (step, )
    """
    ob = classproperty(lambda cls: cls.category)
    serialised_attrs = ("context", )

    def __new__(cls, context: monoidal.Diagram):
        return object.__new__(
            cls if cls.category is not None else cls[context.ar])

    @classmethod
    def checked_params(cls) -> tuple:
        """ None, a layer is checked with its rewrites, see
        :meth:`Rewrite.checked_params`. """
        return ()

    def __init__(self, context: monoidal.Diagram):
        self.context = context
        dom = self.fill(lambda step: step.dom)
        cod = self.fill(lambda step: step.cod)
        cat.Box.__init__(  # its objects are diagrams, not cat.Ob
            self, str(context), dom, cod)  # ty: ignore[invalid-argument-type]

    @property
    def steps(self) -> tuple[Step, ...]:
        """
        The steps of the holes, in the order of the boxes, those inside the
        args of a box in the order of its args, e.g. a hole inside a bubble.

        >>> from discopy.monoidal import Box, Interchanging, Ty
        >>> X = Ty("X")
        >>> f, g = Box("f", X, X), Box("g", X, X)
        >>> step = Interchanging(f, g)
        >>> layer = Layer(step.hole.bubble() >> f @ X)
        >>> assert layer.steps == (step, )
        >>> assert layer.dom == step.dom.bubble() >> f @ X
        """
        return tuple(self.holes(self.context))

    @staticmethod
    def holes(diagram: monoidal.Diagram):
        """
        The steps of the holes of a diagram, inside the args of its boxes too.

        Parameters:
            diagram : The diagram with holes.

        >>> from discopy.monoidal import Box, Interchanging, Ty
        >>> X = Ty("X")
        >>> step = Interchanging(Box("f", X, X), Box("g", X, X))
        >>> assert list(Layer.holes(step.hole.bubble().bubble())) == [step]
        """
        for box in diagram.boxes:
            if isinstance(box.data, Step):
                yield box.data
            for arg in getattr(box, "args", ()):
                yield from Layer.holes(arg)

    def fill(self, side) -> monoidal.Diagram:
        """
        The context with each hole replaced by ``side`` of its step.

        Parameters:
            side : The function from a step to the diagram in its hole.
        """
        return self.fill_holes(self.context, side)

    @staticmethod
    def fill_holes(diagram: monoidal.Diagram, side) -> monoidal.Diagram:
        """
        The diagram with each hole replaced by ``side`` of its step, those
        inside the args of a box too, which may be of another category,
        e.g. inside a functor box or a cut.

        >>> from discopy.monoidal import Box, Interchanging, Ty
        >>> X = Ty("X")
        >>> f, g = Box("f", X, X), Box("g", X, X)
        >>> step = Interchanging(f, g)
        >>> context = step.hole.bubble()
        >>> assert Layer.fill_holes(context, lambda s: s.cod)\\
        ...     == step.cod.bubble()
        """
        def ar_map(box):
            if isinstance(box.data, Step):
                return side(box.data)
            if box.args:
                return box.rebuild(args=tuple(
                    Layer.fill_holes(arg, side) for arg in box.args))
            return box
        return diagram.Functor(
            ob_map=lambda x: x, ar_map=ar_map,
            dom=diagram.ar, cod=diagram.ar)(diagram)

    def frame(self, t: float, foliation: bool = False) -> Drawing:
        """
        The drawing of the context with each hole drawn by the frame of its
        step at time ``t``, see :meth:`Step.frame`, a box with holes inside
        its args drawn around their frames, e.g. a bubble.

        Parameters:
            t : The fraction of the way, from ``0`` to ``1``.
            foliation : Whether to draw the :meth:`~discopy.monoidal.\
Diagram.foliation` of the context, as short as it can be.

        >>> from discopy.monoidal import Box, Interchanging, Ty
        >>> X = Ty("X")
        >>> f, g = Box("f", X, X), Box("g", X, X)
        >>> layer = Layer(Interchanging(f, g).hole.bubble())
        >>> assert layer.frame(0) == layer.dom.to_drawing()
        """
        # pylint: disable-next=import-outside-toplevel,redefined-outer-name
        from discopy.monoidal import Functor  # monoidal imports this module

        def ar_map(box):
            if isinstance(box.data, Step):
                return box.data.frame(t)
            if any(next(self.holes(arg), None) is not None
                   for arg in box.args):
                return box.to_drawing([draw(arg) for arg in box.args])
            return box.to_drawing()

        def draw(diagram):
            return Functor(ob_map=lambda x: x.to_drawing(), ar_map=ar_map,
                           dom=diagram.ar, cod=Drawing)(diagram)
        return draw(self.context.foliation() if foliation else self.context)

    def to_tree(self) -> dict:
        """
        Not implemented: a rewrite has no tree yet, see
        `next#856 <https://github.com/rel-int/discopy-next/issues/856>`_, so
        that none is written that does not decode.

        >>> from discopy.monoidal import Box, Interchanging, Ty
        >>> X = Ty("X")
        >>> Interchanging(Box("f", X, X), Box("g", X, X)).to_tree()
        Traceback (most recent call last):
        ...
        NotImplementedError: Interchanging[monoidal.Diagram] has no tree yet.
        """
        raise NotImplementedError(messages.NO_TREE.format(type(self).__name__))

    def dagger(self) -> Layer:
        """ The layer in the same context, with each step reversed. """
        return type(self)(self.fill(lambda step: step.dagger().hole))

    def locate(self, i: int, n: int = 1) -> int:
        """
        The index in the context of the layers ``i`` to ``i + n`` of the
        codomain, when they are in no hole and every layer of the context
        has one box.

        Parameters:
            i : The index of the first layer of the codomain.
            n : The number of layers.

        Raises:
            AxiomError : When one of the layers is in a hole, or a layer of
                the context has more than one box.

        Example
        -------
        >>> from discopy.monoidal import Box, Interchanging, Ty
        >>> X = Ty("X")
        >>> f, g = Box("f", X, X), Box("g", X, X)
        >>> step = Interchanging(f, g).whisker(above=f @ X, below=f @ X)
        >>> layer, = step.inside
        >>> print(layer)
        f @ X >> Interchanging(f, g) >> f @ X
        >>> layer.locate(3)
        2
        >>> layer.locate(1)
        Traceback (most recent call last):
        ...
        discopy.utils.AxiomError: Layer 1 of ... is in a hole.
        """
        index, at = {}, 0
        for k, layer in enumerate(self.context.inside):
            if len(layer.boxes) != 1:
                raise AxiomError(messages.NOT_ONE_BOX_IN.format(k, self))
            if isinstance(layer.boxes[0].data, Step):
                at += len(layer.boxes[0].data.cod)
            else:
                index[at] = k
                at += 1
        if i not in index or any(
                index.get(i + t) != index[i] + t for t in range(n)):
            raise AxiomError(messages.IN_A_HOLE.format(i, self))
        return index[i]

    def position(self, other: Layer) -> tuple[int, int, Step]:
        """
        The index ``k`` of the hole of ``other``, a layer after this one
        with one step, the index ``q`` in this context of the layers that
        step rewrites, see :meth:`locate`, and the step.

        Parameters:
            other : The layer after, with one step.

        Raises:
            AxiomError : When ``other`` does not have one step, or its step
                rewrites a layer that this one rewrites.

        Example
        -------
        >>> from discopy.monoidal import Box, Interchanging, Ty
        >>> X = Ty("X")
        >>> f, g = Box("f", X, X), Box("g", X, X)
        >>> first = Interchanging(f, g).whisker(below=f @ X >> X @ g)
        >>> then = Interchanging(f, g, left=True).whisker(above=first.cod[:2])
        >>> k, q, step = first.inside[0].position(then.inside[0])
        >>> print(k, q, step)
        2 1 Interchanging(f, g, left=True)
        """
        holes = [k for k, layer in enumerate(other.context.inside)
                 if any(isinstance(box.data, Step) for box in layer.boxes)]
        if len(holes) != 1 or len(other.steps) != 1:
            raise AxiomError(messages.NOT_ONE_STEP.format(other))
        (k, ), (step, ) = holes, other.steps
        return k, self.locate(k, len(step.dom)), step

    def commute(self, other: Layer) -> tuple[Layer, Layer]:
        """
        The layers ``other`` then ``self`` that rewrite as ``self`` then
        ``other``, when ``other`` has one step and does nothing to the
        layers ``self`` rewrites: an instance of the interchange law, which
        the equality of rewrites does not quotient by, see :class:`Rewrite`.

        Parameters:
            other : The layer after, with one step.

        Raises:
            AxiomError : As :meth:`position`.

        Example
        -------
        >>> from discopy.monoidal import Box, Interchanging, Ty
        >>> X = Ty("X")
        >>> f, g = Box("f", X, X), Box("g", X, X)
        >>> first = Interchanging(f, g).whisker(below=f @ X >> X @ g)
        >>> then = Interchanging(f, g, left=True).whisker(above=first.cod[:2])
        >>> before, after = first.inside[0].commute(then.inside[0])
        >>> print(before)
        X @ f >> g @ X >> Interchanging(f, g, left=True)
        >>> print(after)
        Interchanging(f, g) >> X @ g >> f @ X
        >>> assert (before.dom, after.cod) == (first.dom, then.cod)
        """
        k, q, step = self.position(other)
        r = q + sum(len(box.data.dom) - 1 for box in self.context[:q].boxes
                    if isinstance(box.data, Step))
        before = type(self)(self.dom[:r] >> other.context[k:k + 1]
                            >> self.dom[r + len(step.dom):])
        after = type(self)(self.context[:q] >> other.cod[k:k + len(step.cod)]
                           >> self.context[q + len(step.dom):])
        return before, after

    def merge(self, other: Layer) -> Layer:
        """
        The layer doing the steps of ``self`` and the step of ``other`` at
        once, when ``other`` does nothing to the layers ``self`` rewrites.

        Parameters:
            other : The layer after, with one step.

        Raises:
            AxiomError : As :meth:`position`.

        Example
        -------
        >>> from discopy.monoidal import Box, Interchanging, Ty
        >>> X = Ty("X")
        >>> f, g = Box("f", X, X), Box("g", X, X)
        >>> first = Interchanging(f, g).whisker(below=f @ X >> X @ g)
        >>> then = Interchanging(f, g, left=True).whisker(above=first.cod[:2])
        >>> both = first.inside[0].merge(then.inside[0])
        >>> print(both)
        Interchanging(f, g) >> Interchanging(f, g, left=True)
        >>> assert (both.dom, both.cod) == (first.dom, then.cod)
        """
        k, q, step = self.position(other)
        return type(self)(self.context[:q] >> other.context[k:k + 1]
                          >> self.context[q + len(step.dom):])

    def __eq__(self, other):
        return isinstance(other, Layer) and self.context == other.context

    def __hash__(self):
        return hash(self.context)

    def __repr__(self):
        return f"rewrite.Layer({self.context!r})"


@category
class Rewrite[category](cat.Arrow, TestableGeneric):
    """
    A rewrite of diagrams of the ``category`` is a sequence of composable
    :class:`Layer` from a diagram ``dom`` to a diagram ``cod``. Each level
    of the hierarchy has its own, its :attr:`Diagram.Rewrite
    <discopy.monoidal.Diagram.Rewrite>`, with the steps of its
    axioms, e.g. :class:`~discopy.monoidal.Interchanging` from
    :mod:`~discopy.monoidal` up and :class:`~discopy.braided.Crossing` from
    :mod:`~discopy.braided` up.

    Parameters:
        inside : The layers of the rewrite.
        dom : The diagram it rewrites.
        cod : The diagram it rewrites into.

    Example
    -------
    >>> from discopy import braided, monoidal
    >>> X = monoidal.Ty("X")
    >>> f = monoidal.Box("f", X, X)
    >>> assert monoidal.Rewrite is Rewrite[monoidal.Diagram]
    >>> assert type(monoidal.Interchanging(f, f)).ar is monoidal.Rewrite
    >>> braided.Rewrite.id(f)
    Traceback (most recent call last):
    ...
    TypeError: Expected braided.Diagram, got monoidal.Box instead.
    """
    ob = classproperty(lambda cls: cls.category)
    dimension = 2
    """ The dimension of its cells: a rewrite is a 2-cell between arrows. """
    Layer = classproperty(lambda cls: Layer[cls.category])
    Box = classproperty(lambda cls: Step[cls.category])

    @classmethod
    def cast_ob(cls, x):
        """ A diagram of the category, which is not cast but checked. """
        assert_isinstance(x, cls.ob)
        return x

    @classmethod
    def checked_params(cls) -> tuple:
        """
        None: the property matrix does not check rewrites yet, since a step
        goes between parallel diagrams only and the matrix draws each object
        of a law with its own boundary, not from one hom.

        >>> from discopy.testable import Testable
        >>> from discopy.monoidal import Diagram
        >>> assert Rewrite[Diagram] not in Testable.enrolled()
        """
        return ()

    def whisker(self, above=None, below=None, left=None, right=None
                ) -> Rewrite:
        """
        The rewrite in the context ``above >> left @ - @ right >> below``.

        Parameters:
            above : The diagram above, if any.
            below : The diagram below, if any.
            left : The type or diagram on the left, if any.
            right : The type or diagram on the right, if any.

        Example
        -------
        >>> from discopy.monoidal import Box, Interchanging, Ty
        >>> X = Ty("X")
        >>> f, g = Box("f", X, X), Box("g", X, X)
        >>> step = Interchanging(f, g).whisker(above=f @ X @ X, right=X)
        >>> print(step)
        f @ X @ X >> Interchanging(f, g) @ X
        >>> print(step.cod)
        f @ X @ X >> g @ X @ X >> X @ f @ X
        """
        def around(diagram):
            diagram = diagram if left is None else left @ diagram
            diagram = diagram if right is None else diagram @ right
            diagram = diagram if above is None else above >> diagram
            return diagram if below is None else diagram >> below
        return self.ar(
            tuple(self.Layer(around(layer.context))
                  for layer in self.inside),
            around(self.dom), around(self.cod))

    def bubble(self, **params) -> Rewrite:
        """
        The rewrite inside a bubble, deep inference: each layer with its
        context in the bubble, see :meth:`~discopy.monoidal.Diagram.bubble`,
        from the bubble of the domain to that of the codomain.

        Parameters:
            params : Passed to :meth:`~discopy.monoidal.Diagram.bubble`.

        Example
        -------
        >>> from discopy.monoidal import Box, Interchanging, Ty
        >>> X = Ty("X")
        >>> f, g = Box("f", X, X), Box("g", X, X)
        >>> inside = Interchanging(f, g).bubble()
        >>> assert inside.dom == Interchanging(f, g).dom.bubble()
        >>> assert inside.cod == Interchanging(f, g).cod.bubble()
        >>> _ = inside.to_gif(tween=8, timestep=80, loop=True,
        ...     doctest="docs/_static/rewrite/bubble.gif")

        .. image:: /_static/rewrite/bubble.gif
            :align: center
        """
        dom, cod = self.dom.bubble(**params), self.cod.bubble(**params)
        result = dom.ar.Rewrite
        return result(
            tuple(result.Layer(layer.context.bubble(**params))
                  for layer in self.inside), dom, cod)

    def tensor(self, other: Rewrite | monoidal.Diagram) -> Rewrite:
        """
        The rewrites side by side, at once: the layers of both in turn, each
        tensored with the one of the other at the same position, the shorter
        padded with layers with no holes. A diagram is its identity rewrite.
        Called with ``@``.

        Parameters:
            other : The rewrite on the right.

        Example
        -------
        >>> from discopy.monoidal import Box, Interchanging, Ty
        >>> X = Ty("X")
        >>> f, g = Box("f", X, X), Box("g", X, X)
        >>> both = Interchanging(f, g, left=True)\\
        ...     @ Interchanging(g, f, left=True)
        >>> layer, = both.inside
        >>> assert len(layer.steps) == 2
        >>> print(both.cod)
        X @ g @ X @ X >> f @ X @ X @ X >> X @ X @ X @ f >> X @ X @ g @ X
        """
        if not isinstance(other, Rewrite):
            other = self.id(other)
        length = max(len(self.inside), len(other.inside))

        def padded(rewrite):
            return rewrite.inside + (self.Layer(rewrite.cod), )\
                * (length - len(rewrite.inside))
        return self.ar(tuple(
            self.Layer(this.context @ that.context)
            for this, that in zip(padded(self), padded(other))),
            self.dom @ other.dom, self.cod @ other.cod)

    __matmul__ = tensor

    def foliation(self) -> Rewrite:
        """
        The rewrite with each step done as early as it can, at once with the
        steps of an earlier layer: a step goes up past each layer that does
        nothing to the layers it rewrites, see :meth:`Layer.commute`, and
        into the earliest of them, see :meth:`Layer.merge`. It is equal to
        the rewrite up to the interchange law, has the same steps, and its
        animation is shorter, see :meth:`to_gif`.

        Example
        -------
        >>> from discopy.monoidal import Box, Interchanging, Ty
        >>> X = Ty("X")
        >>> f, g = Box("f", X, X), Box("g", X, X)
        >>> source = (f @ X @ X @ X >> X @ g @ X @ X
        ...     >> X @ X @ f @ X >> X @ X @ X @ g)
        >>> target = (X @ g @ X @ X >> f @ X @ X @ X
        ...     >> X @ X @ X @ g >> X @ X @ f @ X)
        >>> rewrite = source.interchanges_to(target)
        >>> print(len(rewrite.inside), len(rewrite.foliation().inside))
        2 1
        >>> layer, = rewrite.foliation().inside
        >>> for step in layer.steps: print(step)
        Interchanging(f, g, left=True)
        Interchanging(f, g, left=True)
        """
        layers = []
        for layer in self.inside:
            earliest, current, afters = None, layer, {}
            for j in reversed(range(len(layers))):
                try:
                    merged = layers[j].merge(current)
                    current, afters[j] = layers[j].commute(current)
                except AxiomError:
                    break
                earliest = j, merged
            if earliest is None:
                layers.append(layer)
                continue
            j, layers[j] = earliest
            layers[j + 1:] = [afters[i] for i in range(j + 1, len(layers))]
        return self.ar(tuple(layers), self.dom, self.cod)

    def frames(self, tween: int = 1, foliation: bool = False
               ) -> list[Drawing]:
        """
        The drawings of each layer at times ``k / tween`` for ``k`` from
        ``0`` to ``tween``, see :meth:`Layer.frame`, from the drawing of the
        domain to that of the codomain. Two drawings of one diagram need not
        be equal, e.g. the frame of a layer and the drawing of its domain:
        between them the laxator moves from one to the other in ``tween``
        frames, see :meth:`~discopy.drawing.Drawing.interpolate`.

        Parameters:
            tween : The number of frames for each layer and each laxator.
            foliation : Whether to draw the foliation of each diagram, see
                :meth:`Layer.frame`, a layer from its domain to its codomain
                drawn as theirs, so that the frames of consecutive layers
                agree.

        Example
        -------
        >>> from discopy.monoidal import Box, Interchanging, Rewrite, Ty
        >>> X = Ty("X")
        >>> e, s = Box("e", X, Ty()), Box("s", Ty(), X @ X @ X)
        >>> m = Box("m", X @ X, X)
        >>> rewrite = Interchanging(e, s, left=True).whisker(above=m)
        >>> layer, = rewrite.inside
        >>> assert layer.frame(0) != rewrite.dom.to_drawing()
        >>> assert len(rewrite.frames(4)) == 1 + 4 + 4
        >>> assert len(Rewrite.id(m).frames(4)) == 1
        """
        if tween < 1:
            raise ValueError(messages.NOT_TWEEN.format(tween))

        def draw(diagram):
            return (diagram.foliation() if foliation else diagram).to_drawing()
        result = [draw(self.dom)]
        for layer in self.inside:
            first, *others = (
                layer.frame(k / tween, foliation) for k in range(tween + 1))
            if foliation:
                first, others[-1] = draw(layer.dom), draw(layer.cod)
            if result[-1] != first:
                result += tweened([result[-1], first], tween)[1:]
            result += others
        last = draw(self.cod)
        if result[-1] != last:
            result += tweened([result[-1], last], tween)[1:]
        return result

    @property
    def captions(self) -> list[str]:
        """
        The caption of each layer, the :attr:`Step.caption` of its steps.

        >>> from discopy.monoidal import Box, Interchanging, Ty
        >>> X = Ty("X")
        >>> f, g = Box("f", X, X), Box("g", X, X)
        >>> step = Interchanging(f, g)
        >>> print((step >> step.dagger()).captions)
        ['Interchanging', 'Interchanging']
        """
        return [", ".join(step.caption for step in layer.steps)
                for layer in self.inside]

    def to_gif(self, tween: int = 1, captions=None, foliation=False,
               **params):
        """
        Animate the rewrite, its :meth:`frames`, see
        :func:`~discopy.drawing.to_gif`, which loops round a rewrite that ends
        where it starts. Every frame is stretched to the height of the
        tallest, see :meth:`~discopy.drawing.Drawing.stretch`, so that its
        boundary wires reach the top and the bottom of the gif.

        Parameters:
            tween : The number of frames for each layer and each laxator.
            captions : The caption of the domain then of each layer, e.g.
                its :attr:`captions`, and of one more frame of the codomain
                at the end if given.
            foliation : Whether to draw the foliation of each diagram, as
                short as it can be, see :meth:`frames`.
            params : Passed to :func:`~discopy.drawing.to_gif`.
        """
        if captions is None:
            frames = self.frames(tween, foliation)
        else:
            frames, captions = self.captioned_frames(
                list(captions), tween, foliation)
            params["captions"] = captions
        height = max(frame.height for frame in frames)
        frames = [frame.stretch(height - frame.height) for frame in frames]
        params.setdefault("smooth_wires", tween > 1)
        params.setdefault("left_to_right", getattr(
            type(self.dom), "draw_left_to_right", False))
        width = max(frame.width for frame in frames)
        if params["left_to_right"]:
            width, height = height, width
        params.setdefault("xlim", (0, width))
        params.setdefault("ylim", (0, height))
        return to_gif(*frames, **params)

    def captioned_frames(self, captions: list, tween: int = 1,
                         foliation: bool = False
                         ) -> tuple[list[Drawing], list]:
        """
        The frames of each layer in turn, see :meth:`frames`, each with the
        caption of its layer, the first with that of the domain, and one
        more frame of the codomain when there is one more caption.

        Parameters:
            captions : The caption of the domain then of each layer, and
                optionally of the codomain.
            tween : The number of frames for each layer and each laxator.
            foliation : Whether to draw the foliation of each diagram.

        >>> from discopy.monoidal import Box, Interchanging, Ty
        >>> X = Ty("X")
        >>> step = Interchanging(Box("f", X, X), Box("g", X, X))
        >>> _, captions = step.captioned_frames(
        ...     ["f, g", *step.captions, "g, f"])
        >>> print(captions)
        ['f, g', 'Interchanging', 'g, f']
        """
        if len(captions) not in (len(self.inside) + 1, len(self.inside) + 2):
            raise ValueError(messages.NOT_CAPTIONS.format(
                len(self.inside) + 1, len(captions)))
        frames = self.ar((), self.dom, self.dom).frames(tween, foliation)
        result = captions[:1]
        for layer, caption in zip(self.inside, captions[1:]):
            new = self.ar((layer, ), layer.dom, layer.cod).frames(
                tween, foliation)[1:]
            frames, result = frames + new, result + [caption] * len(new)
        if len(captions) == len(self.inside) + 2:
            frames, result = frames + frames[-1:], result + captions[-1:]
        return frames, result


class Step[category](cat.Box, Rewrite):
    """
    A step is a generating rewrite from a diagram ``dom`` to a diagram
    ``cod`` with the same domain and codomain, of the ``category`` of
    ``dom`` when not given. It is the rewrite of one layer with one hole,
    its :attr:`hole`, a box named after the step with the step as ``data``.

    A step is drawn by :meth:`frame`. Its subclasses are the steps the axioms
    give, each in the module of its axiom with its own frames, e.g.
    :class:`~discopy.monoidal.Interchanging` and
    :class:`~discopy.braided.Crossing`, and a user's own 2-cells. Such a
    subclass takes the category from its arguments, see :meth:`category_of`.

    Parameters:
        name : The name of the step.
        dom : The diagram it rewrites.
        cod : The diagram it rewrites into.
        data : Extra data in the step, default is ``None``.
        is_dagger : Whether the step is reversed.

    Example
    -------
    >>> from discopy.monoidal import Box, Diagram, Rewrite, Ty
    >>> X = Ty("X")
    >>> f, g = Box("f", X, X), Box("g", X, X)
    >>> step = Step("commute", f >> g, g >> f)
    >>> assert isinstance(step, Rewrite) and type(step) is Step[Diagram]
    >>> print(step.dagger(), "|", step.dagger().dom)
    commute[::-1] | g >> f
    >>> Step("wrong", f, Box("h", X, X @ X))
    Traceback (most recent call last):
    ...
    discopy.utils.AxiomError: Expected parallel arrows, got f: X -> X and \
h: X -> X @ X instead.
    """
    @classmethod
    def levels(cls, C) -> tuple[type, ...]:
        """
        The rewrites of the category, of which a step is one.

        >>> from discopy.monoidal import Diagram
        >>> assert Step.levels(Diagram) == (Rewrite[Diagram], )
        """
        return (Rewrite[C], )

    @staticmethod
    def category_of(*args, **kwargs) -> type:
        """ The category of the diagram ``dom``, the second argument. """
        return (args[1] if len(args) > 1 else kwargs["dom"]).ar

    def __new__(cls, *args, **kwargs):
        return object.__new__(cls if cls.category is not None
                              else cls[cls.category_of(*args, **kwargs)])

    # pylint: disable-next=too-many-arguments,too-many-positional-arguments
    def __init__(self, name: str, dom: monoidal.Diagram,  # cat.Box's
                 cod: monoidal.Diagram, data=None, is_dagger=False):
        cat.Box.__init__(  # its objects are diagrams, not cat.Ob
            self, name, dom, cod,  # ty: ignore[invalid-argument-type]
            data, is_dagger)
        if (self.dom.dom, self.dom.cod) != (self.cod.dom, self.cod.cod):
            raise AxiomError(messages.NOT_PARALLEL.format(*(
                f"{d}: {d.dom} -> {d.cod}" for d in (self.dom, self.cod))))

    @cached_property
    def hole(self) -> cat.Box:
        """
        The box named after the step with the step as ``data``, built when
        the step is first used as a rewrite, its ``data`` set once built so
        that a category whose boxes read their data as an array, e.g.
        tensors, does not read the step as one.

        >>> from discopy.monoidal import Box, Ty
        >>> X = Ty("X")
        >>> step = Step("s", Box("f", X, X), Box("g", X, X))
        >>> assert step.hole.data is step and step.hole.dom == X
        """
        hole = self.dom.ar.Box(str(self), self.dom.dom, self.dom.cod)
        hole.data = self
        return hole

    @property
    def inside(self) -> tuple[Layer, ...]:
        """
        The layers of the step, one with its :attr:`hole` by default.

        >>> from discopy.monoidal import Box, Ty
        >>> X = Ty("X")
        >>> step = Step("s", Box("f", X, X), Box("g", X, X))
        >>> assert step.inside == (Layer(step.hole), )
        """
        if "layers" not in vars(self):
            self.layers = (Layer[self.category](self.hole), )
        return self.layers

    @inside.setter
    def inside(self, layers: tuple):
        if layers[:1] != (self, ):
            self.layers = layers

    to_tree = Layer.to_tree

    @property
    def free_symbols(self) -> "set[sympy.Symbol]":
        """
        The free symbols of the step's data and of its fields that are
        diagrams.

        >>> from sympy.abc import phi  # doctest: +EXTRA
        >>> from discopy.monoidal import Box, Interchanging, Ty
        >>> X = Ty("X")
        >>> assert Interchanging(Box("f", X, X, data=phi), Box("g", X, X))\\
        ...     .free_symbols == {phi}
        """
        return super().free_symbols.union(*(
            arrow.free_symbols for value in self.fields().values()
            for arrow in (value if isinstance(value, tuple) else (value, ))
            if isinstance(arrow, cat.Arrow)))

    def subs(self, *args) -> cat.Box:
        """
        The step with a substitution in its data and in each of its fields
        that is a diagram or a tuple of them, e.g. the boxes of an
        interchanger or the arguments of a :class:`Peirce inference
        <discopy.peirce.alpha.Inference>`.

        >>> from sympy.abc import phi  # doctest: +EXTRA
        >>> from discopy.monoidal import Box, Interchanging, Ty
        >>> X = Ty("X")
        >>> f, g = Box("f", X, X, data=phi), Box("g", X, X)
        >>> assert Interchanging(f, g).subs(phi, 1)\\
        ...     == Interchanging(Box("f", X, X, data=1), g)
        """
        return self.map_fields(lambda arrow: arrow.subs(*args))(
            super().subs(*args))

    def lambdify(self, *symbols: "sympy.Symbol", **kwargs) -> Callable:
        """
        The function from values of the ``symbols`` to the step substituted
        with them, as :meth:`subs` substitutes.

        >>> from sympy.abc import phi  # doctest: +EXTRA
        >>> from discopy.monoidal import Box, Interchanging, Ty
        >>> X = Ty("X")
        >>> f, g = Box("f", X, X, data=phi), Box("g", X, X)
        >>> assert Interchanging(f, g).lambdify(phi)(1)\\
        ...     == Interchanging(Box("f", X, X, data=1), g)
        """
        step = super().lambdify(*symbols, **kwargs)
        fields = self.map_fields(
            lambda arrow: arrow.lambdify(*symbols, **kwargs))
        return lambda *xs: fields(step(*xs), lambda field: field(*xs))

    def map_fields(self, method: Callable) -> Callable:
        """
        The function that rebuilds a step with ``method`` applied to each
        of the fields of this one that is a diagram or a tuple of them,
        passed through ``then``, the identity by default, see :meth:`subs`.

        >>> from discopy.monoidal import Box, Interchanging, Ty
        >>> X = Ty("X")
        >>> step = Interchanging(Box("f", X, X), Box("g", X, X))
        >>> assert step.map_fields(lambda arrow: arrow)(step) == step
        """
        def mapped(value):
            if isinstance(value, cat.Arrow):
                return method(value)
            return tuple(method(x) if isinstance(x, cat.Arrow) else x
                         for x in value)
        fields = {name: mapped(value) for name, value in self.fields().items()
                  if isinstance(value, cat.Arrow) or isinstance(value, tuple)
                  and any(isinstance(x, cat.Arrow) for x in value)}

        def rebuild(step, then=lambda field: field):
            return step.rebuild(**{
                name: then(value) if not isinstance(value, tuple)
                else tuple(then(x) if callable(x) else x for x in value)
                for name, value in fields.items()})
        return rebuild

    def frame(self, t: float) -> Drawing:
        """
        The drawing a fraction ``t`` of the way from ``dom`` to ``cod``, by
        :meth:`~discopy.drawing.Drawing.interpolate`, which raises unless
        they are one interchanger or one slide apart.

        Parameters:
            t : The fraction of the way, from ``0`` to ``1``.
        """
        return self.dom.to_drawing().interpolate(self.cod.to_drawing(), t)

    @property
    def caption(self) -> str:
        """
        The name of the step in a frame of an animation, see
        :meth:`Rewrite.to_gif`: its name, without its arguments, words apart.

        >>> from discopy.monoidal import Box, Interchanging, Ty
        >>> X = Ty("X")
        >>> print(Interchanging(Box("f", X, X), Box("g", X, X)).caption)
        Interchanging
        """
        return self.name.split("(")[0].replace("_", " ")


class Inequation[category](testable.Inequation, Step):
    """
    An inequation of diagrams of the ``category``, its terms parallel: a
    step from its first term to its last, e.g. the instance of a law, see
    :meth:`~discopy.testable.Axiom.instance`, named after it. A chain ``a <=
    b <= c`` of more than two terms is read as the :class:`Rewrite` of one
    step between each two neighbouring terms. Its dagger is the reversed
    inequation, a step from the larger term to the smaller read with
    ``>=``, sound where the order is reversed, e.g. inside a cut, see
    :mod:`~discopy.peirce.alpha`. Its equality and hash are those of an
    :class:`~discopy.testable.Inequation`, which counts the name.

    Each category of diagrams has its own, its ``Inequation``, and its
    ``Equation`` is the special case, see :class:`Equation`.

    Parameters:
        terms : The terms of the inequation, from its domain to its
            codomain.
        symbol : The symbol between each pair of terms.
        symbols : The symbols between each pair of consecutive terms.
        up_to : The function up to which the terms are compared.
        name : The name of the inequation, e.g. that of a law.
        is_dagger : Whether it is read backwards.

    Example
    -------
    >>> from discopy.monoidal import Box, Diagram, Ty
    >>> X = Ty("X")
    >>> f, g = Box("f", X, X), Box("g", X, X)
    >>> step = Diagram.Inequation(f, g, name="f <= g")
    >>> print(step, "|", step.dom, "|", step.cod)
    Inequation(f, g, name='f <= g') | f | g
    >>> print(repr(step.dagger().symbols), step.dagger().dom)
    ('>=',) g
    >>> assert step.dagger().dagger() == step != step.dagger()
    >>> Diagram.Inequation(f, Box("h", X, X @ X))
    Traceback (most recent call last):
    ...
    discopy.utils.AxiomError: Expected parallel arrows, got f: X -> X and \
h: X -> X @ X instead.
    """
    serialised_attrs = ("*terms", "name", "is_dagger")
    dagger_symbol = ">="

    @classmethod
    def levels(cls, C) -> tuple[type, ...]:
        """ The steps of the category, of which an inequation is one. """
        return (Step[C], )

    @staticmethod
    def category_of(*args, **kwargs) -> type:
        """ The category of the first term. """
        return (args[0] if args else kwargs["terms"][0]).ar

    # pylint: disable-next=too-many-arguments
    def __init__(self, *terms, symbol=None, symbols=None, up_to=None,
                 name: str | None = None, is_dagger=False):
        if symbol is None and is_dagger:
            symbol = self.dagger_symbol
        testable.Inequation.__init__(
            self, *terms, symbol=symbol, symbols=symbols, up_to=up_to,
            name=name)
        Step.__init__(self, name or "", terms[0], terms[-1],
                      is_dagger=is_dagger)
        self.name = name

    @property
    def inside(self) -> tuple[Layer, ...]:
        if "layers" not in vars(self) and len(self.terms) > 2:
            self.layers = tuple(Layer[self.category](self[i].hole)
                                for i in range(len(self.terms) - 1))
        return Step.inside.fget(self)

    @inside.setter
    def inside(self, layers: tuple):
        Step.inside.fset(self, layers)

    @property
    def root(self) -> type[Inequation]:
        """ The ``Inequation`` or ``Equation`` of the category. """
        return self.category.Equation if isinstance(self, testable.Equation)\
            else self.category.Inequation

    def instantiate(self, law, *args, name: str, is_dagger=False):
        """
        Initialise a subclass as the instance of ``law`` at ``args``, read
        backwards when ``is_dagger``, e.g. an interchanger of
        ``bifunctoriality``, with a ``name`` of its own.
        """
        instance = law.instance(*args)
        terms = instance.terms
        self.root.__init__(
            self, *(terms[::-1] if is_dagger else terms), name=name,
            is_dagger=is_dagger)
        instance.with_up_to(self)

    __eq__ = testable.Inequation.__eq__
    __hash__ = testable.Inequation.__hash__

    def __bool__(self):
        """
        Whether each term comes before the next, compared unfolded, see
        :meth:`~discopy.cat.Arrow.unfold`, so that a functor box equals the
        image of its arg, and backwards when reversed.

        >>> from discopy.monoidal import Box, Diagram, Functor, Ty
        >>> X = Ty("X")
        >>> f, g = Box("f", X, X), Box("g", X, X)
        >>> F = Functor(lambda x: x, {f: g >> g})
        >>> assert Diagram.Equation(F[f], F(f))
        """
        step = self.dagger() if self.is_dagger else self
        terms = [term.unfold() for term in step.terms]
        terms = terms if step.up_to is None else list(map(step.up_to, terms))
        return all(map(step.order, terms, terms[1:]))

    __str__ = testable.Inequation.__str__

    def __repr__(self):
        result = testable.Inequation.__repr__(self)
        return result if not self.is_dagger\
            else result[:-1] + ", is_dagger=True)"

    def __getitem__(self, key):
        """
        The step between the terms ``key`` and ``key + 1`` of a chain, else
        the slice of a step, e.g. its dagger ``[::-1]``.

        >>> from discopy.markov import Diagram, Ty
        >>> chain = Diagram.copy_counitality.instance(Ty("X"))
        >>> assert chain[1].terms == chain[-1].terms == chain.terms[1:]
        """
        if isinstance(key, int) and len(self.terms) > 2:
            key = range(len(self.terms) - 1)[key]
            a, b = self.terms[key:key + 2]
            return self.with_up_to(self.root(
                a, b, name=self.name, is_dagger=self.is_dagger))
        return super().__getitem__(key)

    def frame(self, t: float) -> Drawing:
        """
        The drawing a fraction ``t`` of the way, see :meth:`Step.frame`,
        else of the domain for the first half of the way and of the
        codomain for the second, when they are no one move apart.

        Parameters:
            t : The fraction of the way, from ``0`` to ``1``.

        >>> from discopy.markov import Diagram, Ty
        >>> step = Diagram.copy_counitality.instance(Ty("X"))[0]
        >>> assert step.frame(0) == step.dom.to_drawing()
        >>> assert step.frame(1) == step.cod.to_drawing()
        """
        try:
            return super().frame(t)
        except ValueError:
            return (self.dom if t < .5 else self.cod).to_drawing()

    def dagger(self) -> Inequation:
        return self.with_up_to(type(self)(
            *self.terms[::-1], name=self.name, is_dagger=not self.is_dagger))

    def with_up_to(self, other: Inequation) -> Inequation:
        """ The ``other`` step compared up to what this one is. """
        if "up_to" in vars(self):
            other.up_to = self.up_to
        return other


class Equation[category](testable.Equation, Inequation):
    """
    An equation of diagrams of the ``category``, its terms parallel: the
    :class:`Inequation` whose order is ``==``, so that its dagger is an
    equation too. It is the ``Equation`` of each category of diagrams,
    e.g. :class:`~discopy.monoidal.Equation`, which draws.

    Example
    -------
    >>> from discopy.markov import Diagram, Ty
    >>> X = Ty("X")
    >>> chain = Diagram.copy_counitality.instance(X)
    >>> assert isinstance(chain, Diagram.Equation)
    >>> assert isinstance(chain, Diagram.Inequation)
    >>> for layer in chain.inside: print(*layer.steps[0].terms, sep=" | ")
    Copy(X) >> Cofunction(X @ X, [1]) | Id(X)
    Id(X) | Copy(X) >> Cofunction(X @ X, [0])
    >>> step = Diagram.copy_cocommutativity.instance(X)
    >>> print(step.dagger(), "|", step.dagger().caption)
    Equation(Copy(X), Copy(X) >> Swap(X, X), name='copy_cocommutativity') \
| copy cocommutativity
    >>> assert step.dagger().dagger() == step != step.dagger()

    The equations and inequations of the rewrites of a category are its
    3-cells, as those of its diagrams are its 2-cells:

    >>> R = Diagram.Rewrite
    >>> assert R.Equation is Equation[R] and R.Inequation is Inequation[R]
    """
    dagger_symbol = "="

    @classmethod
    def levels(cls, C) -> tuple[type, ...]:
        """ The inequations of the category, of which an equation is one.
        """
        return (C.Inequation, )

    __eq__ = testable.Equation.__eq__
    __hash__ = testable.Equation.__hash__


Rewrite.factory(Equation)


class Functor(cat.Functor):
    """
    A functor on rewrites, the identity on diagrams: it sends each step
    where its ``ar_map`` does, to a rewrite between the same diagrams, in
    the context of the step, each layer of the image filling its hole in
    turn, e.g. a derived step to its proof, see
    :meth:`peirce.beta.Iterating.proof
    <discopy.peirce.beta.Iterating.proof>`. A layer with no hole or several
    holes is sent to itself.

    Parameters:
        ar_map : The rewrite of each step, the step itself if it is a
            generator.

    Example
    -------
    >>> from discopy.monoidal import Box, Interchanging, Ty
    >>> X = Ty("X")
    >>> f, g = Box("f", X, X), Box("g", X, X)
    >>> swap = Interchanging(f, g)
    >>> twice = swap >> swap.dagger() >> swap
    >>> F = Functor(ar_map=lambda step: twice if step == swap else step)
    >>> rewrite = swap.whisker(above=f @ X)
    >>> assert len(F(rewrite).inside) == 3
    >>> assert (F(rewrite).dom, F(rewrite).cod) == (rewrite.dom, rewrite.cod)
    """
    def __init__(self, ar_map: Callable[[Step], Rewrite]):
        super().__init__(ar_map=ar_map, dom=Rewrite, cod=Rewrite)

    def __call__(self, other):
        if not isinstance(other, Rewrite):
            return other
        layers = []
        for layer in other.inside:
            steps = layer.steps
            image = self.ar_map[steps[0]] if len(steps) == 1 else None
            layers += [layer] if image is None or image is steps[0] else [
                other.Layer(Layer.fill_holes(
                    layer.context, lambda _, inner=inner: inner.context))
                for inner in image.inside]
        return other.ar(tuple(layers), other.dom, other.cod)
