# -*- coding: utf-8 -*-

"""
The free category with the identity delay, see
:class:`~discopy.abc.DelayCategory`: the free delay category of
:mod:`~discopy.feedback.cat` whose objects and boxes are their own delay, so
that its wait is the identity. The trace needs a tensor: it is that of
:mod:`~discopy.traced`.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Ob
    Arrow
    Box
    Functor

Example
-------
>>> X, Y = map(Ob, "XY")
>>> f = Box("f", X, Y)
>>> assert f.delay() == f and X.delay() == X
>>> assert Arrow.wait(X) == Arrow.id(X)
"""

from __future__ import annotations

from discopy import feedback, messages
from discopy.abc import DelayCategory
from discopy.cat import category
from discopy.utils import export


class Ob(feedback.cat.Ob):
    """
    An object of the free category with the identity delay, its own delay.

    Example
    -------
    >>> from discopy import traced
    >>> X = Ob("X")
    >>> assert X.delay() == X.d == X and eval(repr(X)) == X
    """
    def delay(self, n_steps: int = 1) -> Ob:
        """ An object, its own delay. """
        return self


@category
class Arrow(feedback.cat.Arrow):
    """
    An arrow of the free category with the identity delay, its own delay.

    Parameters:
        inside (tuple[Box, ...]) : The boxes inside the arrow.
        dom (Ob) : The domain of the arrow, i.e. its input.
        cod (Ob) : The codomain of the arrow, i.e. its output.

    Example
    -------
    >>> f = Box("f", Ob("x"), Ob("x"))
    >>> assert Arrow.wait(Ob("x")) == Arrow.id(Ob("x"))
    >>> assert f.delay() == f
    """
    ob = Ob
    wait_naturality = DelayCategory.wait_naturality

    def delay(self, n_steps: int = 1) -> Arrow:
        """ An arrow, its own delay. """
        return self

    @classmethod
    def wait(cls, dom: Ob) -> Arrow:
        """ The wait on an object, its identity. """
        return cls.id(dom)


class Box(feedback.cat.Box, Arrow):
    """
    A box of the free category with the identity delay, its own delay.

    Example
    -------
    >>> f = Box("f", Ob("X"), Ob("Y"))
    >>> assert f.delay() == f and f.time_step == 0
    >>> Box("f", Ob("X"), Ob("Y"), time_step=1)
    Traceback (most recent call last):
    ...
    ValueError: A traced box has no time step, its delay is the identity.
    """
    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        if self.time_step:
            raise ValueError(messages.TRACED_TIME_STEP)

    def delay(self, n_steps: int = 1) -> Box:
        """ A box, its own delay. """
        return self


@Arrow.extend
class Functor(feedback.cat.Functor):
    """
    A functor of the free category with the identity delay.

    Example
    -------
    >>> X, Y = map(Ob, "XY")
    >>> f = Box("f", X, Y)
    >>> F = Functor({X: Y, Y: X}, {f: f[::-1]})
    >>> assert F(f >> f[::-1]) == f[::-1] >> f
    """
    dom = cod = Arrow


Arrow.Atom = Arrow.Box = Box
Id = Arrow.id

export(__name__)
