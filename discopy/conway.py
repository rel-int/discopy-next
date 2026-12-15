# -*- coding: utf-8 -*-

r"""
Three ways to give a symmetric monoidal trace on a category with finite
products, coproducts or biproducts as its tensor.

* In a :class:`~discopy.abc.CartesianCategory`, traces correspond bijectively
  to Conway fixed-point operators. For :math:`f : A \times X \to X`, write
  :math:`f^\dagger(a) = f(a, f^\dagger(a))`. This equation alone does not
  suffice. The choice must commute with substitution in :math:`A` (parameter
  identity), sliding and identifying two recursive variables:

  .. math::

     (a,x \mapsto g(a,f(a,x)))^\dagger(a)
       &= g(a,(a,y \mapsto f(a,g(a,y)))^\dagger(a)), \\
     (h^\dagger)^\dagger &= (a,x \mapsto h(a,x,x))^\dagger.

  Here the first identity uses :math:`f:A\times X\to Y` and
  :math:`g:A\times Y\to X`, and the second :math:`h:A\times X\times X\to X`.
  These are dinaturality and the double dagger identity. No order or
  uniqueness of solutions is assumed.
* In a :class:`~discopy.abc.CocartesianCategory` take the same identities in
  the opposite category. Iteration sends :math:`X \to B + X` to
  :math:`X \to B`. Copying or merging without naturality does not suffice.
* In a :class:`~discopy.abc.BiproductCategory` the equivalent data are a
  Conway star on endomorphisms. In diagrammatic order the sum and product
  identities are :math:`(p+q)^* = (p^*q)^*p^*` and
  :math:`(uv)^* = 1 + u(vu)^*v`, also for rectangular :math:`u,v` of
  opposite types. The family must respect block decomposition: for blocks
  :math:`[a,b;c,d]` with inputs indexing rows, put :math:`e=(a+bd^*c)^*`.
  Its star has blocks :math:`[e,ebd^*;d^*ce,d^*+d^*cebd^*]`. The Kleene
  star of Boolean matrices is one example. Neither idempotent addition nor
  leastness follows from trace alone.

Each pair below is inverse under these hypotheses. The functions check the
category and boundaries, not the laws of a supplied operation. A supplied
``trace(f, n)`` closes the last ``n`` wires, defaulting to ``f.trace(n)``.
Partial operations give formulas only where defined: Python iteration can
diverge and the matrix resolvent requires an invertible :math:`1-d`.

.. autosummary::
    :template: function.rst
    :nosignatures:
    :toctree:

    fix
    trace_from_fix
    iterate
    trace_from_iteration
    star
    trace_from_star
"""

from discopy.abc import (
    BiproductCategory, CartesianCategory, CocartesianCategory)
from discopy.utils import (
    assert_iscomposable, assert_isinstance, assert_istraceable)


def _trace(f, n):
    if not hasattr(f, "trace"):
        raise TypeError(f"Supply a trace for {f.ar}.")
    return f.trace(n)


def fix(f, trace=_trace):
    """
    The fixed point ``A -> X`` of ``f : A @ X -> X``. Copy the result,
    returning one copy and feeding the other back.

    >>> from discopy.python.multiplicative import Function
    >>> f = Function(lambda a, x: min(a, x + 1), (int, int), int)
    >>> assert fix(f)(3) == 3
    """
    assert_isinstance(f, CartesianCategory)
    n = len(f.cod)
    assert_istraceable(f, n)
    return trace(f >> f.ar.copy(f.cod), n)


def trace_from_fix(f, fix, n=1):
    """
    Trace ``f : A @ X -> B @ X`` over the last ``n`` wires ``X``.
    Solve the second component with ``fix`` and substitute in the first.

    >>> from discopy.python.multiplicative import Function
    >>> f = Function(lambda a, x: (2 * x, a), (int, int), (int, int))
    >>> assert trace_from_fix(f, fix)(3) == 6
    """
    assert_isinstance(f, CartesianCategory)
    assert_istraceable(f, n)
    if not n:
        return f
    C, A, B, X = f.ar, f.dom[:-n], f.cod[:-n], f.dom[-n:]
    x = fix(f >> C.discard(B) @ C.id(X))
    return C.copy(A) >> C.id(A) @ x >> f >> C.id(B) @ C.discard(X)


def iterate(f, trace=_trace):
    """
    The iteration ``X -> B`` of ``f : X -> B @ X``. Merge the initial
    input with the summand that asks for another step.

    >>> from discopy.python.additive import Function
    >>> f = Function(lambda x: (x - 1, 1) if x else (42, 0), int, (int, int))
    >>> assert iterate(f)(3) == 42
    """
    assert_isinstance(f, CocartesianCategory)
    n = len(f.dom)
    assert_istraceable(f, n)
    return trace(f.ar.merge(f.dom) >> f, n)


def trace_from_iteration(f, iterate, n=1):
    """
    Trace ``f : A @ X -> B @ X`` over the last ``n`` summands ``X``.
    Start in ``A``, then iterate the restriction to ``X`` until reaching ``B``.

    >>> from discopy.python.additive import Function, Ty
    >>> X = Ty(int)
    >>> assert trace_from_iteration(Function.swap(X, X), iterate)(3) == 3
    """
    assert_isinstance(f, CocartesianCategory)
    assert_istraceable(f, n)
    if not n:
        return f
    C, A, B, X = f.ar, f.dom[:-n], f.cod[:-n], f.dom[-n:]
    x = iterate(C.noise(A) @ C.id(X) >> f)
    return C.id(A) @ C.noise(X) >> f >> C.id(B) @ x >> C.merge(B)


def star(f, trace=_trace):
    """
    The star of ``f : X -> X`` solves ``x = a + x f`` with parameter ``a``.

    >>> from discopy.matrix import Matrix
    >>> f = Matrix[bool]([[0, 1], [0, 0]], 2, 2)
    >>> assert star(f) == f.repeat()
    """
    assert_isinstance(f, BiproductCategory)
    assert_iscomposable(f, f)
    C, X = f.ar, f.dom
    return fix(C.id(X) @ f >> C.merge(X), trace)


def trace_from_star(f, star, n=1):
    """
    Trace the block matrix ``[a, b; c, d]`` over its last ``n`` wires.
    The fixed point of the column ``[b; d]`` is ``b >> star(d)``, so the
    result is ``a + (b >> star(d) >> c)`` with biproduct addition.

    >>> from discopy.matrix import Matrix
    >>> f = Matrix[bool].swap(2, 2)
    >>> assert trace_from_star(f, Matrix.repeat, 2) == Matrix[bool].id(2)
    """
    assert_isinstance(f, BiproductCategory)

    def solve(g):
        C, A, X = g.ar, g.dom[:-n], g.cod
        b = C.id(A) @ C.noise(X) >> g
        d = C.noise(A) @ C.id(X) >> g
        return b >> star(d)

    return trace_from_fix(f, solve, n)
