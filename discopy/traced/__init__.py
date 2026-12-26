# -*- coding: utf-8 -*-

r"""
`Traced monoidal categories
<https://ncatlab.org/nlab/show/traced+monoidal+category>`_, one module per
monoidal level of :mod:`~discopy.feedback` with the identity as delay.
Feedback is the trace and wait is the identity.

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

The pairs in :mod:`~discopy.traced.cartesian`,
:mod:`~discopy.traced.cocartesian` and :mod:`~discopy.traced.biproduct`
are inverse under these hypotheses. The functions check the
category and boundaries, not the laws of a supplied operation. A supplied
``trace(f, n)`` closes the last ``n`` wires, defaulting to ``f.trace(n)``.
Partial operations give formulas only where defined: Python iteration can
diverge and the matrix resolvent requires an invertible :math:`1-d`.

Lecture notes
-------------

:cite:t:`HeunenVicary13` have no traced categories. Their trace (Definition
3.23) is that of an endomorphism of an object with a dual in a symmetric
monoidal category, see :mod:`~discopy.compact`. The trace of this package is
the abstract one, which needs no duals.

The statements below are proved in Lean that isn't public yet. They are about
every monoidal category ``C`` with the structure named, no person has checked
them against the notes, and they do not verify this Python code. Mathlib's
``ExactPairing R L`` is a duality of the notes, with unit
``η_ R L : 𝟙_ C ⟶ R ⊗ L`` and counit ``ε_ R L : L ⊗ R ⟶ 𝟙_ C``.

Proved in Lean: in a symmetric monoidal category with right duals, the trace
over any object made of a cap, a symmetry and a cup satisfies the axioms of a
right trace, ``canonicalTrace``, in Lean that is not merged. Nothing in Lean
shows it equal to the trace of Definition 3.23.

.. code-block:: lean4

    def canonicalTrace [SymmetricCategory C] [RightRigidCategory C] :
        RightTrace C

Only tested, on the examples below: that the trace of
:mod:`~discopy.traced.symmetric` satisfies the cyclic property and the trace
of a tensor (Lemmas 3.26 and 3.27 (a)).

>>> from discopy.traced.symmetric import Ty, Box, Equation
>>> X, Y = map(Ty, "XY")
>>> f, g = Box("f", X, Y), Box("g", Y, X)
>>> h, k = Box("h", X, X), Box("k", Y, Y)
>>> assert Equation((f >> g).trace(), (g >> f).trace())
>>> assert Equation((h @ k).trace(2), h.trace() @ k.trace())

.. autosummary::
    :template: module.rst
    :toctree: ../_api

    monoidal
    spacial
    balanced
    symmetric
    copydiscard
    comarkov
    cartesian
    cocartesian
    biproduct
    closed
"""

from discopy.traced import (  # noqa: F401
    monoidal, spacial, balanced, symmetric, copydiscard, comarkov,
    cartesian, cocartesian, biproduct, closed)
