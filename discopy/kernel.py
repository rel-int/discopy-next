"""
`Dagger kernels <https://ncatlab.org/nlab/show/dagger-kernel+category>`_ of
matrices.

Summary
-------

.. admonition:: Functions

    .. autosummary::
        :template: function.rst
        :nosignatures:
        :toctree:

        dagger_kernel

Lecture notes
-------------

A dagger kernel of ``f: A -> B`` is an isometry ``k: K -> A`` with
``k >> f == 0`` through which every ``x`` with ``x >> f == 0`` factors, see
Definition 2.23 of :cite:t:`HeunenVicary13`, which writes ``k ∘ f = 0`` for
``f ∘ k = 0``. This module computes them in the two dagger categories of
:class:`~discopy.matrix.Matrix` where the notes need them: booleans, i.e.
finite sets and relations, and floating point, i.e. finite-dimensional
Hilbert spaces.

The Lean statements are about every dagger category with zero maps, and no
person has checked them against the notes. They live in the private repository
``rel-int/wiki``. They do not verify this Python code.

Proved in Lean:

* Dagger kernels are unique up to a unique unitary, `unique`_. So the basis
  of a floating point kernel is a choice, only its span is not.
* Lemma 2.24: a dagger kernel of an isometry is zero, `lemma_2_24`_.
* Lemma 2.25: with all dagger kernels, ``f >> f.dagger() == 0`` implies
  ``f == 0``, `lemma_2_25`_.

Only tested: that :func:`dagger_kernel` satisfies Definition 2.23, up to
rounding for floating point.

Not proved: that relations and finite-dimensional Hilbert spaces have all
dagger kernels.

Integer matrices have no dagger kernels in general, e.g. the maps annihilated
by ``(1, -1)`` are the multiples of ``(1, 1)``, which has no integer multiple
of norm one.

>>> dagger_kernel(Matrix[int]([1, -1], 2, 1))
Traceback (most recent call last):
...
TypeError: Matrix[int] has no dagger kernels, cast to bool, float or complex.

.. _unique:
    https://github.com/rel-int/wiki/blob/
    81d263cfdacb992cf3d6a76b178cbe113a18116a/content/giovanni/cqm/Cqm/Chapter2.lean
    #L495

.. _lemma_2_24:
    https://github.com/rel-int/wiki/blob/
    81d263cfdacb992cf3d6a76b178cbe113a18116a/content/giovanni/cqm/Cqm/Statements/Chapter2.lean
    #L117

.. _lemma_2_25:
    https://github.com/rel-int/wiki/blob/
    81d263cfdacb992cf3d6a76b178cbe113a18116a/content/giovanni/cqm/Cqm/Statements/Chapter2.lean
    #L122
"""
from __future__ import annotations

import numpy as np

from discopy import messages
from discopy.matrix import Matrix, is_field


def dagger_kernel(f: Matrix) -> Matrix:
    """
    The dagger kernel of a boolean, floating point or complex matrix.

    For booleans it is the inclusion of the elements related to nothing. For
    floating point its rows are an orthonormal basis of the vectors that ``f``
    sends to zero, where a singular value below rounding error counts as zero.

    Parameters:
        f : The matrix.

    Returns:
        A matrix ``k`` with ``k.cod == f.dom``, ``k >> k.dagger()`` the
        identity and ``k >> f`` zero.

    Example
    -------
    A relation that relates its first element to something, and its second
    to nothing:

    >>> f = Matrix[bool]([1, 1, 0, 0], 2, 2)
    >>> dagger_kernel(f)
    Matrix[bool]([False, True], dom=Nat(1), cod=Nat(2))

    A column of ones over the complex numbers:

    >>> g = Matrix[complex]([1, 1], 2, 1)
    >>> k = dagger_kernel(g)
    >>> assert k.cod == g.dom and int(k.dom) == 1
    >>> assert np.allclose((k >> g).array, 0)
    >>> assert np.allclose((k >> k.dagger()).array, 1)
    """
    if f.dtype != bool and not is_field(f.dtype):
        raise TypeError(messages.NO_DAGGER_KERNEL.format(type(f).__name__))
    rows, columns = int(f.dom), int(f.cod)
    array = np.asarray(f.array).reshape(rows, columns)
    if f.dtype == bool:
        basis = np.eye(rows, dtype=bool)[~array.any(axis=1)]
    else:
        left, values, _ = np.linalg.svd(array)
        tolerance = max(rows, columns) * np.finfo(array.dtype).eps\
            * values.max(initial=0)
        basis = left[:, (values > tolerance).sum():].conj().T
    return type(f)(basis, len(basis), f.dom)
