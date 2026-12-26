"""
Complementarity: how two classical structures on one system interact.

A classical structure is a commutative special dagger Frobenius algebra, e.g.
the copying of an orthonormal basis. This module takes two of them on the same
dimension and checks whether they are complementary (they satisfy the Hopf
law) or strongly complementary (they also form a scaled bialgebra), and builds
the CNOT gates they define.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    ClassicalStructure

Example
-------
The computational basis of a qubit and the basis of its Hadamard transform:

>>> Z, X = ClassicalStructure.basis(2), ClassicalStructure.cyclic(2)
>>> assert Z.is_classical() and X.is_classical()
>>> assert Z.is_complementary(X) and Z.is_strongly_complementary(X)
>>> assert not Z.is_complementary(Z)

Their CNOT is unitary up to the dimension, and three of them swap two wires:

>>> swap = Tensor[complex].swap(Dim(2), Dim(2))
>>> identity = Tensor[complex].id(Dim(2, 2))
>>> cnot, scalar = Z.cnot(X), Z.scalar(X)
>>> assert (Z.dim() @ (cnot >> cnot)).is_close(identity)
>>> assert (scalar @ scalar @ scalar @ (
...     cnot >> Z.reversed_cnot(X) >> cnot)).is_close(swap)

On a qutrit the two CNOTs no longer cancel, since the two structures turn a
wire back with a sign flip :math:`g \\mapsto -g` between them. The second CNOT
is then the dagger of the first, and the middle one of the three carries the
antipode, which also remains on one of the swapped wires:

>>> Z, X = ClassicalStructure.basis(3), ClassicalStructure.cyclic(3)
>>> assert Z.is_strongly_complementary(X) and Z.is_complementary(X)
>>> identity = Tensor[complex].id(Dim(3, 3))
>>> cnot, scalar = Z.cnot(X), Z.scalar(X)
>>> assert not (Z.dim() @ (cnot >> cnot)).is_close(identity)
>>> assert (Z.dim() @ (cnot >> cnot.dagger())).is_close(identity)
>>> three = scalar @ scalar @ scalar @ (cnot >> Z.reversed_cnot(X) >> cnot)
>>> swap = Tensor[complex].swap(Dim(3), Dim(3))
>>> assert not three.is_close(swap)
>>> assert three.is_close(swap >> Z.twist(X) @ Tensor[complex].id(Dim(3)))

A phase on the second basis keeps complementarity and loses the self-adjoint
scalar that strong complementarity asks for:

>>> Z, Y = ClassicalStructure.basis(2), ClassicalStructure.cyclic(2, phase=1j)
>>> assert Y.is_classical() and Z.is_complementary(Y)
>>> assert not Z.is_strongly_complementary(Y)

Lecture notes
-------------

This module implements complementarity (Definition 5.11), strong
complementarity (Definition 5.13) and the CNOT of equation (5.11) of Chapter 5
of :cite:t:`HeunenVicary13`, for tensors.

The Lean statements are about dagger symmetric monoidal categories, not about
this code, and no person has checked them against the notes. They are proved
in Lean that is not public yet. They do not verify this Python code.

Proved in Lean:

* Complementarity does not depend on the order of the two structures, and
  neither does strong complementarity, ``complementary_symmetric`` and
  ``strongly_complementary_symmetric``.
* A strongly complementary pair is complementary (Proposition 5.17) once its
  scalar and its dimension are invertible, ``lemma_5_15`` and
  ``proposition_5_17``. Without the hypothesis on the dimension this is false,
  even with enough copyable states, ``lemma_5_15_and_5_17_fail``.
* A pair is complementary exactly when its CNOT followed by its dagger is the
  identity up to the dimension, ``proposition_5_19``.
* For a strongly complementary and complementary pair with an invertible
  scalar, three CNOTs swap two wires up to the antipode, ``theorem_5_20``.
  Conversely, for a complementary pair with an invertible scalar, that
  equation and a self-adjoint scalar give strong complementarity,
  ``theorem_5_20_converse``.

The notes' Proposition 5.19 and Theorem 5.20 draw no antipode. Read with
identity wires, they fail on a qutrit, ``printed_cnots_fail``, as the examples
above do.
Proposition 5.19 holds as printed when both structures have the same cup,
``proposition_5_19_same_cup``. The authors' 2019 version of the notes already
states both with the correction (Proposition 6.7 and Theorem 6.35).

Lemma 5.16 fails as printed too: its antipode carries the factor ``dim A``
and does not preserve the unit, ``lemma_5_16_printed_fails``. The 2019
version claims none of Lemma 5.15, Lemma 5.16 and Proposition 5.17: it asks
strongly complementary structures to be complementary (Definition 6.28).

The statements, in the namespaces ``Cqm.Chapter5.Statements`` and
``Cqm.Chapter5.Matrices``. ``ClassicalOn X`` is a classical structure on ``X``
with comultiplication ``d``, counit ``e``, multiplication ``m``, unit ``u``
and ``dim``; ``scalar A B`` is ``B.u ≫ A.e``; ``twist`` is
:meth:`ClassicalStructure.twist` and ``smul`` multiplies by a scalar. In each,
``A B : ClassicalOn X`` for ``X`` in a dagger symmetric monoidal category
``C``.

.. code-block:: lean4

   theorem complementary_symmetric :
       Complementary A B ↔ Complementary B A

   theorem strongly_complementary_symmetric (h : StronglyComplementary A B) :
       StronglyComplementary B A

   theorem definition_5_11 :
       Complementary A B ↔
         smul (dim A) (A.d ≫ X ◁ twist A B ≫ B.m) = A.e ≫ B.u

   theorem definition_5_13 :
       StronglyComplementary A B ↔
         (B.m ≫ A.d = smul (scalar A B)
             ((A.d ⊗ₘ A.d) ≫ tensorμ X X X X ≫ (B.m ⊗ₘ B.m)) ∧
           smul (scalar A B) (B.m ≫ A.e) =
             (A.e ⊗ₘ A.e) ≫ (λ_ (𝟙_ C)).hom ∧
           smul (scalar A B) (B.u ≫ A.d) =
             (λ_ (𝟙_ C)).inv ≫ (B.u ⊗ₘ B.u)) ∧
         dagger (scalar A B) = scalar A B

   theorem lemma_5_15 (h : StronglyComplementary A B) [IsIso (scalar A B)] :
       [capWith B A.u = A.e, IsIso (dim A),
         dim A = scalar A B ≫ scalar A B].TFAE

   theorem proposition_5_17 (h : StronglyComplementary A B)
       [IsIso (scalar A B)] (integral : capWith B A.u = A.e) :
       Complementary A B

   theorem proposition_5_19 :
       Complementary A B ↔
         smul (dim A) (cnot A B ≫ dagger (cnot A B)) = 𝟙 (X ⊗ X)

   theorem proposition_5_19_same_cup (cups : A.cup = B.cup) :
       Complementary A B ↔
         smul (dim A) (cnot A B ≫ cnot A B) = 𝟙 (X ⊗ X)

   theorem theorem_5_20 (h : StronglyComplementary A B)
       (c : Complementary A B) [IsIso (scalar A B)] :
       smul (scalar A B ≫ scalar A B ≫ scalar A B)
           (cnot A B ≫ cnotRev A B ≫ cnot A B) =
         (β_ X X).hom ≫ twist A B ▷ X

   theorem theorem_5_20_converse (c : Complementary A B)
       [IsIso (scalar A B)]
       (eq : smul (scalar A B ≫ scalar A B ≫ scalar A B)
           (cnot A B ≫ cnotRev A B ≫ cnot A B) =
         (β_ X X).hom ≫ twist A B ▷ X)
       (real : dagger (scalar A B) = scalar A B) :
       StronglyComplementary A B

``Z₃`` and ``X₃`` are the two structures of the integers modulo 3 on finite
matrices over ``ℂ``, ``Qubit.Z`` and ``Qubit.X`` those of the integers modulo
2, and ``W`` and ``V`` a pair of matrices over ``F₂ × F₂`` with the involution
that swaps the factors:

.. code-block:: lean4

   theorem printed_cnots_fail :
       smul (dim Z₃) (cnot Z₃ X₃ ≫ cnot Z₃ X₃) ≠ 𝟙 _ ∧
         smul (scalar Z₃ X₃ ≫ scalar Z₃ X₃ ≫ scalar Z₃ X₃)
           (cnot Z₃ X₃ ≫ cnotPlain Z₃ X₃ ≫ cnot Z₃ X₃) ≠ (β_ _ _).hom

   theorem lemma_5_16_printed_fails :
       StronglyComplementary Qubit.Z Qubit.X ∧
         IsIso (scalar Qubit.Z Qubit.X) ∧
         EnoughCopyable Qubit.Z ∧ EnoughCopyable Qubit.X ∧
         Qubit.X.u ≫ antipode Qubit.Z Qubit.X ≠ Qubit.X.u

   theorem lemma_5_15_and_5_17_fail :
       StronglyComplementary W V ∧ scalar W V = 𝟙 _ ∧ EnoughCopyable W ∧
         EnoughCopyable V ∧ dim W ≠ scalar W V ≫ scalar W V ∧
         ¬ Complementary W V

Only tested, by the examples above: that this module computes these notions.
Not proved: that every classical structure on a finite-dimensional Hilbert
space is the copying of an orthonormal basis (Theorem 4.18), and so not the
classification of strongly complementary pairs (Theorem 5.18). Lean has one
direction of it, without the group's order: under the hypotheses of
``proposition_5_17``, the copyable states form an abelian group under (5.9).
"""

from __future__ import annotations

from dataclasses import dataclass

from discopy.tensor import Dim, Tensor


@dataclass(frozen=True)
class ClassicalStructure:
    """
    A classical structure on a tensor dimension, given by its comonoid; its
    monoid is the dagger.

    Parameters:
        copy : The comultiplication ``A -> A @ A``.
        delete : The counit ``A -> Dim(1)``.

    Example
    -------
    >>> Z = ClassicalStructure.basis(2)
    >>> assert Z.merge == Z.copy.dagger() and Z.unit == Z.delete.dagger()
    >>> assert (Z.cup >> Z.cap) == Z.dim()
    """
    copy: Tensor
    delete: Tensor

    @classmethod
    def basis(cls, n: int) -> ClassicalStructure:
        """
        The structure that copies the computational basis of dimension ``n``.

        >>> assert ClassicalStructure.basis(3).is_classical()
        """
        copy = [[[int(i == j == k) for k in range(n)]
                 for j in range(n)] for i in range(n)]
        return cls(Tensor[complex](copy, Dim(n), Dim(n, n)),
                   Tensor[complex]([1] * n, Dim(n), Dim(1)))

    @classmethod
    def cyclic(cls, n: int, phase: complex = 1) -> ClassicalStructure:
        """
        The structure whose monoid is the group algebra of the integers modulo
        ``n``, ``|i> @ |j> -> phase * |i + j> / sqrt(n)``, with the unit
        ``sqrt(n) * |0> / phase``. It copies the vectors of the Fourier basis,
        each multiplied by ``phase.conjugate()``.

        Parameters:
            n : The order of the group.
            phase : A complex number of modulus one.

        >>> assert ClassicalStructure.cyclic(3, phase=1j).is_classical()
        """
        merge = [[[phase / n ** .5 * ((i + j) % n == k) for k in range(n)]
                  for j in range(n)] for i in range(n)]
        unit = [n ** .5 / phase * (k == 0) for k in range(n)]
        return cls(Tensor[complex](merge, Dim(n, n), Dim(n)).dagger(),
                   Tensor[complex](unit, Dim(1), Dim(n)).dagger())

    @property
    def id(self) -> Tensor:
        """ The identity of the system. """
        return type(self.copy).id(self.copy.dom)

    @property
    def merge(self) -> Tensor:
        """ The multiplication ``A @ A -> A``. """
        return self.copy.dagger()

    @property
    def unit(self) -> Tensor:
        """ The unit ``Dim(1) -> A``. """
        return self.delete.dagger()

    @property
    def cup(self) -> Tensor:
        """ The state ``Dim(1) -> A @ A`` of the self-duality. """
        return self.unit >> self.copy

    @property
    def cap(self) -> Tensor:
        """ The effect ``A @ A -> Dim(1)`` of the self-duality. """
        return self.merge >> self.delete

    def is_classical(self) -> bool:
        """
        Whether the data is a commutative special dagger Frobenius algebra.

        >>> Z = ClassicalStructure.basis(2)
        >>> doubled = Tensor[complex]([2, 2], Dim(2), Dim(1))
        >>> assert not ClassicalStructure(Z.copy, doubled).is_classical()
        """
        swap = type(self.copy).swap(self.copy.dom, self.copy.dom)
        copy, merge, x = self.copy, self.merge, self.id
        return all(f.is_close(g) for f, g in [
            (swap >> merge, merge),
            (merge @ x >> merge, x @ merge >> merge),
            (self.unit @ x >> merge, x),
            (copy @ x >> x @ merge, merge >> copy),
            (copy >> merge, x)])

    def dim(self) -> Tensor:
        """
        The dimension of the system, as a scalar.

        >>> assert ClassicalStructure.cyclic(3).dim().is_close(
        ...     Tensor[complex](3, Dim(1), Dim(1)))
        """
        return self.unit >> self.delete

    def twist(self, other: ClassicalStructure) -> Tensor:
        """
        The wire bent by the cup of ``other`` and back by the cap of ``self``:
        the antipode of equation (5.7) without its factor :meth:`dim`.

        >>> Z, X = ClassicalStructure.basis(3), ClassicalStructure.cyclic(3)
        >>> assert Z.twist(Z).is_close(Z.id)
        >>> negation = Tensor[complex](
        ...     [[1, 0, 0], [0, 0, 1], [0, 1, 0]], Dim(3), Dim(3))
        >>> assert Z.twist(X).is_close(negation)
        """
        return self.id @ other.cup >> self.cap @ self.id

    def is_complementary(self, other: ClassicalStructure) -> bool:
        """
        Whether the comonoid of ``self`` and the monoid of ``other`` satisfy
        the Hopf law with antipode ``dim @ twist``, Definition 5.11.

        >>> Z, X = ClassicalStructure.basis(4), ClassicalStructure.cyclic(4)
        >>> assert Z.is_complementary(X) and X.is_complementary(Z)
        """
        antipode = self.dim() @ self.twist(other)
        constant = self.delete >> other.unit
        return all(
            (self.copy >> side >> other.merge).is_close(constant)
            for side in (self.id @ antipode, antipode @ self.id))

    def scalar(self, other: ClassicalStructure) -> Tensor:
        """
        The unit of ``other`` followed by the counit of ``self``.

        >>> Z, X = ClassicalStructure.basis(4), ClassicalStructure.cyclic(4)
        >>> assert Z.scalar(X).is_close(Tensor[complex](2, Dim(1), Dim(1)))
        """
        return other.unit >> self.delete

    def is_strongly_complementary(self, other: ClassicalStructure) -> bool:
        """
        Whether the comonoid of ``self`` and the monoid of ``other`` form a
        scaled bialgebra, the four equations (5.8) of Definition 5.13.

        >>> Z, X = ClassicalStructure.basis(2), ClassicalStructure.cyclic(2)
        >>> assert X.is_strongly_complementary(Z)
        """
        x, z = self.id, self.scalar(other)
        swap = type(self.copy).swap(self.copy.dom, self.copy.dom)
        copy, delete = self.copy, self.delete
        merge, unit = other.merge, other.unit
        return all(f.is_close(g) for f, g in [
            (merge >> copy, z @ (
                copy @ copy >> x @ swap @ x >> merge @ merge)),
            (z @ (merge >> delete), delete @ delete),
            (z @ (unit >> copy), unit @ unit),
            (z, z.dagger())])

    def cnot(self, other: ClassicalStructure) -> Tensor:
        """
        Equation (5.11): ``self`` copies the control, the left wire, and
        ``other`` merges the copy into the target.

        >>> Z, X = ClassicalStructure.basis(2), ClassicalStructure.cyclic(2)
        >>> gate = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]]
        >>> assert (Z.scalar(X) @ Z.cnot(X)).is_close(
        ...     Tensor[complex](gate, Dim(2, 2), Dim(2, 2)))
        """
        return self.copy @ self.id >> self.id @ other.merge

    def reversed_cnot(self, other: ClassicalStructure) -> Tensor:
        """
        The CNOT with the right wire as control, the antipode applied to the
        copy before it is merged into the left wire.

        >>> Z, X = ClassicalStructure.basis(2), ClassicalStructure.cyclic(2)
        >>> swap = Tensor[complex].swap(Dim(2), Dim(2))
        >>> assert Z.reversed_cnot(X).is_close(swap >> Z.cnot(X) >> swap)
        """
        return self.id @ self.copy >> (
            self.id @ self.twist(other) >> other.merge) @ self.id
