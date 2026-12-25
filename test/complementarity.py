from pytest import mark

from discopy.complementarity import ClassicalStructure
from discopy.tensor import Dim, Tensor


@mark.parametrize("n", [2, 3, 4, 5])
@mark.parametrize("phase", [1, 1j, .6 + .8j])
def test_cyclic_pair(n, phase):
    """
    The two structures of a cyclic group are complementary for every phase,
    and strongly complementary only when the scalar is self-adjoint.
    """
    Z = ClassicalStructure.basis(n)
    X = ClassicalStructure.cyclic(n, phase)
    assert Z.is_classical() and X.is_classical()
    assert Z.is_complementary(X) and X.is_complementary(Z)
    assert Z.is_strongly_complementary(X) == (phase == 1)

    identity = Tensor[complex].id(Dim(n, n))
    cnot, scalar = Z.cnot(X), Z.scalar(X)
    assert (Z.dim() @ (cnot >> cnot.dagger())).is_close(identity)
    # The corrected Theorem 5.20: the bialgebra laws without self-adjointness.
    swap = Tensor[complex].swap(Dim(n), Dim(n))
    assert (scalar @ scalar @ scalar @ (
        cnot >> Z.reversed_cnot(X) >> cnot)).is_close(
            swap >> Z.twist(X) @ Tensor[complex].id(Dim(n)))
    # CNOT applied twice is the identity only when g = -g and the phase is 1.
    assert (Z.dim() @ (cnot >> cnot)).is_close(identity) == (
        n == 2 and phase == 1)
