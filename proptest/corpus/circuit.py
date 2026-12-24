"""Circuit strings that did not read back in #1072 S1-13."""

from discopy.quantum.circuit import Circuit, Digit, Qudit, Ty, qubit
from discopy.quantum.gates import (
    CRz, Controlled, Discard, MixedState, QuantumGate, Ry, S, scalar, sqrt)

u = QuantumGate("U", qubit, qubit, [1, 0, 0, 1j])

CORPUS = {Circuit: {"str_transparency": {
    "controlled custom gate": lambda: {"term": Controlled(u)},
    "controlled adjoint": lambda: {"term": Controlled(S.dagger())},
    "controlled rotation": lambda: {"term": Controlled(Ry(.5))},
    "controlled controlled rotation": lambda: {"term": Controlled(CRz(.5))},
    "two controls on a custom gate": lambda: {"term": Controlled(Controlled(u))},
    "control across an idle wire": lambda: {"term": Controlled(u, 2)},
    "mixed scalar": lambda: {"term": scalar(.5, is_mixed=True)},
    "adjoint imaginary root": lambda: {"term": sqrt(-1).dagger()},
    "qutrit discard": lambda: {"term": Discard(Ty(Qudit(3)))},
    "four-valued mixed state": lambda: {"term": MixedState(Ty(Digit(4)))},
}}}
