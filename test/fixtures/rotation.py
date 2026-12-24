"""Finite interpretations of the rotation laws, shared by both sides."""

import numpy as np
from hypothesis import strategies as st

from discopy import tensor
from discopy.quantum import circuit
from discopy.utils import factory_name


def interleaved(ty):
    """From classical, quantum, reversed conjugate to one axis per wire."""
    n = sum(not wire.is_quantum for wire in ty.inside)
    i, j = 0, n
    axes = []
    for wire in ty.inside:
        if wire.is_quantum:
            axes.extend((j, 2 * len(ty) - 1 - j))
            j += 1
        else:
            axes.append(i)
            i += 1
    return axes


class Interpretation(tensor.Functor):
    """Draw one tensor per free generator. A map wires its rotations."""

    def __init__(self, category, seed, mixed=False):
        self.rng = np.random.default_rng(seed)
        self.samples, self.mixed = {}, mixed

        def dimension(x):
            if category is not circuit.Circuit:
                return 2
            wire, = x.inside
            return wire.dim ** (2 if mixed and wire.is_quantum else 1)

        super().__init__(dimension, {}, dom=category, dtype=complex)

    def sample(self, box):
        boundary = (box.dom @ box.cod).inside
        size = tuple(getattr(w, "dim", 2) for w in boundary)
        array = self.rng.random(size)
        if self.dom is not circuit.Circuit or any(
                w.is_quantum for w in boundary):
            array = array + 1j * self.rng.random(size)
        if not self.mixed:
            return array
        # One Kraus operator per classical input/output pair. Only quantum
        # legs double, with ket and bra adjacent on each wire.
        axis = slice(None)
        ket = tuple(i for w in boundary for i in (
            (axis, None) if w.is_quantum else (axis, )))
        bra = tuple(i for w in boundary for i in (
            (None, axis) if w.is_quantum else (axis, )))
        return array[ket] * array.conj()[bra]

    def __call__(self, box):
        if not isinstance(box, self.dom.Box):
            return super().__call__(box)
        if box.is_dagger:
            return self(box.dagger()).dagger()
        dom, cod = self(box.dom), self(box.cod)
        if isinstance(box, circuit.Circuit.Wait):
            return self.cod.id(dom)
        if isinstance(box, circuit.Circuit.Feedback):
            return self.contract(box.arg.to_map()).trace(
                len(box.mem), left=box.left)
        if isinstance(box, circuit.Circuit.Feedforward):
            return self(box.dagger()).dagger()
        if isinstance(box, self.dom.Wait) or type(box) is self.dom.Box and (
                box.array is None or self.mixed and box.is_mixed):
            if box not in self.samples:
                self.samples[box] = self.sample(box)
            array = self.samples[box]
        elif self.dom is circuit.Circuit:
            array = box.eval(mixed=self.mixed).array
            if self.mixed:
                a, b = interleaved(box.dom), interleaved(box.cod)
                array = array.transpose(a + [len(a) + i for i in b])
        else:
            array = box.truncation(
                list(dom.inside), list(cod.inside)).eval().array
        return self.cod(array, dom, cod)

    def evaluate(self, term):
        return self.contract(term.to_map()).round(6)


def interpreted(law, equation, data=None):
    if law.name not in ("cap_sliding", "cup_sliding", "right_rotating"):
        return equation
    category = law.category
    if category is not circuit.Circuit and factory_name(category) != (
            "photonic.core.diagram.Diagram"):
        return equation
    seed = 0 if data is None else data.draw(st.integers(0, 2 ** 32 - 1))
    mixed = category is circuit.Circuit and any(
        t.is_mixed for t in equation.terms)
    return equation.modulo(Interpretation(category, seed, mixed).evaluate)
