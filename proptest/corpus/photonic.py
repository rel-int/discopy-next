"""Photonic representation round trips from #1072 S1-14 and #1554."""

from discopy.photonic import channel, qubits
from discopy.photonic.core import control, diagram, zw

CORPUS = {
    diagram.Diagram: {"repr_transparency": {
        f"delayed {type(box).__name__}": lambda box=box: {"term": box.delay()}
        for box in (zw.W(2), zw.Create(1), zw.Select(1), zw.Endo(2),
                    zw.Add(2), zw.Multiply(), zw.Divide(), control.Mod2())
    }},
    channel.Diagram: {"repr_transparency": {
        "daggered imaginary qubit scalar": lambda: {
            "term": qubits.Scalar(.5j).dagger()},
    }},
}
