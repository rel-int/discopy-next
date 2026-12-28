"""
The corpus of :mod:`discopy.photonic`: a functor that splits a wire, on
which a phased spider is no spider, see rel-int/discopy-next#1267.
"""

from discopy.photonic.core.diagram import Bit, Functor
from discopy.photonic.core.zx import X, Z

CORPUS = {Functor: {
    "preserves_trace_left": {
        "a phased spider on a wire split in two": lambda: {
            "functor": Functor({Bit(1): Bit(2)}, {}),
            "f": X(2, 1) >> Z(1, 2, .25), "mem": Bit(1),
            "Γ": Bit(1), "Δ": Bit(1)},
    },
}}
