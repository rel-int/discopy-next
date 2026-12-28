"""
The corpus of :class:`discopy.lambek.categorial.Diagram`, aimed at what its
strategy draws rarely: a currying, whose drawing opens a bubble with a wire
map and no drawing flags of its own.
"""

from discopy.lambek.categorial import Box, Diagram, Ty

a = Ty("a")
curry = Box("f", a @ a, a).curry()

CORPUS = {Diagram: {
    "drawing_dagger_involution": {
        "a currying, its bubble drawn with a wire map": lambda: {"f": curry},
    },
}}
