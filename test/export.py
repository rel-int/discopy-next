from discopy.export import TEXT
from discopy.monoidal import Box, Diagram, Layer, Ty

X, Y, Z = map(Ty, "XYZ")
f, g = Box("f", X, Y), Box("g", Z, X)


def test_tensor_whiskers_layers():
    "The tensor of printed arrows is that of diagrams."
    for left, right in [(f @ X, g), (f, X @ g), (X @ f @ Y, Z @ g @ X)]:
        assert TEXT(left) @ TEXT(right) == TEXT(left @ right)


def test_layer_is_a_generator():
    "A layer of two boxes prints as one layer."
    assert str(Diagram((Layer(f, g), ), X @ Z, Y @ X)) == "f @ g"
