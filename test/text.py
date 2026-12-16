from discopy.monoidal import Box, Diagram, Ty
from discopy.text import TEXT


def test_tensor_preserves_unit_and_whiskering():
    unit = TEXT(Diagram.id(Ty()))
    assert unit.whisker() == unit @ unit == unit
    X, Y, Z = map(Ty, "XYZ")
    f, g = Box("f", X, Y), Box("g", Z, X)
    for left, right in [(f @ X, g), (f, X @ g), (X @ f @ Y, Z @ g @ X)]:
        assert TEXT(left) @ TEXT(right) == TEXT(left @ right)
