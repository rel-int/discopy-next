from discopy.monoidal import Box, Diagram, Ty
from discopy.text import TEXT, Text


def test_tensor_preserves_unit_and_whiskering():
    F = TEXT(Diagram)
    unit = F(Diagram.id(Ty()))
    assert unit.whisker() == unit @ unit == unit
    X, Y, Z = map(Ty, "XYZ")
    f, g = Box("f", X, Y), Box("g", Z, X)
    for left, right in [(f @ X, g), (f, X @ g), (X @ f @ Y, Z @ g @ X)]:
        assert F(left) @ F(right) == F(left @ right)


def test_Text_declares_interchanging_broken():
    X, Y, Z = map(Ty, "XYZ")
    f, g, h = Box("f", X, Y), Box("g", Y, Z), Box("h", Z, X)
    F = TEXT(Diagram)
    left = (F(f) @ F(g)) >> (F(g) @ F(h))
    assert left != (F(f) >> F(g)) @ (F(g) >> F(h))
    assert Text[Diagram].interchanging.broken
