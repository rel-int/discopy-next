from discopy import comarkov, mergenoise
from discopy.cocartesian import Box, Diagram, Equation, Merge, Noise, Swap, Ty

X, Y = map(Ty, "XY")


def test_share_composite():
    f = Box("f", X, X @ X) >> Box("g", X @ X, Y)
    separate, shared = f @ f >> Merge(Y), Merge(X) >> f
    assert not comarkov.Equation(separate, shared)
    assert separate.normal_form() == shared.normal_form() == shared
    assert Equation(separate, shared)
    noisy = Diagram.noise(X @ X) >> separate
    assert not mergenoise.Equation(noisy, Noise(Y))
    assert comarkov.Equation(noisy, Noise(Y))
    assert noisy.normal_form() == Noise(Y)


def test_share_complementary_inputs():
    f = Box("f", X @ X, Y)
    both = X @ Noise(X) @ Noise(X) @ X >> f @ f >> Merge(Y)
    assert both.normal_form() == f
    assert not Equation(f, Swap(X, X) >> f)
    assert not Equation(f @ f, f @ f >> Swap(Y, Y))
