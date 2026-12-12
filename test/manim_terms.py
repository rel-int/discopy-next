import pytest

from discopy.monoidal import Box, Interchange, Ty


def test_code_of_a_script_reads_back():
    """ The code a script prints makes the scene it evaluates to: the same
    mobject data at every sampled time, through a laxator and a layer. """
    pytest.importorskip("manim")
    from fixtures.manim import assert_same_frames, sample
    X = Ty("X")
    e, s = Box("e", X, Ty()), Box("s", Ty(), X @ X @ X)
    m = Box("m", X @ X, X)
    script = Interchange(e, s, left=True).whisker(left=m).to_script()
    scope = {}
    exec(str(script), scope)
    times = (0, .1, .3, .8, 1.5, 2)
    assert_same_frames(
        sample(scope["RewriteScene"](), times),
        sample(script.to_manim(), times))
