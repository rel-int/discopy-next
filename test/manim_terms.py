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


def test_code_imports_no_name_it_binds():
    """ A name the script binds is not imported, even when a module of
    DisCoPy that is loaded defines it, e.g. discopy.drawing.picture.canvas,
    so that its code does not depend on what else was imported. """
    from discopy.drawing import picture
    from discopy.manim import Script, Term
    assert callable(picture.canvas)
    script = Script(Term.name("canvas").animate, (("canvas", Term.value(1)), ))
    assert "picture" not in str(script)
