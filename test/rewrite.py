import numpy as np
import pytest

from discopy.drawing import spiral


def test_foliation_of_planar_matches():
    """ Folding the interchangers that reach a planar match keeps its steps
    and its boundary, each layer composes with the next, and it is shorter:
    steps that rewrite other layers happen at once. """
    lengths = {2: [(16, 12)], 3: [(43, 26), (28, 20), (51, 31)]}
    for n_cups, expected in lengths.items():
        diagram = spiral(n_cups)
        cap = diagram.boxes[1]
        found = []
        for match in diagram.to_map().match((cap @ cap).to_map()):
            rewrite = diagram.interchanges_to(match.substitute(cap @ cap))
            folded = rewrite.foliation()
            assert (folded.dom, folded.cod) == (rewrite.dom, rewrite.cod)
            assert all(layer.cod == then.dom for layer, then
                       in zip(folded.inside, folded.inside[1:]))
            assert sorted(map(str, (
                step for layer in folded.inside for step in layer.steps)))\
                == sorted(map(str, (
                    step for layer in rewrite.inside for step in layer.steps)))
            found.append((len(rewrite.inside), len(folded.inside)))
        assert found == expected


def test_dict_functor_into_drawing_draws_bubbles():
    from discopy.drawing import Drawing
    from discopy.monoidal import Box, Functor, Ty
    X = Ty("X")
    f = Box("f", X, X)
    F = Functor(ob_map={X: X.to_drawing()}, ar_map={f: f.to_drawing()},
                cod=Drawing)
    assert F(f.bubble()) == f.bubble().to_drawing()



def test_to_manim_moves_one_drawing_in_place():
    """ Each frame of the animation is the drawing of the rewrite at its
    time, on the canvas of its frames, not two overlaid: the parts of the
    frame before are emptied, and the mobject keeps where it was put. """
    manim = pytest.importorskip("manim")
    from discopy.monoidal import Box, Interchange, Ty
    X = Ty("X")
    f, g = Box("f", X, X), Box("g", X, X)
    rewrite = Interchange(f, g)
    animation, = rewrite.to_manim().animations
    mobject = animation.mobject
    mobject.scale(.5).to_corner(manim.UL)
    height, centre = mobject.height, mobject.get_center()
    stretch, params = rewrite.canvas(rewrite.frames(8), smooth_wires=True)
    move, = rewrite.moves()

    def points(mob):
        return [part.points for part in mob.family_members_with_points()]

    def expected(t):
        drawing = move(t)
        return points(drawing.stretch(stretch - drawing.height).to_manim(
            **params).match_height(mobject).move_to(mobject))

    animation.begin()
    parts = mobject.family_members_with_points()
    for t in (0, .5, 1):
        animation.interpolate(t)
        actual = points(mobject)
        assert len(actual) == len(expected(t))
        assert all(np.allclose(a, b) for a, b in zip(actual, expected(t)))
    assert all(len(part.points) == 0 for part in parts)
    assert np.isclose(mobject.height, height)
    assert np.allclose(mobject.get_center(), centre)
