import numpy as np
import pytest
from pytest import raises

from discopy.drawing import spiral


def test_inequation_labels():
    from discopy.monoidal import Box, Diagram, Ty
    from discopy.utils import dumps, loads
    f, g, h = (Box(name, Ty(), Ty()) for name in "fgh")
    chain = Diagram.Inequation(f, g, h, symbols=("<=", "~"))
    assert chain[-1].symbols == ("~", )
    backwards = loads(dumps(chain.dagger()))
    assert backwards.symbols == ("~", ">=")
    assert backwards.dagger() == chain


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


def test_eckmann_hilton_as_a_4_cell():
    """ The two interchangers of two scalars are 3-cells with the same
    boundary, and a 4-cell between them is a rewrite of rewrites, which
    composes, whiskers by cells of every lower dimension and tensors with
    the boundaries the 3-cells and the diagrams give. """
    from discopy.monoidal import Box, Interchanging, Ty
    from discopy.rewrite import Rewrite, Step
    X = Ty("X")
    s0, s1, f = Box("s0", Ty(), Ty()), Box("s1", Ty(), Ty()), Box("f", X, X)
    left, right = Interchanging(s0, s1, left=True), Interchanging(s0, s1)
    back = Interchanging(s1, s0, left=True)
    eh = Step("eh", left, right)
    assert type(eh).ar is Rewrite[type(left).ar] and eh.dom.dom == s0 >> s1
    assert Rewrite[type(left).ar].id(left) >> eh == eh
    assert (eh >> eh.dagger()).cod == left

    below, above = eh.whisker(right=back), eh.whisker(left=back)
    assert (below.dom, below.cod) == (left >> back, right >> back)
    assert (above.dom, above.cod) == (back >> left, back >> right)
    whiskered = f @ eh @ X
    assert whiskered.dom.dom == (f @ (s0 >> s1)) @ X
    assert whiskered.cod == f @ right @ X
    assert whiskered.dagger() == f @ eh.dagger() @ X
    assert eh.whisker(left=X, right=X) == X @ eh @ X
    assert (left @ eh).dom == left @ eh.dom
    assert (left @ eh).cod == left @ eh.cod
    assert (left @ eh).inside[0].context == left @ eh.inside[0].context
    with raises(TypeError):
        left.whisker(left=eh)
    assert eh.bubble().cod == right.bubble()

    long = Step("long", left, left >> left.dagger() >> left)
    both, = (eh @ long).inside
    assert len(both.steps) == 2
    assert (eh @ long).cod == right @ (left >> left.dagger() >> left)
    assert len((eh @ long).cod.inside) == 3


def test_a_5_cell_from_the_same_code():
    from discopy.monoidal import Box, Interchanging, Ty
    from discopy.rewrite import Rewrite, Step
    X = Ty("X")
    s0, s1 = Box("s0", Ty(), Ty()), Box("s1", Ty(), Ty())
    eh = Step("eh", Interchanging(s0, s1, left=True), Interchanging(s0, s1))
    loop = eh >> eh.dagger() >> eh
    up = Step("up", eh, loop)
    assert isinstance(up, Rewrite[type(eh).ar])
    whiskered = X @ up.whisker(right=eh.dagger())
    assert whiskered.cod == X @ (loop >> eh.dagger())
    assert (up @ up).dom == eh @ eh and (up @ up).cod == loop @ loop
    assert whiskered.dagger().dagger() == whiskered


def test_dict_functor_into_drawing_draws_bubbles():
    from discopy.drawing import Drawing
    from discopy.monoidal import Box, Functor, Ty
    X = Ty("X")
    f = Box("f", X, X)
    F = Functor(ob_map={X: X.to_drawing()}, ar_map={f: f.to_drawing()},
                cod=Drawing)
    assert F(f.bubble()) == f.bubble().to_drawing()


def test_functor_keeps_a_layer_with_no_hole():
    """ A functor of rewrites sends a layer with no step to itself. """
    from discopy.monoidal import Box, Diagram, Ty
    from discopy.rewrite import Functor, Layer
    f = Box("f", Ty("X"), Ty("X"))
    rewrite = Diagram.Rewrite((Layer[Diagram](f), ), f, f)
    F = Functor(ar_map=lambda step: step,
                dom=Diagram.Rewrite, cod=Diagram.Rewrite)
    assert F(rewrite) == rewrite


def test_trees_of_rewrites_of_every_dimension():
    """ A rewrite reads back from its tree and from JSON in every dimension:
    the step in each hole is written as its tree, see next#856. """
    from discopy.monoidal import Box, Interchanging, Ty
    from discopy.rewrite import Step
    from discopy.utils import dumps, from_tree, loads
    X = Ty("X")
    s0, s1, f = Box("s0", Ty(), Ty()), Box("s1", Ty(), Ty()), Box("f", X, X)
    left = Interchanging(s0, s1, left=True)
    eh = Step("eh", left, Interchanging(s0, s1))
    up = Step("up", eh, eh >> eh.dagger() >> eh)
    for cell in (f @ left @ X, left >> left.dagger(),
                 f @ eh @ eh, eh.bubble(), X @ up):
        for back in (from_tree(cell.to_tree()), loads(dumps(cell))):
            assert type(back) is type(cell) and back == cell


def test_functor_of_rewrites_with_a_functor_below():
    """ A functor of rewrites with a functor below as ob_map sends the
    context around each step by it, at dimension 3 and 4, and refuses a step
    image that does not go between the images of its boundary. """
    from discopy import monoidal
    from discopy.monoidal import Box, Interchanging, Ty
    from discopy.rewrite import Functor, Step
    from discopy.utils import AxiomError
    X = Ty("X")
    s0, s1, f = Box("s0", Ty(), Ty()), Box("s1", Ty(), Ty()), Box("f", X, X)
    left, right = Interchanging(s0, s1, left=True), Interchanging(s0, s1)
    back = Interchanging(s1, s0, left=True)
    G = monoidal.Functor(ar_map={s0: s0 >> s0, f: f >> f})
    H = Functor(G, {left: Interchanging(s0 >> s0, s1, left=True),
                    right: Interchanging(s0 >> s0, s1),
                    back: Interchanging(s1, s0 >> s0, left=True)})
    whiskered = (f @ left).whisker(right=f @ back.cod)
    image = H(whiskered)
    assert (image.dom, image.cod) == (G(whiskered.dom), G(whiskered.cod))
    assert image == (G(f) @ H(left)).whisker(right=G(f @ back.cod))
    assert H(left >> back) == H(left) >> H(back)

    eh = Step("eh", left, right)
    K = Functor(H, {eh: Step("eh2", H(left), H(right))})
    for cell in (eh, eh.whisker(right=back), X @ eh, eh >> eh.dagger()):
        assert (K(cell).dom, K(cell).cod) == (H(cell.dom), H(cell.cod))
    assert K(eh.whisker(right=back)) == K(eh).whisker(right=H(back))

    with raises(AxiomError):
        Functor(ar_map={left: left >> left.dagger()},
                dom=type(left).ar, cod=type(left).ar)(left)
    with raises(AxiomError):
        Functor(H, {eh: eh})(eh)


def test_to_manim_moves_one_drawing_in_place():
    """ Each frame of the animation is the drawing of the rewrite at its
    time, on the canvas of its frames, not two overlaid: the parts of the
    frame before are emptied, and the mobject keeps where it was put. """
    manim = pytest.importorskip("manim")
    from discopy.monoidal import Box, Interchanging, Ty
    X = Ty("X")
    f, g = Box("f", X, X), Box("g", X, X)
    rewrite = Interchanging(f, g)
    animation, = rewrite.to_manim().animation.animations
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


def test_to_manim_renders_its_scene_to_path(tmp_path):
    """ With a path, the scene is rendered there in the format of its
    extension, playing each move then waiting a second, at the frame rate
    of manim's config. """
    manim = pytest.importorskip("manim")
    image = pytest.importorskip("PIL.Image")
    from discopy.monoidal import Box, Interchanging, Ty
    X = Ty("X")
    rewrite = Interchanging(Box("f", X, X), Box("g", X, X))
    path = tmp_path / "rewrite" / "interchange.gif"
    with manim.tempconfig({"quality": "low_quality", "frame_rate": 10}):
        scene = rewrite.to_manim(run_time=.5, path=str(path))
    assert scene.renderer.time == pytest.approx(.5 + 1)
    assert image.open(path).n_frames == 15


def test_to_movie_is_its_control_data():
    """ The movie of a rewrite: a laxator from the drawing of the domain,
    then the frame of its layer, their run times in proportion to how far
    each travels, every frame checked against test/fixtures/manim. """
    pytest.importorskip("manim")
    from fixtures.manim import assert_movie
    from discopy.monoidal import Box, Interchanging, Ty
    X = Ty("X")
    e, s = Box("e", X, Ty()), Box("s", Ty(), X @ X @ X)
    m = Box("m", X @ X, X)
    rewrite = Interchanging(e, s, left=True).whisker(left=m)
    assert_movie(rewrite, "laxator-then-interchange", run_time=1)
