import numpy as np
import pytest
from pytest import raises

from discopy.drawing import spiral


def test_then_in_context():
    from discopy.monoidal import Box, Id, Rewrite, Ty
    from discopy.rewrite import Step
    X, Y = map(Ty, "XY")
    f, g = Box("f", X, X), Box("g", X, X)
    split = Box("split", Y, Y @ X @ Y)
    replace = Step("replace", f, g)
    start = Rewrite.id(split >> Y @ f @ Y >> split[::-1])
    r = start.then(replace, at=[1, 1])
    assert r == (Y @ replace @ Y).whisker(left=split, right=split[::-1])
    assert r.then(replace[::-1], at=[1, 1]) == r >> r[::-1]
    assert start.then() == start
    assert start.then(r, r[::-1]) == start >> r >> r[::-1]
    insert = Step("insert", Id(X), f)
    assert Rewrite.id(g).then(insert, at=[1, 0]).cod == g >> f
    assert Rewrite.id(g).then(insert, at=(1, 0)).cod == g >> f
    scalar = Box("s", Ty(), Ty())
    assert Rewrite.id(g).then(Step("add", Id(), scalar), at=[1, 1]).cod \
        == g >> X @ scalar


def test_then_invalid_context():
    from discopy.monoidal import Box, Rewrite, Ty
    from discopy.rewrite import Step
    from discopy.utils import AxiomError
    X, Y = map(Ty, "XY")
    f, g = Box("f", X, X), Box("g", X, X)
    r, step = Rewrite.id(f @ Y), Step("replace", f, g)
    for steps in ((), (step, step[::-1])):
        with raises(ValueError, match="exactly one rewrite"):
            r.then(*steps, at=[0, 0])
    for coordinates in ([], [0], [0, 0, 0]):
        with raises(NotImplementedError, match="two coordinates"):
            r.then(step, at=coordinates)
    for coordinates in ([-1, 0], [1, 0], [0, -1], [0, 2]):
        with raises(IndexError):
            r.then(step, at=coordinates)
    for coordinates in ([0., 0], (0, True), {0, 1}):
        with raises(TypeError):
            r.then(step, at=coordinates)
    with raises(AxiomError):
        r.then(step, at=[0, 1])
    with raises(AxiomError):
        r.then(step[::-1], at=[0, 0])
    with raises(NotImplementedError):
        Step("higher", r, r).then(Step("higher", r, r), at=[0, 0])


def test_contract_connected_dots():
    from discopy.monoidal import Box, Id, Ty
    from discopy.rewrite import Step
    X, Y, Z = map(Ty, "XYZ")
    dot = dict(draw_as_spider=True, drawing_name="", color="blue")
    f = Box("f", X, Y @ Z, **dot)
    g = Box("g", Y, X @ Y, **dot)
    h = Box("h", Z, Z, **dot)
    k = Box("k", X, X @ Y @ Z, **dot)
    step = Step("expand", k, f >> g @ h)
    assert not step.is_substitution
    assert step.frame(0) == k.to_drawing()
    assert step.frame(1) == step.cod.to_drawing()
    middle = step.frame(.5)
    assert len(middle.boxes) == 1 and middle.cod == X @ Y @ Z
    before, after = Box("a", X, Z @ X @ Y), Box("b", Z @ k.cod @ Y, Y)
    whole = (Z @ step @ Y).whisker(left=before, right=after)
    for t in (0, .25, .5, .75, 1):
        frame = whole.inside[0].frame(t)
        assert frame == whole.dagger().inside[0].frame(1 - t)
        assert (frame.dom, frame.cod) == (X, Y)
        frame.validate_attributes()
    assert Step("disconnected", h @ h, h @ Id(Z)).is_substitution
    labelled = Box("a", X, k.cod, draw_as_spider=True, color="blue")
    assert Step("labelled", k, labelled).is_substitution


def test_contract_to_wire():
    from discopy.monoidal import Box, Id, Ty
    from discopy.rewrite import Step
    X, Y = map(Ty, "XY")
    dot = dict(draw_as_spider=True, drawing_name="")
    split, drop = Box("f", X, X @ Y, **dot), Box("g", Y, Ty(), **dot)
    step = Step("counit", split >> X @ drop, Id(X))
    assert not step.is_substitution
    assert step.frame(1).is_identity
    assert step.frames(2)[-1] == Id(X).to_drawing()
    assert step.frame(.25) == step.dagger().frame(.75)
    assert all(box.color[-1] == .75 for box in step.frame(.25).boxes)
    for t in (.25, .5, .75):
        step.frame(t).validate_attributes()
    whole = step.whisker(right=split)
    move, laxator = whole.moves()
    assert move(1 - 1e-6).height == pytest.approx(move(1).height, abs=1e-5)
    assert move(1) == laxator(0)
    assert laxator(1) == split.to_drawing()


def test_directed_slide_in_context():
    from discopy.monoidal import Box, Ty
    from discopy.rewrite import Step
    X, Y, Z = map(Ty, "XYZ")
    f = Box("f", X @ X, X, draw_as_spider=True)
    cross = Box("c", X @ Y, Y @ X, draw_as_wires=True)
    step = Step("slide", f @ Y >> cross, X @ cross >> cross @ X >> Y @ f,
                draw_as_braid_sliding=True)
    before = Box("a", Z, Z @ step.dom.dom @ Z)
    move, = (Z @ step @ Z).whisker(left=before).moves()
    a, b = move(.5 - 1e-6), move(.5 + 1e-6)
    for node in a.cod_nodes:
        assert a.positions[node] == pytest.approx(b.positions[node], abs=1e-5)
    assert step.dagger().frame(.25) == step.frame(.75)


def test_slide_classification():
    from discopy.braided import BraidSliding, hexagon
    from discopy.monoidal import Box, Ty
    from discopy.rewrite import Step
    X, Y = map(Ty, "XY")
    f = Box("branch", X ** 2, X ** 4, draw_as_spider=True)
    c = Box("c", X @ Y, Y @ X, draw_as_wires=True)
    slide = BraidSliding(f, Y, left=False, braid=hexagon(f.ar, lambda x, y: c))
    step = Step("slide", slide.dom, slide.cod, draw_as_braid_sliding=True)
    assert Step("plain", slide.dom, slide.cod).is_substitution
    assert not step.is_substitution and not step.dagger().is_substitution
    assert step.frame(.25) == step.dagger().frame(.75) == slide.frame(.25)
    assert Step("other", f, Box("g", f.dom, f.cod),
                draw_as_braid_sliding=True).is_substitution


def test_marked_crossings():
    from discopy.monoidal import Box, Interchanging, Rewrite, Ty
    from discopy.rewrite import Step
    from discopy.utils import from_tree
    X, Y = map(Ty, "XY")
    style = dict(draw_as_spider=True, spider_size=24)
    f = Box("join", X @ X, X, drawing_name="J", color="green", **style)
    c = Box("exchange", X @ Y, Y @ X, draw_as_wires=True,
            drawing_name="C", color="purple", **style)
    lhs, rhs = f @ Y >> c, X @ c >> c @ X >> Y @ f
    plain = Step("slide", lhs, rhs)
    step = Step("slide", lhs, rhs, draw_as_braid_sliding=True)
    assert step == plain and hash(step) == hash(plain)
    assert step.frame(.5) != plain.frame(.5)
    assert from_tree(step.to_tree()).draw_as_braid_sliding
    r = Rewrite.id(Y @ lhs @ X).then(step, at=[0, 1])
    both = r.then(step[::-1], at=[0, 1])
    assert both.dom == both.cod == Y @ lhs @ X
    assert all(s.draw_as_braid_sliding
               for layer in both.inside for s in layer.steps)
    forward, backward = both.moves()
    assert forward(.25) == backward(.75)

    def labels(d):
        svg = d.to_svg(wire_labels=False, smooth_wires=False)
        return [svg.count(f"<!-- ${key}$ -->") for key in "JC"]

    assert labels(step.frame(.15)) == [1, 1]
    assert labels(step.frame(.5)) == [1, 0]
    assert labels(step.frame(.85)) == [1, 2]
    assert labels(Interchanging(f, c, left=True).frame(.5)) == [1, 1]
    assert labels(Step("associate", f @ X >> f, X @ f >> f).frame(.5)) \
        == [1, 0]
    assert c.spider_size == f.spider_size == 24


def test_directed_slide_tangents():
    from runpy import run_path
    from discopy.drawing.backend import Backend
    demo = run_path("docs/_static/rewrite/monads.py")
    for name in "UVDE":
        step = demo[name]
        d = step.frame(.5)
        dot, = (n for n in d.box_nodes if not n.box.is_crossing)
        assert all(n.box == demo["L"] for n in d.box_nodes if n != dot)
        strands = d.strands()
        wire, = (n for n in d.cod_nodes if n in strands)
        a = np.array(d.positions[d.dom_nodes[strands[wire]]])
        b = np.array(d.positions[wire])
        assert d.positions[dot] == pytest.approx((a + b) / 2)
        tangent = (b - a) * [2, 1]
        for u, v in d.edges:
            if dot not in (u, v):
                continue
            curve, _, halo = Backend.slide_curve(d, u, v)
            leg = np.subtract(curve[1 if u == dot else 2], d.positions[dot])
            assert not halo and np.linalg.norm(leg) > 0
            assert np.isclose(leg @ tangent, 0)


def test_slide_boundaries_move_together():
    from runpy import run_path
    move, = run_path("docs/_static/rewrite/monads.py")["slides"].moves()

    def inputs(t):
        d = move(t)
        d.validate_attributes()
        return np.array([d.positions[n] for n in d.dom_nodes])

    for t in (0, .49, .5, .51, .9, 1 - 1e-7):
        assert np.allclose(inputs(t), inputs(t + 1e-7), atol=1e-6)


def test_monad_movies():
    from runpy import run_path
    from discopy.monoidal import Interchanging
    demo = run_path("docs/_static/rewrite/monads.py")
    for name in ("monad", "slides", "proof"):
        movie = demo[name]
        assert not any(layer.is_substitution for layer in movie.inside)
        frames = movie.frames(2)
        assert frames[0] == movie.dom.to_drawing()
        assert frames[-1] == movie.cod.to_drawing()
    proof, p, M = demo["proof"], demo["p"], demo["M"]
    assert (proof.dom, proof.cod) == (p @ M >> p, M @ p >> p)
    assert len(proof.inside) == len(proof.moves()) == 11
    assert [step.name for layer in proof.inside for step in layer.steps
            if not isinstance(step, Interchanging)] == [
                "Slide μT", "Associate S", "Associate T", "Slide μS"]
    assert all(box in (demo["s"], demo["t"], demo["L"])
               for layer in proof.inside for box in layer.cod.boxes)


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


def test_foliation_of_a_rewrite_of_rewrites():
    from discopy.monoidal import Box, Ty
    from discopy.rewrite import Step
    X = Ty("X")
    f, g, h = (Box(name, X, X) for name in "fgh")
    s, u, su = Step("s", f, g), Step("u", g, h), Step("su", f, h)
    up, down = Step("up", s >> u, su), Step("down", su, s >> u)
    rewrite = up >> down
    assert rewrite.foliation() == rewrite
    aside = Step("aside", s, s).whisker(right=u)
    foliated = (down >> aside).foliation()
    assert foliated == down >> aside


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


def test_dict_functor_into_drawing_reads_bubbles_off_ar_map():
    """ A bubble is a generator indexed by its args, so a dictionary into
    drawings gives its drawing, as `to_drawing` does. """
    from pytest import raises
    from discopy.drawing import string
    from discopy.monoidal import Box, Functor, Ty
    X = Ty("X")
    f = Box("f", X, X)
    ob_map, ar_map = {X: X.to_drawing()}, {f: f.to_drawing()}
    with raises(KeyError):
        Functor(ob_map, ar_map, cod=string.Diagram)(f.bubble())
    ar_map[f.bubble()] = f.bubble().to_drawing()
    F = Functor(ob_map, ar_map, cod=string.Diagram)
    assert F(f.bubble() >> f) == (f.bubble() >> f).to_drawing()


def test_functor_keeps_a_layer_with_no_hole():
    """ A functor of rewrites sends a layer with no step to itself. """
    from discopy.monoidal import Box, Diagram, Ty
    from discopy.rewrite import Functor, Layer
    f = Box("f", Ty("X"), Ty("X"))
    rewrite = Diagram.Rewrite((Layer[Diagram](f), ), f, f)
    F = Functor(ar_map=lambda step: step,
                dom=Diagram.Rewrite, cod=Diagram.Rewrite)
    assert F(rewrite) == rewrite


def test_str_of_a_rewrite_reads_back():
    """ next#1047: a step is named by itself, not by its layer, and ``Id``
    is the identity of every dimension. """
    from discopy.monoidal import Box, Diagram, Ty
    from discopy.rewrite import Rewrite, Step
    x = Ty("x")
    f, g = Box("f", x, x), Box("g", x, x)
    s, t = Step("s", f, g), Step("t", g, f)
    up = Step("up", s >> t, s >> t)
    for cell in (Rewrite.id(f), Rewrite.id(Diagram.id(x)), s @ x >> t @ x,
                 s >> s[::-1], up, Rewrite[Rewrite[Diagram]].id(s)):
        assert type(cell).str_transparency(cell)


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


def test_functor_sends_the_reverse_interchanger_to_the_dagger():
    """ The reverse of an interchanger is no dagger box, its image by a
    dictionary that names the interchanger is the dagger of that image. """
    from discopy.monoidal import Box, Interchanging, Rewrite, Ty
    from discopy.rewrite import Functor, Step
    f, g = (Box(n, Ty(), Ty()) for n in "fg")
    e = Interchanging(f, g)
    F = Functor(ar_map={e: Step("s", e.dom, e.cod)}, dom=Rewrite, cod=Rewrite)
    assert F(e.dagger()) == F(e).dagger() == Step("s", e.dom, e.cod).dagger()
    assert F(e >> e.dagger()) == F(e) >> F(e).dagger()
    s, t = Step("s", e.dom, e.cod), Step("t", e.cod, e.dom)
    with raises(ValueError):
        Functor(ar_map={s[::-1]: t}, dom=Rewrite, cod=Rewrite)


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


def test_manim_easing_cannot_overshoot_a_cancellation():
    pytest.importorskip("manim")
    from discopy.braided import DoubleBraiding, Ty
    step = DoubleBraiding(Ty("X"), Ty("Y")).dagger()
    move, = step.to_manim(easing="move").animation.animations
    move.begin()
    move.interpolate(1.)
    wires = move.mobject.get_all_points()
    move.rate_func = lambda t: np.nextafter(t, 2.)
    move.interpolate(1.)
    assert np.array_equal(move.mobject.get_all_points(), wires)


def test_substitution_preserves_the_boundary(monkeypatch):
    pytest.importorskip("manim")
    from discopy.manim import Canvas
    from discopy.monoidal import Box, Ty
    from discopy.rewrite import Layer, Step
    X, Y = Ty("X"), Ty("Y")
    step = Step("s", Box("f", X, Y), Box("g", X, X) >> Box("h", X, Y))
    layer = Layer(Y @ step.hole @ X)
    height, params = step.canvas([layer.frame(0), layer.frame(1)])
    canvas = Canvas(height, **params)
    frames, draw = [], canvas.draw

    def record(drawing):
        frames.append(drawing)
        return draw(drawing)
    monkeypatch.setattr(canvas, "draw", record)
    move = layer.to_manim(canvas)
    for t in (0, .25, .5, .75, 1):
        move(t)
        frame = frames[-1]
        assert (frame.dom, frame.cod) == (Y @ X @ X, Y @ Y @ X)
        for node in frame.dom_nodes + frame.cod_nodes:
            assert frame.positions[node] == frames[0].positions[node]
    for side, frame in enumerate((frames[0], frames[-1])):
        expected = layer.frame(side)
        expected = expected.stretch(canvas.height - expected.height)
        for node, point in expected.positions.items():
            assert frame.positions[node] == point


def test_to_manim_substitutes_a_step_with_no_move():
    """ A step with no move of its own is drawn by substitution: the context
    is laid out around a blank hole as around the step's domain and its
    codomain, so the move starts and ends where they are drawn, and the
    outline is drawn around the hole only meanwhile. """
    manim = pytest.importorskip("manim")
    from discopy.monoidal import Box, Rewrite, Ty
    from discopy.rewrite import Layer, Step
    X, Y = Ty("X"), Ty("Y")
    f, a, b = Box("f", X, X), Box("a", Ty(), X @ X), Box("b", X @ X @ X, Ty())
    step = Step("split", f, Box("g", X, X @ Y) >> Box("h", X @ Y, X))
    layer = Layer(a @ X >> X @ step.hole @ X >> b)
    assert layer.is_substitution and not Layer(a @ X).is_substitution
    rewrite = Rewrite((layer, ), layer.dom, layer.cod)
    animation, = rewrite.to_manim().animation.animations
    mobject = animation.mobject
    height = mobject.height
    animation.begin()
    for t, outlined in ((0, False), (.5, True), (1, False)):
        animation.interpolate(t)
        outline = mobject.submobjects[-1]
        assert isinstance(outline, manim.DashedVMobject) == outlined
        if outlined:  # around the hole, inside the drawing
            assert np.all(outline.get_corner(manim.DL)
                          >= mobject.get_corner(manim.DL))
            assert np.all(outline.get_corner(manim.UR)
                          <= mobject.get_corner(manim.UR))
        assert np.isclose(mobject.height, height)
    from discopy.manim import Canvas
    stretch, params = rewrite.canvas(rewrite.frames(8), smooth_wires=True)
    canvas = Canvas(stretch, **params)

    def drawn(mobject):  # its parts but the outline
        return [part for part in mobject
                if not isinstance(part, manim.DashedVMobject)]

    def b(move, t):
        return [part.points for whole in drawn(move(t))
                for part in whole.family_members_with_points()]
    for easing, still in (("steady", False), ("rewrite", True)):
        move = layer.to_manim(canvas, easing)
        assert all(np.allclose(*pair) for pair in zip(
            b(move, 0), b(move, .05))) == still
    layer = Layer(step.hole @ X >> X @ f)
    first = Rewrite((layer, ), layer.dom, layer.cod)
    both = first >> first.cod.interchanges_to(X @ f >> step.cod @ X)
    runs = both.to_manim().animation.animations
    move = layer.to_manim(canvas)
    with manim.tempconfig({"background_color": manim.WHITE}):
        mobject = move(.25)
    outline = mobject[-1]
    assert outline.get_stroke_color().to_hex() == "#000000"
    assert "#FFFFFF" not in {
        part.get_stroke_color().to_hex()
        for whole in drawn(mobject)
        for part in whole.family_members_with_points()
        if part.get_stroke_width()}
    assert [len(getattr(run, "animations", [run])) for run in runs] == [1, 2]
    assert len(both.to_manim(easing="steady").animation.animations) == 3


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


def test_to_movie_of_a_substitution():
    """ A layer of substitutions plays as its own move, eased from rest to
    rest, then the interchanges after it as one run: every frame, the
    outline fading in and out included, is checked against the movie in
    test/fixtures/manim. """
    pytest.importorskip("manim")
    from fixtures.manim import assert_movie
    from discopy.monoidal import Box, Rewrite, Ty
    from discopy.rewrite import Layer, Step
    X, Y = Ty("X"), Ty("Y")
    f = Box("f", X, X)
    step = Step("split", f, Box("g", X, X @ Y) >> Box("h", X @ Y, X))
    layer = Layer(step.hole @ X >> X @ f)
    first = Rewrite((layer, ), layer.dom, layer.cod)
    rewrite = first >> first.cod.interchanges_to(X @ f >> step.cod @ X)
    assert_movie(rewrite, "substitution-then-interchanges")


def test_equation_of_sums_of_boxes_with_array_data():
    import numpy as np
    from discopy.monoidal import Box, Diagram, Ty
    X = Ty("X")
    f = Box("f", X, X, data=np.array([1, 2]))
    g = Box("g", X, X, data=np.array([3]))
    assert Diagram.Equation(f + g, f + g) and Diagram.Equation(f + g, g + f)
    assert not Diagram.Equation(f + g, f + f)


def test_to_manim_strokes_scale_with_the_drawing():
    """ The outlines of a video keep their width relative to the drawing,
    as in its SVG, however far it is scaled to fit the frame: a tall
    diagram has outlines as thin, for the size of its boxes, as a short
    one, rather than covering their labels. """
    pytest.importorskip("manim")
    from discopy.monoidal import Box, Interchanging, Ty
    X = Ty("X")
    f, g, h = Box("every", X, X), Box("g", X, X), Box("h", X, X)
    short = Interchanging(f, g)
    tall = Interchanging(f, g).whisker(left=Box.id(X @ X).then(
        *(h @ X for _ in range(20))))

    def widths(rewrite):
        mobject = rewrite.to_manim().animation.animations[0].mobject
        height, _ = rewrite.canvas(rewrite.frames())
        return {round(part.get_stroke_width() / 100 * height / mobject.height,
                      4) for part in mobject.family_members_with_points()
                if part.get_stroke_width()}

    assert widths(short) == widths(tall)


def test_to_manim_outline_is_twice_the_wires_beside_a_crossing():
    """ The dashed outline of a substitution is twice as thick as the
    wires, not as the halo under a braid beside it, which is wider and
    drawn with smooth wires. """
    manim = pytest.importorskip("manim")
    from discopy.manim import Canvas
    from discopy.rewrite import Layer, Step
    from discopy.braided import Box, Diagram, Ty
    X = Ty("X")
    f = Box("f", X, X)
    step = Step("split", f, Box("g", X, X) >> Box("h", X, X))
    layer = Layer(step.hole @ X >> Diagram.braid(X, X))
    rewrite = Diagram.Rewrite((layer, ), layer.dom, layer.cod)
    stretch, params = rewrite.canvas(rewrite.frames(8), smooth_wires=True)
    mobject = layer.to_manim(Canvas(stretch, **params))(.5)
    outline = mobject[-1]
    assert isinstance(outline, manim.DashedVMobject)
    widths = {part.get_stroke_width() for whole in mobject[:-1]
              for part in whole.family_members_with_points()} - {0}
    assert len(widths) > 1
    assert np.isclose(outline.get_stroke_width(), 2 * min(widths))


def test_substitution_in_a_step_in_context():
    """ A whiskered step, its boundary and a rewrite of rewrites were left
    as they were, and reading the symbols of a hole recursed for ever. """
    phi = pytest.importorskip("sympy").Symbol("phi")
    from discopy.monoidal import Box, Interchanging, Ty
    from discopy.rewrite import Layer, Step
    X = Ty("X")
    f, g = Box("f", X, X, data=phi), Box("g", X, X)
    step = Interchanging(f, g)
    one = Interchanging(Box("f", X, X, data=1), g)
    for rewrite, expected in [
            (step @ X, one @ X), (X @ step, X @ one),
            (step >> step.dagger(), one >> one.dagger())]:
        assert rewrite.free_symbols == {phi}
        assert rewrite.subs(phi, 1) == expected == rewrite.lambdify(phi)(1)
        assert rewrite.subs(phi, 1).dom == expected.dom
    layer = Layer(step.hole.bubble() >> f @ X)
    assert layer.subs(phi, phi + 1) == Layer(
        step.subs(phi, phi + 1).hole.bubble() >> f.subs(phi, phi + 1) @ X)
    up = Step("up", step, step)
    assert up.hole.free_symbols == {phi}
    assert up.hole.subs(phi, 1).data == Step("up", one, one)
    for hole, expected in [(step.hole, one.hole),
                           (step.hole.bubble(), one.hole.bubble())]:
        assert hole.free_symbols == {phi}
        assert hole.subs(phi, 1) == expected == hole.lambdify(phi)(1)


def test_merge_refuses_a_step_on_a_bubble_rewritten_inside():
    from discopy.monoidal import Box, Ty
    from discopy.rewrite import Step
    from discopy.utils import AxiomError
    X = Ty("X")
    f, g, h = (Box(name, X, X) for name in "fgh")
    inner, then = Step("s", f, g).bubble(), Step("t", g.bubble(), h)
    first, = inner.inside
    second, = then.inside
    with raises(AxiomError):
        first.merge(second)
    with raises(AxiomError):
        first.commute(second)
    rewrite = inner >> then
    assert rewrite.foliation() == rewrite


def test_merge_refuses_a_hole_beside_a_box():
    from discopy.monoidal import Box, Rewrite, Ty
    from discopy.rewrite import Layer, Step
    from discopy.utils import AxiomError
    X = Ty("X")
    f, g, h, k = (Box(name, X, X) for name in "fghk")
    s1, s2 = Step("s1", f, g), Step("s2", h, k >> k)
    first = Layer(s1.hole @ X @ X >> X @ h @ X >> X @ X @ f)
    then = Layer(g @ X @ X >> (X @ s2.hole @ X >> X @ X @ f).foliation())
    assert first.cod == then.dom
    with raises(AxiomError):
        first.merge(then)
    with raises(AxiomError):
        first.commute(then)
    rewrite = Rewrite((first, then), first.dom, then.cod)
    foliation = rewrite.foliation()
    assert (foliation.dom, foliation.cod) == (rewrite.dom, rewrite.cod)


def test_substitution_refuses_a_kept_pair_of_different_boxes():
    from discopy.monoidal import Box, Ty
    from discopy.rewrite import Substitution
    from discopy.utils import AxiomError
    x = Ty("x")
    f, g = (Box(name, x, x) for name in "fg")
    with raises(AxiomError):
        Substitution(f >> g, f >> g, ((0, 1), (1, 0)))


def test_to_manim_substitution_with_an_empty_side():
    pytest.importorskip("manim")
    from discopy.monoidal import Box, Id, Ty
    from discopy.rewrite import Step
    x = Ty("x")
    scalar = Box("s", Ty(), x) >> Box("e", x, Ty())
    for step in [Step("s", scalar, Id()), Step("s", Id(), scalar)]:
        assert len(step.to_movie(run_time=1, frame_rate=4).frames) == 5
