from pytest import importorskip, raises, warns

from discopy import messages
from discopy import monoidal
from discopy.monoidal import Colour
from discopy.rigid import *


def test_Ob_init():
    with raises(TypeError) as err:
        Wire("x", z="y")


def test_Ob_eq():
    assert Wire("a") == Wire("a").l.r and Wire("a") != "a"


def test_Ob_hash():
    a = Wire("a")
    assert {a: 42}[a] == 42


def test_Ty_over_under():
    X, Y = map(Ty, "XY")
    assert X.over(Y) == X @ Y.l == X << Y
    assert Y.under(X) == X.r @ Y == X >> Y


def test_Box_hash():
    X, Y = map(Ty, "XY")
    f = Box("f", X, Y)
    assert f == f @ Id()
    assert hash(f) == hash(f @ Id())
    assert hash(f) == hash(Id() @ f)
    assert f @ Id() in {f}
    assert {f: 42}[f @ Id()] == 42


def test_Box_hash_winding():
    """
    Rigid boxes that differ only by their winding number must not be equal
    nor hash equally, see https://github.com/discopy/discopy/pull/387
    """
    X = Ty("X")
    f = Box("f", X, X)
    assert f != f.rotate() and hash(f) != hash(f.rotate())
    assert f == Box("f", X, X) and hash(f) == hash(Box("f", X, X))


def test_Box_dagger_keeps_winding():
    from discopy import rigid
    X, Y = map(Ty, "XY")
    f = Box("f", X, Y)
    for box in [f.r, f.l, f.r.r, f.l.l]:
        assert box[::-1].z == box.z and box[::-1][::-1] == box
        assert eval(repr(box[::-1])) == box[::-1]
    assert f.r[::-1] == f[::-1].r and f.l[::-1] == f[::-1].l


def test_Ob_repr():
    assert repr(Wire("a", z=42)) == "rigid.Wire('a', z=42)"


def test_Ob_str():
    a = Wire("a")
    assert str(a) == "a" and str(a.r) == "a.r" and str(a.l) == "a.l"


def test_Wire_unwind():
    red, blue = Colour("red"), Colour("blue")
    x = Wire("x", dom=red, cod=blue)
    assert x.r.r.unwind() == x


def test_the_empty_type_of_a_colour_is_its_own_adjoint():
    """ The empty type of a colour carries it on both sides, so taking an
    adjoint swaps it for itself: ``t.r.l == t`` down the hierarchy, and the
    colour survives the round trip through ``repr``, see #636. """
    from discopy import frobenius, pivotal, rigid
    black = Colour("black")
    for module in (rigid, pivotal, frobenius):
        unit = module.Ty.id(black)
        assert unit.l == unit == unit.r
        assert unit.r.dom == unit.r.cod == black
        assert eval(repr(unit), {
            module.__name__.split(".")[-1]: module,
            "monoidal": monoidal}) == unit
    assert Ty.id(black) != Ty() and Ty.id(black).r != Ty()


def test_two_argument_cup_and_cap_are_deprecated():
    """ A cup or a cap takes the one type its rule does, the second follows
    from it: the form that took both still builds the same box, with a
    warning, and its boundary keeps the colour of the type. """
    x = Ty(Wire("x", dom=Colour("a"), cod=Colour("b")))
    with warns(DeprecationWarning, match="use Cup"):
        assert Cup(x, x.r) == Cup(x)
    with warns(DeprecationWarning, match="use Cap"):
        assert Cap(x, x.l) == Cap(x)
    assert Cup(x).cod == Cap(x).dom == Ty.id(Colour("a")) != Ty()


def test_Ty_z():
    with raises(ValueError):
        Ty("X", "Y").z
    with raises(ValueError):
        Ty().z
    assert Ty("X").l.z == -1


def test_Nat_r():
    assert Nat(2).r == Nat(2)


def test_Diagram_cups():
    with raises(TypeError) as err:
        Diagram.cups("x", Ty("X"))
    with raises(TypeError) as err:
        Diagram.cups(Ty("X"), "x")


def test_Diagram_caps():
    with raises(TypeError) as err:
        Diagram.caps("x", Ty("X"))
    with raises(TypeError) as err:
        Diagram.caps(Ty("X"), "x")


def test_Diagram_cups_caps_of_unequal_lengths():
    X = Ty("X")
    for left, right in [(Ty(), X.r), (X, Ty()), (X @ X, X.r)]:
        with raises(AxiomError):
            Diagram.cups(left, right)
        with raises(AxiomError):
            Diagram.caps(right, left)


def test_Diagram_normal_form():
    X = Ty("X")
    assert Id(X).transpose(left=True).normal_form() == Id(X.l)
    assert Id(X).transpose().normal_form() == Id(X.r)

    f = Box("f", Ty("A"), Ty("B") @ Ty("C"))
    assert f.normal_form() == f
    assert f.transpose().transpose(left=True).normal_form() == f
    assert f.transpose(left=True).transpose().normal_form() == f
    diagram = f\
        .transpose(left=True).transpose(left=True).transpose().transpose()
    assert diagram.normal_form() == f
    snake = X @ Cap(X.r) >> Cup(X) @ X
    assert (f @ snake).foliation().normal_form() == f @ X

    Eckmann_Hilton = Box("s0", Ty(), Ty()) @ Box("s1", Ty(), Ty())
    with raises(NotImplementedError) as err:
        Eckmann_Hilton.normal_form()
    assert str(err.value) == messages.NOT_CONNECTED.format(Eckmann_Hilton)


def test_Cup_init():
    with raises(TypeError):
        Cup("x")
    t = Ty("n", "s")
    with raises(ValueError) as err:
        Cup(t)
    with raises(ValueError) as err:
        Cup(Ty())


def test_Cap_init():
    with raises(TypeError):
        Cap("x")
    t = Ty("n", "s")
    with raises(ValueError) as err:
        Cap(t)
    with raises(ValueError) as err:
        Cap(Ty())


def test_Cup_Cap_adjoint():
    n = Ty("n")
    assert Cap(n).l == Cup(n.l.l)
    assert Cap(n).r == Cup(n)
    assert Cup(n).l == Cap(n)
    assert Cup(n).r == Cap(n.r.r)


def test_reversing_a_snake_needs_no_dagger_on_its_boxes():
    from discopy import pivotal
    X = Ty("X")
    step = Diagram.snaking.instance(X)[0]
    snake = X @ Cap(X.r) >> Cup(X) @ X
    with raises(AxiomError):
        snake.dagger()
    assert step.dagger().terms == (Id(X), snake)
    assert step.dagger().dagger() == step

    Y = pivotal.Ty("Y")
    cup, cap = pivotal.Cup(Y), pivotal.Cap(Y)
    assert cup.dagger() == cap and cap.dagger() == cup


def test_cup_and_cap_sliding():
    from discopy import rigid
    X, Y, Z = map(Ty, "XYZ")
    f = Box("f", X @ Y, Z) >> Box("g", Z, Y @ Z)
    for slide, law in [(CupSliding, Diagram.cup_sliding),
                       (CapSliding, Diagram.cap_sliding)]:
        step = slide(f=f)
        assert type(step).ar is Rewrite
        assert step.terms == law.instance(f).terms
        assert step.dagger().terms == step.terms[::-1]
        assert step.dagger().dagger() == eval(repr(step)) == step
        assert step.forward(step.dom).cod == step.cod


def test_sliding_motion():
    X, Y = map(Ty, "XY")
    f = Box("f", X, Y)
    for slide in CupSliding, CapSliding:
        step = slide(f)
        start, middle, end = step.frames(tween=2)
        assert start == step.dom.to_drawing()
        assert end == step.cod.to_drawing()
        assert middle not in (start, end)
        assert step.dagger().frame(.75) == step.frame(.25)
        parallel = slide((f @ f).foliation())
        assert parallel.frame(0) == parallel.dom.to_drawing()
        assert parallel.frame(1) == parallel.cod.to_drawing()


def test_AxiomError():
    n, s = Ty("n"), Ty("s")
    for left, right in [(n, n), (n, s), (n, n.l), (n, n.l.l)]:
        with raises(AxiomError) as err:
            Diagram.cups(left, right)
    with raises(AxiomError) as err:
        Diagram.caps(n, n.l.l)
    with raises(AxiomError) as err:
        Cup(n).dagger()
    with raises(AxiomError) as err:
        Cap(n).dagger()


def test_id_adjoint():
    assert Id(Ty("n")).r == Id(Ty("n").r)
    assert Id(Ty("n")).l == Id(Ty("n").l)
    assert Id().l == Id() == Id().r


def test_sum_adjoint():
    X = Ty("X")
    two, boxes = Box("two", X, X), Box("boxes", X, X)
    two_boxes = two + boxes
    assert two_boxes.l == two.l + boxes.l
    assert two_boxes.l.r == two_boxes


def test_curry_uncurry():
    X, Y, Z = map(Ty, "XYZ")
    f = Box("f", X @ Y, Z)
    assert f.curry(n=0) == f == f.uncurry(n=0)
    assert f.curry().uncurry().normal_form() == f
    assert f.curry(left=False).uncurry(left=False).normal_form() == f
    assert f.curry(n=2).uncurry(n=2).normal_form() == f
    with raises(ValueError):
        f.curry(n=3)
    with raises(ValueError):
        f.uncurry(n=2)


def test_curry_zero():
    X = Ty("X")
    f = Box("f", X @ X, X)
    assert f.curry(0) == f == f.curry(0, left=False)


def test_functor_factory():
    """ The functor of a rigid diagram rotates, so a boundary keeps its z. """
    X, Y = map(Ty, "XY")
    assert Diagram.Functor is Functor
    assert Diagram.Functor({X: Y}, {})(X.r) == Y.r


def test_to_rigid_is_the_identity_on_rigid_diagrams():
    X, Y = map(Ty, "XY")
    f, g = Box("f", X, Y, data=7), Box("g", X.r, Y)
    for diagram in (g, f.r, f.l, Cup(X) >> Cap(Y)):
        assert diagram.to_rigid() == diagram
    assert f.l.to_rigid().data == 7


def test_Layer_merge_to_identity():
    X = Ty("X")
    with raises(AxiomError):  # a snake is no layer, see #599.
        Layer(Cap(X), X).merge(Layer(X, Cup(X.l)))


def test_rotated_box_serialisation():
    from hypothesis import find, given, settings
    from discopy.utils import dumps, loads
    for z in [-2, -1, 1, 2]:
        assert find(Box.strategy(), lambda box, z=z: box.z == z).z == z

    from discopy import pivotal
    f = pivotal.Box("f", pivotal.Ty("X"), pivotal.Ty("Y"))
    for box in [f.r.delay(), f.delay().l.l]:
        assert loads(dumps(box)) == box

    @settings(max_examples=50)
    @given(Box.strategy())
    def round_trip(box):
        assert loads(dumps(box)) == box
    round_trip()


def test_Bubble_rotate():
    from discopy import rigid
    from discopy.utils import dumps, loads
    X, Y = map(Ty, "XY")
    f, g = Box("f", X, Y), Box("g", Y, X)
    bubble = f.bubble(name="N")
    assert (bubble.r.dom, bubble.r.cod, bubble.r.z) == (Y.r, X.r, 1)
    assert bubble.r.args == (f, ) and bubble.r != f.r.bubble(name="N")
    assert bubble.r.l == bubble == bubble.l.r and bubble.r.r != bubble
    for rotated in (bubble.r, bubble.l.l):
        assert eval(repr(rotated)) == rotated == loads(dumps(rotated))
        assert rotated[::-1][::-1] == rotated
        assert eval(repr(rotated[::-1])).is_dagger
    assert str(bubble.l.l) == "(f).bubble(name='N').l.l"
    assert bubble.r[::-1] == bubble[::-1].r
    F = Functor({X: Y, Y: X}, {f: g})
    assert F(bubble.r) == F(bubble).r == g.bubble(name="N").r


def test_Bubble_rotate_subs():
    importorskip("sympy")
    from sympy.abc import phi
    X, Y = map(Ty, "XY")
    symbolic = Box("f", X, Y, data=phi).bubble()
    assert symbolic.r.subs(phi, 1) == symbolic.subs(phi, 1).r


def test_str_transparency_of_a_rotated_box():
    """ A rotated box prints as its unwound box rotated, e.g. ``f.r``, so
    its atom is that box, by its name, see #489. """
    X, Y = map(Ty, "XY")
    f = Box("f", X, Y)
    for box in [f.r, f.l, f.r.r, f.l.l, f[::-1].r, f.l[::-1].l]:
        assert box.atoms()[0] == f
        assert Diagram.str_transparency(box)
    assert Diagram.str_transparency(f.l @ f.r >> X.l @ f.r[::-1])


def test_normalization_yanks_snakes():
    n = Ty("n")
    f = Box("f", n, n)
    snake = n @ Cap(n.r) >> Cup(n) @ n
    assert snake.normalization() == Snaking(n).dagger()
    left = Cap(n) @ n >> n @ Cup(n.l)
    assert left.normalization() == Snaking(n, left=True).dagger()
    rewrite = (f @ snake).foliation().normalization()
    assert type(rewrite) is Diagram.Rewrite
    assert rewrite.cod == f @ n == (f @ snake).foliation().normal_form()


def test_rotations_of_a_box_with_args_keep_its_drawing_name():
    from discopy import rigid
    X = rigid.Ty("X")
    W = rigid.Box("f", X, X).bubble(drawing_name="W")
    for box in (W.r, W.l, W.r.l, W.l.r, W.r[::-1]):
        assert box.drawing_name == "W"


def test_rotations_of_a_box_with_args_turn_its_args():
    from discopy import rigid
    X, Y = rigid.Ty("X"), rigid.Ty("Y")
    f, g = rigid.Box("f", X, Y), rigid.Box("g", Y, X)

    def W(dom, cod, *args):
        return rigid.Box("W", dom, cod, args=args, drawing_name="W")
    # Drawn as the half turn of its picture: its args turned, in reverse.
    for turned, args in [(W(X, Y, f, g).r, (g.r, f.r)),
                         (W(X, Y, f, g).l, (g.l, f.l)),
                         (W(X, Y, f, g).r.r, (f.r.r, g.r.r))]:
        assert turned.args == (f, g)
        assert turned.to_drawing() == W(turned.dom, turned.cod, *args)\
            .to_drawing()
    # An arg that cannot turn, e.g. a monoidal box, is drawn as it is.
    from discopy import monoidal
    arg = monoidal.Box("f", "x", "x")
    turned = W(X, X, arg).r
    assert turned.to_drawing() == W(turned.dom, turned.cod, arg).to_drawing()
