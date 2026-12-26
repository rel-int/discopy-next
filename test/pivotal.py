from pytest import importorskip, raises

from discopy.utils import AxiomError
from discopy.pivotal import *


def test_trace():
    with raises(AxiomError):
        Box("f", "x", "y").trace()


def test_Sum():
    f = Box("f", "x", "x")
    assert Sum([f]) == f
    assert isinstance(f + f, Sum) and (f + f).terms == (f, f)
    image = Functor(lambda x: x, {f: f + f})(f)
    assert isinstance(image, Sum) and image.terms == (f, f)


def test_Box_is_traced():
    from discopy import feedback
    X = Ty("X")
    assert isinstance(Box("f", X, X), feedback.monoidal.Box)


def test_subs_keeps_winding_number_and_time_step():
    phi = importorskip("sympy").Symbol("phi")
    from discopy.lambek.pregroup import Ty as P, Word
    X = Ty("X")
    f = Box("f", X, X @ X, data=phi)
    assert f.delay().r.subs(phi, 1) == f.subs(phi, 1).delay().r
    assert f.lambdify(phi)(1).r[::-1] == f.r[::-1].lambdify(phi)(1)
    n, s = P("n"), P("s")
    word = Word("w", n @ s, dom=n.r, data=phi)
    assert word.l.subs(phi, 1) == Word("w", n @ s, dom=n.r, data=1).l


def test_Bubble_rotate():
    X, Y = map(Ty, "XY")
    bubble = Box("f", X, Y).bubble()
    assert bubble.r.z == bubble.l.z == 1 and bubble.r.r == bubble



def heights(diagram):
    """
    Integer heights on the regions of a diagram, each cup and cap one
    higher inside than outside and two regions across a wire at most one
    apart, or None if there are none. These are the colourings with every
    cup and cap counting one that `DisCoLean.Statements.Pivotal.optimal`
    takes, so a diagram with heights has the fewest cups and caps for its
    embedding.
    """
    parent, bounds, depth, width = {}, [], 0, len(diagram.dom)

    def find(x):
        while parent.get(x, x) != x:
            x = parent[x]
        return x

    def apart(depth, width):
        return [bound for g in range(width) for bound in (
            ((depth, g), (depth, g + 1), 1), ((depth, g + 1), (depth, g), 1))]

    for layer in diagram.inside:
        for box, offset in layer.boxes_and_offsets:
            n, m = len(box.dom), len(box.cod)
            bounds += apart(depth, width)
            for g in range(width + 1):
                above = ([g] if g <= offset else [])\
                    + ([g - n + m] if g >= offset + n else [])
                for h in above:
                    parent[find((depth, g))] = find((depth + 1, h))
            if isinstance(box, (Cup, Cap)):
                k = depth + isinstance(box, Cap)
                inside, outside = (k, offset + 1), (k, offset)
                bounds += [(inside, outside, 1), (outside, inside, -1)]
            depth, width = depth + 1, width - n + m
    bounds = [(find(x), find(y), c) for x, y, c in bounds + apart(depth, width)]
    height = {x: 0 for bound in bounds for x in bound[:2]}
    for _ in range(len(height) + 1):
        changed = False
        for x, y, c in bounds:
            if height[y] + c < height[x]:
                height[x], changed = height[y] + c, True
        if not changed:
            return height
    return None


def to_compact(diagram):
    from discopy import compact
    return eval(repr(diagram).replace("pivotal.", "compact."),
                {"compact": compact})


def test_straighten():
    import random
    from discopy import compact
    X, Y = map(Ty, "XY")
    boxes = [Box("f", X, X @ Y), Box("g", Y @ X, Ty()), Box("h", Ty(), X)]

    def build(rng):
        result = Id(rng.choice([Ty(), X, X @ Y.r]))
        for _ in range(rng.randint(2, 9)):
            cod, i = result.cod, rng.randint(0, len(result.cod))
            box = rng.choice(boxes + [Cap(X, X.r), Cap(Y.r, Y)])
            box = box.r if rng.random() < .5 else box
            if cod[i:i + 2] and cod[i:i + 1].r == cod[i + 1:i + 2]:
                box = Cup(cod[i:i + 1], cod[i + 1:i + 2])
            if cod[i:i + len(box.dom)] == box.dom:
                result >>= cod[:i] @ box @ cod[i + len(box.dom):]
        return result

    rng = random.Random(0)
    for _ in range(200):
        diagram = build(rng)
        result = diagram.straighten()
        assert compact.Equation(to_compact(diagram), to_compact(result))
        assert heights(result) is not None
    f = Box("f", X, X)
    assert heights(f.l.transpose()) is None and heights(f) is not None


def test_straighten_has_heights():
    from hypothesis import given, settings
    from discopy import compact

    @settings(max_examples=50, deadline=None)
    @given(Diagram.strategy())
    def check(diagram):
        try:
            result = diagram.straighten()
        except AxiomError:
            assert any(box.locations for box in diagram.boxes)
            return
        assert compact.Equation(to_compact(diagram), to_compact(result))
        assert heights(result) is not None
    check()


def test_straighten_feedback_and_wait():
    X, Y, M = map(Ty, "XYM")
    feedback = Box("f", X @ M.delay(), Y @ M).feedback()
    for box in (feedback, feedback.dagger(), Diagram.Wait(X)):
        bent = box.transpose()
        result = bent.straighten()
        assert result == box.r
        assert sum(isinstance(b, (Cup, Cap)) for b in bent.boxes) == 2
        assert not any(isinstance(b, (Cup, Cap)) for b in result.boxes)
        assert heights(result) is not None


def test_straighten_counts_bends_outside_feedback():
    X, Y, Z, M = map(Ty, "XYZM")
    f = Box("f", X @ M.delay(), Y @ Z @ M).feedback()
    diagram = Cap(X.r, X) @ Z.r >> X.r @ f @ Z.r >> X.r @ Y @ Cup(Z, Z.r)
    result = diagram.straighten()
    assert result == Z.r @ Cap(Y.r, Y) >> f.r @ Y

    expanded = Z.r @ Cap(Y.r, Y) >> f.transpose() @ Y
    assert sum(isinstance(b, (Cup, Cap)) for b in expanded.boxes) == 4
    assert sum(isinstance(b, (Cup, Cap)) for b in diagram.boxes) == 2
    assert list(expanded.yank())[-1] == diagram
    assert heights(result) is not None


def test_TemperleyLieb_against_compact_hypergraphs():
    import random
    from discopy import compact

    def build(steps):
        X, Y = map(Ty, "XY")
        result = Id(X @ Y)
        for kind, i, atom in steps:
            cod = result.cod
            if kind == "cup" and i + 1 < len(cod) and cod[i].r == cod[i + 1]:
                cup = Cup(cod[i:i + 1], cod[i + 1:i + 2])
                result >>= cod[:i] @ cup @ cod[i + 2:]
            elif kind == "cap" and i <= len(cod):
                wire = (X, Y)[atom]
                result >>= cod[:i] @ Cap(wire, wire.r) @ cod[i:]
        return result

    def to_compact(diagram):
        unfolded = Id(diagram.dom)
        for layer in diagram.inside:
            unfolded >>= layer[0].to_generators()\
                if isinstance(layer[0], TemperleyLieb)\
                else Diagram((layer, ), layer.dom, layer.cod)
        return eval(repr(unfolded).replace("pivotal.", "compact."),
                    {"compact": compact})

    rng, fused = random.Random(0), 0
    for _ in range(300):
        diagram = build([(rng.choice(["cup", "cap"]), rng.randint(0, 4),
                          rng.randint(0, 1)) for _ in range(rng.randint(2, 7))])
        result = diagram.foliation()
        fused += any(isinstance(layer[0], TemperleyLieb)
                     for layer in result.inside)
        assert compact.Equation(to_compact(diagram), to_compact(result))
    assert fused > 50
    X = Ty("X")
    assert not compact.Equation(
        to_compact(Cap(X, X.r) >> Cup(X, X.r)), to_compact(Id(Ty())))


def test_TemperleyLieb_loops():
    X, Y = map(Ty, "XY")
    loop = lambda w: Cap(w, w.r) >> Cup(w, w.r)
    nested = Cap(X, X.r) >> X @ loop(Y) @ X.r >> Cup(X, X.r)
    assert nested.foliation() == TemperleyLieb(
        Ty(), Ty(), [], [(0, [(X, [(Y, [])])])])
    assert nested.foliation() != (loop(X) @ loop(Y)).foliation()
    assert (loop(X) @ loop(Y)).foliation() == (loop(Y) @ loop(X)).foliation()
    assert (X @ loop(Y)).foliation() != (loop(Y) @ X).foliation()
    assert loop(X).foliation() != loop(X.r).foliation()
    above = Cup(X, X.r) @ loop(Y) >> Cap(X, X.r)
    below = loop(Y) @ Cup(X, X.r) >> Cap(X, X.r)
    assert above.foliation() == below.foliation()
    for diagram in (nested, above, X @ loop(Y) @ X.r >> Cup(X, X.r)):
        value, = diagram.foliation().boxes
        assert value.to_generators().foliation() == value
        assert value[::-1] == value.to_generators()[::-1].foliation()
        assert value.r == value.to_generators().r.foliation()
