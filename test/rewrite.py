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


def test_eckmann_hilton_as_a_4_cell():
    """ The two interchangers of two scalars are 3-cells with the same
    boundary, and a 4-cell between them is a rewrite of rewrites, which
    composes, whiskers by cells of every lower dimension and tensors with
    the boundaries the 3-cells and the diagrams give. """
    from discopy.monoidal import Box, Interchange, Ty
    from discopy.rewrite import Rewrite, Step
    X = Ty("X")
    s0, s1, f = Box("s0", Ty(), Ty()), Box("s1", Ty(), Ty()), Box("f", X, X)
    left, right = Interchange(s0, s1, left=True), Interchange(s0, s1)
    back = Interchange(s1, s0, left=True)
    eh = Step("eh", left, right)
    assert type(eh).ar is Rewrite[type(left).ar] and eh.dom.dom == s0 >> s1
    assert Rewrite[type(left).ar].id(left) >> eh == eh
    assert (eh >> eh.dagger()).cod == left

    below, above = eh.whisker(below=back), eh.whisker(above=back)
    assert (below.dom, below.cod) == (left >> back, right >> back)
    assert (above.dom, above.cod) == (back >> left, back >> right)
    whiskered = eh.whisker(left=f) @ X
    assert whiskered.dom.dom == (f @ (s0 >> s1)) @ X
    assert whiskered.cod == right.whisker(left=f) @ X
    assert whiskered.dagger() == eh.dagger().whisker(left=f) @ X
    assert eh.bubble().cod == right.bubble()

    long = Step("long", left, left >> left.dagger() >> left)
    both, = (eh @ long).inside
    assert len(both.steps) == 2
    assert (eh @ long).cod == right @ (left >> left.dagger() >> left)
    assert len((eh @ long).cod.inside) == 3


def test_a_5_cell_from_the_same_code():
    from discopy.monoidal import Box, Interchange, Ty
    from discopy.rewrite import Rewrite, Step
    X = Ty("X")
    s0, s1 = Box("s0", Ty(), Ty()), Box("s1", Ty(), Ty())
    eh = Step("eh", Interchange(s0, s1, left=True), Interchange(s0, s1))
    loop = eh >> eh.dagger() >> eh
    up = Step("up", eh, loop)
    assert isinstance(up, Rewrite[type(eh).ar])
    whiskered = up.whisker(below=eh.dagger()).whisker(left=X)
    assert whiskered.cod == (loop >> eh.dagger()).whisker(left=X)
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


def test_trees_of_rewrites_of_every_dimension():
    """ A rewrite reads back from its tree and from JSON in every dimension:
    the step in each hole is written as its tree, see next#856. """
    from discopy.monoidal import Box, Interchange, Ty
    from discopy.rewrite import Step
    from discopy.utils import dumps, from_tree, loads
    X = Ty("X")
    s0, s1, f = Box("s0", Ty(), Ty()), Box("s1", Ty(), Ty()), Box("f", X, X)
    left = Interchange(s0, s1, left=True)
    eh = Step("eh", left, Interchange(s0, s1))
    up = Step("up", eh, eh >> eh.dagger() >> eh)
    for cell in (left.whisker(left=f) @ X, left >> left.dagger(),
                 eh.whisker(left=f) @ eh, eh.bubble(), up.whisker(left=X)):
        for back in (from_tree(cell.to_tree()), loads(dumps(cell))):
            assert type(back) is type(cell) and back == cell
