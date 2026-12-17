"""Moves from https://stringdiagram.com/2026/10/17/monads-the-movies/"""
from discopy.monoidal import Box, Id, Ty
from discopy.rewrite import Step

S, T = Ty('S'), Ty('T')
S.inside[0].bubble_colour = coral = '#ca452e'
T.inside[0].bubble_colour = blue = '#007eaa'
dot = dict(draw_as_spider=True, drawing_name='')
e = Box('ηS', Ty(), S, color=coral, **dot)
f = Box('ηT', Ty(), T, color=blue, **dot)
s = Box('μS', S @ S, S, color=coral, **dot)
t = Box('μT', T @ T, T, color=blue, **dot)
L = Box('λ', T @ S, S @ T, draw_as_wires=True)

left = Step('Left unit', e @ S >> s, Id(S))
right = Step('Right unit', S @ e >> s, Id(S))
A = Step('Associate S', s @ S >> s, S @ s >> s)
B = Step('Associate T', t @ T >> t, T @ t >> t)
U = Step('Slide ηT', f @ S >> L, S @ f)
V = Step('Slide ηS', T @ e >> L, e @ T)
D = Step('Slide μT', t @ S >> L, T @ L >> L @ T >> S @ t)
E = Step('Slide μS', T @ s >> L, L @ S >> S @ L >> s @ T)

M, p = S @ T, S @ L @ T >> s @ t
a, b = S @ L @ T @ M, M @ S @ L @ T
sort = a >> S @ S @ T @ L @ T >> S @ S @ L @ T @ T
expand = (S @ S @ D @ T).whisker(left=a, right=s @ S @ T @ T >> s @ t)
red = (A @ T ** 3).whisker(left=sort, right=S @ B.dom)
cyan = (S @ B).whisker(left=sort >> A.cod @ T ** 3)
collect = (S @ E[::-1] @ T @ T).whisker(left=b, right=S @ S @ T @ t >> s @ t)
lhs, rhs = p @ M >> p, M @ p >> p
proof = lhs.interchanges_to(expand.dom) >> expand
for move in (red, cyan, collect):
    proof = proof >> proof.cod.interchanges_to(move.dom) >> move
proof = proof >> proof.cod.interchanges_to(rhs)
assert (proof.dom, proof.cod) == (lhs, rhs)

monad = (left >> right[::-1]) @ A
slides = U @ V @ D @ E
if __name__ == '__main__':
    options = dict(wire_labels=False, easing='move', linewidth=2, nodesize=2)
    for ext in ('.mp4', '.gif'):
        monad.to_manim(path='monad' + ext, run_time=3, **options)
        slides.to_manim(path='slides' + ext, run_time=5, **options)
        proof.to_manim(path='composite' + ext, run_time=1.6, **options)
