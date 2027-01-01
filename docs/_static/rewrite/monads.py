"""Moves from https://stringdiagram.com/2026/10/17/monads-the-movies/"""
from discopy.monoidal import Box, Id, Interchanging, Rewrite, Ty
from discopy.rewrite import Step

S, T = Ty('S'), Ty('T')
S.inside[0].bubble_colour = coral = '#ca452e'
T.inside[0].bubble_colour = blue = '#007eaa'
dot = dict(draw_as_spider=True, spider_size=32)
e = Box('ηS', Ty(), S, color=coral, drawing_name='η', **dot)
f = Box('ηT', Ty(), T, color=blue, drawing_name='η', **dot)
s = Box('μS', S @ S, S, color=coral, drawing_name='μ', **dot)
t = Box('μT', T @ T, T, color=blue, drawing_name='μ', **dot)
L = Box('λ', T @ S, S @ T, draw_as_wires=True, color='#343052', **dot)

left = Step('Left unit', e @ S >> s, Id(S))
right = Step('Right unit', S @ e >> s, Id(S))
A = Step('Associate S', s @ S >> s, S @ s >> s)
B = Step('Associate T', t @ T >> t, T @ t >> t)
U = Step('Slide ηT', f @ S >> L, S @ f, draw_as_braid_sliding=True)
V = Step('Slide ηS', T @ e >> L, e @ T, draw_as_braid_sliding=True)
D = Step('Slide μT', t @ S >> L, T @ L >> L @ T >> S @ t,
         draw_as_braid_sliding=True)
E = Step('Slide μS', T @ s >> L, L @ S >> S @ L >> s @ T,
         draw_as_braid_sliding=True)

# monads_film.py reads from 'M, p =' through the assertion after 'proof = r'
# and highlights one 'r = r.then(' line per move.
M, p = S @ T, S @ L @ T >> s @ t
lhs, rhs = p @ M >> p, M @ p >> p
r = Rewrite.id(lhs)

r = r.then(Interchanging(s, t, left=True), at=[1, 0])
r = r.then(Interchanging(s, L, left=True), at=[2, 0])
r = r.then(D, at=[1, 2])
r = r.then(Interchanging(t, s @ S), at=[3, 0])
r = r.then(Interchanging(t, s), at=[4, 0])
r = r.then(A, at=[3, 0])
r = r.then(B, at=[5, 1])
r = r.then(Interchanging(s @ T, t, left=True), at=[4, 0])
r = r.then(Interchanging(L, L, left=True), at=[0, 1])
r = r.then(E[::-1], at=[1, 1])
r = r.then(Interchanging(L, t, left=True), at=[2, 1])

proof = r
assert (proof.dom, proof.cod) == (lhs, rhs)

monad = (left >> right[::-1]) @ A
slides = U @ V @ D @ E
if __name__ == '__main__':
    options = dict(wire_labels=False, easing='move', linewidth=2, nodesize=2)
    for ext in ('.mp4', '.gif'):
        monad.to_manim(path='monad' + ext, run_time=3, **options)
        slides.to_manim(path='slides' + ext, run_time=5, **options)
        proof.to_manim(path='composite' + ext, run_time=1.6, **options)
