from manim import *

from discopy import monoidal, rewrite
from discopy.manim import Canvas, background

layer0 = rewrite.Layer(monoidal.Box('Interchange(s0, s1, left=True)', monoidal.Ty(), monoidal.Ty(), data=monoidal.Interchange(monoidal.Box('s0', monoidal.Ty(), monoidal.Ty()), monoidal.Box('s1', monoidal.Ty(), monoidal.Ty()), left=True)))
layer1 = rewrite.Layer(monoidal.Box('Interchange(s1, s0, left=True)', monoidal.Ty(), monoidal.Ty(), data=monoidal.Interchange(monoidal.Box('s1', monoidal.Ty(), monoidal.Ty()), monoidal.Box('s0', monoidal.Ty(), monoidal.Ty()), left=True)))


class RewriteScene(Scene):
    def __init__(self, **kwargs):
        with background('white'):
            super().__init__(**kwargs)
            canvas = Canvas(2, background_color='white', smooth_wires=True, left_to_right=False, xlim=(0, 2.0), ylim=(0, 2), figsize=(2.0, 2))
            mobject = canvas.fit(canvas.draw(layer0.frame(0)))
            self.animation = Succession(
                canvas.move(
                    mobject,
                    layer0.frame,
                    run_time=2.0,
                    rate_func=linear),
                canvas.move(
                    mobject,
                    layer1.frame,
                    run_time=2.0,
                    rate_func=linear),
                rate_func=smootherstep)

    def construct(self):
        with background('white'):
            self.play(Succession(self.animation, Wait()))
