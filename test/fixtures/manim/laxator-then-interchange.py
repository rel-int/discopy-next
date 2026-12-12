from functools import partial

from manim import *

from discopy import monoidal, rewrite
from discopy.manim import Canvas, background

diagram0 = monoidal.Diagram(inside=(monoidal.Layer(monoidal.Box('m', monoidal.Ty(monoidal.Wire('X'), monoidal.Wire('X')), monoidal.Ty(monoidal.Wire('X')))), monoidal.Layer(monoidal.Box('e', monoidal.Ty(monoidal.Wire('X')), monoidal.Ty())), monoidal.Layer(monoidal.Box('s', monoidal.Ty(), monoidal.Ty(monoidal.Wire('X'), monoidal.Wire('X'), monoidal.Wire('X'))))), dom=monoidal.Ty(monoidal.Wire('X'), monoidal.Wire('X')), cod=monoidal.Ty(monoidal.Wire('X'), monoidal.Wire('X'), monoidal.Wire('X')))
layer0 = rewrite.Layer(monoidal.Diagram(inside=(monoidal.Layer(monoidal.Box('m', monoidal.Ty(monoidal.Wire('X'), monoidal.Wire('X')), monoidal.Ty(monoidal.Wire('X')))), monoidal.Layer(monoidal.Box('Interchange(e, s, left=True)', monoidal.Ty(monoidal.Wire('X')), monoidal.Ty(monoidal.Wire('X'), monoidal.Wire('X'), monoidal.Wire('X')), data=monoidal.Interchange(monoidal.Box('e', monoidal.Ty(monoidal.Wire('X')), monoidal.Ty()), monoidal.Box('s', monoidal.Ty(), monoidal.Ty(monoidal.Wire('X'), monoidal.Wire('X'), monoidal.Wire('X'))), left=True)))), dom=monoidal.Ty(monoidal.Wire('X'), monoidal.Wire('X')), cod=monoidal.Ty(monoidal.Wire('X'), monoidal.Wire('X'), monoidal.Wire('X'))))


class RewriteScene(Scene):
    def __init__(self, **kwargs):
        with background('white'):
            super().__init__(**kwargs)
            canvas = Canvas(3, background_color='white', smooth_wires=True, left_to_right=False, xlim=(0, 4.5), ylim=(0, 3), figsize=(4.5, 3))
            mobject = canvas.fit(
                canvas.draw(
                    partial(
                        rewrite.laxator,
                        diagram0.to_drawing,
                        partial(layer0.frame, 0))(
                        0)))
            self.animation = Succession(
                canvas.move(
                    mobject,
                    partial(
                        rewrite.laxator,
                        diagram0.to_drawing,
                        partial(layer0.frame, 0)),
                    run_time=0.8,
                    rate_func=linear),
                canvas.move(
                    mobject,
                    layer0.frame,
                    run_time=3.2,
                    rate_func=linear),
                rate_func=smootherstep)

    def construct(self):
        with background('white'):
            self.play(Succession(self.animation, Wait()))
