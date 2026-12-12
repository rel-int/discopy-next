from manim import *

from discopy import monoidal, rewrite
from discopy.manim import Canvas, background

layer0 = rewrite.Layer(monoidal.Diagram(inside=(monoidal.Layer(monoidal.Box('split', monoidal.Ty(monoidal.Wire('X')), monoidal.Ty(monoidal.Wire('X')), data=rewrite.Step[monoidal.Diagram]('split', monoidal.Box('f', monoidal.Ty(monoidal.Wire('X')), monoidal.Ty(monoidal.Wire('X'))), monoidal.Diagram(inside=(monoidal.Layer(monoidal.Box('g', monoidal.Ty(monoidal.Wire('X')), monoidal.Ty(monoidal.Wire('X'), monoidal.Wire('Y')))), monoidal.Layer(monoidal.Box('h', monoidal.Ty(monoidal.Wire('X'), monoidal.Wire('Y')), monoidal.Ty(monoidal.Wire('X'))))), dom=monoidal.Ty(monoidal.Wire('X')), cod=monoidal.Ty(monoidal.Wire('X'))))), monoidal.Ty(monoidal.Wire('X'))), monoidal.Layer(monoidal.Ty(monoidal.Wire('X')), monoidal.Box('f', monoidal.Ty(monoidal.Wire('X')), monoidal.Ty(monoidal.Wire('X'))))), dom=monoidal.Ty(monoidal.Wire('X'), monoidal.Wire('X')), cod=monoidal.Ty(monoidal.Wire('X'), monoidal.Wire('X'))))
layer1 = rewrite.Layer(monoidal.Diagram(inside=(monoidal.Layer(monoidal.Box('g', monoidal.Ty(monoidal.Wire('X')), monoidal.Ty(monoidal.Wire('X'), monoidal.Wire('Y'))), monoidal.Ty(monoidal.Wire('X'))), monoidal.Layer(monoidal.Box('Interchange(h, f, left=True)', monoidal.Ty(monoidal.Wire('X'), monoidal.Wire('Y'), monoidal.Wire('X')), monoidal.Ty(monoidal.Wire('X'), monoidal.Wire('X')), data=monoidal.Interchange(monoidal.Diagram(inside=(monoidal.Layer(monoidal.Box('h', monoidal.Ty(monoidal.Wire('X'), monoidal.Wire('Y')), monoidal.Ty(monoidal.Wire('X')))),), dom=monoidal.Ty(monoidal.Wire('X'), monoidal.Wire('Y')), cod=monoidal.Ty(monoidal.Wire('X'))), monoidal.Box('f', monoidal.Ty(monoidal.Wire('X')), monoidal.Ty(monoidal.Wire('X'))), left=True)))), dom=monoidal.Ty(monoidal.Wire('X'), monoidal.Wire('X')), cod=monoidal.Ty(monoidal.Wire('X'), monoidal.Wire('X'))))
layer2 = rewrite.Layer(monoidal.Diagram(inside=(monoidal.Layer(monoidal.Box('Interchange(g, f, left=True)', monoidal.Ty(monoidal.Wire('X'), monoidal.Wire('X')), monoidal.Ty(monoidal.Wire('X'), monoidal.Wire('Y'), monoidal.Wire('X')), data=monoidal.Interchange(monoidal.Diagram(inside=(monoidal.Layer(monoidal.Box('g', monoidal.Ty(monoidal.Wire('X')), monoidal.Ty(monoidal.Wire('X'), monoidal.Wire('Y')))),), dom=monoidal.Ty(monoidal.Wire('X')), cod=monoidal.Ty(monoidal.Wire('X'), monoidal.Wire('Y'))), monoidal.Box('f', monoidal.Ty(monoidal.Wire('X')), monoidal.Ty(monoidal.Wire('X'))), left=True))), monoidal.Layer(monoidal.Box('h', monoidal.Ty(monoidal.Wire('X'), monoidal.Wire('Y')), monoidal.Ty(monoidal.Wire('X'))), monoidal.Ty(monoidal.Wire('X')))), dom=monoidal.Ty(monoidal.Wire('X'), monoidal.Wire('X')), cod=monoidal.Ty(monoidal.Wire('X'), monoidal.Wire('X'))))


class RewriteScene(Scene):
    def __init__(self, **kwargs):
        with background('white'):
            super().__init__(**kwargs)
            canvas = Canvas(3, background_color='white', smooth_wires=True, left_to_right=False, xlim=(0, 3.0), ylim=(0, 3), figsize=(3.0, 3))
            mobject = canvas.fit(canvas.draw(layer0.frame(0)))
            self.animation = Succession(
                canvas.move(
                    mobject,
                    layer0.to_manim(canvas, 'rewrite'),
                    run_time=1.0,
                    rate_func=smootherstep),
                Succession(
                    canvas.move(
                        mobject,
                        layer1.frame,
                        run_time=1.0,
                        rate_func=linear),
                    canvas.move(
                        mobject,
                        layer2.frame,
                        run_time=1.0,
                        rate_func=linear),
                    rate_func=smootherstep),
                rate_func=linear)

    def construct(self):
        with background('white'):
            self.play(Succession(self.animation, Wait()))
