"""
Motion of spiders in hypergraph categories.

.. autosummary::
    :template: function.rst
    :toctree:

    spider_step
"""

from discopy.drawing.planegraph import Drawing, between
from discopy.hypergraph import EyePopping, Fusing, LegCrossing, SpiderStep


def spider_step(step: SpiderStep, t: float) -> Drawing:
    """
    Move each vertex towards its place in the target of a spider step.

    >>> from discopy.hypergraph import Spider, Ty
    >>> X = Ty("X")
    >>> step = Fusing(Spider(1, 2, X), Spider(2, 1, X), 1)
    >>> quarter = spider_step(step, .25)
    >>> assert quarter == step.dagger().frame(.75)
    >>> [quarter.positions[n] for n in quarter.box_nodes]
    [Point(x=1.0, y=1.25), Point(x=1.75, y=0.5)]
    """
    if step.is_dagger:
        return step.dagger().frame(1 - t)
    source, target = step.dom.to_drawing(), step.cod.to_drawing()
    if target.is_identity:
        target = target.relabel_nodes(positions={
            n: source.positions[n] for n in target.nodes})
        target.width, target.height = source.width, source.height
    if t in (0, 1):
        return (source, target)[int(t)]
    opacity = 1.
    if isinstance(step, EyePopping):
        if t >= .75:
            u = 4 * (1 - t)
            opacity = u * u * (3 - 2 * u)
            # SVG rounds to six decimals. Manim reads no colour at zero.
            if not round(opacity, 6):
                return target
            source = step.category.Spider(1, 1, step.x).to_drawing()
        t = min(1., t / .75)
    start, end = source.framed(), target.framed()

    if not isinstance(step, Fusing):
        t = t * t * (3 - 2 * t)
    positions = {
        n: between(start.positions[n], step.place(n, start, end), t)
        for n in source.nodes}
    result = source.relabel_nodes(positions=positions)
    result.width = start.width + t * (end.width - start.width)
    result.height = start.height + t * (end.height - start.height)
    result.add_box_corners()
    result = result.place(result.box_nodes, {
        node: positions[node] for node in result.box_nodes})
    for box in result.boxes:
        if target.is_identity and box.draw_as_spider:
            # A halo wider than the shrinking eye cuts its own wire.
            box.fading = True
            box.color = (0, 0, 0, opacity)
        if isinstance(step, LegCrossing) and box.is_crossing:
            box.absorption = t ** 4, step.out
    return result
