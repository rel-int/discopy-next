"""
Motion of braids and directed crossings.

.. autosummary::
    :template: function.rst
    :toctree:

    as_braid_sliding
    braid_sliding
    mark_crossings
"""

import math

import numpy as np

from discopy import config
from discopy.braided import BraidSliding, hexagon
from discopy.drawing.backend import Backend
from discopy.drawing.picture import intersections
from discopy.drawing.string import Diagram, between
from discopy.utils import Point


def as_braid_sliding(step) -> BraidSliding | None:
    """
    A downward slide with the same endpoints and directed crossing, if any.

    >>> from discopy.monoidal import Box, Ty
    >>> from discopy.rewrite import Step
    >>> X, Y = map(Ty, "XY")
    >>> f = Box("f", Ty(), X, draw_as_spider=True)
    >>> c = Box("c", X @ Y, Y @ X, draw_as_wires=True)
    >>> step = Step("slide", f @ Y >> c, Y @ f, draw_as_braid_sliding=True)
    >>> assert as_braid_sliding(step).dom == step.dom
    """
    if len(step.dom.boxes) < 2 or not step.cod.boxes:
        return None
    dot, cross = step.dom.boxes[:2]
    if not (getattr(dot, "draw_as_spider", False) and dot.cod
            and getattr(cross, "draw_as_wires", False)
            and step.cod.boxes[-1] == dot
            and len(step.dom.dom) == len(dot.dom) + 1):
        return None
    left = bool(step.dom.offsets[0])
    X, Y = dot.cod[0], step.dom.dom[0 if left else -1]
    pair = (Y, X) if left else (X, Y)
    if tuple(cross.dom) != pair or tuple(cross.cod) != pair[::-1] \
            or any(x != X for x in (*dot.dom, *dot.cod)):
        return None
    braid = hexagon(dot.ar, lambda x, y: cross)
    slide = BraidSliding(dot, Y, left=left, braid=braid)
    return slide if slide.dom == step.dom and slide.cod == step.cod \
        else None


def braid_sliding(  # pylint: disable=too-many-locals  # Reidemeister III
        step: BraidSliding, t: float) -> Diagram:
    """
    Turn the moving block through the passing wires at time ``t``.

    >>> from discopy.braided import Braid, Ty
    >>> X, Y, Z = map(Ty, "XYZ")
    >>> step = BraidSliding(Braid(Y, Z), X)
    >>> assert braid_sliding(step, 0) == step.dom.to_drawing()
    """
    if not step.down:
        return step.dagger().frame(1 - t)
    source, target = step.dom.to_drawing(), step.cod.to_drawing()
    if t in (0, 1):
        return target if t else source
    if step.dom == step.cod:
        return source
    if not step.box.dom and not step.box.cod:
        return source.interpolate(target, t)
    k = int(bool(step.box.dom) and (t >= .5 or not step.box.cod))
    drawing = (source, target)[k]
    block = step.box.to_drawing()
    n = len(drawing.boxes) - len(block.boxes)
    start = n if k else 0
    moving = range(start, start + len(block.boxes))
    crossings = [p for p in drawing.box_nodes if p.j not in moving]
    directed = len(step.wire) == 1 and len(block.boxes) == 1 \
        and block.boxes[0].draw_as_spider and all(
            p.box.is_crossing and not p.box.draw_as_braid
            and not p.box.draw_as_permutation for p in crossings)
    if n != len(step.wire) * len(step.box.dom if k else step.box.cod) \
            or not directed and not all(
                p.box.draw_as_braid for p in crossings):
        try:
            return source.slide(target, t)
        except ValueError:
            return source.morph(target, t)
    w, h = block.width / 2, block.height / 2
    centres = [Point(d.width - w if step.left != i else w,
                     h if i else d.height - h)
               for i, d in enumerate((source, target))]
    centre = between(centres[0], centres[1], t)
    dx, dy = centres[1].x - centres[0].x, centres[0].y - centres[1].y
    if directed:
        turn = math.sin(math.pi * t) ** 2
        i, j = (0, -1) if step.left else (-1, 0)
        a, b = [between(source.positions[u], target.positions[v], .5)
                for u, v in ((source.dom_nodes[i], target.dom_nodes[i]),
                             (source.cod_nodes[j], target.cod_nodes[j]))]
        middle = between(a, b, .5)
        midpoint = between(centres[0], centres[1], .5)
        centre = centre.shift(*((p - q) * turn
                                for p, q in zip(middle, midpoint)))
        angle = math.atan2(a.y, 2 * abs(a.x - b.x)) * turn
    else:
        turn = 4 * t * (1 - t) if step.box.dom and step.box.cod else 0
        angle = min(config.BRAID_TILT, math.atan2(abs(dx), dy)) * turn
        if any(box.draw_as_braid for box in block.boxes):
            angle /= 2
        margin = min(t, 1 - t)
        angle = min(angle, math.atan2(margin * abs(dx), h),
                    math.atan2(margin * dy, w))
        drawing.add_box_corners()
    angle = math.copysign(angle, dx)
    axis = Point(math.sin(angle), -math.cos(angle))

    def turned(p):
        x, y = p.x - centres[k].x, p.y - centres[k].y
        if directed:
            x *= 1 - turn / 2
        return centre.shift(-x * axis.y - y * axis.x,
                            x * axis.x - y * axis.y)

    positions = {node: turned(p) for node, p in drawing.positions.items()
                 if node.data.get("j") in moving}
    for a, b in zip(source.dom_nodes + source.cod_nodes,
                    target.dom_nodes + target.cod_nodes):
        positions[a] = between(source.positions[a], target.positions[b], t)
    u = min(1., 3 * abs(t - k))
    blend = u * u * (3 - 2 * u)
    for node in drawing.box_dom_nodes + drawing.box_cod_nodes:
        data = drawing.graph.nodes[node]
        data["halo"] = 0 if directed else 7 - 3.5 * blend
        data["reach"] = 1 / (2 + blend)
        if directed:
            data["turn"] = turn
        if node.j in moving:
            data["axis"] = axis
    step.turn_ports(drawing, positions, moving, blend)
    step.straighten(drawing, positions, crossings, k, blend)
    result = drawing.relabel_nodes(positions=positions)
    result.height = positions[drawing.dom_nodes[0]].y
    result.width = source.width + t * (target.width - source.width)
    if directed and any(n.box.draw_as_spider for n in crossings):
        result = mark_crossings(step, result, crossings, k)
    return result


def mark_crossings(step, drawing, crossings, k):
    """
    Place marked crossings where each leg meets the passing strand.
    As the ports retract, this can be on the wire beyond either port.

    >>> from discopy.monoidal import Box, Ty
    >>> X, Y = map(Ty, 'XY')
    >>> f = Box('f', X, X, draw_as_spider=True)
    >>> c = Box('c', X @ Y, Y @ X, draw_as_spider=True,
    ...         draw_as_wires=True, spider_size=20)
    >>> step = BraidSliding(f, Y, left=False, braid=lambda x, y: c)
    >>> assert step.frame(.5).boxes[0].spider_size == 0
    """
    ts = np.linspace(0, 1, 25)[:, None]
    weights = np.hstack(((1 - ts) ** 3, 3 * ts * (1 - ts) ** 2,
                         3 * ts ** 2 * (1 - ts), ts ** 3))

    def extend(nodes):
        return [next(drawing.graph.predecessors(nodes[0])), *nodes,
                next(drawing.graph.successors(nodes[-1]))]

    def sample(nodes):
        return np.vstack([weights @ Backend.slide_curve(drawing, a, b)[0]
                          for a, b in zip(nodes, nodes[1:])])

    def place(mark, leg):
        centre = drawing.positions[dot]
        points = sample(leg + [dot] if k else [dot] + leg)
        hits = intersections(passing, points)
        point = Point(*map(float, hits[0][0])) if hits else centre
        result.positions[mark] = point
        if mark.box.spider_size is not None:
            points_per_unit = config.DRAWING_DEFAULT["points_per_unit"]
            distance = points_per_unit * math.dist(centre, point)
            clearance = 2 * distance - (dot.box.spider_size or 0)
            mark.box.spider_size = max(0, min(mark.box.spider_size,
                                              clearance))

    pairs = [Backend.crossing_wires(n) for n in crossings]
    passing = sample(extend([
        p for pair in pairs for p in pair[int(step.left)]]))
    result = drawing.place(crossings)
    dot = drawing.box_nodes[-1 if k else 0]
    for node, pair in zip(crossings, pairs):
        place(result.box_nodes[node.j], extend(pair[int(not step.left)]))
    return result
