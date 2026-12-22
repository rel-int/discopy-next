"""
The drawings that animate the rewrite steps of :mod:`~discopy.rigid`.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Track

.. autosummary::
    :template: function.rst
    :nosignatures:
    :toctree:

    to_drawing
    nested_bends
    superscript
    snaking
    on_rails
    slide
    glide
    bend_track
    bend_sliding
    rotating_track
    rotating
"""

from __future__ import annotations

import copy
from functools import reduce
from cmath import exp, phase
from collections.abc import Callable
from math import ceil, cos, pi, sin

from networkx import node_connected_component

from discopy import cat, config, monoidal, rewrite, rigid
from discopy.abc import PivotalCategory
from discopy.utils import Node, Point
from discopy.drawing.backend import Backend
from discopy.drawing.planegraph import Drawing, between


def to_drawing(diagram: rigid.Diagram,
               functor: type[monoidal.Functor] | None = None,
               functor_factory: type[monoidal.Functor] | None = None
               ) -> Drawing:
    """
    The drawing of a rigid diagram, see
    :meth:`rigid.Diagram.to_drawing <discopy.rigid.Diagram.to_drawing>`: as
    :meth:`monoidal.Diagram.to_drawing <discopy.monoidal.Diagram.to_drawing>`
    draws it, but for each
    run of nested cups, or of nested caps, e.g. those of
    :meth:`~discopy.rigid.Diagram.cups` and
    :meth:`~discopy.rigid.Diagram.caps`, which is drawn as one matching of
    concentric half circles, see :func:`nested_bends` and
    :meth:`~discopy.drawing.Drawing.planar_matching`.

    Parameters:
        diagram : The diagram to draw.
        functor : Passed to :meth:`~discopy.monoidal.Diagram.to_drawing`.
        functor_factory : Passed to
            :meth:`~discopy.monoidal.Diagram.to_drawing`.

    Example
    -------
    >>> from discopy.rigid import Box, Diagram, Ty
    >>> X, Y = map(Ty, "XY")
    >>> f = Box("f", X, Y @ Y @ Y)
    >>> diagram = f @ (Y @ Y @ Y).r >> Diagram.cups(Y @ Y @ Y,
    ...                                            (Y @ Y @ Y).r)
    >>> print(*(node.box.name for node in diagram.to_drawing().box_nodes))
    f Cup(Y, Y.r) Cup(Y, Y.r) Cup(Y, Y.r)
    >>> diagram.draw(doctest="docs/_static/rigid/nested-cups.svg")

    .. image:: /_static/rigid/nested-cups.svg
        :align: center
    """
    draw = monoidal.Diagram.to_drawing
    pieces, start, k = [], 0, 0
    while k < len(diagram.inside):
        run = nested_bends(diagram, k)
        if not run:
            k += 1
            continue
        if start < k:
            pieces.append(draw(diagram[start:k], functor, functor_factory))
        k += len(run[1])
        (left, (dom, cod), right), pairs = run
        pieces.append(
            Drawing.id(left.to_drawing())
            @ Drawing.planar_matching(dom, cod, pairs, [
                box for layer in diagram.inside[k - len(run[1]):k]
                for box in layer.boxes])
            @ Drawing.id(right.to_drawing()))
        start = k
    if not pieces:
        return draw(diagram, functor, functor_factory)
    if start < len(diagram.inside):
        pieces.append(draw(diagram[start:], functor, functor_factory))
    return reduce(Drawing.then, pieces)


def nested_bends(diagram: rigid.Diagram, k: int) -> tuple[
        tuple[rigid.Ty, tuple[rigid.Ty, rigid.Ty], rigid.Ty],
        list[tuple[int, int]]] | None:
    """
    The longest run of two or more nested cups, or caps, from layer
    ``k``, each layer one bend: the wires left of it, the domain and
    codomain of the run and those right of it, and the pairs of the
    matching it is, in the order of the layers, see
    :meth:`~discopy.drawing.Drawing.planar_matching`.

    Parameters:
        diagram : The diagram.
        k : The layer the run starts at.

    Example
    -------
    >>> from discopy.rigid import Cup, Diagram, Ty
    >>> X, Y = map(Ty, "XY")
    >>> (left, middle, right), pairs = nested_bends(
    ...     Diagram.cups(X @ Y, Y.r @ X.r), 0)
    >>> print(left, "|", *middle, "|", right, "|", pairs)
    Ty() | X @ Y @ Y.r @ X.r Ty() | Ty() | [(1, 2), (0, 3)]
    >>> assert nested_bends(Cup(X, X.r), 0) is None
    """
    def bend(j):
        if j >= len(diagram.inside) or len(diagram.inside[j].boxes) != 1:
            return None
        ((box, offset), ) = diagram.inside[j].boxes_and_offsets
        is_cup = getattr(box, "draw_as_cup", False)
        return (is_cup, offset) if is_cup or getattr(
            box, "draw_as_cap", False) else None
    first = bend(k)
    if first is None:
        return None
    is_cup, offset = first
    m = 1
    while bend(k + m) == (is_cup, offset + (-m if is_cup else m)):
        m += 1
    if m < 2:
        return None
    if is_cup:
        typ, lo = diagram.inside[k].dom, offset - m + 1
        middle = (typ[lo:lo + 2 * m], typ[:0])
    else:
        typ, lo = diagram.inside[k + m - 1].cod, offset
        middle = (typ[:0], typ[lo:lo + 2 * m])
    pairs = [(i, 2 * m - 1 - i) for i in range(m)]
    return ((typ[:lo], middle, typ[lo + 2 * m:]),
            pairs[::-1] if is_cup else pairs)


def superscript(box: cat.Box) -> str:
    """
    The superscript of the label of a box, its rotations, e.g. ``f^r`` for
    ``f.r`` and ``f^ll`` for ``f.l.l``: in a rigid category the corner cut
    off tells a box from its transpose but not ``f.r`` from ``f.l``, see
    :meth:`~discopy.drawing.backend.Backend.draw_box_label`. A box of a
    pivotal category, where ``f.r == f.l``, or of no rigid category, has
    none. It is the default of the ``superscript`` of
    :data:`~discopy.config.BOX_DRAWING_ATTRIBUTES`.

    Parameters:
        box : The box.

    Example
    -------
    >>> from discopy import pivotal
    >>> from discopy.rigid import Box, Ty
    >>> f = Box("f", Ty("X"), Ty("Y"))
    >>> print(repr(superscript(f)), superscript(f.r), superscript(f.l.l))
    '' r ll
    >>> g = pivotal.Box("g", pivotal.Ty("X"), pivotal.Ty("Y"))
    >>> print(repr(superscript(g.r)))
    ''
    """
    if not isinstance(box, rigid.Box) or isinstance(box, PivotalCategory):
        return ""
    return ("r" if box.z > 0 else "l") * abs(box.z)


def snaking(step: rigid.Snaking, t: float) -> Drawing:
    """
    The frame ``t`` of the way through a :class:`~discopy.rigid.Snaking`:
    the wire bends into a snake. In the dagger, each node moves in a
    straight line to the bottom of its wire, and the height to zero, that
    of a wire composed with other drawings, see
    :meth:`~discopy.drawing.Drawing.then`, so that the drawing around the
    snake closes up without a jump at ``t = 1``, where it is the drawing of
    the wire. The caps stay above the cups throughout. The cups and caps
    are ``placed``, so that :meth:`~discopy.drawing.Drawing.then` moves
    none of their ports and the two ends of the wire meet in any context,
    see :meth:`~discopy.drawing.Drawing.strand_end`.

    Parameters:
        step : The step to draw.
        t : The fraction of the way, from ``0`` to ``1``.

    Example
    -------
    >>> from discopy.rigid import Id, Ty, Snaking
    >>> X = Ty("X")
    >>> step = Snaking(X)
    >>> assert snaking(step, 0) == Id(X).to_drawing()
    >>> assert snaking(step, 1) == step.cod.to_drawing()
    >>> middle = snaking(step, .5)
    >>> sorted(p.x for node, p in middle.positions.items()
    ...        if node.kind in ("dom", "cod"))
    [0.375, 1.375]
    >>> middle.height
    1.0
    """
    if not step.is_dagger:
        return snaking(step.dagger(), 1 - t)
    snake, wire = step.dom.to_drawing(), step.cod.to_drawing()
    if t == 1:
        return wire
    strands = snake.graph.to_undirected()
    target = {}
    for node in snake.nodes:
        if node.kind == "dom":
            x = wire.positions[node].x
            for other in node_connected_component(strands, node):
                target[other] = Point(x, 0)
    result = snake.relabel_nodes(positions={
        node: between(p, target[node], t)
        for node, p in snake.positions.items()}).resized(snake, wire, t)
    result.height = (1 - t) * snake.height
    placed = {node: Node("box", j=node.j, box=copy.copy(node.box))
              for node in result.box_nodes}
    for node in placed.values():
        node.box.placed = True
    result = result.relabel_nodes(placed)
    result.boxes = tuple(node.box for node in result.box_nodes)
    return result


class Track:
    """
    A track for a box to travel along, as a train on its rails: a sequence
    of straight legs and arcs of circle, each given by its length and the
    angles, in radians, of its tangent at its two ends, the tangent turning
    at a constant rate along it, e.g. ``(1, -pi / 2, -pi / 2)`` a straight
    leg down. Its points are those of the curve from ``start``, its length
    scaled by ``speed``, e.g. a snake pulled taut, see
    :class:`~discopy.rigid.Rotating`. Its points are complex numbers, ``x +
    y * 1j``.

    Parameters:
        segments : The length and the angles at the ends of each segment.
        start : The point where the track starts.
        speed : The length of the curve along a unit of the track.

    Example
    -------
    >>> from math import pi
    >>> cup = Track([(1, -pi / 2, -pi / 2), (pi, -pi / 2, pi / 2),
    ...              (1, pi / 2, pi / 2)], 2j)
    >>> points = [cup.point(s) for s in (0, 1, 1 + pi / 2, 2 + pi)]
    >>> print(*(complex(round(p.real, 6), round(p.imag, 6)) for p in points))
    2j 1j (1+0j) (2+2j)
    >>> print(round(cup.angle(1 + pi / 2), 6), cup.length == 2 + pi)
    0.0 True
    """
    def __init__(self, segments: list[tuple[float, float, float]],
                 start: complex, speed: float = 1):
        self.segments, self.start, self.speed = segments, start, speed
        self.length = sum(length for length, *_ in segments)

    def locate(self, s: float) -> tuple[int, float]:
        """ The segment of the track at ``s`` and how far along it. """
        for k, (length, *_) in enumerate(self.segments[:-1]):
            if s <= length:
                return k, s
            s -= length
        return len(self.segments) - 1, s

    def angle(self, s: float) -> float:
        """ The angle of the tangent at ``s``. """
        k, u = self.locate(s)
        length, alpha, beta = self.segments[k]
        return alpha + (beta - alpha) * u / length if length else alpha

    def turn(self, s: float) -> float:
        """ How fast the tangent turns at ``s``, in radians per unit. """
        length, alpha, beta = self.segments[self.locate(s)[0]]
        return (beta - alpha) / length if length else 0

    def point(self, s: float) -> complex:
        """ The point at ``s``, the start shifted by the integral of the
        tangent, segment by segment. """
        x, y = self.start.real, self.start.imag
        for k, (length, alpha, beta) in enumerate(self.segments):
            u = min(s, length) if k < len(self.segments) - 1 else s
            rate = (beta - alpha) / length if length else 0
            end = alpha + rate * u
            if abs(rate) > 1e-12:
                x += self.speed * (sin(end) - sin(alpha)) / rate
                y -= self.speed * (cos(end) - cos(alpha)) / rate
            else:
                x += self.speed * u * cos(alpha)
                y += self.speed * u * sin(alpha)
            s -= length
            if s <= 0:
                break
        return complex(x, y)

    def knots(self, start: float, end: float) -> list[float]:
        """
        The points from ``start`` to ``end`` where the cubics of a strand
        along the track meet: the ends of the segments in between, and
        every eighth of a half turn on an arc, so that a cubic between two
        of them is a circle to the eye.

        >>> from math import pi
        >>> cup = Track([(1, -pi / 2, -pi / 2), (pi, -pi / 2, pi / 2)],
        ...             2j)
        >>> print([round(s, 2) for s in cup.knots(.5, 0)])
        [0.5, 0]
        >>> len(cup.knots(0, 1 + pi))
        10
        """
        result, at = {start, end}, 0
        low, high = min(start, end), max(start, end)
        for length, alpha, beta in self.segments:
            pieces = max(1, ceil(abs(beta - alpha) / (pi / 8)))
            for k in range(pieces + 1):
                if low < at + length * k / pieces < high:
                    result.add(at + length * k / pieces)
            at += length
        return sorted(result, reverse=start > end)

    def stops(self, start: float, end: float, n: int) -> list[float]:
        """
        Where the ``n`` nodes of a cup or a cap stand on a strand from
        ``start`` to ``end``: the start, the middle and the end of each arc
        on the way, three nodes an arc, as they stand when the drawing of a
        diagram is laid on the track.

        >>> from math import pi
        >>> cup = Track([(1, -pi / 2, -pi / 2), (pi, -pi / 2, pi / 2),
        ...              (1, pi / 2, pi / 2)], 2j)
        >>> print([round(s, 2) for s in cup.stops(.5, 2 + pi, 3)])
        [1, 2.57, 4.14]
        >>> print([round(s, 2) for s in cup.stops(2 + pi, 0, 3)])
        [4.14, 2.57, 1]
        """
        arcs, at = [], 0
        for length, alpha, beta in self.segments:
            if alpha != beta:
                arcs.append((at, at + length / 2, at + length))
            at += length
        if start > end:
            arcs = [arc[::-1] for arc in arcs[::-1]]
        arcs = [arc for arc in arcs if (arc[2] - start) * (end - start) > 0
                and (arc[0] - end) * (start - end) > 0] or [(end, end, end)]
        result = [stop for arc in arcs for stop in arc][:n]
        return result + result[-1:] * (n - len(result))

    def strand(self, offset: float, start: float, end: float
               ) -> list[complex]:
        """
        The control points of the cubics of the strand ``offset`` to the
        right of the track, from ``start`` to ``end``, each meeting the next
        at a knot, see :meth:`knots`, with the tangent of the strand there.

        >>> from math import pi
        >>> leg = Track([(2, -pi / 2, -pi / 2)], 2j)
        >>> print(*(complex(round(p.real, 6), round(p.imag, 6))
        ...         for p in leg.strand(.5, 0, 2)))
        (0.5+2j) (0.5+1.333333j) (0.5+0.666667j) (0.5+0j)
        """
        def at(s):
            return self.point(s) + self.normal(s) * offset

        def velocity(s):
            return self.tangent(s) * (self.speed - offset * self.turn(s))
        knots, points = self.knots(start, end), [at(start)]
        for a, b in zip(knots, knots[1:]):
            points += [at(a) + velocity(a) * ((b - a) / 3),
                       at(b) - velocity(b) * ((b - a) / 3), at(b)]
        return points

    def tangent(self, s: float) -> complex:
        """ The unit vector of the tangent at ``s``. """
        return exp(1j * self.angle(s))

    def normal(self, s: float) -> complex:
        """ The unit vector to the right of a box travelling down the track,
        i.e. to the left of its tangent. """
        return 1j * self.tangent(s)


def on_rails(diagram: rigid.Diagram, f: rigid.Box, track: Track, s: float,
             bounds: tuple[float, float, float, float] | None = None
             ) -> Drawing:
    """
    The drawing of ``diagram`` with its one box ``f``, or its rotation
    ``f.r``, at ``s`` along a ``track``, turned so that its wires go along
    the track: its inputs towards the start, its outputs towards the end,
    every other wire a strand of the track, see :meth:`Track.strand`, which
    ends where the wire meets the boundary. The box keeps its corner cut at
    its own bottom right as it turns, see
    :meth:`~discopy.drawing.backend.Backend.draw_box`, its ports on the
    track, so that it is aligned with the chord between them, which is the
    tangent at its centre on an arc. Its ``angle``, from ``0`` for ``f``
    upright to ``pi`` for ``f.r``, is that of its node. Each wire is drawn
    along its ``path``, see
    :meth:`~discopy.drawing.backend.Backend.edge_path`.

    Parameters:
        diagram : The diagram whose drawing it is, e.g. ``f`` on a cup.
        f : The box, the other boxes being cups and caps.
        track : The track.
        s : How far along the track the box is.
        bounds : The rectangle drawn, the one that holds the drawing by
            default, so that a track drawn with bounds stays in place while
            the box travels along it.

    Example
    -------
    >>> from math import pi
    >>> from discopy.rigid import Box, Cup, Ty
    >>> X, Y = map(Ty, "XY")
    >>> f = Box("f", X, Y)
    >>> cup = Track([(1, -pi / 2, -pi / 2), (pi, -pi / 2, pi / 2),
    ...              (1, pi / 2, pi / 2)], 2j)
    >>> upright = on_rails(f @ Y.r >> Cup(Y, Y.r), f, cup, .5)
    >>> turned = on_rails(X @ f.r >> Cup(X, X.r), f, cup, 1.5 + pi)
    >>> for drawing in upright, turned:
    ...     print(round(drawing.graph.nodes[drawing.box_nodes[0]]["angle"], 6),
    ...           [(round(p.x, 2), round(p.y, 2))
    ...            for n, p in drawing.positions.items() if n.kind == "dom"])
    0.0 [(0.75, 2.5), (2.75, 2.5)]
    3.141593 [(0.5, 2.5), (2.5, 2.5)]

    Without ``bounds``, each drawing is the rectangle that holds it, so the
    track is in place only for the same rectangle, e.g. that of
    :func:`bend_sliding`.
    """
    drawing = diagram.to_drawing()
    box_node = next(node for node in drawing.box_nodes
                    if not node.box.draw_as_wires)
    j, rotated = box_node.j, f not in diagram.boxes
    width, height = (max(len(f.dom), len(f.cod), 1) - 1) / 2 + .25, .25
    ends = (track.point(max(s - height, 0)),
            track.point(min(s + height, track.length)))
    chord = ends[1] - ends[0]
    turn, centre = 1j * chord / abs(chord), (ends[0] + ends[1]) / 2

    def strand_of(port):  # its offset and whether it goes to the start
        side = (port.kind == "box_dom") != rotated
        n = len(f.dom if side else f.cod)
        return (n - 1 - port.i if rotated else port.i) - (n - 1) / 2, side

    def edge(offset, axis, sign):  # where a strand leaves the box
        def ahead(u):
            point = track.point(u) + track.normal(u) * offset
            return ((point - centre) / axis).real - height
        low = high = s
        while ahead(high) < 0 and 0 < high < track.length:
            low, high = high, min(max(high + sign / 10, 0), track.length)
        for _ in range(30):
            low, high = (low, (low + high) / 2) if ahead(
                (low + high) / 2) >= 0 else ((low + high) / 2, high)
        return high

    def across(port, node):  # the other end of a strand of a matching
        n, box = len(node.box.dom), node.box
        a = port.i if port.kind == "box_dom" else n + port.i
        b = next(sum(pair) - a for pair in box.pairs if a in pair)
        return Node("box_dom", i=b, j=node.j, x=box.dom[b]) if b < n\
            else Node("box_cod", i=b - n, j=node.j, x=box.cod[b - n])
    ports = [node for node in drawing.nodes
             if node.kind in ("box_dom", "box_cod") and node.j == j]
    positions, paths = {box_node: centre}, {}
    corners = [centre + turn * (x * width + y * height * 1j)
               for x in (-1, 1) for y in (-1, 1)]
    strands = drawing.graph.to_undirected()
    strands.remove_node(box_node)
    for port in ports:
        offset, side = strand_of(port)
        axis = turn * (1j if side else -1j)
        end, sign = (0, -1) if side else (track.length, 1)
        near = edge(offset, axis, sign)
        positions[port] = track.point(near) + track.normal(near) * offset
        chain = [port]
        while len(chain) == 1 or chain[-1].kind not in ("dom", "cod"):
            chain.append(across(*chain[-2:]) if chain[-1].kind == "box"
                         and chain[-1].box.draw_as_matching else next(
                             node for node in strands[chain[-1]]
                             if node not in chain))
        stops = [near] + [
            min(stop, near) if side else max(stop, near)
            for stop in track.stops(near, end, len(chain) - 2)] + [end]
        for k, (u, v) in enumerate(zip(chain, chain[1:])):
            strand = track.strand(offset, stops[k], stops[k + 1])
            positions[v] = strand[-1]
            if drawing.graph.has_edge(u, v):
                paths[u, v] = strand
            else:
                paths[v, u] = strand[::-1]
    points = list(positions.values()) + corners + [
        p for path in paths.values() for p in path]
    x0, y0, x1, y1 = bounds or (
        min(p.real for p in points) - .5, min(p.imag for p in points) - .25,
        max(p.real for p in points) + .5, max(p.imag for p in points) + .25)
    result = drawing.relabel_nodes(positions={
        node: Point(positions[node].real - x0, positions[node].imag - y0)
        for node in drawing.nodes})
    result.width, result.height = x1 - x0, y1 - y0
    for node in result.dom_nodes + result.cod_nodes:
        result.positions[node] = Point(result.positions[node].x, (
            result.height if node.kind == "dom" else 0))
    for (source, target), path in paths.items():
        anchor = "target" if source.kind in ("dom", "cod", "box") else "source"
        origin = positions[source if anchor == "source" else target]
        result.graph.edges[source, target].update(anchor=anchor, path=[
            ((p - origin).real, (p - origin).imag) for p in path])
    angle = phase(turn) % (2 * pi)
    result.graph.nodes[box_node].update(
        angle=angle,
        superscript=(superscript(f.rotate()), angle / pi))
    return result


def slide(terms: tuple[rigid.Diagram, rigid.Diagram], f: rigid.Box,
          rail: Callable[[float], Drawing], t: float) -> Drawing:
    """
    The frame ``t`` of the way through a slide of the box ``f`` from the
    term ``terms[0]`` to ``terms[1]``, its rotation: gliding from the
    drawing of the first onto the ``rail`` at ``0`` for the first
    :data:`~discopy.config.GLIDE` of the way, along it for the middle and
    off it at ``1`` onto the drawing of the second, turned half way round,
    see :func:`glide`. The corner of the box cut off grows or shrinks from
    the size it has in the drawing of the first term to that of the second,
    see :meth:`~discopy.drawing.Drawing.asymmetry`, so that the frames
    start and end as the terms are drawn: ``f`` is cut at its bottom right
    only when some other box is, and ``f.r`` always at its top left, the
    same corner turned half way round.

    >>> from discopy.rigid import Box, CupSliding, Ty
    >>> X = Ty("X")
    >>> f = Box("f", X, X)
    >>> step, track = CupSliding(f), bend_track(CupSliding(f))
    >>> def rail(u):
    ...     term = step.dom if u < .5 else step.cod
    ...     return on_rails(term, f, track, .5 + u * (track.length - 1))
    >>> frames = [slide((step.dom, step.cod), f, rail, t) for t in (0, .5, 1)]
    >>> print(*(frame.asymmetry() for frame in frames))
    0.0 0.0625 0.125
    """
    if t < config.GLIDE:
        result = glide(terms[0].to_drawing(), rail(0), t / config.GLIDE)
    elif t > 1 - config.GLIDE:
        end = terms[1].to_drawing()
        box_node = next(node for node in end.box_nodes
                        if not node.box.draw_as_wires)
        end.graph.nodes[box_node].update(
            angle=pi, superscript=(superscript(f.rotate()), 1.))
        result = glide(rail(1), end, (t - 1 + config.GLIDE) / config.GLIDE)
    else:
        result = rail((t - config.GLIDE) / (1 - 2 * config.GLIDE))
    start, end = (term.to_drawing().asymmetry() for term in terms)
    result.graph.graph["asymmetry"] = start + t * (end - start)
    return result


def glide(start: Drawing, end: Drawing, t: float) -> Drawing:
    """
    The drawing ``t`` of the way from ``start`` to ``end``, two drawings of
    one diagram, every node and every cubic of every wire, see
    :meth:`~discopy.drawing.backend.Backend.wire_paths`, moving in a
    straight line, a wire of fewer cubics split into as many: e.g. from the
    drawing of a diagram to the first frame of a box on rails, see
    :func:`on_rails`, so that a slide starts where the drawing of its
    domain is and ends where that of its codomain is.

    >>> from discopy.rigid import Box, CupSliding, Ty
    >>> X, Y = map(Ty, "XY")
    >>> f = Box("f", X, Y)
    >>> step = CupSliding(f)
    >>> start, end = step.dom.to_drawing(), step.frame(.2)
    >>> assert glide(start, end, 0) == start and glide(start, end, 1) == end
    """
    def split(cubic):
        a, b, c, d = cubic
        ab, bc, cd = (a + b) / 2, (b + c) / 2, (c + d) / 2
        abc, bcd = (ab + bc) / 2, (bc + cd) / 2
        middle = (abc + bcd) / 2
        return [[a, ab, abc, middle], [middle, bcd, cd, d]]

    def longer(chain, n):
        while len(chain) < n:
            k = max(range(len(chain)),
                    key=lambda k: abs(chain[k][-1] - chain[k][0]))
            chain = chain[:k] + split(chain[k]) + chain[k + 1:]
        return chain
    result = start.relabel_nodes(positions={
        node: between(p, end.positions[node], t)
        for node, p in start.positions.items()})
    result.width = start.width + t * (end.width - start.width)
    result.height = start.height + t * (end.height - start.height)
    ends = Backend.wire_paths(start), Backend.wire_paths(end)
    for edge in ends[0].keys() & ends[1].keys():
        n = max(len(ends[0][edge]), len(ends[1][edge]))
        chain = [[a + t * (b - a) for a, b in zip(*cubics)] for cubics in zip(
            longer(ends[0][edge], n), longer(ends[1][edge], n))]
        source = edge[0]
        anchor = "target" if source.kind in ("dom", "cod", "box") else "source"
        origin = complex(*result.positions[edge[anchor == "target"]])
        points = [chain[0][0]] + [p for cubic in chain for p in cubic[1:]]
        result.graph.edges[edge].update(anchor=anchor, path=[
            ((p - origin).real, (p - origin).imag) for p in points])
    for node in result.box_nodes:
        angles = [d.graph.nodes[node].get("angle") for d in (start, end)]
        if None not in angles:
            result.graph.nodes[node]["angle"] = angles[0] + t * (
                angles[1] - angles[0])
        elif angles != [None, None]:
            result.graph.nodes[node]["angle"] = next(
                a for a in angles if a is not None)
    for node in result.box_nodes:
        labels = [d.graph.nodes[node].get("superscript") for d in (start, end)]
        if None not in labels:
            result.graph.nodes[node]["superscript"] = (labels[1][0], labels[0][
                1] + t * (labels[1][1] - labels[0][1]))
    return result


def bend_track(step: rigid.BendSliding) -> Track:
    """
    The cup or the cap a box slides round, its legs one wire long and its
    radius that of the drawing of a cup, half a wire, or wide enough for
    the strands of every wire of the box: a :class:`~discopy.rigid.CupSliding`
    goes down its left leg, a :class:`~discopy.rigid.CapSliding` goes up
    the right leg of the cup upside down.

    Parameters:
        step : The slide.

    Example
    -------
    >>> from discopy.rigid import Box, CapSliding, CupSliding, Ty
    >>> X = Ty("X")
    >>> cup, cap = (bend_track(slide(Box("f", X, X)))
    ...             for slide in (CupSliding, CapSliding))
    >>> print(cup.point(0), cap.point(0), len(cap.segments))
    1j 0j 3
    >>> print(bend_track(CupSliding(Box("f", X @ X, X))).length == 2 + pi)
    True
    """
    radius = max(len(step.f.dom), len(step.f.cod), 1) / 2
    if isinstance(step, rigid.CupSliding):
        return Track([(1, -pi / 2, -pi / 2), (pi * radius, -pi / 2, pi / 2),
                      (1, pi / 2, pi / 2)], 1j)
    return Track([(1, pi / 2, pi / 2), (pi * radius, pi / 2, -pi / 2),
                  (1, -pi / 2, -pi / 2)], 0j)


def bend_sliding(step: rigid.BendSliding, t: float) -> Drawing:
    """
    The frame ``t`` of the way through a :class:`~discopy.rigid.CupSliding`
    or a :class:`~discopy.rigid.CapSliding`: the box at ``t`` of the way
    along the bend, see :func:`on_rails` and :func:`bend_track`, the bend
    in place throughout: the domain until it is half way, the codomain
    after. The box starts and ends half way down a leg, and the frames are
    drawn in the rectangle of the bend with room for the box to turn round
    it, its legs reaching the boundary, as in the drawing of a box on a
    cup. The first and the last fifth glide from the drawing of the domain
    onto the track and off it onto that of the codomain, see :func:`glide`,
    so that the slide starts and ends where the steps around it do. A
    diagram of more than one box slides as an ordinary equation.

    Parameters:
        step : The slide.
        t : The fraction of the way, from ``0`` to ``1``.

    Example
    -------
    >>> from discopy.rigid import Box, CupSliding, Ty
    >>> X, Y = map(Ty, "XY")
    >>> step = CupSliding(Box("f", X, Y))
    >>> start, middle, end = (bend_sliding(step, t) for t in (0, .5, 1))
    >>> assert start == step.dom.to_drawing()
    >>> assert end == step.cod.to_drawing()
    >>> print(*(round(frame.graph.nodes[frame.box_nodes[0]]["angle"], 6)
    ...         for frame in (start, middle, end)))
    0.0 1.570796 3.141593
    >>> assert bend_sliding(step.dagger(), .25) == bend_sliding(step, .75)
    """
    if not isinstance(step.f, rigid.Box) or step.f.rotate() == step.f:
        return rewrite.Equation.frame(step, t)
    track, t = bend_track(step), 1 - t if step.is_dagger else t
    forward = (step.cod, step.dom) if step.is_dagger else (
        step.dom, step.cod)
    is_cup = isinstance(step, rigid.CupSliding)
    radius = margin = max(len(step.f.dom), len(step.f.cod), 1) / 2
    bounds = (-margin, -radius - margin, 2 * radius + margin, 1) if is_cup\
        else (-margin, 0, 2 * radius + margin, 1 + radius + margin)
    start = track.segments[0][0] / 2
    travel = track.length - 2 * start

    def rail(u):
        s = start + travel * (u if is_cup else 1 - u)
        return on_rails(forward[int(u >= .5)], step.f, track, s, bounds)
    return slide(forward, step.f, rail, t)


def rotating_track(step: rigid.Rotating, t: float) -> Track:
    """
    The snake at ``t`` of the way to a straight wire: up, over a cap,
    down through the box, round a cup and up again, every tangent
    turning towards up, the curve shrinking to a third of its length,
    see :class:`~discopy.rigid.Rotating`.

    Parameters:
        step : The step.
        t : The fraction of the way, from ``0`` to ``1``.

    Example
    -------

    >>> from discopy.rigid import Box, Rotating, Ty
    >>> X = Ty("X")
    >>> track = rotating_track(Rotating(Box("f", X, X)), 1)
    >>> print(round(track.angle(0), 6), round(track.angle(7), 6))
    1.570796 1.570796
    """
    radius = (max(len(step.f.dom), len(step.f.cod), 1) - 1) / 2 + 1
    up, down = pi / 2, -pi / 2
    leg = radius + 2.5
    snake = [(leg, up, up), (pi * radius, up, down), (2, down, down),
             (pi * radius, down, up), (leg, up, up)]
    return Track([(length, (1 - t) * a + t * up, (1 - t) * b + t * up)
                  for length, a, b in snake], 0j, speed=1 - 2 * t / 3)


def rotating(step: rigid.Rotating, t: float) -> Drawing:
    """
    The frame ``t`` of the way through a :class:`~discopy.rigid.Rotating`:
    the snake at ``t`` of the way to a straight wire, the box in the middle
    of it, see :func:`rotating_track`, gliding from the drawing of the
    transpose and onto that of the rotation, see :func:`glide`.

    Parameters:
        step : The step.
        t : The fraction of the way, from ``0`` to ``1``.

    Example
    -------

    >>> from discopy.rigid import Box, Rotating, Ty
    >>> X = Ty("X")
    >>> step = Rotating(Box("f", X, X))
    >>> for t in (0, 1):
    ...     frame = rotating(step, t)
    ...     print(*(round(angle, 6) for _, angle in
    ...             frame.graph.nodes(data="angle") if angle is not None))
    0.0
    3.141593
    """
    t = 1 - t if step.is_dagger else t
    terms = (step.cod, step.dom) if step.is_dagger else (
        step.dom, step.cod)

    def rail(u):
        track = rotating_track(step, u)
        return on_rails(
            terms[int(u >= .5)], step.f, track, track.length / 2)
    return slide(terms, step.f, rail, t)
