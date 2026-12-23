# -*- coding: utf-8 -*-

"""
Ribbons as strips in space: surfaces of constant width, each a centre line
in three dimensions with a unit director across it, relaxed by physical
simulation and seen from above, see :func:`simulate`.

A dual rail drawing, see :meth:`~discopy.balanced.Diagram.to_braided`, is
read as one strip by :func:`centreline`: its wires, braids, folds, twists
and boxes are pieces of one ribbon, lying flat in the page but where it
crosses itself or turns over. The frames of a rewrite step between two such
drawings are the equilibria of the strip, from one drawing to the other, so
that a ribbon pulled straight turns its loop into a twist as a real ribbon
would, see :class:`~discopy.traced.balanced.Yanking`.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Strip
    Path

.. admonition:: Functions

    .. autosummary::
        :template: function.rst
        :nosignatures:
        :toctree:

        centreline
        simulate
"""

from __future__ import annotations

from dataclasses import dataclass, field
from functools import lru_cache
from math import acos, ceil, pi

import numpy as np

from discopy.config import DRAWING_DEFAULT, RIBBON_FOLD_DEPTH
from discopy.utils import Node, Point
from discopy.drawing import string

#: The weights of the energy of a strip, see :func:`relax`.
WEIGHTS = {
    "stretch": 3e3,  # the length of a box
    "slack": 1.,  # the length of the rest of it, as it shortens
    "spacing": 10.,  # its nodes spread along it as they started
    "bend": .02,  # the curvature of its centre line
    "twist": .01,  # the turn of its director along it
    "flat": .5,  # its director out of the page, i.e. turned edge on
    "lift": 50.,  # its centre line out of the page
    "unit": 1e3,  # its director a unit vector
    "normal": 1e3,  # its director across its centre line
    "repel": 3e3,  # its pieces kept apart
    "anchor": 1e2,  # each node pulled to where the drawing has it
}

#: How far apart a strip keeps the pieces of its centre line that cross.
GAP = .08

#: How much of the way to the next crossing of its rails the rail behind
#: is broken for, either side of a crossing, as in a twist, where it is
#: ``.15`` of the strand of half a twist, see
#: :meth:`~discopy.drawing.backend.Backend.draw_dual_rail_twist`.
RAIL_GAP = .116

#: The furthest the next crossing of the rails counts for, about the length
#: of a twist, so that the rail behind a crossing far from any other is
#: broken no further than in a twist.
TWIST_LENGTH = .5

#: How far past the edge of a piece of the strip in front the piece behind
#: it stops, as a ribbon under another stops in a braid, see
#: :meth:`~discopy.drawing.backend.Backend.draw_dual_rail_braid`.
UNDER_GAP = .022

#: How long the edges of a strip are, at most, in either drawing.
SPACING = .04

#: How thick a strip is, a fraction of its width: its edge shows as a band
#: of that width where it turns edge on.
THICKNESS = .1


@dataclass
class Path:
    """
    The centre line of a ribbon in space, sampled densely along it.

    Parameters:
        points : The points of the centre line, an array of shape ``(n, 3)``,
            the third coordinate out of the page.
        directors : The unit vector across the ribbon at each point, from
            its left rail to its right rail as it goes.
        boxes : The pairs of indices of the points that start and end each
            box on it, with the box and its width.
        ends : The ports of the drawing that the path starts and ends at,
            as a kind, ``"dom"`` or ``"cod"``, and the index of the ribbon.
        crossings : The pairs of indices of the points that start and end
            each pass through a braid, with the position of the braid.
        twists : The pairs of indices of the points that start and end each
            twist.

    Example
    -------
    >>> path = Path(np.array([[0, 0, 0], [0, -1, 0.]]),
    ...             np.tile([1., 0, 0], (2, 1)))
    >>> path.boxes, path.ends, path.crossings, path.twists
    ([], (), [], [])
    """
    points: np.ndarray
    directors: np.ndarray
    boxes: list = field(default_factory=list)
    ends: tuple = ()
    crossings: list = field(default_factory=list)
    twists: list = field(default_factory=list)

    @property
    def lengths(self) -> np.ndarray:
        """ The arc length of the path at each of its points, in the page.

        >>> path = Path(np.array([[0, 0, 0], [3, 4, 0.]]), np.zeros((2, 3)))
        >>> path.lengths.tolist()
        [0.0, 5.0]
        """
        steps = np.linalg.norm(np.diff(self.points[:, :2], axis=0), axis=1)
        return np.concatenate([[0], np.cumsum(steps)])


def ribbon_ports(drawing) -> dict:
    """
    The ports of the ribbons of a dual rail drawing, i.e. the middle of each
    pair of rails, keyed by its kind, the index of its box and of its ribbon.

    >>> from discopy.balanced import Ty, Twist
    >>> ports = ribbon_ports(Twist(Ty("X")).to_braided().to_drawing())
    >>> ports["dom", None, 0], ports["cod", None, 0]
    (Point(x=0.625, y=1), Point(x=0.625, y=0))
    """
    ports = {}
    for node, point in drawing.positions.items():
        if node.kind in ("dom", "cod", "box_dom", "box_cod"):
            key = (node.kind, node.data.get("j"), node.i // 2)
            ports.setdefault(key, []).append(point)
    return {key: Point(sum(p.x for p in ps) / len(ps), ps[0].y)
            for key, ps in ports.items()}


def bezier(points, us):
    """ The points of the cubic Bezier with control ``points`` at ``us``.

    >>> bezier([(0, 0), (0, 1), (1, 1), (1, 0)], [0, .5, 1]).tolist()
    [[0.0, 0.0], [0.5, 0.75], [1.0, 0.0]]
    """
    p = np.array(points, dtype=float)
    us = np.asarray(us)[:, None]
    return ((1 - us) ** 3 * p[0] + 3 * (1 - us) ** 2 * us * p[1]
            + 3 * (1 - us) * us ** 2 * p[2] + us ** 3 * p[3])


def twist_angle(v: float) -> float:
    """
    The angle a ribbon has turned a fraction ``v`` of the way down a
    :class:`~discopy.balanced.DualRailTwist` as it is drawn, each half of it
    a pair of braid strands, see
    :meth:`~discopy.drawing.backend.Backend.draw_dual_rail_twist`: its rails
    are the cosine of the angle apart.

    >>> twist_angle(0), twist_angle(.5), round(twist_angle(1), 6)
    (0.0, 3.141592653589793, 6.283185)
    """
    half, q = (0, 2 * v) if v < .5 else (1, 2 * v - 1)
    low, high = 0., 1.  # The height of a strand is 3u(1-u)/2 + u^3.
    for _ in range(50):
        u = (low + high) / 2
        low, high = (u, high) if 1.5 * u * (1 - u) + u ** 3 < q else (low, u)
    u = (low + high) / 2
    angle = acos(max(-1., min(1., 1 - 2 * (3 * u ** 2 - 2 * u ** 3))))
    return angle + pi * half


def centreline(drawing, samples: int = 64) -> Path:
    """
    The ribbon of a dual rail drawing of one ribbon as a path, from the
    first of its ends: its wires are straight, its braids are the strands of
    their centres, one over the other, its cups and caps are the half
    ellipses between their folds and its twists turn its director a full
    circle as they are drawn, see :func:`twist_angle`. A box is straight.

    Parameters:
        drawing : A dual rail drawing of one ribbon.
        samples : The number of points on each piece.

    Example
    -------
    >>> from discopy.balanced import Ty, Twist
    >>> path = centreline(Twist(Ty("X")).to_braided().to_drawing())
    >>> path.ends, round(float(path.lengths[-1]), 6)
    ((('dom', 0), ('cod', 0)), 1.0)
    >>> (path.directors[[0, -1]].round(6) + 0.).tolist()
    [[1.0, 0.0, 0.0], [1.0, 0.0, 0.0]]
    """
    ports, links = ribbon_ports(drawing), {}
    for a, b in drawing.graph.edges:
        if "i" in a.data and "i" in b.data and a.i % 2 == 0:
            ka, kb = ((n.kind, n.data.get("j"), n.i // 2) for n in (a, b))
            links[ka], links[kb] = kb, ka
    inside = {}
    for j, box in enumerate(drawing.boxes):
        if getattr(box, "draw_as_dual_rail_braid", False):
            pairs = [(("box_dom", j, 0), ("box_cod", j, 1)),
                     (("box_dom", j, 1), ("box_cod", j, 0))]
        elif getattr(box, "draw_as_dual_rail_cup", False):
            pairs = [(("box_dom", j, 0), ("box_dom", j, 1))]
        elif getattr(box, "draw_as_dual_rail_cap", False):
            pairs = [(("box_cod", j, 0), ("box_cod", j, 1))]
        else:
            pairs = [(("box_dom", j, 0), ("box_cod", j, 0))]
        for a, b in pairs:
            inside[a], inside[b] = (j, b), (j, a)
    ends = sorted((key for key in ports if key[0] in ("dom", "cod")),
                  key=lambda key: (key[0] != "dom", key[2]))
    start = ends[0]
    cornered = drawing.relabel_nodes()
    cornered.add_box_corners()
    width = DRAWING_DEFAULT["ribbon_width"]
    us = np.linspace(0, 1, samples + 1)
    points, hints, angles, boxes, crossings, twists = [], [], [], [], [], []

    def add(xy, z=None, angle=None):
        n = len(xy)
        points.append(np.column_stack([xy, np.zeros(n)]))
        hints.append(np.zeros(n) if z is None else z)
        angles.append(np.full(n, np.nan) if angle is None else angle)
    port = start
    while True:
        other = links[port]
        add(np.array([ports[port], ports[other]]) * 1.)
        if other[0] in ("dom", "cod"):
            port = other
            break
        j, port = inside[other]
        box, a, b = drawing.boxes[j], ports[other], ports[port]
        down = other[0] == "box_dom"
        if getattr(box, "draw_as_dual_rail_braid", False):
            top, bottom = (a, b) if down else (b, a)
            middle = drawing.positions[Node("box", box=box, j=j)].y
            xy = bezier([top, (top.x, middle), (bottom.x, middle), bottom], us)
            xy = xy if down else xy[::-1]
            under = (top.x < bottom.x) != box.is_dagger
            first = sum(map(len, points))
            add(xy, (-1 if under else 1) * GAP / 2 * np.sin(pi * us))
            crossings.append((first, first + len(us) - 1, Point(
                (top.x + bottom.x) / 2, middle)))
        elif getattr(box, "draw_as_dual_rail_cup", False)\
                or getattr(box, "draw_as_dual_rail_cap", False):
            sign = -1 if box.draw_as_dual_rail_cup else 1
            rails = sorted(p.x for node, p in drawing.positions.items()
                           if node.kind == ("box_dom" if sign < 0 else
                                            "box_cod") and node.j == j)
            outer = min((rails[3] - rails[0]) / 2, RIBBON_FOLD_DEPTH)
            depth = outer - (rails[1] - rails[0]) / 2
            left, right = sorted((a, b))
            middle, radius = (left.x + right.x) / 2, (right.x - left.x) / 2
            theta = pi * us
            xy = np.column_stack([middle - radius * np.cos(theta),
                                  a.y + sign * depth * np.sin(theta)])
            add(xy if a.x < b.x else xy[::-1])
        else:
            xy = np.array([(a.x + (b.x - a.x) * u, a.y + (b.y - a.y) * u)
                           for u in us])
            if getattr(box, "draw_as_dual_rail_twist", False):
                sign = -1 if box.is_dagger else 1
                angle = np.array([sign * twist_angle(u if down else 1 - u)
                                  for u in us])
                first = sum(map(len, points))
                twists.append((first, first + len(us) - 1))
                add(xy, angle=angle)
            else:
                start_index = sum(map(len, points))
                add(xy)
                corners = [p.x for node, p in cornered.positions.items()
                           if node.kind.startswith("box-corner")
                           and node.j == j]
                boxes.append((start_index, start_index + len(us) - 1, box,
                              max(corners) - min(corners) if corners
                              else 2 * width))
    xyz = np.concatenate(points)
    xyz[:, 2] = np.concatenate(hints)
    angle = np.concatenate(angles)
    tangents = np.gradient(xyz[:, :2], axis=0)
    norms = np.linalg.norm(tangents, axis=1)
    norms[norms == 0] = 1
    tangents /= norms[:, None]
    flat = np.column_stack([-tangents[:, 1], tangents[:, 0],
                            np.zeros(len(xyz))])  # z cross t
    directors, last = np.zeros_like(xyz), None
    for k in range(len(xyz)):
        d = flat[k] if np.isnan(angle[k]) else np.array(
            [np.cos(angle[k]), 0, np.sin(angle[k])])
        if last is not None and d @ last < 0:
            d = -d
        directors[k] = last = d
    return Path(xyz, directors, boxes, (start[::2], port[::2]), crossings,
                twists)


def resample(path: Path, counts: list[int]) -> tuple[np.ndarray, ...]:
    """
    The nodes of a strip on a path: each piece of it between its boxes, and
    each box, split into ``counts`` edges of the same length, the points
    and the directors of the path at their ends, and their arc lengths.

    >>> path = Path(np.array([[0, 0, 0], [0, -2, 0.]]),
    ...             np.array([[1, 0, 0], [1, 0, 0.]]))
    >>> points, directors, marks = resample(path, [4])
    >>> points[:, 1].tolist()
    [0.0, -0.5, -1.0, -1.5, -2.0]
    """
    lengths = path.lengths
    cuts = [0] + [k for start, end, *_ in path.boxes for k in (start, end)]\
        + [len(lengths) - 1]
    marks = [lengths[0]]
    for (a, b), n in zip(zip(cuts, cuts[1:]), counts):
        marks += list(np.linspace(lengths[a], lengths[b], n + 1)[1:])
    marks = np.array(marks)
    keep = np.concatenate([[True], np.diff(lengths) > 0])
    xs = lengths[keep]
    points = np.column_stack([np.interp(marks, xs, path.points[keep, k])
                              for k in range(3)])
    directors = np.column_stack([
        np.interp(marks, xs, path.directors[keep, k]) for k in range(3)])
    directors /= np.linalg.norm(directors, axis=1)[:, None]
    return points, directors, marks


def piece_lengths(path: Path) -> list[float]:
    """ The lengths of the pieces of a path between and along its boxes.

    >>> from discopy.balanced import Ty, Box
    >>> path = centreline(Box("f", Ty("X"), Ty("X")).to_braided().to_drawing())
    >>> [round(float(length), 6) for length in piece_lengths(path)]
    [0.25, 0.5, 0.25]
    """
    lengths = path.lengths
    cuts = [0] + [k for start, end, *_ in path.boxes for k in (start, end)]\
        + [len(lengths) - 1]
    return [lengths[b] - lengths[a] for a, b in zip(cuts, cuts[1:])]


def twist_angles(centre: np.ndarray, director: np.ndarray, start: float = 0.
                 ) -> tuple[np.ndarray, ...]:
    """
    The angle of a ``director`` about the ``centre`` line at each node, from
    the page, unwrapped along it from near ``start``, with the frame it is
    measured in and how far the centre line lies along the page there, e.g.
    a strip measured about the centre line of the drawing it is pulled to.

    >>> n = 5
    >>> angle = np.linspace(0, 2 * pi, n)
    >>> centre = np.column_stack([np.zeros(n), -np.arange(n), np.zeros(n)])
    >>> director = np.column_stack([np.cos(angle), 0 * angle, np.sin(angle)])
    >>> (twist_angles(centre, director)[0] / pi).round(6).tolist()
    [0.0, 0.5, 1.0, 1.5, 2.0]
    """
    tangent = np.gradient(centre, axis=0)
    tangent /= np.linalg.norm(tangent, axis=1)[:, None]
    flat = np.column_stack([-tangent[:, 1], tangent[:, 0],
                            np.zeros(len(tangent))])
    along = np.linalg.norm(flat, axis=1)
    first = flat / np.maximum(along, 1e-9)[:, None]
    second = np.cross(tangent, first)
    angles = np.unwrap(np.arctan2((director * second).sum(1),
                                  (director * first).sum(1)))
    angles += 2 * pi * np.round((start - angles[0]) / (2 * pi))
    return angles, first, second, along


class Energy:
    """
    The energy of a strip of ``n`` nodes as a sum of squares, with its
    gradient and the Hessian of Gauss and Newton, see :func:`relax`: its
    centre line is pulled with the ``tension`` along its flexible edges,
    whose lengths keep the proportions of ``rest`` and, weakly, the lengths
    themselves, while a rigid edge, that of a box, keeps its length, as does
    each piece between boxes. It bends, its director turns along it, and
    each leaves the page at a cost, see :data:`WEIGHTS`, while its pieces
    are kept :data:`GAP` apart. The ``anchors`` pull each node to a drawing.

    Parameters:
        rest : The length of each edge, in proportion for a flexible one.
        rigid : Whether each node is on a box, whose edges are rigid.
        free : Which coordinates of the centre line and of the director of
            each node may move, two arrays of shape ``(n, )``.
        tension : The pull along the strip.
        anchors : Triples of a weight and the targets of the centre line
            and of the angles of its director, see :func:`twist_angles`.
        weights : The weights of each term, see :data:`WEIGHTS`.
        width : The width of the strip.

    Example
    -------
    A straight strip, flat in the page, costs nothing, and bent it does:

    >>> n = 5
    >>> centre = np.column_stack([np.zeros(n), -np.linspace(0, 1, n),
    ...                           np.zeros(n)])
    >>> director = np.tile([1., 0, 0], (n, 1))
    >>> free = np.ones(n, bool)
    >>> free[[0, n - 1]] = False
    >>> energy = Energy(np.full(n - 1, .25), np.zeros(n, bool), (free, free))
    >>> residual = energy(centre, director, jacobian=False)
    >>> round(float(residual @ residual), 6)
    0.0
    >>> centre[2, 0] = .1
    >>> residual = energy(centre, director, jacobian=False)
    >>> assert residual @ residual > 0
    """
    # pylint: disable-next=too-many-arguments
    def __init__(self, rest, rigid, free, tension=0.,
                 anchors=(), weights=None, width=DRAWING_DEFAULT[
                     "ribbon_width"]):
        self.rest, self.rigid, self.free = rest, rigid, free
        self.width = width
        self.tension, self.anchors = tension, anchors
        self.weights = dict(WEIGHTS, **(weights or {}))
        n, columns = len(rigid), 0
        self.columns = [-np.ones((n, 3), int) for _ in (0, 1)]
        for k, mask in enumerate(free):
            for i in np.nonzero(mask)[0]:
                self.columns[k][i] = range(columns, columns + 3)
                columns += 3
        self.size = columns

    def apply(self, centre, director, step):
        """ The strip moved by a ``step`` of its free coordinates. """
        centre, director = centre.copy(), director.copy()
        for array, columns, mask in zip(
                (centre, director), self.columns, self.free):
            array[mask] += step[columns[mask]]
        return centre, director

    # pylint: disable-next=too-many-locals,too-many-statements
    def __call__(self, centre, director, jacobian=True):
        """
        The residuals of the strip, then, if ``jacobian``, their Jacobian
        and the geometric stiffness of its tension.
        """
        weights, h, (cols_c, cols_d) = self.weights, self.rest, self.columns
        residuals, rows, cols, values = [], [], [], []

        def block(residual, entries):
            base = sum(map(len, residuals))
            residuals.append(residual)
            for index, value in entries:
                value = np.broadcast_to(value, residual.shape)
                ok = index >= 0
                rows.append(base + np.nonzero(ok)[0])
                cols.append(index[ok])
                values.append(value[ok])
        n = len(centre)
        hn = np.concatenate([[h[0]], (h[1:] + h[:-1]) / 2, [h[-1]]])
        e = centre[1:] - centre[:-1]
        length = np.linalg.norm(e, axis=1)
        unit = e / length[:, None]
        rigid = self.rigid[1:] & self.rigid[:-1]

        def edge(scale):  # The derivative of a function of each length.
            return ([(cols_c[1:, k], scale * unit[:, k]) for k in range(3)]
                    + [(cols_c[:-1, k], -scale * unit[:, k])
                       for k in range(3)])
        stretch = np.where(rigid, np.sqrt(weights["stretch"] / h), 0.)
        block(stretch * (length - h), edge(stretch))
        pull = np.where(rigid, 0., np.sqrt(2 * self.tension * length))
        block(pull, edge(np.where(rigid, 0., np.sqrt(
            self.tension / 2 / length))))
        ratio = length / h
        a = np.nonzero(~rigid[:-1] & ~rigid[1:])[0]
        spacing = np.sqrt(weights["spacing"] * (h[a] + h[a + 1]) / 2)
        block(spacing * (ratio[a] - ratio[a + 1]), [
            (cols_c[a + 1, k], spacing * unit[a, k] / h[a]) for k in range(3)
        ] + [(cols_c[a, k], -spacing * unit[a, k] / h[a]) for k in range(3)]
            + [(cols_c[a + 2, k], -spacing * unit[a + 1, k] / h[a + 1])
               for k in range(3)]
            + [(cols_c[a + 1, k], spacing * unit[a + 1, k] / h[a + 1])
               for k in range(3)])
        # Each flexible edge is drawn to its length, more weakly than a box,
        # so that the strip takes in its slack where it is as it shortens.
        slack = np.where(rigid, 0., np.sqrt(weights["slack"] / h))
        block(slack * (length - h), edge(slack))
        # Between boxes, each piece keeps its length, so that the boxes move
        # along the strip as the drawings have them.
        pieces = np.split(np.arange(n - 1), np.nonzero(np.diff(rigid))[0] + 1)
        pieces = [piece for piece in pieces if not rigid[piece[0]]]
        for piece in pieces if len(pieces) > 1 else ():
            weight = np.sqrt(weights["stretch"] / h[piece].sum())
            base = sum(map(len, residuals))
            residuals.append(np.array([
                weight * (length[piece].sum() - h[piece].sum())]))
            for k in range(3):
                for index, sign in [(cols_c[piece + 1, k], 1),
                                    (cols_c[piece, k], -1)]:
                    ok = index >= 0
                    rows.append(np.full(ok.sum(), base))
                    cols.append(index[ok])
                    values.append(sign * weight * unit[piece, k][ok])
        stiff = np.where(self.rigid, 1e3, 1.)
        # The curvature at each node is the turn of the unit tangent over
        # the length about it, whatever the lengths of its edges.
        bend = np.sqrt(weights["bend"] * stiff[1:-1] / hn[1:-1])
        project = (np.eye(3)[None] - unit[:, :, None] * unit[:, None, :])\
            / length[:, None, None]
        for k in range(3):
            block(bend * (unit[1:, k] - unit[:-1, k]), [
                (cols_c[2:, m], bend * project[1:, k, m]) for m in range(3)
            ] + [(cols_c[1:-1, m], -bend * (project[1:, k, m]
                                            + project[:-1, k, m]))
                 for m in range(3)]
                + [(cols_c[:-2, m], bend * project[:-1, k, m])
                   for m in range(3)])
        twist = np.sqrt(weights["twist"] * np.minimum(
            stiff[1:], stiff[:-1]) / h)
        for k in range(3):
            block(twist * (director[1:, k] - director[:-1, k]),
                  [(cols_d[1:, k], twist), (cols_d[:-1, k], -twist)])
        norm = np.sqrt(weights["unit"])
        block(norm * ((director ** 2).sum(1) - 1),
              [(cols_d[:, k], 2 * norm * director[:, k]) for k in range(3)])
        after = np.concatenate([np.arange(1, n), [n - 1]])
        before = np.concatenate([[0], np.arange(n - 1)])
        tangent = centre[after] - centre[before]
        normal = np.sqrt(weights["normal"]) / (hn * (after - before))
        block(normal * (director * tangent).sum(1),
              [(cols_d[:, k], normal * tangent[:, k]) for k in range(3)]
              + [(cols_c[after, k], normal * director[:, k])
                 for k in range(3)]
              + [(cols_c[before, k], -normal * director[:, k])
                 for k in range(3)])
        flat, lift = (np.sqrt(weights[key] * hn) for key in ("flat", "lift"))
        block(flat * director[:, 2], [(cols_d[:, 2], flat)])
        block(lift * centre[:, 2], [(cols_c[:, 2], lift)])
        # The surface keeps apart from itself, sampled on lines across it
        # closer than the gap, so that no rail passes through it.
        from scipy.spatial import KDTree
        arc = np.concatenate([[0], np.cumsum(length)])
        across = np.linspace(-1, 1, 5) * self.width / 2
        points = (centre[:, None, :] + across[None, :, None]
                  * director[:, None, :]).reshape(-1, 3)
        pairs = KDTree(points).query_pairs(GAP, output_type="ndarray")
        i, j = pairs[:, 0] // len(across), pairs[:, 1] // len(across)
        far = np.abs(arc[j] - arc[i]) > 4 * GAP + self.width
        pairs, i, j = pairs[far], i[far], j[far]
        si, sj = (across[pairs[:, k] % len(across)] for k in (0, 1))
        apart = points[pairs[:, 0]] - points[pairs[:, 1]]
        distance = np.maximum(np.linalg.norm(apart, axis=1), 1e-9)
        normal_ = apart / distance[:, None]
        repel = np.sqrt(weights["repel"])
        block(repel * (GAP - distance),
              [(cols_c[i, k], -repel * normal_[:, k]) for k in range(3)]
              + [(cols_d[i, k], -repel * si * normal_[:, k])
                 for k in range(3)]
              + [(cols_c[j, k], repel * normal_[:, k]) for k in range(3)]
              + [(cols_d[j, k], repel * sj * normal_[:, k])
                 for k in range(3)])
        for weight, target_c, target_angles in self.anchors:
            if not weight:
                continue
            spring = np.sqrt(weight * hn)
            for k in range(3):
                block(spring * (centre[:, k] - target_c[:, k]),
                      [(cols_c[:, k], spring)])
            # The angle of the director in the frame of the target, each
            # pulled the shorter way round, so that a twist slides to its
            # place.
            angles, first, second, along = twist_angles(target_c, director)
            spring = spring * along ** 2
            radius = np.maximum(np.hypot((director * first).sum(1),
                                         (director * second).sum(1)), 1e-9)
            slope = (np.cos(angles)[:, None] * second
                     - np.sin(angles)[:, None] * first) / radius[:, None]
            off = (angles - target_angles + pi) % (2 * pi) - pi
            block(spring * off,
                  [(cols_d[:, k], spring * slope[:, k]) for k in range(3)])
        residual = np.concatenate(residuals)
        if not jacobian:
            return residual
        from scipy.sparse import coo_matrix
        matrix = coo_matrix((np.concatenate(values), (
            np.concatenate(rows), np.concatenate(cols))),
            shape=(len(residual), self.size)).tocsr()
        # The tension stiffens each edge across it, by tension / length,
        # as does a stretched rigid edge, which Gauss-Newton leaves out.
        across = np.maximum(stretch ** 2 * (length - h) / length, 0)\
            + np.where(rigid, 0., self.tension / length)
        g_rows, g_cols, g_values = [], [], []
        for a_ in range(3):
            for b_ in range(3):
                value = across * ((a_ == b_) - unit[:, a_] * unit[:, b_])
                for first, second, sign in [
                        (slice(1, None), slice(1, None), 1),
                        (slice(None, -1), slice(None, -1), 1),
                        (slice(1, None), slice(None, -1), -1),
                        (slice(None, -1), slice(1, None), -1)]:
                    row, col = cols_c[first, a_], cols_c[second, b_]
                    ok = (row >= 0) & (col >= 0)
                    g_rows.append(row[ok])
                    g_cols.append(col[ok])
                    g_values.append(sign * value[ok])
        stiffness = coo_matrix((np.concatenate(g_values), (
            np.concatenate(g_rows), np.concatenate(g_cols))),
            shape=(self.size, self.size))
        return residual, matrix, stiffness


def relax(energy: Energy, centre, director, iterations=60, tol=1e-7):
    """
    The strip relaxed from ``centre`` and ``director`` to a minimum of the
    ``energy``, by the damped Newton steps of Levenberg and Marquardt.

    Parameters:
        energy : The energy of the strip.
        centre : Its centre line, an array of shape ``(n, 3)``.
        director : Its director at each node.
        iterations : The most steps it takes.
        tol : The relative decrease of the energy at which it stops.

    Example
    -------
    >>> n = 9
    >>> centre = np.column_stack([np.zeros(n), -np.linspace(0, 1, n),
    ...                           np.zeros(n)])
    >>> centre[4, 0] = .1
    >>> director = np.tile([1., 0, 0], (n, 1))
    >>> free = np.ones(n, bool)
    >>> free[[0, n - 1]] = False
    >>> energy = Energy(np.full(n - 1, 1 / 8), np.zeros(n, bool),
    ...                 (free, free), tension=1.)
    >>> centre, director = relax(energy, centre, director)
    >>> round(float(np.abs(centre[:, 0]).max()), 3)
    0.0
    """
    from scipy.sparse import diags
    from scipy.sparse.linalg import spsolve
    residual, matrix, stiffness = energy(centre, director)
    cost, damping = residual @ residual, 1e-3
    for _ in range(iterations):
        gradient = matrix.T @ residual
        hessian = (matrix.T @ matrix + stiffness).tocsc()
        while True:
            step = spsolve(hessian + damping * diags(
                hessian.diagonal() + 1e-9), -gradient)
            moved = energy.apply(centre, director, step)
            new = energy(*moved, jacobian=False)
            if new @ new < cost:
                damping = max(damping / 3, 1e-9)
                break
            damping *= 4
            if damping > 1e8:
                return centre, director
        done = cost - new @ new < tol * cost
        (centre, director), cost = moved, new @ new
        if done:
            break
        residual, matrix, stiffness = energy(centre, director)
    return centre, director


def point_to_segment(point, start, end) -> float:
    """ The distance from ``point`` to the segment from ``start`` to ``end``.

    >>> point_to_segment(np.array([0, 1.]), np.array([-1, 0.]),
    ...                  np.array([1, 0.]))
    1.0
    """
    along = end - start
    u = np.clip((point - start) @ along / max(along @ along, 1e-12), 0, 1)
    return float(np.linalg.norm(point - start - u * along))


def smooth_curve(points: np.ndarray) -> list:
    """
    The cubic Beziers of the curve of Catmull and Rom through ``points``,
    one for each pair of consecutive points.

    >>> pieces = smooth_curve(np.array([[0, 0], [1, 1], [2, 0.]]))
    >>> [len(piece) for piece in pieces], pieces[0][1]
    ([4, 4], Point(x=0.16666666666666666, y=0.16666666666666666))
    """
    if len(points) < 2:
        return []
    padded = np.vstack([points[0], points, points[-1]])
    return [[Point(*map(float, padded[k + 1])),
             Point(*map(float, padded[k + 1] + (
                 padded[k + 2] - padded[k]) / 6)),
             Point(*map(float, padded[k + 2] - (
                 padded[k + 3] - padded[k + 1]) / 6)),
             Point(*map(float, padded[k + 2]))]
            for k in range(len(points) - 1)]


class Strip:
    """
    A strip in space seen from above, see :func:`simulate`: a ribbon of
    constant ``width`` along its ``centre`` line, across its ``director``,
    coloured ``colour`` on its front and a darker shade of it on its back,
    see :meth:`~discopy.drawing.backend.Backend.back_color`, with its
    ``boxes`` on it. Its pieces are drawn from the back to the front.

    Parameters:
        centre : Its centre line, an array of shape ``(n, 3)``, the third
            coordinate towards the reader.
        director : The unit vector across it at each node.
        width : Its width.
        colour : The colour of its front, if any.
        boxes : The triples of the first node, the last node and the box,
            with its width, of each box on it.
        port : The kind and the index of the port of its box that it is
            drawn from, and where that port is from its origin, by default
            its first input at its origin.
        breaks : The nodes that start a strip of their own, e.g. two
            ribbons drawn together, which hide each other as one hides
            itself.
        thickness : Its thickness, a fraction of its width, see
            :data:`THICKNESS`.

    Example
    -------
    >>> n = 17
    >>> angle = np.linspace(0, 2 * pi, n)
    >>> strip = Strip(
    ...     np.column_stack([np.zeros(n), np.linspace(1, -1, n), np.zeros(n)]),
    ...     np.column_stack([np.cos(angle), np.zeros(n), np.sin(angle)]),
    ...     .25, "gray")
    >>> [round(float(x), 2) for x in strip.facing]
    [1.0, 0.71, 0.0, -0.71, -1.0, -0.71, -0.0, 0.71, 1.0]
    """
    # pylint: disable-next=too-many-arguments,too-many-positional-arguments
    def __init__(self, centre, director, width, colour=None, boxes=(),
                 port=("box_dom", 0, (0., 0.)), breaks=(),
                 thickness=THICKNESS):
        self.centre, self.director = centre, director
        self.width, self.colour, self.boxes = width, colour, boxes
        self.port, self.breaks = port, tuple(breaks)
        self.thickness = thickness

    @property
    def chains(self) -> list[tuple[int, int]]:
        """ The first and the last node of each strip it draws, see
        ``breaks``.

        >>> Strip(np.zeros((5, 3)), np.zeros((5, 3)), 1., breaks=[2]).chains
        [(0, 1), (2, 4)]
        """
        starts = [0, *self.breaks, len(self.centre)]
        return [(a, b - 1) for a, b in zip(starts, starts[1:])]

    @property
    def broken(self) -> np.ndarray:
        """
        Whether each edge goes from one of its strips to the next.

        >>> points = np.array([[0, 0, 0], [0, 1, 0]] * 2)
        >>> print(Strip(points, points, 1, breaks=(2, )).broken)
        [False  True False]
        """
        result = np.zeros(len(self.centre) - 1, bool)
        result[[k - 1 for k in self.breaks]] = True
        return result

    def gradient(self, values: np.ndarray) -> np.ndarray:
        """
        The gradient of ``values`` at each node, along its strip.

        >>> points = np.array([[0, 0, 0], [0, 1, 0]] * 2)
        >>> values = np.array([0, 1, 5, 7])
        >>> print(Strip(points, points, 1, breaks=(2, )).gradient(values))
        [1. 1. 2. 2.]
        """
        return np.concatenate([np.gradient(values[a:b + 1], axis=0)
                               for a, b in self.chains])

    @property
    def facing(self) -> np.ndarray:
        """ How far the strip faces the reader at each other node, the
        sine of its angle to the page, negative where it shows its back. """
        tangent = self.gradient(self.centre)
        normal = np.cross(tangent, self.director)
        return (normal[:, 2] / np.maximum(np.linalg.norm(
            normal, axis=1), 1e-12))[::2]

    def translation(self, positions, node):
        """ Translation of the pinned port in its surrounding drawing. """
        kind, i, offset = self.port
        port = next(p for n, p in positions.items() if n.kind == kind
                    and n.data.get("j") == node.j and n.data.get("i") == i)
        return np.array(port) - np.array(offset)

    def draw(self, backend, positions: dict, node: Node, **params):
        """
        Draws the strip of the box ``node`` on a ``backend``, from where
        ``positions`` has its port, see ``port``: the runs of its
        edges at each depth, the edges at the back first, each run filled
        with its front or its back, cut where it is edge on, and then its
        rails, each run overlapping the next by half an edge so that no
        seam shows.

        Parameters:
            backend : The backend to draw on.
            positions : The positions of the nodes of the drawing.
            node : The node of the box of the strip.
            params : The params of the drawing, e.g. its ``fontsize``.
        """
        from discopy.drawing.backend import bezier_subcurve
        centre, half = self.centre, self.width / 2
        page = self.translation(positions, node)
        left = centre[:, :2] - half * self.director[:, :2] + page
        right = centre[:, :2] + half * self.director[:, :2] + page
        tangent = self.gradient(centre[:, :2])
        across = np.column_stack([-tangent[:, 1], tangent[:, 0]])
        signed = ((right - left) * across).sum(1)
        n, on_box = len(centre), np.zeros(len(centre) - 1, bool)
        for first, last, *_ in self.boxes:
            on_box[first:last] = True
        broken = self.broken
        cuts = [(k, signed[k] / (signed[k] - signed[k + 1]))
                for k in range(n - 1) if signed[k] * signed[k + 1] < 0
                and not on_box[k] and not broken[k]]
        steps = np.linalg.norm(np.diff(centre, axis=0), axis=1)
        # Its strips are far apart along it, so that they hide each other.
        steps[broken] = len(centre) * self.width
        arc = np.concatenate([[0], np.cumsum(steps)])
        gaps = {"left": [], "right": []}
        for k, s in cuts:
            here = arc[k] + s * steps[k]
            others = [abs(arc[k1] + s1 * steps[k1] - here)
                      for k1, s1 in cuts if k1 != k]
            if not others:
                continue
            reach = RAIL_GAP * min(min(others), TWIST_LENGTH)
            tilt = (1 - s) * self.director[k, 2] + s * self.director[k + 1, 2]
            gaps["left" if tilt > 0 else "right"].append(tuple(
                np.interp([here - reach, here + reach], arc, range(n))))
        hidden = self.hidden(arc)
        for side in gaps:
            gaps[side] += hidden
        depth = np.round((centre[1:, 2] + centre[:-1, 2]) / 2 / (GAP / 2))
        order = sorted((i for i in range(n - 1) if not broken[i]),
                       key=lambda i: (depth[i], i))
        runs, last = [], None
        for i in order:
            if runs and not on_box[i] and last == (depth[i], i - 1)\
                    and not on_box[i - 1]:
                runs[-1].append(i)
            else:
                runs.append([i])
            last = (depth[i], i)
        boxes = {first: (last, box, width)
                 for first, last, box, width in self.boxes}
        for run in runs:
            if on_box[run[0]]:
                first = max(k for k in boxes if k <= run[0])
                if run[0] == first:
                    self.draw_box(backend, page, first, *boxes[first],
                                  **params)
                continue
            a, b = run[0], run[-1] + 1
            low, high = next(c for c in self.chains if c[0] <= a <= c[1])
            ends = (.5 if a > low and not on_box[a - 1] else 0,
                    .5 if b < high and not on_box[b] else 0)
            window = slice(max(a - 1, low), min(b + 2, high + 1))
            pieces = {side: smooth_curve(rail[window])
                      for side, rail in (("left", left), ("right", right))}
            shift = 1 if a > low else 0

            def span(side, k, t0=0., t1=1.):
                return bezier_subcurve(pieces[side][k - a + shift], t0, t1)
            marks = sorted([(a - ends[0], None)] + [
                (k, s) for k, s in cuts if a <= k < b] + [
                (int(x), x - int(x)) for low, high in hidden
                for x in (low, high) if a - ends[0] < x < b + ends[1]] + [
                (b + ends[1], None)], key=lambda m: m[0] + (m[1] or 0))
            for (k0, s0), (k1, s1) in zip(marks, marks[1:]):
                middle = (k0 + (s0 or 0) + k1 + (s1 or 0)) / 2
                if any(low < middle < high for low, high in hidden):
                    continue
                if self.colour is not None:
                    self.draw_edge(backend, page, k0 + (s0 or 0),
                                   k1 + (s1 or 0))
                steps = self.spans(span, k0, s0, k1, s1, a, b)
                if not steps["left"] or self.colour is None:
                    continue
                facing = signed[min(max(round(middle), a), b)]
                colour = self.colour if facing > 0\
                    else backend.back_color(self.colour)
                lefts, rights = steps["left"], steps["right"]
                backend.draw_filled_shape(lefts[0][0], [
                    ("curve", *piece[1:]) for piece in lefts] + [
                    ("line", rights[-1][3])] + [
                    ("curve", piece[2], piece[1], piece[0])
                    for piece in reversed(rights)], colour)
            for side in ("left", "right"):
                for start, end in self.visible(
                        a - ends[0], b + ends[1], gaps[side]):
                    for piece in self.spans(span, start, None, end, None,
                                            a, b)[side]:
                        backend.draw_bezier(
                            piece, adaptive=self.colour is None)

    @property
    def normal(self) -> np.ndarray:
        """ The unit normal to the strip at each node, on the side of it
        that faces the reader. """
        normal = np.cross(self.gradient(self.centre), self.director)
        normal /= np.maximum(np.linalg.norm(normal, axis=1), 1e-12)[:, None]
        return normal * np.where(normal[:, 2] < 0, -1, 1)[:, None]

    def draw_edge(self, backend, page, start: float, end: float):
        """
        Draws the edge of the strip that faces the reader, from the node
        ``start`` to the node ``end``, a fraction of the way between nodes
        allowed: a band either side of it, of the :data:`THICKNESS` of the
        strip, as wide as the strip is edge on, half of which its face, drawn
        over it, covers.
        """
        thickness = self.width * self.thickness
        normal, director = self.normal, self.director
        edge = self.centre + self.width / 2 * np.where(
            director[:, 2] < 0, -1, 1)[:, None] * director
        xs = [start] + list(range(int(np.floor(start)) + 1,
                                  int(np.ceil(end)))) + [end]
        seen = [np.linalg.norm(normal[int(np.floor(x)), :2]) * thickness
                > THICKNESS / 100 for x in xs]
        if not any(seen):
            return

        def at(values, x):
            k = min(int(np.floor(x)), len(values) - 2)
            return (1 - (x - k)) * values[k] + (x - k) * values[k + 1]
        front, back = ([at(edge, x)[:2] + side * thickness * at(normal, x)[:2]
                        + page for x in xs] for side in (1, -1))
        colour = backend.back_color(backend.back_color(self.colour))
        backend.draw_filled_shape(Point(*front[0]), [
            ("line", Point(*p)) for p in front[1:] + back[::-1]], colour)
        for p, q, a, b in zip(back, back[1:], seen, seen[1:]):
            if not (a or b):
                continue
            backend.draw_bezier([Point(*p), Point(*(p + (q - p) / 3)),
                                 Point(*(p + 2 * (q - p) / 3)), Point(*q)],
                                adaptive=False)

    def hidden(self, arc: np.ndarray) -> list:
        """
        The intervals of the strip, in edges, hidden behind another piece of
        it, as the ribbon under another in a braid stops short of it: where
        its centre line is nearer to the centre line of a piece in front
        than half its width on the page, narrower as it turns edge on, and
        :data:`UNDER_GAP`, the more so the further
        in front that piece is, so that a gap opens as it moves in front.
        """
        from scipy.spatial import KDTree
        centre, half, broken = self.centre, self.width / 2, self.broken
        reach = half + UNDER_GAP
        page = centre[:, :2]
        tree = KDTree(page)
        clearance = np.full(len(centre), np.inf)
        for i, j in tree.query_pairs(reach + SPACING, output_type="ndarray"):
            if abs(arc[i] - arc[j]) < self.width + 4 * GAP:
                continue
            for under, over in ((i, j), (j, i)):
                rise = centre[over, 2] - centre[under, 2]
                cover = half * np.linalg.norm(self.director[over, :2])
                need = (cover + UNDER_GAP) * smoothstep(
                    (rise - GAP / 4) / (GAP / 2))
                if not need:
                    continue
                distance = min(
                    point_to_segment(page[under], page[k], page[k + 1])
                    for k in (over - 1, over)
                    if 0 <= k < len(page) - 1 and not broken[k])
                clearance[under] = min(clearance[under], distance - need)

        def crossing(k):
            before, after = clearance[k - 1], clearance[k]
            if np.isinf(before) or np.isinf(after):
                return float(k - np.isinf(after))
            return k - 1 + before / (before - after)
        result, start = [], None
        for k in range(len(centre)):
            if clearance[k] < 0 and start is None:
                start = k if k == 0 else crossing(k)
            if clearance[k] >= 0 and start is not None:
                result.append((start, crossing(k)))
                start = None
        if start is not None:
            result.append((start, len(centre) - 1))
        return result

    @staticmethod
    def visible(start: float, end: float, gaps: list) -> list:
        """ The intervals from ``start`` to ``end`` left by the ``gaps``.

        >>> Strip.visible(0, 4, [(1, 2), (3.5, 5)])
        [(0, 1), (2, 3.5)]
        """
        result = [(start, end)]
        for low, high in gaps:
            result = [piece for a, b in result for piece in (
                [(a, b)] if high <= a or b <= low
                else [(a, low)] * int(a < low) + [(high, b)] * int(high < b))]
        return result

    @staticmethod
    # pylint: disable-next=too-many-arguments,too-many-positional-arguments
    def spans(span, k0, s0, k1, s1, a, b) -> dict:
        """ The pieces of each rail from the edge ``k0`` at ``s0`` to the edge
        ``k1`` at ``s1``, a fraction of the way along it, a half edge before
        ``a`` or after ``b`` being half of the edge beyond the run. """
        result = {}
        for side in ("left", "right"):
            pieces = []
            start = (int(np.floor(k0)), k0 - np.floor(k0))\
                if s0 is None else (k0, s0)
            end = (int(np.floor(k1)), k1 - np.floor(k1))\
                if s1 is None else (k1, s1)
            if end[1] == 0 and s1 is None:
                end = (end[0] - 1, 1.)
            for k in range(start[0], end[0] + 1):
                t0 = start[1] if k == start[0] else 0.
                t1 = end[1] if k == end[0] else 1.
                if t1 > t0 and a - 1 <= k <= b:
                    pieces.append(span(side, k, t0, t1))
            result[side] = pieces
        return result

    # pylint: disable-next=too-many-arguments,too-many-positional-arguments
    def draw_box(self, backend, page, first, last, box, width, **params):
        """ Draws the box from node ``first`` to node ``last``, the width of
        its face the cosine of its turn, its back showing no label. """
        centre, director = self.centre, self.director
        corners = [centre[k, :2] + side * width / 2 * director[k, :2] + page
                   for k, side in ((first, -1), (first, 1),
                                   (last, 1), (last, -1))]
        tangent = centre[last] - centre[first]
        facing = np.cross(tangent, director[(first + last) // 2])
        facing = facing[2] / max(np.linalg.norm(facing), 1e-12)
        colour = getattr(box, "color", "white")
        backend.draw_polygon(*map(Point, *zip(*corners)), facecolor=(
            colour if facing >= 0 else backend.back_color(colour)))
        from discopy.config import DRAWING_DEFAULT as DEFAULT
        fontsize = facing * (params.get("fontsize") or DEFAULT["fontsize"])
        if params.get("draw_box_labels", True) and fontsize >= 1:
            label = (centre[first, :2] + centre[last, :2]) / 2 + page
            backend.draw_text(backend.box_label(box, **params), *label,
                              ha="center", va="center", fontsize=fontsize,
                              color=backend.readable_foreground(colour))


class Mesh(Strip):
    """
    The faces of an inextensible strip. Draw straight material links rather
    than splines through the vertices. Opaque faces hide the rail behind
    them, so no gap needs to be cut in either face at a crossing.

    >>> centre = np.array([[0., 1, 0], [0., 0, 0]])
    >>> Mesh(centre, np.tile([1., 0, 0], (2, 1)), .25).facing.tolist()
    [1.0]
    """
    def draw(self, backend, positions, node, **params):
        from matplotlib.colors import to_hex, to_rgb

        shift = self.translation(positions, node)
        tangent = np.gradient(self.centre, axis=0)
        normal = np.cross(tangent, self.director)
        normal /= np.linalg.norm(normal, axis=1)[:, None]
        half = self.width / 2
        left, right = (self.centre + sign * half * self.director
                       for sign in (-1, 1))
        rise = half * self.thickness * normal
        front = np.array(to_rgb(backend.resolve(self.colour)))
        light = np.array([-.35, .35, .86])
        panels = []
        for a, b, shade in [(left + rise, right + rise, 1.),
                            (right - rise, left - rise, .58),
                            (left - rise, left + rise, .36),
                            (right + rise, right - rise, .36)]:
            faces = np.stack([a[:-1], a[1:], b[1:], b[:-1]], axis=1)
            normals = np.cross(np.diff(a + b, axis=0),
                               (b - a)[1:] + (b - a)[:-1])
            normals /= np.linalg.norm(normals, axis=1)[:, None]
            for face, direction in zip(faces, normals):
                if direction[2] <= 0:
                    continue
                value = shade * (.62 + .38 * max(0, direction @ light))
                red, green, blue = front * value
                colour = to_hex((red, green, blue))
                panels.append((face[:, 2].mean(), face, colour))
        for _, face, colour in sorted(panels, key=lambda p: p[0]):
            backend.draw_polygon(*(Point(*p) for p in face[:, :2] + shift),
                                 facecolor=colour, edgecolor=colour)


class Simulation:
    """
    The frames of a strip simulated from the dual rail drawing ``dom`` to
    the dual rail drawing ``cod``, see :func:`simulate`: the equilibria of
    the strip at ``len(states) - 1`` times between them, between which its
    frames interpolate, each frame the drawing of one box that draws the
    strip, see :class:`Strip`, between the boundaries of the two drawings.

    Parameters:
        dom : The drawing at the start.
        cod : The drawing at the end.
        states : The centre line and the director of the strip at each time.
        boxes : The first node, the last node, the box and the width of
            each box on the strip.
        ends : The ports that the strip starts and ends at, those of each
            of its strips in turn, see :class:`Strip`.
        framed : The two drawings as they are drawn, see
            :meth:`~discopy.drawing.string.Diagram.framed`, where the strip is.
        breaks : The nodes that start a strip of their own.
        times : The time of each state, by which its boundary moves, evenly
            spaced by default, see :meth:`steady`.

    Example
    -------
    >>> from discopy.balanced import Id, Ty, Twist
    >>> x = Ty("X")
    >>> dom, cod = (f.to_braided().to_drawing() for f in (Id(x), Twist(x)))
    >>> simulation = simulate(dom, cod, states=4, spin=(.5, 2 * pi))
    >>> len(simulation.states), simulation(0) == dom
    (5, True)
    >>> assert simulation(.5).box_nodes[0].box.draw_as_strip
    """
    surface = Strip

    # pylint: disable-next=too-many-arguments,too-many-positional-arguments
    def __init__(self, dom, cod, states, boxes=(), ends=(), framed=None,
                 breaks=(), times=None):
        self.dom, self.cod, self.states = dom, cod, states
        self.boxes, self.ends, self.breaks = boxes, ends, tuple(breaks)
        self.framed = framed or (dom, cod)
        self.times = np.linspace(0, 1, len(states)) if times is None\
            else times

    def steady(self, samples: int = 8) -> Simulation:
        """
        The same simulation at an even speed: as many states, at the times
        between which its picture changes as much, measured on ``samples``
        times as many states.

        A node changes by how far it moves, with its rails, and how far it
        turns to show its other side. The change between two times counts
        twice, as much as each other: over all the nodes, so that a loop
        turning over plays as long as it fills the picture, and over the
        tenth that change most, weighted by how much the strip bends or
        twists there, so that a small loop collapsing into a twist plays
        slowly enough to follow. A fifth of the time is spread evenly, so
        that nothing rushes.

        Example
        -------
        >>> from discopy.balanced import Id, Ty, Twist
        >>> x = Ty("X")
        >>> dom, cod = (f.to_braided().to_drawing() for f in (Id(x), Twist(x)))
        >>> simulation = simulate(dom, cod, states=8, spin=(.5, 2 * pi))
        >>> steady = simulation.steady()
        >>> len(steady.states), steady(1) == cod
        (9, True)
        """
        n = len(self.states) - 1
        ts = np.linspace(0, 1, samples * n + 1)
        states = [self.state(t) for t in ts]
        width = DRAWING_DEFAULT["ribbon_width"]

        def facing(centre, director):
            normal = np.cross(np.gradient(centre, axis=0), director)
            return normal[:, 2] / np.maximum(
                np.linalg.norm(normal, axis=1), 1e-12)

        def change(c0, d0, c1, d1):
            moves = np.linalg.norm(c1 - c0, axis=1)\
                + width / 2 * np.linalg.norm(d1 - d0, axis=1)\
                + width * np.abs(facing(c1, d1) - facing(c0, d0))
            step = np.maximum(np.linalg.norm(
                np.gradient(c0, axis=0), axis=1), 1e-12)[:, None]
            tangent = np.gradient(c0, axis=0) / step
            bend = np.linalg.norm(np.gradient(tangent, axis=0) / step
                                  + np.gradient(d0, axis=0) / step, axis=1)
            top = max(1, len(moves) // 10)
            return moves.mean(), np.sort(
                moves * np.clip((width * bend) ** 3, 1, 512))[-top:].mean()
        plain, bent = (np.concatenate([[0], np.cumsum(c)]) for c in zip(*[
            change(c0, d0, c1, d1)
            for (c0, d0), (c1, d1) in zip(states, states[1:])]))
        travel = plain / max(plain[-1], 1e-12)\
            + bent / max(bent[-1], 1e-12) + ts / 2
        times = np.interp(np.linspace(0, travel[-1], n + 1), travel, ts)
        return Simulation(self.dom, self.cod, [self.state(t) for t in times],
                          self.boxes, self.ends, self.framed, self.breaks,
                          np.interp(times, np.linspace(0, 1, n + 1),
                                    self.times))

    def state(self, t: float) -> tuple[np.ndarray, np.ndarray]:
        """ The strip at time ``t``, between its states by the splines of
        Catmull and Rom, so that it moves with no jolt. """
        n = len(self.states) - 1
        k = min(int(t * n), n - 1)
        u = t * n - k
        p = [self.states[min(max(i, 0), n)] for i in range(k - 1, k + 3)]
        weights = [(-u + 2 * u ** 2 - u ** 3) / 2,
                   (2 - 5 * u ** 2 + 3 * u ** 3) / 2,
                   (u + 4 * u ** 2 - 3 * u ** 3) / 2, (-u ** 2 + u ** 3) / 2]
        centre, director = (sum(w * q[i] for w, q in zip(weights, p))
                            for i in (0, 1))
        return centre, director / np.linalg.norm(
            director, axis=1)[:, None]

    def __call__(self, t: float):
        """
        The drawing of the strip at time ``t``, ``dom`` at ``0`` and ``cod``
        at ``1``: its boundary moves from that of ``dom`` to that of ``cod``,
        its ends meet its wires and its box draws the strip.
        """
        if t in (0, 1):
            return self.cod if t else self.dom
        return self.drawing(t, THICKNESS * smoothstep(min(t, 1 - t) / .1))

    def drawing(self, t, thickness=THICKNESS):
        """ Draw the material strip, including at either end of a move. """
        from discopy import monoidal
        start, end = self.framed
        (drawing, framed), (drawn, other) = zip((self.dom, self.cod),
                                                self.framed)
        centre, director = self.state(t)
        t = float(np.interp(t, np.linspace(0, 1, len(self.states)),
                            self.times))
        # The frame is drawn framed as the drawings are, see
        # string.Diagram.frame_dual_rail, by a shift between theirs.
        shifts = [next((np.array(framed.positions[node]) - np.array(
            drawing.positions[node]) for node in drawing.nodes
            if node.kind in ("box_dom", "box_cod")), np.zeros(2))
            for drawing, framed in zip((self.dom, self.cod), self.framed)]
        shift = (1 - t) * shifts[0] + t * shifts[1]
        ribbon = (start.dom or start.cod).inside[0].cod
        width = getattr(ribbon, "width", None)\
            or DRAWING_DEFAULT["ribbon_width"]
        box = monoidal.Box("strip", start.dom, start.cod)
        box.draw_as_strip, box.no_label, box.placed = True, True, True
        result = string.Diagram.from_box(box)
        size = [a + t * (b - a) for a, b in zip(
            (self.dom.width, self.dom.height),
            (self.cod.width, self.cod.height))]
        origin = Point(size[0] / 2, size[1] / 2)
        positions = {}
        for node in result.nodes:
            if node.kind in ("dom", "cod"):
                a, b = start.positions[node], end.positions[node]
                positions[node] = Point(a.x + t * (b.x - a.x) - shift[0],
                                        a.y + t * (b.y - a.y) - shift[1])
        starts = [0, *self.breaks, len(centre)]
        for (kind, ribbon_index), k in zip(self.ends, (
                k for a, b in zip(starts, starts[1:]) for k in (a, b - 1))):
            rails = sorted(
                tuple(centre[k, :2] + side * width / 2 * director[k, :2])
                for side in (-1, 1))
            for i, rail in enumerate(rails):
                node = next(n for n in result.nodes if n.kind == "box_" + kind
                            and n.i == 2 * ribbon_index + i)
                positions[node] = Point(*(np.array(rail) - shift))
        positions[result.box_nodes[0]] = origin
        result = result.relabel_nodes(positions=positions)
        port = next(n for n in result.nodes if n.kind.startswith("box_"))
        result.box_nodes[0].box.strip = self.surface(
            centre, director, width, getattr(ribbon, "name", None),
            self.boxes, (port.kind, port.i, positions[port] + shift),
            self.breaks, thickness)
        if framed is not drawing or other is not drawn:
            result.box_nodes[0].box.framing = (Point(*shift), Point(*(
                (1 - t) * (framed.width - drawing.width)
                + t * (other.width - drawn.width) if k == 0 else
                (1 - t) * (framed.height - drawing.height)
                + t * (other.height - drawn.height) for k in (0, 1))))
        result.width, result.height = size
        return result


class Turn(Simulation):
    """
    A half turn of the bend of a cup or cap. The two rails form a ladder
    pinned at its first and last rungs. Each link retains its length in
    the final pose. Rungs are rigid too, diagonals are springs: the
    mesh can shear. As the crossing opens the bend hangs lower.

    >>> from discopy.ribbon import Braid, Cup, Twist, Ty
    >>> X = Ty("X")
    >>> f = Braid(X, X.r) >> Cup(X.r, X)
    >>> g = Twist(X)[::-1] @ X.r >> Cup(X, X.r)
    >>> turn = Turn(f.to_braided().to_drawing(), g.to_braided().to_drawing(),
    ...             inverse=False)
    >>> turn.drawing(1).boxes[0].strip.centre.shape
    (97, 3)
    """
    surface = Mesh
    links, length = 96, 5.6

    def __init__(self, dom, cod, inverse):
        start, end = dom.framed(), cod.framed()
        kind = "dom" if start.dom else "cod"
        ports = ribbon_ports(start)
        left, right = (ports[kind, None, i] for i in range(2))
        width = (start.dom or start.cod).inside[0].cod.width
        self.width = width
        self.origin = np.array([(left.x + right.x) / 2, left.y, 0.])
        self.sign = np.array([1, 1 if start.dom else -1,
                              -1 if inverse else 1])
        self.sign[2] *= self.sign[1]
        states, self.rest = self.turns(width, (right.x - left.x) / 2)
        super().__init__(start, end, states, ends=((kind, 0), (kind, 1)))

    @classmethod
    def guide(cls, t, width, radius):
        """ Turn the semicircle about the vertical. Its two legs take
        half the twist each, starting behind and in front of the braid. """
        x, y, z = np.eye(3)
        u = np.linspace(0, 1, 201)[:, None]
        v = u ** 2 * (3 - 2 * u)
        angle = pi * t
        axis = np.cos(angle) * x - np.sin(angle) * z
        lift = (1 - t) * np.sin(pi * u) ** 2
        leg = -radius * (1 - v) * x + .48 * v * axis - .22 * lift * z
        b = pi * u[1:-1]
        bend = np.cos(b) * axis - np.sin(b) * y
        height = 1.8
        for _ in range(6):
            points = np.vstack([leg - height * u * y, .48 * bend - height * y,
                                (-leg - height * u * y)[::-1]])
            lengths = np.linalg.norm(np.diff(points, axis=0), axis=1)
            height += (cls.length - lengths.sum()) / 2
        theta = angle * np.maximum(0, u - .65) * 2 + .28 * lift
        across = np.cos(theta) * x - np.sin(theta) * z
        tilt = .3 * angle * np.cos(b)
        normal = np.sin(angle) * x + np.cos(angle) * z
        arc_director = np.cos(tilt) * bend + np.sin(tilt) * normal
        directors = np.vstack([across, arc_director, -across[::-1]])
        tangent = np.gradient(points, axis=0)
        tangent /= np.linalg.norm(tangent, axis=1)[:, None]
        directors -= tangent * (directors * tangent).sum(1)[:, None]
        directors /= np.linalg.norm(directors, axis=1)[:, None]
        directors[0], directors[-1] = x, -x
        marks = np.r_[0, lengths.cumsum()]
        samples = np.linspace(0, marks[-1], cls.links + 1)
        grid = np.column_stack([
            np.interp(samples, marks, values)
            for values in np.hstack([points, directors]).T])
        return cls.rails(grid[:, :3], grid[:, 3:], width)

    @staticmethod
    def rails(centre, director, width):
        """ Interleave the two rails in material order. """
        offset = width / 2 * director
        return np.stack([centre - offset, centre + offset], 1).reshape(-1, 3)

    @classmethod
    def flat(cls, width, radius):
        """ The inner rail saves half a circumference difference per leg.
        Bow each half-twist in depth to spend exactly that much extra
        material on the inner rail, leaving the bend in the plane. """
        from scipy.optimize import root

        x, y, z = np.eye(3)
        u = np.linspace(0, 1, 31)[:, None]
        theta = pi * np.clip((u - .3) / .4, 0, 1)
        across = np.cos(theta) * x - np.sin(theta) * z
        b = np.linspace(0, pi, 37)[1:-1, None]
        bend = -np.cos(b) * x - np.sin(b) * y
        directors = np.vstack([across, bend, -across[::-1]])

        def pose(height, depth):
            leg = -radius * x + depth * np.sin(theta) * z
            centre = np.vstack([leg - height * u * y,
                                radius * bend - height * y,
                                (-leg - height * u * y)[::-1]])
            return cls.rails(centre, directors, width)

        def residual(pair):
            points = pose(*pair)
            links = np.linalg.norm(points[2:] - points[:-2], axis=1)
            return links.reshape(-1, 2).sum(0) - cls.length

        solution = root(residual, [1.4, .35], tol=1e-12)
        if not solution.success:
            raise ValueError("Cannot balance the two ribbon edges.")
        return pose(*solution.x)

    @staticmethod
    def constrain(points, width, links, guide=None, stiffness=800):
        """ Constrained Gauss-Newton with the four pinned corners omitted.
        Follow the guide with a penalty on changes of curvature and shear,
        then project onto the link and rung constraints alone. """
        from scipy.sparse import bmat, coo_matrix, diags, eye
        from scipy.sparse.linalg import spsolve

        n = len(points)
        edges = np.arange(n - 2)
        rungs = np.arange(2, n - 2, 2)
        rest = np.r_[links, np.full(len(rungs), width)]
        bend = diags([1., -2., 1.], [0, 6, 12], shape=(3*n - 12, 3*n),
                     format="csc")[:, 6:-6]
        metric = eye(3*n - 12) + 2500 * bend.T @ bend

        def distances(i, j):
            difference = points[j] - points[i]
            length = np.linalg.norm(difference, axis=1)
            unit = difference / length[:, None]
            rows = np.arange(len(i)).repeat(6)
            cols = 3 * np.c_[i, j][:, :, None] + np.arange(3)
            jac = coo_matrix((np.c_[-unit, unit].ravel(),
                              (rows, cols.ravel())), shape=(len(i), 3*n))
            return length, jac.tocsc()[:, 6:-6]

        steps = 25 if guide is not None else 0
        for k in range(steps + 10):
            lengths, J = distances(np.r_[edges, rungs],
                                   np.r_[edges + 2, rungs + 1])
            if k >= steps and np.max(abs(lengths - rest)) < 1e-12:
                return points
            diagonal, D = distances(edges, edges + np.where(edges % 2, 1, 3))
            H = metric + stiffness * D.T @ D
            force = np.zeros(H.shape[0])
            if k < steps:
                shear = diagonal - np.hypot(width, links)
                force = .18 * (metric @ (guide - points)[2:-2].ravel()
                               - stiffness * D.T @ shear)
            system = bmat([[H, J.T], [J, None]], format="csc")
            step = spsolve(system, np.r_[force, rest - lengths])
            points[2:-2] += step[:len(force)].reshape(-1, 3)
        raise ValueError("Ribbon length constraints did not converge.")

    @classmethod
    @lru_cache(maxsize=4)
    def turns(cls, width, radius):
        """ Relax from the previous pose so the bend stays on one branch. """
        end = cls.flat(width, radius)
        links = np.linalg.norm(end[2:] - end[:-2], axis=1)
        points = end.copy()
        states = []
        for t in np.linspace(1, 0, 61):
            if t < 1:
                guide = cls.guide(t, width, radius)
                weight = smoothstep((1 - t) / .45)
                target = end + weight * (guide - end)
                cls.constrain(points, width, links, target, 800 * weight ** 2)
            left, right = points[::2], points[1::2]
            states.append(((left + right) / 2, (right - left) / width))
        return states[::-1], links

    def state(self, t):
        """ Project again after interpolation, at the actual play time. """
        points = self.rails(*super().state(t), self.width)
        self.constrain(points, self.width, self.rest)
        left, right = points[::2], points[1::2]
        return (self.origin + self.sign * (left + right) / 2,
                self.sign[1] * self.sign * (right - left) / self.width)


def smoothstep(x: float) -> float:
    """ The cubic easing of ``x`` clipped to the unit interval.

    >>> smoothstep(-1), smoothstep(.5), smoothstep(2)
    (0.0, 0.5, 1.0)
    """
    x = min(1., max(0., x))
    return x * x * (3 - 2 * x)


def rotate(vector, axis, angle):
    """ The ``vector`` rotated by ``angle`` about ``axis``, by Rodrigues.

    >>> rotate(np.array([1., 0, 0]), np.array([0, 1., 0]), pi).round(6) + 0.
    array([-1.,  0.,  0.])
    """
    axis = axis / np.linalg.norm(axis)
    return vector * np.cos(angle) + np.cross(axis, vector) * np.sin(angle)\
        + axis * (axis @ vector) * (1 - np.cos(angle))


def settle(state: tuple, target: tuple, weight: float) -> tuple:
    """
    The ``state`` of a strip, a centre line and a director, moved a
    ``weight`` of the way to the ``target``: its centre line in a straight
    line and its director about it, the shorter way round, so that it never
    passes through zero.

    >>> n = 5
    >>> centre = np.column_stack([np.zeros(n), -np.arange(n), np.zeros(n)])
    >>> flat = np.tile([1., 0, 0], (n, 1))
    >>> edge_on = np.tile([0., 0, 1], (n, 1))
    >>> _, half = settle((centre, flat), (centre, edge_on), .5)
    >>> half.round(3)[0] + 0.
    array([0.707, 0.   , 0.707])
    >>> _, director = settle((centre, flat), (centre, edge_on), 1.)
    >>> assert np.allclose(director, edge_on)
    """
    if weight <= 0:
        return tuple(x.copy() for x in state)
    centre = (1 - weight) * state[0] + weight * target[0]
    angles, first, second, _ = twist_angles(centre, state[1])
    goal = twist_angles(centre, target[1])[0]
    off = (angles - goal + pi) % (2 * pi) - pi
    angle = goal + (1 - weight) * off

    def turned(angle):
        return np.cos(angle)[:, None] * first + np.sin(angle)[:, None] * second
    director = turned(angle) + (1 - weight) * (
        state[1] - turned(angles)) + weight * (target[1] - turned(goal))
    return centre, director / np.linalg.norm(director, axis=1)[:, None]


# pylint: disable-next=too-many-arguments,too-many-locals,too-many-statements
def simulate(dom, cod, states: int = 32, spin: tuple | None = None,
             tension: tuple = (.02, .02),
             release: tuple = (.3, .3), settling: tuple = (.1, .2)
             ) -> Simulation:
    """
    The animation of one ribbon from the dual rail drawing ``dom`` to the
    dual rail drawing ``cod`` by physical simulation: the ribbon is a strip
    in space, a surface of constant width, read from each drawing by
    :func:`centreline`, and each frame is an equilibrium of its
    :class:`Energy`, relaxed from the one before, see :func:`relax`, so that
    the strip moves continuously and never passes through itself. It costs
    the strip to leave the page, so that it lies flat but where it crosses
    itself or turns over, and to turn edge on, so that its twists are short.

    Its ends move from where they are in ``dom`` to where they are in
    ``cod``, held upright, and it is pulled with a tension that grows from
    the first of ``tension`` to the second. Each node is pulled to where
    ``dom`` has it, more weakly with time until the first of ``release``,
    and to where ``cod`` has it, more strongly from the second of
    ``release`` before the end, so that the strip starts and ends as drawn.

    Parameters:
        dom : The dual rail drawing of one ribbon at the start.
        cod : The dual rail drawing at the end, with the same boundary.
        states : The number of equilibria between them.
        spin : A pair of where the strip is turned, a fraction of the way
            along it or ``None`` for its boxes, and the angle it turns, e.g.
            the middle of a ribbon turning a full circle, by four fifths of
            the way, so that the strip settles before ``cod`` holds it.
        tension : The tension at the start and at the end.
        release : How long ``dom`` holds the strip, and ``cod``.
        settling : How long the strip takes to settle from ``dom``, and
            onto ``cod``, see :func:`settle`, so that it meets each drawing
            exactly, as a simulation only comes near it.

    Example
    -------
    >>> from discopy.balanced import Id, Ty, Twist
    >>> x = Ty("x")
    >>> twists = (Twist(x) >> Twist(x)[::-1]).to_braided().to_drawing()
    >>> simulation = simulate(Id(x).to_braided().to_drawing(), twists,
    ...                       states=8, spin=(.5, 2 * pi))
    >>> assert simulation(1) == twists
    >>> strip = simulation(.5).box_nodes[0].box.strip
    >>> round(float(min(strip.facing)), 1)
    -1.0
    """
    # The strip lives where the drawings are drawn, framed round their
    # folds, see string.Diagram.framed, and its frames, which have none, not.
    framed = dom.framed(), cod.framed()
    paths = centreline(framed[0]), centreline(framed[1])
    lengths = [piece_lengths(path) for path in paths]
    counts = [4 if k % 2 else max(4, ceil(max(a, b) / SPACING))
              for k, (a, b) in enumerate(zip(*lengths))]
    (centre0, director0, _), (centre1, director1, _) = (
        resample(path, counts) for path in paths)
    n, rigid, boxes, first = len(centre0), np.zeros(len(centre0), bool), [], 0
    for k, count in enumerate(counts):
        if k % 2:
            rigid[first:first + count + 1] = True
            _, _, box, width = paths[0].boxes[k // 2]
            boxes.append((first, first + count, box, width))
        first += count
    rest0, rest1 = (np.linalg.norm(np.diff(c[:, :2], axis=0), axis=1)
                    for c in (centre0, centre1))
    angles0 = twist_angles(centre0, director0)[0]
    angles1 = twist_angles(centre1, director1, angles0[0])[0]
    ends = [0, 1, n - 2, n - 1]
    turned = [] if spin is None else [
        i for first, last, *_ in boxes for i in range(first, last + 1)
    ] if spin[0] is None else [round(spin[0] * (n - 1))]
    turn = 0. if spin is None else spin[1]
    centre, director, result = centre0.copy(), director0.copy(), []
    for k in range(states + 1):
        t = k / states
        free = np.ones(n, bool), np.ones(n, bool)
        for mask in free:
            mask[ends] = False
        centre[ends] = (1 - t) * centre0[ends] + t * centre1[ends]
        centre[ends, 2] = 0
        director[ends] = (1 - t) * director0[ends] + t * director1[ends]
        for i in turned:
            free[1][i] = False
            director[i] = rotate(director0[i],
                                 centre0[min(i + 1, n - 1)]
                                 - centre0[max(i - 1, 0)],
                                 turn * smoothstep(t / .8))
        director /= np.linalg.norm(director, axis=1)[:, None]
        weight = WEIGHTS["anchor"]
        held = (weight * max(0, 1 - t / release[0]) ** 3,
                weight * max(0, 1 - (1 - t) / release[1]) ** 3)
        energy = Energy(
            (1 - t) * rest0 + t * rest1, rigid, free,
            tension=tension[0] * (tension[1] / tension[0]) ** smoothstep(
                t / .7),
            anchors=[
                (held[0], centre0, angles0), (held[1], centre1, angles1)])
        centre, director = relax(energy, centre, director)
        target, weight = ((centre0, director0), 1 - t / settling[0])\
            if t < .5 else ((centre1, director1), 1 - (1 - t) / settling[1])
        result.append(settle((centre, director), target, smoothstep(weight)))
    return Simulation(dom, cod, result, boxes, paths[0].ends,
                      framed).steady()


def band_angles(drawing, ys: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """
    The angles of a band of two ribbons, i.e. the dual rail drawing of
    ``x @ y``, at each height of ``ys``: that of the band about its axis,
    by which the ribbons wind round each other, a half turn in each braid
    and a full turn in the twist of the band, and that of each ribbon about
    its own centre line, a full turn in a twist of either or of the band.

    Parameters:
        drawing : The dual rail drawing of the band.
        ys : The heights, from the top.

    Example
    -------
    >>> from discopy.balanced import Diagram, DualRailTwist, Ty
    >>> cod = Diagram.twist(Ty("x") @ Ty("y")).to_braided()
    >>> ys = np.array([cod.to_drawing().height, 0])
    >>> for f in (DualRailTwist(cod.dom), cod):
    ...     band, ribbons = band_angles(f.to_drawing(), ys)
    ...     print((band / pi).round(6).tolist(),
    ...           (ribbons / pi).round(6).tolist())
    [0.0, 2.0] [[0.0, 2.0], [0.0, 2.0]]
    [0.0, 2.0] [[0.0, 2.0], [0.0, 2.0]]
    """
    ports = ribbon_ports(drawing)
    xs = [ports["dom", None, r].x for r in (0, 1)]
    axis, radius = (xs[0] + xs[1]) / 2, (xs[1] - xs[0]) / 2
    tops = [ports["box_dom", j, 0].y for j in range(len(drawing.boxes))]
    heights = np.concatenate([ys, tops])
    band, ribbons = np.zeros(len(heights)), np.zeros((2, len(heights)))
    vs = np.linspace(0, 1, 257)
    for j, box in enumerate(drawing.boxes):
        top, bottom = tops[j], ports["box_cod", j, 0].y
        sign = -1 if box.is_dagger else 1
        down = np.clip((top - heights) / (top - bottom), 0, 1)
        if getattr(box, "draw_as_dual_rail_braid", False):
            middle = drawing.positions[Node("box", box=box, j=j)].y
            curve = bezier([(0, top), (0, middle), (0, middle),
                            (0, bottom)], vs)[:, 1]
            v = np.interp(-heights, -curve, vs)
            band += sign * pi * (3 * v ** 2 - 2 * v ** 3)
        elif getattr(box, "draw_as_dual_rail_twist", False):
            turn = sign * np.array([twist_angle(v) for v in down])
            if len(box.dom) > 2:
                band += turn
                ribbons += turn
                continue
            theta = band[len(ys) + j]
            here = [axis + side * radius * np.cos(theta) for side in (-1, 1)]
            x = ports["box_dom", j, 0].x
            ribbons[int(abs(here[1] - x) < abs(here[0] - x))] += turn
    return band[:len(ys)], ribbons[:, :len(ys)]


def crossing_heights(drawing, samples: int = 64) -> np.ndarray:
    """
    The heights along each braid and twist of a dual rail drawing at which
    its strands are drawn evenly, by the parameter of their curves, where a
    strand nearly level needs many heights to be drawn smoothly.

    >>> from discopy.balanced import Diagram, Ty
    >>> drawing = Diagram.twist(Ty("x") @ Ty("y")).to_braided().to_drawing()
    >>> len(crossing_heights(drawing, samples=8))
    36
    """
    ports, result = ribbon_ports(drawing), []
    vs = np.linspace(0, 1, samples + 1)
    for j, box in enumerate(drawing.boxes):
        top, bottom = ports["box_dom", j, 0].y, ports["box_cod", j, 0].y
        if getattr(box, "draw_as_dual_rail_braid", False):
            middle = drawing.positions[Node("box", box=box, j=j)].y
            result.append(bezier([(0, top), (0, middle), (0, middle),
                                  (0, bottom)], vs)[:, 1])
        elif getattr(box, "draw_as_dual_rail_twist", False):
            result.append(top + (bottom - top) * vs)
    return np.concatenate(result) if result else np.zeros(0)


def balance(dom, cod, states: int = 32) -> Simulation:
    """
    The animation of two ribbons from the dual rail drawing ``dom`` to the
    dual rail drawing ``cod`` of the same band, e.g. its twist and its
    braids and twists, see :class:`~discopy.balanced.Balancing`, read by
    :func:`band_angles`: each ribbon lies across the axis of the band at
    the angle of the band, its centre that far round, and turns about its
    centre line by an angle of its own, each angle eased from ``dom`` to
    ``cod`` at every height, so that the ribbons never meet. The frames are
    those of a :class:`Simulation` of its two strips.

    Parameters:
        dom : The dual rail drawing of the band at the start.
        cod : The dual rail drawing at the end, with the same boundary.
        states : The number of times between them.

    Example
    -------
    >>> from discopy.balanced import Diagram, DualRailTwist, Ty
    >>> cod = Diagram.twist(Ty("x") @ Ty("y")).to_braided()
    >>> dom, cod = DualRailTwist(cod.dom).to_drawing(), cod.to_drawing()
    >>> simulation = balance(dom, cod, states=4)
    >>> simulation(1) == cod, simulation(.5).box_nodes[0].box.strip.chains
    (True, [(0, 388), (389, 777)])
    """
    heights = [drawing.height for drawing in (dom, cod)]
    s = np.unique(np.concatenate([
        np.linspace(0, 1, ceil(max(heights) / SPACING) + 1),
        *(1 - crossing_heights(drawing) / drawing.height
          for drawing in (dom, cod))]).round(9))
    profiles = [band_angles(drawing, height * (1 - s))
                for drawing, height in zip((dom, cod), heights)]
    xs = [[ribbon_ports(drawing)["dom", None, r].x for r in (0, 1)]
          for drawing in (dom, cod)]
    result = []
    for k in range(states + 1):
        t = k / states
        e = smoothstep(t)
        band, ribbons = ((1 - e) * a + e * b for a, b in zip(*profiles))
        left, right = ((1 - t) * a + t * b for a, b in zip(*xs))
        axis, radius = (left + right) / 2, (right - left) / 2
        height = (1 - t) * heights[0] + t * heights[1]
        centre = np.concatenate([np.column_stack([
            axis + side * radius * np.cos(band), height * (1 - s),
            side * radius * np.sin(band)]) for side in (-1, 1)])
        # Each ribbon turns from the page about its centre line, across
        # which it keeps its width where it crosses the other, as drawn.
        tangent = np.concatenate([np.gradient(centre[:len(s)], axis=0),
                                  np.gradient(centre[len(s):], axis=0)])
        across = np.cross([0, 0, 1.], tangent)
        across /= np.linalg.norm(across, axis=1)[:, None]
        up = np.cross(tangent, across)
        up /= np.linalg.norm(up, axis=1)[:, None]
        angle = np.concatenate(ribbons)[:, None]
        director = np.cos(angle) * across + np.sin(angle) * up
        result.append((centre, director))
    return Simulation(dom, cod, result, ends=[
        ("dom", 0), ("cod", 0), ("dom", 1), ("cod", 1)], breaks=[len(s)])


def sample(path: Path, marks) -> tuple[np.ndarray, np.ndarray]:
    """
    The points and the directors of a ``path`` at the arc lengths ``marks``.

    >>> path = Path(np.array([[0, 0, 0], [0, -2, 0.]]),
    ...             np.array([[1, 0, 0], [1, 0, 0.]]))
    >>> sample(path, [0, .5])[0][:, 1].tolist()
    [0.0, -0.5]
    """
    lengths = path.lengths
    keep = np.concatenate([[True], np.diff(lengths) > 0])
    xs = lengths[keep]
    points, directors = (np.column_stack([
        np.interp(marks, xs, values[keep, k]) for k in range(3)])
        for values in (path.points, path.directors))
    return points, directors / np.linalg.norm(directors, axis=1)[:, None]


def transport(centre: np.ndarray, director: np.ndarray) -> np.ndarray:
    """
    The ``director`` at the first node of a ``centre`` line carried along it
    with no twist, by parallel transport: at each node it is the one before
    turned only as much as the centre line turns.

    >>> centre = np.array([[0, 0, 0], [1, 0, 0], [1, 1, 0.]])
    >>> transport(centre, np.array([0, 0, 1.])).tolist()
    [[0.0, 0.0, 1.0], [0.0, 0.0, 1.0], [0.0, 0.0, 1.0]]
    """
    tangent = np.gradient(centre, axis=0)
    tangent /= np.linalg.norm(tangent, axis=1)[:, None]
    result = [director]
    for t in tangent[1:]:
        d = result[-1] - (result[-1] @ t) * t
        result.append(d / np.linalg.norm(d))
    return np.array(result)


def angle_about(a: np.ndarray, b: np.ndarray, axis: np.ndarray) -> float:
    """ The angle from ``a`` to ``b`` about ``axis``, from ``-pi`` to ``pi``.

    >>> x, y, z = np.eye(3)
    >>> angle_about(x, y, z) / pi
    0.5
    """
    return float(np.arctan2(np.cross(a, b) @ axis, a @ b))


def rotation(axis: np.ndarray, angle: float) -> np.ndarray:
    """ The matrix of the rotation by ``angle`` about ``axis``.

    >>> (rotation(np.array([0, 0, 1.]), pi / 2) @ [1, 0, 0]).round(6) + 0.
    array([0., 1., 0.])
    """
    return np.array([rotate(v, axis, angle) for v in np.eye(3)]).T


def arc(points: np.ndarray, count: int) -> np.ndarray:
    """ ``count`` points evenly spaced along the polyline ``points``.

    >>> arc(np.array([[0, 0, 0], [1, 0, 0], [3, 0, 0.]]), 4)[:, 0].tolist()
    [0.0, 1.0, 2.0, 3.0]
    """
    steps = np.linalg.norm(np.diff(points, axis=0), axis=1)
    lengths = np.concatenate([[0], np.cumsum(steps)])
    marks = np.linspace(0, lengths[-1], count)
    if lengths[-1] == 0:
        return np.repeat(points[:1], count, axis=0)
    keep = np.concatenate([[True], steps > 0])
    return np.column_stack([np.interp(marks, lengths[keep], points[keep, k])
                            for k in range(3)])


def teardrop(sigma: np.ndarray, radius: float, angle: float
             ) -> tuple[np.ndarray, np.ndarray]:
    """
    A loop from the origin back to it, at arc lengths ``sigma`` from ``0`` to
    ``1`` of the way round, with its tangents: along the two lines from the
    origin that touch the circle of ``radius`` round ``(radius / sin(angle),
    0)``, at ``angle`` either side of its axis, and anticlockwise round the
    circle between them. At a right ``angle`` it is the circle itself.

    >>> points, tangents = teardrop(np.array([0, .5, 1]), 1, pi / 2)
    >>> (points.round(6) + 0.).tolist()
    [[0.0, 0.0], [2.0, 0.0], [0.0, 0.0]]
    >>> (tangents.round(6) + 0.).tolist()
    [[0.0, -1.0], [0.0, 1.0], [0.0, -1.0]]
    """
    side = radius * np.cos(angle) / np.sin(angle)
    turn = pi + 2 * angle
    total = 2 * side + radius * turn
    s = np.asarray(sigma) * total
    centre = np.array([radius / np.sin(angle), 0])
    start = -(pi / 2 + angle)
    out = np.array([np.cos(angle), -np.sin(angle)])
    back = np.array([-np.cos(angle), -np.sin(angle)])
    a = start + np.clip(s - side, 0, radius * turn) / max(radius, 1e-12)
    on_arc = centre + radius * np.column_stack([np.cos(a), np.sin(a)])
    points = np.where((s < side)[:, None], s[:, None] * out, on_arc)
    points = np.where((s > total - side)[:, None],
                      (total - s)[:, None] * -back, points)
    tangents = np.column_stack([-np.sin(a), np.cos(a)])
    tangents = np.where((s < side)[:, None], out, tangents)
    tangents = np.where((s > total - side)[:, None], back, tangents)
    return points, tangents


def hermite(start, start_tangent, end, end_tangent, count=128):
    """ The cubic from ``start`` to ``end`` with the given unit tangents,
    each scaled by the distance between them.

    >>> hermite(np.zeros(3), np.array([1, 0, 0.]), np.array([1, 0, 0.]),
    ...         np.array([1, 0, 0.]), 3)[:, 0].tolist()
    [0.0, 0.5, 1.0]
    """
    s = np.linspace(0, 1, count)[:, None]
    scale = np.linalg.norm(end - start)
    return ((2 * s ** 3 - 3 * s ** 2 + 1) * start
            + (s ** 3 - 2 * s ** 2 + s) * scale * start_tangent
            + (-2 * s ** 3 + 3 * s ** 2) * end
            + (s ** 3 - s ** 2) * scale * end_tangent)


# pylint: disable-next=too-many-locals,too-many-statements
def pull(dom, cod, states: int = 96, window: tuple = (.4, .15)
         ) -> Simulation:
    """
    The animation of a ribbon pulled tight from the dual rail drawing
    ``dom``, where it curls through a braid, to the dual rail drawing
    ``cod``, where it has a twist instead: the ribbon is pulled from both
    ends at once and gets shorter as it goes, its loop drawn in until it
    collapses into the twist.

    The loop is a :func:`teardrop` through the braid, lying flat in a
    plane, its radius shrinking to nothing as its length is taken up. As it
    shrinks, its plane tilts from the page to stand across the ribbon, its
    two passes through the braid drawn apart along the ribbon, so that the
    loop, collapsing, is the twist: the ribbon lying flat round it turns a
    full circle about it. The rest of the ribbon runs from its ends to the
    loop, with no twist but where it meets the loop. The strip settles from
    ``dom`` and onto ``cod`` over the first and the last ``window`` of the
    way, see :func:`settle`.

    Parameters:
        dom : The dual rail drawing of one ribbon through a braid twice.
        cod : The dual rail drawing of the same ribbon with a twist.
        states : The number of states between them.
        window : How long the strip takes to settle from ``dom``, and onto
            ``cod``.

    Example
    -------
    >>> from discopy.traced.balanced import Yanking, Ty
    >>> step = Yanking(Ty("x"))
    >>> dom, cod = (f.to_braided().to_drawing() for f in (step.dom, step.cod))
    >>> simulation = pull(dom, cod, states=8)
    >>> assert simulation(0) == dom and simulation(1) == cod
    >>> lengths = [float(np.linalg.norm(np.diff(c[:, :2], axis=0), axis=1)
    ...            .sum()) for c, _ in simulation.states]
    >>> assert all(a > b for a, b in zip(lengths, lengths[1:]))
    """
    framed = dom.framed(), cod.framed()
    paths = centreline(framed[0]), centreline(framed[1])
    (a, b, crossing), (c, d, _) = paths[0].crossings[:2]
    first, last = paths[1].twists[0]
    lengths = paths[0].lengths, paths[1].lengths
    loops = ((lengths[0][(a + b) // 2], lengths[0][(c + d) // 2]),
             (lengths[1][first], lengths[1][last]))
    n = max(16, ceil(lengths[0][-1] / SPACING)) + 1
    i1, i2 = (round(x / lengths[0][-1] * (n - 1)) for x in loops[0])

    def marks(loop, total):
        return np.concatenate([np.linspace(0, loop[0], i1 + 1)[:-1],
                               np.linspace(loop[0], loop[1], i2 - i1 + 1),
                               np.linspace(loop[1], total, n - i2)[1:]])
    start, end = (sample(path, marks(loop, length[-1])) for path, loop, length
                  in zip(paths, loops, lengths))
    corner = np.array([crossing.x, crossing.y, 0.])
    offsets = start[0][i1:i2 + 1, :2] - corner[:2]
    axis = offsets.mean(0) / np.linalg.norm(offsets.mean(0))
    sense = np.sign((offsets[:-1, 0] * offsets[1:, 1]
                     - offsets[:-1, 1] * offsets[1:, 0]).sum()) or 1
    u0 = np.array([*axis, 0.])
    w0 = sense * np.array([-axis[1], axis[0], 0.])
    angle0 = pi / 4
    radius0 = np.linalg.norm(offsets, axis=1).max() / (
        1 / np.sin(angle0) + 1)
    over = np.sign(start[0][i1, 2]) or 1
    m0 = np.array([0, 0, -over])
    target = end[0][(i1 + i2) // 2]
    m1 = end[0][i2] - end[0][i1]
    m1 /= np.linalg.norm(m1)
    hinge = np.cross(m0, m1)
    twist = end[0][i2] - end[0][i1]
    pitch1 = np.linalg.norm(twist)
    sigma = np.linspace(0, 1, i2 - i1 + 1)
    tops = [(c[0], c[1] - c[0]) for c, _ in (start, end)]
    bottoms = [(c[-1], c[-1] - c[-2]) for c, _ in (start, end)]
    result, deltas, sign = [], [0., 0.], None
    for k in range(states + 1):
        t = k / states
        e = smoothstep(t)
        f = smoothstep((e - .35) / .55)
        radius = radius0 * (1 - e) ** 2
        angle = angle0 + (pi / 2 - angle0) * f
        pitch = GAP + (pitch1 - GAP) * f
        turn = rotation(hinge, pi / 2 * f)
        m = turn @ m0
        local, tangents = teardrop(sigma, max(radius, 1e-9), angle)
        plane = np.array([u0, w0]) @ turn.T
        loop = corner + (target - corner) * e + local @ plane\
            + pitch * (sigma - .5)[:, None] * m
        flat = tangents @ plane
        size = 2 * radius * np.cos(angle) / np.sin(angle)\
            + radius * (pi + 2 * angle)
        along = size * flat + pitch * m
        along /= np.linalg.norm(along, axis=1)[:, None]
        across = np.cross(m, flat)
        across /= np.linalg.norm(across, axis=1)[:, None]
        legs = []
        for (p0, v0), (p1, v1), j, s in ((*tops, 0, 1), (*bottoms, -1, -1)):
            point = (1 - t) * p0 + t * p1
            tangent = (1 - t) * v0 / np.linalg.norm(v0)\
                + t * v1 / np.linalg.norm(v1)
            tangent /= np.linalg.norm(tangent)
            director = (1 - t) * start[1][j] + t * end[1][j]
            director /= np.linalg.norm(director)
            if s > 0:
                leg = arc(hermite(point, tangent, loop[0], along[0]), i1 + 1)
            else:
                leg = arc(hermite(point, -tangent, loop[-1], -along[-1]),
                          n - i2)
            legs.append((leg, transport(leg, director)))
        if sign is None:
            sign = np.sign(across[0] @ legs[0][1][-1]) or 1
        across *= sign
        for i, ((leg, director), k_loop) in enumerate(zip(legs, (0, -1))):
            tangent = np.gradient(leg, axis=0)
            tangent /= np.linalg.norm(tangent, axis=1)[:, None]
            delta = angle_about(director[-1], across[k_loop], tangent[-1])
            delta += 2 * pi * round((deltas[i] - delta) / (2 * pi))
            deltas[i] = delta
            ramp = [smoothstep(x) for x in np.linspace(0, 1, len(leg))]
            legs[i] = (leg, np.array([
                rotate(v, w, delta * r)
                for v, w, r in zip(director, tangent, ramp)]))
        centre = np.concatenate([legs[0][0][:-1], loop, legs[1][0][::-1][1:]])
        director = np.concatenate([legs[0][1][:-1], across,
                                   legs[1][1][::-1][1:]])
        state = settle((centre, director), start, smoothstep(
            1 - t / window[0])) if t < .5 else settle(
                (centre, director), end, smoothstep(1 - (1 - t) / window[1]))
        result.append(state)
    return Simulation(dom, cod, result, [], paths[0].ends, framed).steady()
