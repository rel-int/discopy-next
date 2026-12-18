"""
DisCoPy's drawing modules: :mod:`~discopy.drawing.planegraph` is the
category of drawings, i.e. labeled graphs embedded in the plane, onto which
every diagram is sent by a functor; :mod:`~discopy.drawing.optimiser` lays a
diagram out by another, into open quadratic programs, and a pivotal one as a
planar map with rotating boxes; :mod:`~discopy.drawing.backend` renders them
with matplotlib, TikZ or Typst; :mod:`~discopy.drawing.widget` shows them as
interactive anywidget widgets in notebooks.
"""

import os
import re
from base64 import b64encode
from PIL import Image
from tempfile import TemporaryDirectory

from discopy import messages
from discopy.utils import Node, Point
from discopy.drawing import backend, planegraph
from discopy.drawing.backend import (
    Backend,
    TikZ,
    Typst,
    Matplotlib,
    ATTRIBUTES,
    DEFAULT,
    COLORS,
    SHAPES,
)
from discopy.drawing.planegraph import (
    Point,
    PlaneGraph,
    Drawing,
)


def __getattr__(name):
    if name == "Equation":
        import warnings
        from discopy.monoidal import Equation
        warnings.warn(
            "discopy.drawing.Equation is deprecated, use the Equation of the "
            "relevant module instead, e.g. discopy.symmetric.Equation or "
            "discopy.monoidal.Equation.", DeprecationWarning, stacklevel=2)
        return Equation
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


def side_by_side(*terms, symbol: str = "", symbols=None, space=1) -> Drawing:
    """
    The drawings of some terms side by side, with a symbol between each two,
    e.g. a diagram ``↦`` its image under a functor: a picture rather than an
    equation, whose terms are parallel, see
    :class:`~discopy.monoidal.Equation`, which draws itself the same way.

    Parameters:
        terms : Anything with a ``to_drawing`` method, e.g. diagrams.
        symbol : The symbol between each two terms, none by default.
        symbols : The symbol between each two consecutive terms, overriding
            ``symbol``.
        space : The space between the terms.

    Example
    -------
    >>> from discopy.monoidal import Box, Ty
    >>> f = Box("f", Ty("x"), Ty("y"))
    >>> side_by_side(f, f.dagger(), symbol="$\\mapsto$").draw(
    ...     doctest="docs/_static/drawing/side-by-side.svg")
    >>> side_by_side(f, f, f, symbols=["="])
    Traceback (most recent call last):
    ...
    ValueError: Expected 2 symbols, got 1.

    .. image:: /_static/drawing/side-by-side.svg
        :align: center
    """
    symbols = (symbol, ) * (len(terms) - 1) if symbols is None else symbols
    if len(symbols) != len(terms) - 1:
        raise ValueError(
            f"Expected {len(terms) - 1} symbols, got {len(symbols)}.")
    result = terms[0].to_drawing()
    for symbol_, term in zip(symbols, terms[1:]):
        result = result.add(term.to_drawing(), symbol_, space)
    return result


def draw(diagram, **params):
    """
    Draws a diagram with matplotlib, or as TikZ code with ``to_tikz=True``,
    see :func:`~discopy.drawing.backend.draw`.

    Parameters
    ----------
    textpad : pair of floats, optional
        Padding between text and wires, default is :code:`(2**-4, 2**-4)`.
    wire_labels : bool, optional
        Whether to draw type labels, default is :code:`False`.
    draw_box_labels : bool, optional
        Whether to draw box labels, default is :code:`True`.
    smooth_wires : bool, optional
        Whether to draw a wire between two ports vertical at both ends, as a
        cubic Bezier, rather than bending into the lower one, default is
        :code:`False`.
    aspect : string, optional
        Aspect ratio, one of :code:`['auto', 'equal']`.
    margins : tuple, optional
        Margins, default is :code:`(0, 0)`.
    nodesize : float, optional
        Node size for spiders and controlled gates.
    fontsize : int, optional
        Font size for the boxes, default is :code:`10`.
    fontsize_types : int, optional
        Font size for the types, default is :code:`10`.
    figsize : tuple, optional
        Figure size.
    path : str, optional
        Where to save the image, if `None` we call :code:`plt.show()`.
    format : str, optional
        Format of the saved image, taken from the extension of :code:`path`
        when it is a file name, required when it is an in-memory buffer;
        :code:`"typst"` draws with the :class:`Typst` backend.
    doctest : str, optional
        Path to a documentation image used as a drawing baseline: the
        image is created if missing and compared against otherwise, or
        overwritten when :code:`discopy.config.OVERRIDE_DOCTEST_IMAGES`
        is :code:`True`.
    tol : float, optional
        Comparison tolerance for raster images, default is :code:`20`.
    to_tikz : bool, optional
        Whether to output tikz code instead of matplotlib.
    asymmetry : float, optional
        Shift one corner of each box drawn as a plain polygon (not spiders,
        wires, braids or other special shapes) so that a box, its dagger, its
        transpose and its conjugate are told apart, default is :code:`0.125`
        when some box is a conjugate, a transpose or a dagger not drawn as a
        braid, :code:`0` otherwise.
    left_to_right : bool, optional
        Whether to draw left to right, by default the
        ``draw_left_to_right`` of the class of the diagram.
    """
    params.setdefault("left_to_right", getattr(
        type(diagram), "draw_left_to_right", False))
    return diagram.to_drawing().draw(**params)


def from_picture(jpeg, config: dict):
    """
    The diagram a picture of it shows, read back by
    :mod:`~discopy.drawing.vision`: a pixel net says what each pixel is, a
    small OCR model reads the name of each box and the type of each
    labelled wire, the module is the smallest in which it decodes from the
    one whose structural primitives and types appear, and
    :func:`~discopy.drawing.picture.decode` builds the diagram. It needs
    PyTorch and trained weights, see
    :func:`~discopy.drawing.vision.from_picture` for the ``config``.
    """
    from discopy.drawing import vision
    return vision.from_picture(jpeg, config)


def to_typst(diagram, **params):
    """
    Convert a diagram to a Typst Document AST.

    Parameters
    ----------
    diagram : Diagram
        The diagram to convert.
    params : Passed to :class:`Typst`.

    Returns
    -------
    doc : Document
        A Typst Document AST that can be rendered to source text or SVG.

    Example
    -------
    >>> from discopy.monoidal import Ty, Box
    >>> f = Box("f", Ty("X"), Ty("Y"))
    >>> doc = to_typst(f)
    >>> source = doc.render()
    >>> assert 'import "@preview/cetz' in source
    >>> assert "bezier" in source or "line" in source
    """
    params.setdefault("left_to_right", getattr(
        type(diagram), "draw_left_to_right", False))
    return diagram.to_drawing().to_typst(**params)


def animate(*drawings, **params):
    """
    Animate the ``drawings``, one frame each, as an animated svg, or as a gif
    when the ``path`` ends with ``.gif``, see
    :meth:`~discopy.rewrite.Rewrite.draw` for the animation of a rewrite.

    Every frame is stretched to the height of the tallest, see
    :meth:`Drawing.stretch`, its inputs at the top and its outputs at the
    bottom even when a step draws them inside, and centred in the width of
    the widest, so that the animation keeps the symmetry of its frames.

    The svg is drawn on a transparent background and turns its black strokes
    white on a dark page, as :meth:`Diagram.draw` does, and it moves each
    element smoothly between the frames that differ only in where things
    are, see :func:`animated_svg`. The gif is drawn on white, e.g. to post
    it where an svg does not show.

    Parameters
    ----------
    drawings : list[Drawing]
        The drawings, or diagrams, of each frame.
    path : str, optional
        Where to save the animation, if :code:`None` it is returned as an
        :code:`<img>` tag that shows wherever the notebook gets rendered.
    timestep : int, optional
        Time step in milliseconds, default is :code:`500`.
    tween : int, optional
        Frames per step, default is :code:`1`: from each drawing to the next
        the drawing moves by :meth:`Drawing.interpolate`, guessing the move,
        and raises :code:`ValueError` when two consecutive diagrams are not
        one move apart. A rewrite says its moves instead, see
        :meth:`~discopy.rewrite.Rewrite.draw`. The wires between two ports
        are then drawn vertical at both ends, i.e. with
        :code:`smooth_wires=True`.
    loop : bool, optional
        Whether to loop, default is :code:`False`, going back to the first
        drawing by playing the frames backwards unless they end where they
        start, e.g. the loop of an Eckmann-Hilton argument.
    captions : list[str], optional
        The caption above each drawing, drawn above its frames too when
        :code:`tween > 1`, in a band of every frame, see
        :data:`discopy.config.DRAWING_DEFAULT`.
    caption : str, optional
        The caption of every drawing, when no :code:`captions` are given.
    params : any, optional
        Passed to :meth:`Diagram.draw`.

    Returns
    -------
    image : IPython.display.HTML | str | None
        The animation in an :code:`<img>` tag when there is no ``path``.

    Example
    -------
    >>> from discopy.monoidal import Box, Ty
    >>> x = Ty("x")
    >>> f, g = Box("f", x, x), Box("g", x, x)
    >>> image = animate(f, f >> g, f >> g >> f, timestep=200)
    >>> assert 'src="data:image/svg+xml;base64,' in str(getattr(
    ...     image, "data", image))
    """
    path, compare = backend.doctest_or_path(
        params.pop("path", None), params.pop("doctest", None))
    timestep = params.pop("timestep", 500)
    loop = params.pop("loop", False)
    is_gif = path is not None and os.fspath(path).lower().endswith(".gif")
    tween = params.pop("tween", 1)
    params.setdefault("smooth_wires", tween > 1)
    steps = [d.to_drawing() for d in drawings]
    caption, captions = params.pop("caption", None), params.pop(
        "captions", None)
    captions = [caption] * len(steps) if captions is None else list(captions)
    if len(captions) != len(steps):
        raise ValueError(
            f"Expected {len(steps)} captions, got {len(captions)}.")
    if any(caption is not None for caption in captions):
        captions = ["" if caption is None else caption for caption in captions]
    captions = captions[:1] + [c for c in captions[1:] for _ in range(tween)]
    steps = tweened(steps, tween)
    params.setdefault("left_to_right", getattr(
        type(drawings[0]), "draw_left_to_right", False))
    width, height = (max(getattr(step, attr) for step in steps)
                     for attr in ("width", "height"))
    steps = [step.stretch(height - step.height).relabel_nodes(positions={
        node: Point(point.x + (width - step.width) / 2, {
            "dom": height, "cod": 0}.get(node.kind, point.y))
        for node, point in step.stretch(height - step.height).positions.items()
    }) for step in steps]
    for step in steps:
        step.width = width
    if params["left_to_right"]:
        width, height = height, width
    params.setdefault("xlim", (0, width))
    params.setdefault("ylim", (0, height))
    if "figsize" not in params:
        params["figsize"] = (width, height + DEFAULT["caption_space"] * any(
            caption is not None for caption in captions))
    if loop and len(steps) > 1 and steps[-1] == steps[0]:
        steps, captions = steps[:-1], captions[:-1]
    elif loop:
        steps, captions = steps + steps[-2:0:-1], captions + captions[-2:0:-1]
    with TemporaryDirectory() as directory:
        frames = []
        for i, (step, caption) in enumerate(zip(steps, captions)):
            tmp_path = os.path.join(
                directory, f"{i}.{'png' if is_gif else 'svg'}")
            step.draw(
                path=tmp_path, **dict(params, show=False, caption=caption))
            if is_gif:
                frames.append(Image.open(tmp_path))
            else:
                with open(tmp_path, encoding="utf-8") as file:
                    frames.append(file.read())

        def save(actual_path):
            if is_gif:
                frames[0].save(
                    actual_path, format="GIF", append_images=frames[1:],
                    save_all=True, duration=timestep,
                    **{"loop": 0} if loop else {})
            else:
                with open(actual_path, "w", encoding="utf-8") as file:
                    file.write(animated_svg(frames, timestep, loop))

        if path is None:
            path = os.path.join(directory, "animation.svg")
            save(path)
            with open(path, "rb") as file:
                source = b64encode(file.read()).decode()
        elif compare:
            backend.save_and_compare(
                path, save, tol=params.get("tol", backend.DEFAULT["plt_tol"]))
            return None
        else:
            save(path)
            return None
    image = ('<img alt="animated diagram" '
             f'src="data:image/svg+xml;base64,{source}">')
    try:
        from IPython.display import HTML
        return HTML(image)
    except ImportError:
        return image


SVG_NAMESPACES = {
    "": "http://www.w3.org/2000/svg", "xlink": "http://www.w3.org/1999/xlink"}
TRANSLATE = re.compile(r"translate\(([^ )]+) ([^ )]+)\)(.*)")
REFERENCE = re.compile(r"#([^)\s\"']+)")
ID = re.compile(r' id="[^"]*"')
CONTAINER = re.compile(r"(figure|axes)_\d+")


def animated_svg(frames: list[str], timestep: int = 500,
                 loop: bool = False) -> str:
    """
    One svg that shows each of the svg ``frames`` for ``timestep``
    milliseconds, with SMIL animations so that it plays wherever an svg is
    shown as an image, e.g. on GitHub.

    Consecutive frames whose elements differ only in where they are, i.e.
    in the numbers of their paths and the translation of their groups, are a
    run, drawn once: each such element moves smoothly from one frame to the
    next with an :code:`<animate>`. Each element of a run, e.g. a wire, is
    written once for all the runs where it is the same, shown in those and
    hidden in the others, in an order that paints each frame as its own svg
    does. The definitions the frames share, e.g. the glyphs of their labels,
    are written once. Coordinates are rounded to hundredths of a point, so
    that the file does not depend on the last digits of a float. Without
    animations, the svg shows its first frame.

    Parameters
    ----------
    frames : list[str]
        The svg of each frame, all of the same size, e.g. drawn by
        :meth:`Diagram.draw`.
    timestep : int
        How long each frame is shown, in milliseconds.
    loop : bool
        Whether to start again after the last frame, else stay on it.

    Example
    -------
    A point moves right, then a circle replaces it:

    >>> svg = '<svg xmlns="http://www.w3.org/2000/svg">{}</svg>'.format
    >>> frames = [svg(f'<path d="M {x} 0"/>') for x in (0, 1)]
    >>> frames.append(svg('<circle r="1"/>'))
    >>> print(animated_svg(frames, timestep=100))
    ... # doctest: +NORMALIZE_WHITESPACE
    <svg xmlns="http://www.w3.org/2000/svg"><path d="M 0 0" \
visibility="visible"><animate attributeName="d" values="M 0 0;M 1 0;M 1 0" \
keyTimes="0;0.333333;1" dur="300ms" fill="freeze" /><animate \
attributeName="visibility" values="visible;hidden" keyTimes="0;0.666667" \
calcMode="discrete" dur="300ms" fill="freeze" /></path><circle r="1" \
visibility="hidden"><animate attributeName="visibility" \
values="hidden;visible" keyTimes="0;0.666667" calcMode="discrete" \
dur="300ms" fill="freeze" /></circle></svg>
    """
    from difflib import SequenceMatcher
    from itertools import groupby
    from xml.etree import ElementTree
    for prefix, uri in SVG_NAMESPACES.items():
        ElementTree.register_namespace(prefix, uri)
    svg, n = f"{{{SVG_NAMESPACES['']}}}", len(frames)
    timing = {"dur": f"{n * timestep}ms"}
    timing.update(repeatCount="indefinite") if loop else timing.update(
        fill="freeze")

    def time(k):
        return f"{k / n:.6f}".rstrip("0").rstrip(".")

    def rounded(number):
        number = number if isinstance(number, str) else number[0]
        result = f"{float(number):.2f}".rstrip("0").rstrip(".")
        return "0" if result == "-0" else result

    def artists(body):
        for element in body:
            if CONTAINER.fullmatch(element.get("id", ""))\
                    and set(element.attrib) == {"id"}:
                yield from artists(element)
            else:
                yield element

    def shape(body):
        result = []
        for element in (e for part in body for e in part.iter()):
            attributes = dict(element.attrib)
            if "d" in attributes:
                attributes["d"] = backend.NUMBER.sub("#", attributes["d"])
            match = TRANSLATE.fullmatch(attributes.get("transform", ""))
            if match:
                attributes["transform"] = match[3]
            result.append((element.tag, sorted(attributes.items()),
                           (element.text or "").strip()))
        return result

    def held(values, run):
        return values[:1] * bool(run[0]) + values + values[-1:] * (
            run[-1] != n - 1)

    def morph(run, bodies):
        parents = {child: parent for part in bodies[0]
                   for parent in part.iter() for child in parent}
        times = ";".join(map(time, ([0] if run[0] else []) + run + (
            [n] if run[-1] != n - 1 else [])))
        for same in zip(*[[e for part in body for e in part.iter()]
                          for body in bodies]):
            element = same[0]
            values = [" ".join(e.get("d", "").split()) for e in same]
            if len(set(values)) > 1:
                ElementTree.SubElement(
                    element, svg + "animate", attributeName="d",
                    values=";".join(held(values, run)), keyTimes=times,
                    **timing)
            values = [e.get("transform") for e in same]
            if len(set(values)) > 1:
                values = [TRANSLATE.sub(r"\1 \2", value or "")
                          for value in values]
                wrapper = ElementTree.Element(
                    svg + "g", transform=f"translate({values[0]})")
                ElementTree.SubElement(
                    wrapper, svg + "animateTransform",
                    attributeName="transform", type="translate",
                    values=";".join(held(values, run)), keyTimes=times,
                    **timing)
                element.set("transform", TRANSLATE.sub(
                    r"\3", element.get("transform", "")).strip())
                parent = parents.get(element)
                container = parent if parent is not None else bodies[0]
                container.insert(list(container).index(element), wrapper)
                container.remove(element)
                wrapper.append(element)

    roots = [ElementTree.fromstring(text) for text in frames]
    result = ElementTree.Element(roots[0].tag, roots[0].attrib)
    styles, defs, bodies = [], {}, []
    for k, root in enumerate(roots):
        renames = {}
        for child in [c for c in root if c.tag == svg + "style"]:
            if child.text not in [style.text for style in styles]:
                styles.append(child)
        for parent in list(root.iter()):
            for child in [c for c in parent if c.tag == svg + "defs"]:
                parent.remove(child)
                for element in child:
                    key = element.get("id") or ElementTree.tostring(element)
                    if key in defs and ElementTree.tostring(
                            defs[key]) != ElementTree.tostring(element):
                        key = renames[key] = f"{key}-{k}"
                        element.set("id", key)
                    defs.setdefault(key, element)
        body = [c for c in root if c.tag != svg + "style"]
        for element in (e for part in body for e in part.iter()):
            for name, value in element.attrib.items():
                if name != "id" and REFERENCE.search(value):
                    element.set(name, REFERENCE.sub(
                        lambda m: "#" + renames.get(m[1], m[1]), value))
            if "d" in element.attrib:
                element.set("d", backend.NUMBER.sub(rounded, element.get("d")))
            match = TRANSLATE.fullmatch(element.get("transform", ""))
            if match:
                element.set("transform", "translate({} {}){}".format(
                    *(rounded(x) for x in match.group(1, 2)), match[3]))
        bodies.append(body)
    result.extend(styles)
    if defs:
        ElementTree.SubElement(result, svg + "defs").extend(defs.values())
    shapes, runs = list(map(shape, bodies)), []
    for k in range(n):
        if runs and shapes[k] == shapes[runs[-1][0]]:
            runs[-1].append(k)
        else:
            runs.append([k])
    merged, shown, elements = [], {}, {}
    for r, run in enumerate(runs):
        morph(run, [bodies[k] for k in run])
        keys, seen = [], {}
        for element in artists(bodies[run[0]]):
            if "id" in element.attrib:
                element.set("id", f"{element.get('id')}-{r}")
            text = ID.sub("", ElementTree.tostring(
                element, encoding="unicode"))
            key = (text, seen.setdefault(text, 0))
            seen[text] += 1
            keys.append(key)
            elements.setdefault(key, element)
            shown.setdefault(key, []).append(r)
        merged = [key for tag, i1, i2, j1, j2 in SequenceMatcher(
            None, merged, keys, autojunk=False).get_opcodes()
            for key in (keys[j1:j2] if tag == "insert"
                        else merged[i1:i2] + keys[j1:j2] * (tag == "replace"))]
    for shown_in, keys in groupby(merged, key=lambda key: shown[key]):
        group = [elements[key] for key in keys]
        times = [t for r in shown_in for t in (runs[r][0], runs[r][-1] + 1)]
        times = [t for t in times if times.count(t) == 1]
        if times == [0, n]:
            result.extend(group)
            continue
        target = group[0] if len(group) == 1 else ElementTree.Element(
            svg + "g")
        result.append(target)
        target.extend(group[len(group) == 1:])
        values = ["visible", "hidden"] * n
        values = values if times[0] == 0 else values[1:]
        times = [t for t in ([0] if times[0] else []) + times if t < n]
        target.set("visibility", values[0])
        ElementTree.SubElement(
            target, svg + "animate", attributeName="visibility",
            values=";".join(values[:len(times)]),
            keyTimes=";".join(map(time, times)), calcMode="discrete",
            **timing)
    return ElementTree.tostring(result, encoding="unicode")


def tweened(steps: list[Drawing], tween: int) -> list[Drawing]:
    """
    The drawings with ``tween - 1`` more between each one and the next, see
    :meth:`Drawing.interpolate`.

    Example
    -------
    >>> from discopy.monoidal import Ty, Box
    >>> X = Ty("X")
    >>> f, g = Box("f", X, X), Box("g", X, X)
    >>> steps = [d.to_drawing() for d in (f @ X >> X @ g, X @ g >> f @ X)]
    >>> assert len(tweened(steps, 4)) == 1 + 4
    >>> assert len(tweened(steps + [f.to_drawing()], 1)) == 3
    >>> tweened(steps, 0)
    Traceback (most recent call last):
    ...
    ValueError: tween must be a positive integer, not 0.
    """
    if tween < 1:
        raise ValueError(messages.NOT_TWEEN.format(tween))
    result = steps[:1]
    for before, after in zip(steps, steps[1:]):
        result += [before.interpolate(after, k / tween)
                   for k in range(1, tween)] + [after]
    return result


def spiral(n_cups):
    """
    Implements the asymptotic worst-case for normal_form, see arXiv:1804.07832.
    """
    from discopy.monoidal import Ty, Box, Id
    x = Ty("x")
    unit, counit = Box("unit", Ty(), x), Box("counit", x, Ty())
    cup, cap = Box("cup", x @ x, Ty()), Box("cap", Ty(), x @ x)
    for box in [unit, counit, cup, cap]:
        box.draw_as_spider, box.drawing_name = True, ""
        box.shape, box.color = "circle", "black"
    result = unit
    for i in range(n_cups):
        result = result >> Id(x ** i) @ cap @ Id(x ** (i + 1))
    result = result >> Id(x ** n_cups) @ counit @ Id(x ** n_cups)
    for i in range(n_cups):
        result = result >>\
            Id(x ** (n_cups - i - 1)) @ cup @ Id(x ** (n_cups - i - 1))
    return result
