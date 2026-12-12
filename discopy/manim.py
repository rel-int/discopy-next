"""
Scenes of `manim <https://www.manim.community>`_ as terms, built without
manim, the way :mod:`~discopy.lean` compiles the categories of
:mod:`~discopy.abc` to Lean.

A :class:`Term` records a call: a name of manim, e.g. ``Succession``, a
DisCoPy object, an attribute of a term or a term called on arguments. It
prints as the Python code that makes it and evaluates to what that code
makes, see :meth:`Term.eval`. A :class:`Script` is a scene of manim that
plays one animation then waits a second: it prints as the module of its
``Scene`` and evaluates to an instance of it, see :meth:`Script.to_manim`.
So :meth:`~discopy.rewrite.Rewrite.to_manim` builds the script of a rewrite
first, see :meth:`~discopy.rewrite.Rewrite.to_script`, and a test checks the
equality of scripts, not of rendered frames.

The control data of a gif of the docs is the code of its script, beside
it with the extension ``.py``, see :meth:`Script.doctest`, and the gif is
rendered from the script only when that code changes, as the Lean of
``discolean/DisCoLean/ABC.lean`` is regenerated from :func:`lean.generate`.

What a term cannot say is what DisCoPy draws at each time of a move: a move
of a rewrite is a term such as ``Layer(...).frame``, which DisCoPy evaluates
at the time manim asks for, e.g. by a simulation, see
:class:`~discopy.braided.Pull`. That is checked on the data of the
mobjects, at sampled times, by the tests of the steps.

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Term
    Script
    Canvas

.. admonition:: Functions

    .. autosummary::
        :template: function.rst
        :nosignatures:
        :toctree:

        quote
        background
"""

from __future__ import annotations

import builtins
import difflib
import inspect
import os
import re
import sys
from contextlib import contextmanager
from dataclasses import dataclass
from functools import partial
from importlib.util import find_spec
from itertools import count
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import TYPE_CHECKING, Any

from discopy import config as discopy_config

if TYPE_CHECKING:
    import manim

    from discopy.drawing import Drawing

WIDTH = 79
""" The length of a line of code, past which a call breaks its arguments. """

QUALITY = {"quality": "low_quality"}
""" The config of manim a gif of the docs is rendered under. """


@dataclass(frozen=True)
class Term:
    """
    A term of a manim scene: a ``name`` in the namespace of manim or of the
    script, a ``value``, e.g. a DisCoPy object, printed by its ``repr``, an
    ``attribute`` of a term or a ``call`` of a term on arguments. Calling a
    term, or taking one of its attributes, gives a term, as on the terms of
    :mod:`~discopy.lean`.

    Parameters:
        kind : One of ``"name"``, ``"value"``, ``"attribute"``, ``"call"``.
        symbol : The name, or that of the attribute.
        args : The value, the term of the attribute, or the function then
            the arguments of the call.
        kwargs : The keyword arguments of the call, as pairs.

    Example
    -------
    >>> canvas = Term.name("canvas")
    >>> move = canvas.move(Term.name("mobject"), run_time=2.)
    >>> print(move)
    canvas.move(mobject, run_time=2.0)
    >>> assert move == canvas.move(Term.name("mobject"), run_time=2.)
    >>> Term.value(1).eval()
    1
    """
    kind: str
    symbol: str = ""
    args: tuple = ()
    kwargs: tuple = ()

    @staticmethod
    def name(symbol: str) -> Term:
        """ The term of a name, e.g. ``Succession``. """
        return Term("name", symbol)

    @staticmethod
    def value(value) -> Term:
        """ The term of a value, printed by its ``repr``. """
        return Term("value", args=(value, ))

    def __getattr__(self, name):
        if name.startswith("_"):
            raise AttributeError(name)
        return Term("attribute", name, (self, ))

    def __call__(self, *args, **kwargs):
        return Term("call", args=(self, *args), kwargs=tuple(kwargs.items()))

    def __str__(self):
        return self.pretty()

    def pretty(self, indent: int = 0, names: tuple = ()) -> str:
        """
        The code of the term, its calls broken one argument a line when they
        do not fit in :data:`WIDTH` from ``indent``, a value that ``names``
        pairs with a name written as that name.

        Parameters:
            indent : The column the code starts at.
            names : Pairs of a value and of its name.
        """
        if self.kind == "name":
            return self.symbol
        if self.kind == "value":
            return pretty(self.args[0], indent, names)
        if self.kind == "attribute":
            return f"{self.args[0].pretty(indent, names)}.{self.symbol}"
        function, *args = self.args
        items = [pretty(arg, indent + 4, names) for arg in args] + [
            f"{key}={pretty(value, indent + 4, names)}"
            for key, value in self.kwargs]
        head, line = function.pretty(indent, names), ", ".join(items)
        if indent + len(head) + len(line) + 2 <= WIDTH and "\n" not in line:
            return f"{head}({line})"
        return f"{head}(\n" + ",\n".join(
            " " * (indent + 4) + item for item in items) + ")"

    def values(self) -> list:
        """ The values of the term, in the order its code reads them. """
        if self.kind == "value":
            return [self.args[0]]
        return values(self.args + tuple(value for _, value in self.kwargs))

    def eval(self, scope: dict | None = None):
        """
        What the code of the term makes, its names read in the ``scope``,
        by default that of :func:`namespace`, its values as they are.

        Parameters:
            scope : The names the term reads.
        """
        scope = namespace() if scope is None else scope
        if self.kind == "name":
            return scope[self.symbol]
        if self.kind == "value":
            return self.args[0]
        if self.kind == "attribute":
            return getattr(self.args[0].eval(scope), self.symbol)
        function, *args = (evaluate(arg, scope) for arg in self.args)
        return function(*args, **{
            key: evaluate(value, scope) for key, value in self.kwargs})


def pretty(value, indent: int = 0, names: tuple = ()) -> str:
    """
    The code of a term, or of a value, a tuple or a list of them, a value
    that ``names`` pairs with a name written as that name.

    >>> print(pretty((Term.name("x"), 1.0), names=((1.0, "one"), )))
    (x, one)
    """
    if isinstance(value, Term):
        return value.pretty(indent, names)
    name = lookup(value, names)
    if name is not None:
        return name
    if (inspect.isfunction(value) or inspect.isclass(value))\
            and value.__module__.startswith("discopy."):
        return f"{value.__module__[8:]}.{value.__qualname__}"
    if isinstance(value, (tuple, list)) and any(
            isinstance(x, Term) for x in value):
        items = ", ".join(pretty(x, indent, names) for x in value)
        return f"({items}, )" if isinstance(value, tuple) and len(value) == 1\
            else f"({items})" if isinstance(value, tuple) else f"[{items}]"
    return repr(value)


def values(value) -> list:
    """
    The values of a term, or of the terms in a tuple or a list.

    >>> values((Term.value(1), Term.name("f")(Term.value("a")), 2))
    [1, 'a']
    """
    if isinstance(value, Term):
        return value.values()
    if isinstance(value, (tuple, list)):
        return [x for y in value for x in values(y)]
    return []


def requirements(code: str, scope=()) -> list[str]:
    """
    The imports of the names the ``code`` reads unqualified, but those in
    ``scope`` and the builtins: a module of DisCoPy, e.g. ``monoidal``,
    ``nx`` for networkx, or a class of DisCoPy, e.g. ``Drawing``, from the
    first module, in alphabetical order, that defines it.

    Parameters:
        code : The code.
        scope : The names to leave out, e.g. those of :func:`namespace`.

    Example
    -------
    >>> from discopy.monoidal import Box, Ty
    >>> code = repr(Box("f", Ty(), Ty()).to_drawing())
    >>> for line in requirements(code): print(line)
    import networkx as nx
    from discopy import monoidal
    from discopy.drawing.planegraph import Drawing, PlaneGraph
    from discopy.utils import Node, Point
    """
    packages, classes = set(), {}
    modules = sorted(
        name for name in sys.modules if name.startswith("discopy"))
    names = set(re.findall(r"(?<![\w.'\"])([A-Za-z_]\w*)(?=[.(])", code))
    for name in sorted(names - set(scope) - set(dir(builtins))):
        if find_spec(f"discopy.{name}") is not None:
            packages.add(name)
            continue
        module = next((module for module in modules if getattr(
            getattr(sys.modules[module], name, None), "__module__", None)
            == module), None)
        if module is not None:
            classes.setdefault(module, []).append(name)
    classes.setdefault("discopy.manim", []).extend(
        name for name in ("Canvas", "background") if name in names)
    classes = {module: names for module, names in classes.items() if names}
    return ["import networkx as nx"] * ("nx" in names) + [
        f"from discopy import {', '.join(sorted(packages))}"] * bool(
        packages) + [f"from {module} import {', '.join(names)}"
                     for module, names in sorted(classes.items())]


def lookup(value, names: tuple) -> str | None:
    """
    The name ``names`` pairs with a value, if any, of the same type.

    >>> print(lookup(1.0, ((1.0, "one"), )), lookup(1, ((1.0, "one"), )))
    one None
    """
    return next((name for key, name in names if key is value or (
        type(key) is type(value) and key == value)), None)


def evaluate(value, scope: dict):
    """
    A term evaluated, as are those in a tuple or a list.

    >>> evaluate((Term.name("x"), 2), {"x": 1})
    (1, 2)
    """
    if isinstance(value, Term):
        return value.eval(scope)
    if isinstance(value, (tuple, list)):
        return type(value)(evaluate(x, scope) for x in value)
    return value


def quote(value) -> Term:
    """
    The term of a value: a bound method is the attribute of the term of its
    object, a :func:`functools.partial` the call of ``partial`` and anything
    else a value, e.g. the bound method ``layer.frame`` that a rewrite plays,
    see :meth:`~discopy.rewrite.Rewrite.moves`.

    Parameters:
        value : The value to quote.

    Example
    -------
    >>> from discopy.monoidal import Box, Ty
    >>> drawing = Box("f", Ty(), Ty()).to_drawing()
    >>> term = quote(partial(drawing.interpolate, drawing))
    >>> print(term.args[0], term.args[1].symbol)
    partial interpolate
    >>> assert term.eval()(.5) == drawing
    """
    if isinstance(value, Term):
        return value
    if isinstance(value, partial):
        return Term.name("partial")(
            quote(value.func), *map(quote, value.args), **{
                key: quote(arg) for key, arg in value.keywords.items()})
    if inspect.ismethod(value):
        return getattr(quote(value.__self__), value.__name__)
    return Term.value(value)


def namespace() -> dict[str, Any]:
    """ The names a script reads: those of ``from manim import *``, if
    manim is installed, then :func:`~functools.partial`, :class:`Canvas`
    and :func:`background`.

    >>> print(namespace()["partial"].__name__)
    partial
    """
    scope: dict[str, Any] = {}
    if find_spec("manim") is not None:
        exec("from manim import *", scope)  # pylint: disable=exec-used
    return scope | {
        "partial": partial, "Canvas": Canvas, "background": background}


@contextmanager
def background(colour: str | None):
    """
    Set manim's ``config.background_color`` to ``colour`` while it is
    entered, so that the scene built and the frames drawn under it are drawn
    for that colour, see :meth:`~discopy.utils.RichDisplay.to_manim`, or
    leave manim's if ``None``.

    Parameters:
        colour : The colour, e.g. ``"white"``.

    Example
    -------
    >>> from manim import config  # doctest: +EXTRA
    >>> with background("white"):
    ...     print(config.background_color.to_hex())
    #FFFFFF
    """
    # pylint: disable-next=import-outside-toplevel  # it needs manim
    from manim import ManimColor, config
    if colour is None:
        yield
        return
    default, config.background_color = (
        config.background_color, ManimColor(colour))
    try:
        yield
    finally:
        config.background_color = default


class Canvas:
    """
    The canvas the frames of a rewrite are drawn on: each drawing stretched
    to ``height``, see :meth:`~discopy.drawing.Drawing.stretch`, and drawn
    with ``params`` for ``background_color``, see
    :meth:`~discopy.utils.RichDisplay.to_manim`.

    Parameters:
        height : The height each drawing is stretched to.
        background_color : The colour the frames are drawn for, manim's if
            ``None``.
        params : Passed to :meth:`~discopy.utils.RichDisplay.to_manim`.

    Example
    -------
    >>> canvas = Canvas(2., xlim=(0, 1), ylim=(0, 2))
    >>> print(canvas)
    Canvas(2.0, background_color='white', xlim=(0, 1), ylim=(0, 2))
    >>> assert eval(repr(canvas)) == canvas
    """
    def __init__(self, height: float, background_color: str | None = "white",
                 **params):
        self.height, self.background_color = height, background_color
        self.params = params

    def __repr__(self):
        params = "".join(
            f", {key}={value!r}" for key, value in self.params.items())
        return f"Canvas({self.height!r}, "\
            f"background_color={self.background_color!r}{params})"

    def __eq__(self, other):
        return isinstance(other, Canvas) and (
            self.height, self.background_color, self.params) == (
            other.height, other.background_color, other.params)

    def draw(self, drawing: Drawing) -> manim.Mobject:
        """
        The mobject of a drawing on the canvas.

        Parameters:
            drawing : The drawing.
        """
        with background(self.background_color):
            return drawing.stretch(
                self.height - drawing.height).to_manim(**self.params)

    @staticmethod
    def fit(mobject: manim.Mobject) -> manim.Mobject:
        """
        The mobject scaled to fit the frame of manim's config.

        Parameters:
            mobject : The mobject.
        """
        from manim import config  # pylint: disable=import-outside-toplevel
        return mobject.scale(min(config.frame_width / mobject.width,
                                 config.frame_height / mobject.height))

    def move(self, mobject: manim.Mobject, move, **params) -> manim.Animation:
        """
        The animation of a ``move``, a function from time to drawings, see
        :meth:`~discopy.rewrite.Rewrite.moves`, on the ``mobject``: each
        frame is the drawing at its time, drawn on the canvas with the
        height and the centre of the mobject, whose parts it replaces, since
        manim's renderer draws the parts a mobject had when the animation
        began.

        Parameters:
            mobject : The mobject, e.g. that of the first drawing.
            move : The function from time, from ``0`` to ``1``, to drawings.
            params : Passed to manim's ``UpdateFromAlphaFunc``, e.g.
                ``run_time`` and ``rate_func``.
        """
        # pylint: disable-next=import-outside-toplevel  # it needs manim
        from manim import UpdateFromAlphaFunc

        def update(mob, t):
            frame = self.draw(move(t)).match_height(mob).move_to(mob)
            for part in mob.family_members_with_points():
                part.clear_points()
            mob.submobjects = frame.submobjects
        return UpdateFromAlphaFunc(mobject, update, **params)


@dataclass(frozen=True)
class Script:
    """
    A manim scene that plays one ``animation`` then waits a second, on
    ``background_color``, in one play so that the video has no seam where
    the wait begins: the ``bindings`` name, in turn, what the animation
    reads, e.g. a canvas and the mobject that moves on it.

    It prints as the module of its scene and evaluates to an instance of
    it, see :meth:`to_manim`, whose ``animation`` is that of the script.

    Parameters:
        animation : The term of the animation.
        bindings : The pairs of a name and of the term it is bound to.
        background_color : The colour of the scene, manim's if ``None``.
        name : The name of the class of the scene.

    Example
    -------
    >>> canvas = Term.name("Canvas")(2., xlim=(0, 1), ylim=(0, 2))
    >>> script = Script(Term.name("Wait")(), (("canvas", canvas), ))
    >>> print(script)  # doctest: +NORMALIZE_WHITESPACE
    from manim import *
    <BLANKLINE>
    from discopy.manim import Canvas, background
    <BLANKLINE>
    <BLANKLINE>
    class RewriteScene(Scene):
        def __init__(self, **kwargs):
            with background('white'):
                super().__init__(**kwargs)
            canvas = Canvas(2.0, xlim=(0, 1), ylim=(0, 2))
            self.animation = Wait()
    <BLANKLINE>
        def construct(self):
            with background('white'):
                self.play(Succession(self.animation, Wait()))
    >>> scene = script.to_manim()  # doctest: +EXTRA
    >>> print(type(scene).__name__, scene.animation.run_time)
    RewriteScene 1
    """
    animation: Term
    bindings: tuple[tuple[str, Term], ...] = ()
    background_color: str | None = "white"
    name: str = "RewriteScene"

    def __str__(self):
        return self.code()

    def code(self, context: dict | None = None) -> str:
        """
        The module of the scene: its imports, one name for each DisCoPy
        object its terms read, e.g. ``layer0`` for the first
        :class:`~discopy.rewrite.Layer`, then the class of the scene, as
        :func:`~discopy.lean.generate` declares what its terms use. The
        objects that the ``context`` maps to a name are written as that
        name, and not declared.

        Parameters:
            context : A dict from DisCoPy objects to names already declared.

        Example
        -------
        >>> from discopy.monoidal import Box, Ty
        >>> f = Box("f", Ty(), Ty())
        >>> script = Script(Term.name("FadeIn")(Term.value(f).to_manim()))
        >>> print(script.code().splitlines()[5])
        box0 = monoidal.Box('f', monoidal.Ty(), monoidal.Ty())
        >>> print(script.code({f: "f"}).splitlines()[-5].strip())
        self.animation = FadeIn(f.to_manim())
        >>> scene = script.to_manim()  # doctest: +EXTRA
        >>> print(type(scene.animation).__name__)
        FadeIn
        """
        names, declared = list((context or {}).items()), []
        terms = [term for _, term in self.bindings] + [self.animation]
        for value in values(terms):
            if type(value).__module__.startswith("discopy.")\
                    and not isinstance(value, Canvas)\
                    and not inspect.isroutine(value)\
                    and lookup(value, tuple(names)) is None:
                prefix = type(value).__name__.split("[")[0].lower()
                count = sum(name.startswith(prefix) for _, name in declared)
                declared.append((value, f"{prefix}{count}"))
                names.append(declared[-1])
        names = tuple(names)
        body = "\n".join(
            f"            {key} = {pretty(term, 12, names)}" for key, term
            in (*self.bindings, ("self.animation", self.animation)))
        declarations = "".join(
            f"{name} = {value!r}\n" for value, name in declared)
        colour = repr(self.background_color)
        imports = "from functools import partial\n\n"\
            if "partial(" in body else ""
        read = set(re.findall(r"\w+", declarations))
        imports += "from manim import *\n\n" + "".join(
            f"{line}\n" for line in requirements(
                declarations + body + "background()", set(namespace()) - read
                | {"self", *(key for key, _ in self.bindings)}))
        if declarations:
            imports += f"\n{declarations}"
        return (
            f"{imports}\n\nclass {self.name}(Scene):\n"
            "    def __init__(self, **kwargs):\n"
            f"        with background({colour}):\n"
            "            super().__init__(**kwargs)\n"
            f"{body}\n\n"
            "    def construct(self):\n"
            f"        with background({colour}):\n"
            "            self.play(Succession(self.animation, Wait()))\n")

    def to_manim(self) -> manim.Scene:
        """
        The scene of the script: an instance of a subclass of manim's
        ``Scene``, its ``animation`` evaluated as the module of
        :func:`str` reads.
        """
        # pylint: disable-next=import-outside-toplevel  # it needs manim
        from manim import Scene, Succession, Wait
        script = self

        def __init__(self, **kwargs):
            with background(script.background_color):
                Scene.__init__(self, **kwargs)
                scope = namespace()
                for key, term in script.bindings:
                    scope[key] = evaluate(term, scope)
                self.animation = script.animation.eval(scope)

        def construct(self):
            with background(script.background_color):
                self.play(Succession(self.animation, Wait()))
        return type(self.name, (Scene, ), {
            "__init__": __init__, "construct": construct})()

    def render(self, path: str) -> manim.Scene:
        """
        Render the scene to ``path``, in the format its extension names,
        e.g. ``gif`` or ``mp4``, under manim's ``config``, e.g. of a
        ``with tempconfig(...)`` around the call.

        Parameters:
            path : Where to render the scene.
        """
        # pylint: disable-next=import-outside-toplevel  # it needs manim
        from manim import tempconfig
        path = os.path.abspath(path)
        extension = os.path.splitext(path)[1][1:]
        with TemporaryDirectory() as directory:
            movie = os.path.join(directory, "movie.mp4")\
                if extension == "gif" else path
            with tempconfig({
                    "media_dir": directory, "output_file": movie,
                    "format": "mp4" if extension == "gif" else extension}):
                scene = self.to_manim()
                scene.render()
            if extension == "gif":
                os.makedirs(os.path.dirname(path), exist_ok=True)
                encode_gif(movie, path)
        return scene

    def check(self, path: str) -> bool:
        """
        Check the code of the script against the control data at ``path``:
        write it there when missing, or when
        :data:`~discopy.config.OVERRIDE_DOCTEST_IMAGES` is ``True``, and
        raise an ``AssertionError`` with the diff otherwise when it differs.

        Parameters:
            path : The file of the code, e.g. ``yanking.py``.

        Returns:
            Whether the code was written.

        Example
        -------
        >>> from tempfile import TemporaryDirectory
        >>> script = Script(Term.name("Wait")())
        >>> with TemporaryDirectory() as directory:
        ...     path = os.path.join(directory, "wait.py")
        ...     assert script.check(path) and not script.check(path)
        ...     Script(Term.name("Wait")(2.)).check(path)
        Traceback (most recent call last):
        ...
        AssertionError: ...wait.py is not the code of the script:
        ...
        -            self.animation = Wait()
        +            self.animation = Wait(2.0)
        ...
        """
        code = str(self)
        if os.path.exists(path) and not discopy_config.OVERRIDE_DOCTEST_IMAGES:
            control = Path(path).read_text(encoding="utf-8")
            if control == code:
                return False
            diff = "".join(difflib.unified_diff(
                control.splitlines(True), code.splitlines(True),
                str(path), "script"))
            raise AssertionError(
                f"{path} is not the code of the script:\n{diff}\n"
                "Delete it, or set discopy.config.OVERRIDE_DOCTEST_IMAGES "
                "= True, to write it and render what it controls again.")
        os.makedirs(os.path.dirname(os.path.abspath(path)), exist_ok=True)
        Path(path).write_text(code, encoding="utf-8")
        return True

    def doctest(self, path: str) -> manim.Scene:
        """
        The scene, rendered to the gif at ``path`` under :data:`QUALITY`
        only when its code changes: the code of the script is the control
        data of the gif, beside it with the extension ``.py``, see
        :meth:`check`, so that a gif of the docs is tested against the
        code that renders it, not compared frame by frame. A missing gif is
        rendered too.

        Parameters:
            path : The gif, e.g. ``docs/_static/traced/yanking.gif``.
        """
        # pylint: disable-next=import-outside-toplevel  # it needs manim
        from manim import tempconfig
        written = self.check(os.path.splitext(path)[0] + ".py")
        if written or not os.path.exists(path):
            with tempconfig(QUALITY | {
                    "verbosity": "WARNING", "progress_bar": "none"}):
                return self.render(path)
        return self.to_manim()


def encode_gif(movie: str, path: str) -> None:
    """
    Encode a movie as a gif with a palette of its own colours, which
    :meth:`Script.render` uses rather than manim's encoder: manim reduces
    the palette it computes to the fixed one of ``rgb8``, three bits of red
    and green and two of blue, so that the greys of an anti-aliased wire
    turn yellow and white turns blue.

    Parameters:
        movie : The path of the movie, e.g. an ``mp4``.
        path : Where to write the gif.

    Example
    -------
    >>> import os, av, numpy as np  # doctest: +EXTRA
    >>> from tempfile import TemporaryDirectory
    >>> with TemporaryDirectory() as directory:
    ...     movie = os.path.join(directory, "grey.mp4")
    ...     with av.open(movie, "w") as container:
    ...         stream = container.add_stream("libx264", rate=10)
    ...         stream.width = stream.height = 16
    ...         for value in (0, 128, 255):
    ...             image = np.full((16, 16, 3), value, dtype=np.uint8)
    ...             frame = av.VideoFrame.from_ndarray(image, format="rgb24")
    ...             container.mux(stream.encode(frame))
    ...         container.mux(stream.encode())
    ...     encode_gif(movie, os.path.join(directory, "grey.gif"))
    ...     with av.open(os.path.join(directory, "grey.gif")) as container:
    ...         images = [frame.to_ndarray(format="rgb24")
    ...                   for frame in container.decode(video=0)]
    >>> print(len(images), all(
    ...     (image[..., 0] == image[..., 2]).all() for image in images))
    3 True
    """
    # pylint: disable-next=import-outside-toplevel  # it needs av
    import av
    # pylint: disable-next=import-outside-toplevel  # it needs av
    from av.filter import Graph
    with av.open(movie) as source, av.open(path, "w") as target:
        stream = source.streams.video[0]
        gif = target.add_stream(
            "gif", rate=stream.average_rate, width=stream.width,
            height=stream.height, pix_fmt="pal8")
        graph = Graph()
        buffer, split = graph.add_buffer(template=stream), graph.add("split")
        palette = graph.add("palettegen", "stats_mode=diff")
        dither = graph.add(
            "paletteuse", "dither=bayer:bayer_scale=5:diff_mode=rectangle")
        sink = graph.add("buffersink")
        buffer.link_to(split)
        split.link_to(palette, 0, 0)
        split.link_to(dither, 1, 0)
        palette.link_to(dither, 0, 1)
        dither.link_to(sink)
        graph.configure()
        for frame in source.decode(video=0):
            graph.push(frame)
        graph.push(None)
        for pts in count():
            try:
                frame = graph.vpull()
            except av.error.EOFError:
                break
            frame.pts, frame.time_base = pts, gif.codec_context.time_base
            target.mux(gif.encode(frame))
        target.mux(gif.encode())
