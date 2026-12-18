"""Draw the laws of each free category on its module page."""

from pathlib import Path

from sphinx.util import logging

from discopy import abc, cat, monoidal
from discopy.testable import Axiom, Equation
from discopy.utils import AxiomError

logger = logging.getLogger(__name__)


def laws(category):
    """Take the names from abc, their implementations from the category."""
    owners = {name: base for base in reversed(category.__mro__)
              if base.__module__ == abc.__name__
              for name, value in vars(base).items() if isinstance(value, Axiom)}
    return {name: (owners[name], law) for name, law in category.axioms.items()
            if name in owners and law.applicable}


def on_one_wire(arrow):
    """Embed a plain category's paths in the free monoidal category."""
    def wire(obj):
        return monoidal.Ty(str(obj))

    return monoidal.Id(wire(arrow.dom)).then(*(
        monoidal.Box(str(box), wire(box.dom), wire(box.cod))
        for box in arrow.inside))


def components(equation):
    """A law of a functor can equate tuples of both objects and arrows."""
    if not isinstance(equation.terms[0], tuple):
        yield "", equation
        return
    for i, terms in enumerate(zip(*equation.terms, strict=True)):
        cls = monoidal.Equation if isinstance(terms[0], monoidal.Diagram) \
            else Equation
        yield f"-{i}", cls(*terms, symbols=equation.symbols)


def illustrate(name, law, directory):
    """A failing law may return the exception raised building its terms."""
    try:
        equation = law.canonical()
    except (AttributeError, AxiomError, TypeError, ValueError) as error:
        equation = error
    if equation is NotImplemented:
        return
    label = f"``{name}``" + (" (failing)" if law.broken else "")
    if isinstance(equation, Exception):
        logger.info("Cannot draw %s: %s", law, equation)
        yield from (f"{label} (no schematic diagram)", "")
        return
    yield from (label, "")
    category = law.category
    for suffix, part in components(equation):
        if isinstance(part.terms[0], cat.Arrow)\
                and not hasattr(part.terms[0], "to_drawing"):
            part = monoidal.Equation(*map(on_one_wire, part.terms),
                                     symbols=part.symbols)
        if not hasattr(part, "draw"):
            yield from (f"``{part}``", "")
            continue
        filename = f"{category.__module__}.{category.__name__}.{name}{suffix}.svg"
        part.draw(path=str(directory / filename))
        yield from (f".. image:: /_api/{filename}",
                    f"   :alt: {part}", "   :align: center", "")


def gallery(category, directory):
    """Group the canonical equations by the class that states them."""
    title = f"Axioms of {category.__name__}"
    yield from ("", title, "-" * len(title), "")
    try:
        category.ob("A")
    except TypeError:
        yield "This category's objects take no names for schematic diagrams."
        yield ""
        return

    yield from ("These are the laws declared in :mod:`~discopy.abc`. "
                "Sides that coincide by construction look the same. "
                "A law marked *failing* need not hold in this implementation.", "")
    groups = {}
    for name, (owner, law) in laws(category).items():
        groups.setdefault(owner.__name__, []).append((name, law))
    for owner, declarations in groups.items():
        yield from (owner, "^" * len(owner), "")
        for name, law in declarations:
            yield from illustrate(name, law, directory)


def process_module(app, what, name, module, options, lines):
    """Ignore summaries, re-exports and the boxes of a category."""
    if what != "module" or app.env.temp_data.get("docname") != f"_api/{name}":
        return
    for key, cls in list(vars(module).items()):
        if (isinstance(cls, type) and cls.__module__ == name
                and cls.__name__ == key and issubclass(cls, cat.Arrow)
                and (key == "Arrow" or issubclass(cls, monoidal.Diagram))
                and cls.ar is cls):
            lines.extend(gallery(cls, Path(app.srcdir) / "_api"))


def setup(app):
    app.connect("autodoc-process-docstring", process_module)
    return {"parallel_read_safe": True, "parallel_write_safe": True}
