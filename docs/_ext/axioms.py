"""Draw each law once, on the page of the abc class that states it."""

from pathlib import Path

from sphinx.util import logging

from discopy import (
    abc, balanced, biproduct, braided, cartesian, cat, cocartesian, comarkov,
    frobenius, markov, monoidal, pivotal, ribbon, rigid, spacial, symmetric)
from discopy.closed import monoidal as closed, symmetric as closed_symmetric
from discopy.dataflow import symmetric as dataflow
from discopy.feedback import (
    balanced as feedback_balanced, cat as feedback_cat, monoidal as feedback,
    spacial as feedback_spacial, symmetric as feedback_symmetric)
from discopy.linear import cat as linear_cat, monoidal as linear
from discopy.testable import Axiom, Equation
from discopy.utils import AxiomError

logger = logging.getLogger(__name__)

FREE = (
    cat.Arrow, monoidal.Diagram, spacial.Diagram, braided.Diagram,
    balanced.Diagram, symmetric.Diagram, markov.Diagram, comarkov.Diagram,
    cartesian.Diagram, cocartesian.Diagram, biproduct.Diagram,
    closed.Diagram, closed_symmetric.Diagram, rigid.Diagram,
    linear_cat.Arrow, linear.Diagram, feedback_cat.Arrow, feedback.Diagram,
    feedback_spacial.Diagram, feedback_balanced.Diagram,
    feedback_symmetric.Diagram, dataflow.Diagram, pivotal.Diagram,
    ribbon.Diagram, frobenius.Diagram)
"""
The free categories to draw in, the least structure first: a law is drawn in
the first one that implements the class stating it and can build its terms.
"""

STEPS = {
    (abc.MonoidalCategory, "interchanging"): monoidal.Interchanging,
    (abc.BraidedCategory, "braiding"): braided.DoubleBraiding,
    (abc.BraidedCategory, "braid_sliding"): braided.BraidSliding,
    (abc.SymmetricCategory, "swap_sliding"): symmetric.SwapSliding,
    (abc.RigidCategory, "snaking"): rigid.Snaking,
    (abc.RigidCategory, "cup_sliding"): rigid.CupSliding,
    (abc.RigidCategory, "cap_sliding"): rigid.CapSliding,
    (abc.HypergraphCategory, "fusing"): frobenius.Fusing,
    (abc.HypergraphCategory, "eye_popping"): frobenius.EyePopping,
    (abc.HypergraphCategory, "leg_crossing"): frobenius.LegCrossing}
"""The rewrite step that applies a law, whose page animates it."""


def canonical(owner, law):
    """The equation an abc class states, on the boxes of a free category."""
    for category in FREE:
        if not issubclass(category, owner):
            continue
        try:
            return law.bind(category).canonical()
        except (AttributeError, AxiomError, TypeError, ValueError) as error:
            logger.info("Cannot draw %s in %s: %s", law, category, error)
    return None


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


def illustrate(owner, name, law, directory):
    """Draw a law its class states itself, not one it aliases or drops."""
    if not law.applicable or law.function.__qualname__ \
            != f"{owner.__qualname__}.{name}":
        return
    equation = canonical(owner, law)
    if equation is None:
        return
    yield ""
    for suffix, part in components(equation):
        if not hasattr(part, "draw") and isinstance(part.terms[0], cat.Arrow):
            part = monoidal.Equation(*map(on_one_wire, part.terms),
                                     symbols=part.symbols)
        if not hasattr(part, "draw"):
            yield from (f"``{part}``", "")
            continue
        filename = f"{owner.__module__}.{owner.__name__}.{name}{suffix}.svg"
        part.draw(path=str(directory / filename))
        yield from (f".. image:: /_api/{filename}",
                    f"   :alt: {part}", "   :align: center", "")


def link_step(owner, name):
    """Link a law to the rewrite step that applies it, if there is one."""
    step = STEPS.get((owner, name))
    if step is not None:
        path = f"{step.__module__}.{step.__name__}"
        yield from ("", "As a rewrite step: "
                    f":class:`{path.removeprefix('discopy.')} <{path}>`.", "")


def failing(category):
    """The laws of abc that fail in a category, by the class stating them."""
    groups = {}
    for name, law in category.axioms.items():
        owner = next((
            base for base in reversed(category.__mro__)
            if base.__module__ == abc.__name__
            and isinstance(vars(base).get(name), Axiom)), None)
        if owner is not None and law.broken:
            groups.setdefault(owner, []).append(name)
    return groups


def list_failing(category):
    """Link each law that fails to its drawing."""
    groups = failing(category)
    if not groups:
        return
    yield from ("", ".. rubric:: Laws that fail", "")
    for owner, names in groups.items():
        path = f"{owner.__module__}.{owner.__name__}"
        links = ", ".join(f":meth:`{name} <{path}.{name}>`" for name in names)
        yield f"* :class:`~{path}`: {links}"
    yield ""


def process_docstring(app, what, name, obj, options, lines):
    """Only the page of a class itself, not its summaries and re-exports."""
    page = app.env.temp_data.get("docname")
    if what == "class" and page == f"_api/{name}" and isinstance(obj, type) \
            and getattr(obj, "ar", None) is obj and hasattr(obj, "axioms"):
        lines.extend(list_failing(obj))
    owner, _, law = name.rpartition(".")
    if what == "method" and page == f"_api/{owner}" and isinstance(obj, Axiom)\
            and owner == f"{abc.__name__}.{obj.category.__name__}":
        lines.extend(illustrate(
            obj.category, law, obj, Path(app.srcdir) / "_api"))
        lines.extend(link_step(obj.category, law))


def setup(app):
    app.connect("autodoc-process-docstring", process_docstring, priority=700)
    return {"parallel_read_safe": True, "parallel_write_safe": True}
