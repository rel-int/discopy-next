"""
Draw the terms of ``Monoidal.Free`` with :mod:`discopy`, for the widget of
``DisCoLean.Monoidal.Draw``.

A term is read from JSON as ``Free.toJson`` writes it, one constructor per
rule of :class:`discopy.abc.MonoidalCategory`, e.g. ``{"comp": [{"box":
{"name": "f", "dom": ["x"], "cod": ["y"]}}, {"id": ["y"]}]}``, and
interpreted in :class:`discopy.monoidal.Diagram` by the unique monoidal
functor that sends a box to the box of the same name: ``id`` to
:meth:`Diagram.id`, ``comp`` to ``>>`` and ``tensor`` to ``@``. Related terms
are sent to equal diagrams, which is what the coherence theorem of
``DisCoLean.Monoidal`` says.

The first argument is ``{"terms": [...], "symbol": "="}``: one term is drawn
as a diagram, several as an :class:`Equation` between them. The SVG goes to
standard output, an error to standard error with a non-zero exit code.

Example
-------
>>> svg = draw({"terms": [{"box": {"name": "f", "dom": ["x"], "cod": []}}]})
>>> assert svg.startswith("<?xml")
"""

import json
import sys

from discopy.monoidal import Box, Diagram, Equation, Ty


def interpret(term: dict) -> Diagram:
    """ The image of a term under the functor into diagrams. """
    (rule, value), = term.items()
    if rule == "id":
        return Diagram.id(Ty(*value))
    if rule == "box":
        return Box(value["name"], Ty(*value["dom"]), Ty(*value["cod"]))
    f, g = map(interpret, value)
    if rule == "comp":
        return f >> g
    if rule == "tensor":
        return f @ g
    raise ValueError(f"unknown rule {rule!r}")


def draw(query: dict) -> str:
    """ The SVG of a term, or of an equation between terms. """
    terms = [interpret(term) for term in query["terms"]]
    figure = terms[0] if len(terms) == 1 else Equation(
        *terms, symbol=query.get("symbol", "="))
    return figure.to_svg()


if __name__ == "__main__":
    sys.stdout.write(draw(json.loads(sys.argv[1])))
