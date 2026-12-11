"""
The interpretation of ``Monoidal.Free`` in :class:`discopy.monoidal.Diagram`
that ``draw.py`` draws for the widget of ``DisCoLean.Monoidal.Draw``.
"""

from discopy.monoidal import Box, Ty

import importlib.util
import pathlib

spec = importlib.util.spec_from_file_location(
    "draw", pathlib.Path(__file__).parent / "draw.py")
draw_py = importlib.util.module_from_spec(spec)
spec.loader.exec_module(draw_py)
draw, interpret = draw_py.draw, draw_py.interpret


def box(name, dom, cod):
    return {"box": {"name": name, "dom": dom, "cod": cod}}


f, g = box("f", ["x"], ["y"]), box("g", ["z"], [])


def test_interpret():
    x, y, z = map(Ty, "xyz")
    assert interpret({"comp": [{"id": ["x"]}, f]}) == Box("f", x, y)
    assert interpret({"tensor": [f, g]}) == Box("f", x, y) @ Box("g", z, Ty())


def test_interchange():
    left = {"tensor": [f, g]}
    right = {"comp": [{"tensor": [f, {"id": ["z"]}]},
                      {"tensor": [{"id": ["y"]}, g]}]}
    assert interpret(left) == interpret(right)
    assert draw({"terms": [left, right]}).startswith("<?xml")
