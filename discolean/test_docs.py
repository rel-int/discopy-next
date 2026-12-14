"""
The doc check of :func:`discopy.lean.to_lean`: every doctest of ``discopy/``
that prints ``to_lean()`` with no context expects a whole Lean file, which
the doctest itself checks against what ``to_lean`` returns, and which this
test checks with Lean, so that the docs, the Python and ``DisCoLean/ABC.lean``
cannot drift apart. A rewrite compiles to a term of
``DisCoLean/Monoidal/Rewrite.lean``, any other object to one over
``DisCoLean/ABC.lean``.

It is skipped when ``DisCoLean`` is not built: run ``lake build`` in
``discolean/``.
"""

import doctest
import importlib
import pathlib
import pkgutil
import subprocess

import pytest

import discopy

ROOT = pathlib.Path(__file__).parent
OLEAN = ROOT / ".lake" / "build" / "lib" / "lean" / "DisCoLean" / "Monoidal"\
    / "Rewrite.olean"


def examples() -> list[tuple[str, str]]:
    """ The name and the expected Lean file of each doctest that prints
    ``to_lean`` with no context. """
    result, finder = [], doctest.DocTestFinder()
    for info in pkgutil.walk_packages(discopy.__path__, "discopy."):
        try:
            module = importlib.import_module(info.name)
        except ImportError:
            continue
        for test in finder.find(module):
            for i, example in enumerate(test.examples):
                if "to_lean(" in example.source\
                        and example.want.startswith("import DisCoLean"):
                    want = example.want.replace("<BLANKLINE>", "")
                    result.append((f"{test.name}[{i}]", want))
    return sorted(set(result))


EXAMPLES = examples()


def test_some_examples():
    assert EXAMPLES


@pytest.mark.parametrize("name, file", EXAMPLES, ids=[n for n, _ in EXAMPLES])
def test_lean_checks(name, file, tmp_path):
    if not OLEAN.exists():
        pytest.skip(f"{OLEAN} is not built: run `lake build` in discolean/")
    path = tmp_path / "Example.lean"
    path.write_text(file)
    result = subprocess.run(
        ["lake", "env", "lean", str(path)], cwd=ROOT,
        capture_output=True, text=True, check=False)
    assert result.returncode == 0, f"{name}:\n{file}\n{result.stdout}"
