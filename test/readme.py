"""Check that the Python code blocks of README.md run and its links resolve."""

import re
from pathlib import Path

import matplotlib
import pytest

ROOT = Path(__file__).parent.parent
README = ROOT / "README.md"
FEEDBACK_POWER = ROOT / "docs/notebooks/photonic/feedback-power/README.md"
FENCE = re.compile(r"```.*?```", re.DOTALL)
LINK = re.compile(r"\]\(([^)]*)\)")
HEADING = re.compile(r"^#+ (.+)$", re.MULTILINE)


def test_readme(monkeypatch):
    from fixtures.readme import run_code_blocks
    monkeypatch.chdir(README.parent)
    matplotlib.use("Agg")
    run_code_blocks(README)


def test_feedback_power_readme(monkeypatch):
    pytest.importorskip("discopy.photonic")
    from fixtures.readme import run_code_blocks
    monkeypatch.chdir(FEEDBACK_POWER.parent)
    matplotlib.use("Agg")
    run_code_blocks(FEEDBACK_POWER)


@pytest.mark.parametrize("readme", [README, FEEDBACK_POWER])
def test_readme_links_resolve(readme):
    text = FENCE.sub("", readme.read_text(encoding="utf-8"))
    anchors = {"#" + re.sub(r"[^\w\- ]", "", heading.lower()).replace(" ", "-")
               for heading in HEADING.findall(text)}
    broken = [target for target in LINK.findall(text)
              if not target.startswith(("http://", "https://"))
              and target not in anchors
              and not (readme.parent / target).exists()]
    assert broken == []
