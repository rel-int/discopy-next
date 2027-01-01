"""Generate the upgrade table and stage upstream tests without import shims."""

import argparse
import ast
import json
import re
import shutil
import subprocess
import sys
import tomllib
from pathlib import Path


DOCS = Path(__file__).resolve().parent
TABLE = DOCS / "compatibility.toml"
GUIDE = DOCS / "upgrade-imports.inc"


def render(tables):
    """Render the migration table included by Sphinx."""
    sections = []
    for key, title in [("common", "Both baselines"), ("release", "1.2.2 only"),
                       ("upstream", "Post-1.2.2 upstream main only")]:
        lines = [f"### {title}", "", "| Old import | Use in next | Why |",
                 "| --- | --- | --- |"]
        for old, new, pr, note in tables[key]["renames"]:
            link = f"https://github.com/rel-int/discopy-next/pull/{pr[1:]}"
            lines.append(f"| `{old}` | `{new}` | {note} [{pr}]({link}). |")
        sections.append("\n".join(lines))
    return "\n\n".join(sections) + "\n"


def translate(source, renames):
    """Rewrite imports, keeping their local names and the test assertions."""
    def target(name):
        prefix = name
        while prefix:
            if prefix in renames:
                return renames[prefix] + name[len(prefix):]
            prefix = prefix.rpartition(".")[0]
        return name

    # AST columns are UTF-8 byte offsets. Keep bytes until after the edits.
    lines = source.encode().splitlines(keepends=True)
    offsets = [0]
    for line in lines:
        offsets.append(offsets[-1] + len(line))
    edits = []
    for node in ast.walk(ast.parse(source)):
        replacements = []
        if isinstance(node, ast.ImportFrom) and not node.level:
            for alias in node.names:
                full = f"{node.module}.{alias.name}"
                new = target(full)
                module, name = new.rsplit(".", 1)
                bind = alias.asname or alias.name
                suffix = f" as {bind}" if bind != name else ""
                replacements.append((
                    new != full, f"from {module} import {name}{suffix}"))
        elif isinstance(node, ast.Import):
            for alias in node.names:
                new = target(alias.name)
                if new != alias.name and alias.asname is None:
                    raise ValueError(
                        f"Use an explicit alias for {alias.name!r}")
                suffix = f" as {alias.asname}" if alias.asname else ""
                replacements.append((new != alias.name,
                                     f"import {new}{suffix}"))
        if any(changed for changed, _ in replacements):
            start = offsets[node.lineno - 1] + node.col_offset
            end = offsets[node.end_lineno - 1] + node.end_col_offset
            replacement = "; ".join(line for _, line in replacements)
            edits.append((start, end, replacement.encode()))
    result = source.encode()
    for start, end, replacement in sorted(edits, reverse=True):
        result = result[:start] + replacement + result[end:]
    return result.decode()


def stage(source, destination, renames):
    """Copy tests and inputs, never the old library."""
    destination.mkdir(parents=True)
    shutil.copytree(source / "test", destination / "test")
    for folder in ("notebooks", "_static"):
        shutil.copytree(source / "docs" / folder,
                        destination / "docs" / folder)
    shutil.copy2(source / "README.md", destination)
    (destination / "pytest.ini").write_text(
        "[pytest]\npythonpath = test\n"
        "testpaths = test/*.py test/*/*.py\n"
        "addopts = --import-mode=importlib\n", encoding="utf-8")
    for path in sorted((destination / "test").glob("*.py")) + sorted(
            (destination / "test").glob("*/*.py")):
        code = translate(path.read_text(encoding="utf-8"), renames)
        path.write_text(code, encoding="utf-8")
    notebooks = destination / "docs" / "notebooks"
    for path in sorted(notebooks.glob("*.md")):
        subprocess.run([
            sys.executable, "-m", "marimo", "export", "ipynb", str(path),
            "-o", str(path.with_suffix(".ipynb"))], check=True)
    for path in sorted(notebooks.glob("*.ipynb")):
        notebook = json.loads(path.read_text(encoding="utf-8"))
        for cell in notebook["cells"]:
            if cell["cell_type"] == "code":
                code = "".join(cell["source"])
                # Hide line magics from the parser, then restore them.
                magics = {}

                def mask(match):
                    label = f"__compatibility_magic_{len(magics)}__"
                    magics[label] = match.group()
                    return label

                code = re.sub(r"^(?:%|!).*$", mask, code, flags=re.MULTILINE)
                code = translate(code, renames)
                for label, magic in magics.items():
                    code = code.replace(label, magic)
                cell["source"] = code.splitlines(keepends=True)
        path.write_text(json.dumps(notebook, ensure_ascii=False),
                        encoding="utf-8")


def main():
    """Run the requested documentation or staging operation."""
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    guide = commands.add_parser("guide", help="regenerate the import table")
    guide.add_argument("--check", action="store_true")
    prepare = commands.add_parser("stage", help="stage tests and notebooks")
    prepare.add_argument("baseline", choices=("release", "upstream"))
    prepare.add_argument("checkout", type=Path)
    prepare.add_argument("destination", type=Path)
    args = parser.parse_args()
    with TABLE.open("rb") as file:
        tables = tomllib.load(file)
    if args.command == "stage":
        rows = tables["common"]["renames"] + tables[args.baseline]["renames"]
        renames = {old: new for old, new, *_ in rows}
        stage(args.checkout, args.destination, renames)
    elif args.check:
        if GUIDE.read_text(encoding="utf-8") != render(tables):
            parser.exit(1, "Run python docs/compatibility.py guide.\n")
    else:
        GUIDE.write_text(render(tables), encoding="utf-8")


if __name__ == "__main__":
    main()
