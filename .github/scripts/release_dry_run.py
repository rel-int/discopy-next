"""Exercise the release wheel without putting the checkout on sys.path."""

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import tomllib


EXTRA_IMPORTS = {
    "tensor": ("quimb.tensor", "cotengra", "opt_einsum"),
    "quantum": ("discopy.quantum.tk", "discopy.quantum.pennylane"),
    "lambek": ("discopy.lambek.bobcat", "spacy", "transformers"),
    "photonic": ("discopy.photonic", "discopy.photonic.perceval"),
    "notebooks": ("discopy.drawing.widget", "marimo"),
    "docs": ("sphinx", "myst_nb"),
    "test": ("coverage", "hypothesis", "pytest", "xdist"),
    "typst": ("typst",),
    "optimiser": ("osqp",),
    "manim": ("manim",),
}


def run(*command, cwd):
    """Run off-tree and do not inherit a source PYTHONPATH."""
    env = os.environ.copy()
    env.pop("PYTHONPATH", None)
    subprocess.run(command, cwd=cwd, check=True, env=env)


def environment(root):
    """Create a fresh env, with no installed packages for uv to prefer."""
    run("uv", "--no-config", "venv", "--python", sys.executable, "venv",
        cwd=root)
    binary = "Scripts/python.exe" if os.name == "nt" else "bin/python"
    return root / "venv" / binary


def floors(source, wheel):
    """Check each extra independently with the lowest direct requirements."""
    project = source / "pyproject.toml"
    extras = tomllib.loads(project.read_text(encoding="utf-8"))["project"][
        "optional-dependencies"]
    failed = []
    for extra in ("", *extras):
        label = extra or "base"
        print(f"\n=== {label} ===", flush=True)
        with TemporaryDirectory() as scratch:
            root = Path(scratch)
            try:
                python = environment(root)
                # Reading the project requirements makes them direct to uv;
                # using only the wheel would resolve them as transitive.
                selected = [extra] if extra else []
                for name in selected:
                    for requirement in extras[name]:
                        if requirement.startswith("discopy["):
                            selected.extend(dep for dep in
                                            requirement[8:-1].split(",")
                                            if dep not in selected)
                options = [arg for name in selected
                           for arg in ("--extra", name)]
                target = f"{wheel}[{extra}]" if extra else str(wheel)
                run("uv", "--no-config", "pip", "install", "--python", python,
                    "--resolution", "lowest-direct", "-r", project,
                    *options, target, cwd=root)
                run("uv", "--no-config", "pip", "check", "--python", python,
                    cwd=root)
                run(python, "-I", "-c", """
from importlib import import_module
import sys
from pathlib import Path
import discopy
from discopy.monoidal import Box, Ty

assert Path(discopy.__file__).is_relative_to(sys.prefix), discopy.__file__
assert '<svg' in Box('f', Ty('x'), Ty('y')).to_svg()
for module in sys.argv[1:]:
    print(f'Importing {module}', flush=True)
    import_module(module)
""", *EXTRA_IMPORTS.get(extra, ()), cwd=root)
            except subprocess.CalledProcessError:
                failed.append(label)
    if failed:
        raise SystemExit(
            f"Failed wheel installations or smoke tests: {', '.join(failed)}")


def notebooks(source, wheel):
    """Run the same notebook suite as CI, but with only the installed code."""
    with TemporaryDirectory() as scratch:
        root = Path(scratch)
        python = environment(root)
        run("uv", "--no-config", "pip", "install", "--python", python,
            f"{wheel}[test,docs,tensor]", cwd=root)
        docs = root / "docs"
        docs.mkdir()
        shutil.copytree(source / "docs/notebooks", docs / "notebooks")
        exporter = docs / "export_notebooks.py"
        shutil.copyfile(source / "docs/export_notebooks.py", exporter)
        run(python, "-I", exporter, "--check", "--jobs", "2", cwd=root)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("check", choices=("floors", "notebooks"))
    parser.add_argument("source", type=Path)
    parser.add_argument("dist", type=Path)
    args = parser.parse_args()
    wheel, = args.dist.resolve().glob("discopy-*.whl")
    {"floors": floors, "notebooks": notebooks}[args.check](
        args.source.resolve(), wheel)
