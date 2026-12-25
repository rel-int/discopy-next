"""Render the API templates without enumerating every class's members twice.

Our templates need only names. Autodoc reads the members when it renders
the page, so autosummary need not inspect them to write the directive.
"""
from pathlib import Path

from sphinx.ext.autodoc.mock import mock
from sphinx.ext.autosummary import (
    ImportExceptionGroup, get_documenter, import_by_name)
from sphinx.ext.autosummary.generate import (
    AutosummaryRenderer, find_autosummary_in_files)
from sphinx.util import logging


def generate(app):
    renderer = AutosummaryRenderer(app)
    sources = [app.env.doc2path(doc) for doc in sorted(app.env.found_docs)
               if not doc.startswith("_api/")]
    seen = set()
    with mock(app.config.autosummary_mock_imports):
        pending = find_autosummary_in_files(sources)
        while pending:
            entry = pending.pop()
            if entry.path is None or entry in seen:
                continue
            seen.add(entry)
            try:
                name, obj, parent, module = import_by_name(entry.name)
            except ImportExceptionGroup:
                logging.getLogger(__name__).warning(
                    "Cannot import %s", entry.name)
                continue
            objname = name.removeprefix(module + ".")
            template = entry.template or get_documenter(
                app, obj, parent).objtype + ".rst"
            text = renderer.render(template, dict(
                fullname=name, module=module, name=objname, objname=objname))
            path = Path(entry.path, name + ".rst")
            path.parent.mkdir(parents=True, exist_ok=True)
            if not path.exists() or path.read_text() != text:
                path.write_text(text)
            if template == "module.rst":
                pending.extend(find_autosummary_in_files([str(path)]))


def setup(app):
    app.connect("builder-inited", generate)
    return {"parallel_read_safe": True, "parallel_write_safe": True}
