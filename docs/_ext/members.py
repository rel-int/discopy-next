"""Link each public member to its first definition in the class's MRO."""

from collections import defaultdict

from docutils import nodes
from sphinx import addnodes
from sphinx.util.nodes import make_refnode


def select_member(app, what, name, obj, skip, options):
    """Skip circular aliases and attributes already rendered by Napoleon."""
    if what not in ("class", "exception"):
        return None
    if name in app.env.temp_data.get("documented_attributes", ()):
        return True
    cutoff = options.get("inherited-members")
    if isinstance(obj, type) and cutoff:
        # Autodoc copies annotations from bases onto subclasses. Look for
        # the binding itself before the inherited-members cutoff.
        for i, base in enumerate(app.env.temp_data.get("class_mro", ())):
            if i and base.__name__ in cutoff:
                return True
            if name in vars(base):
                break
    if name == "ar" and isinstance(obj, type):
        from discopy.cat import Arrow
        if obj is not Arrow and vars(obj).get("ar") is obj:
            return True
    return None


def record_bases(app, what, name, obj, options, lines):
    """Remember the MRO while autodoc has the class, including re-exports."""
    if what in ("class", "exception") and isinstance(obj, type):
        app.env.temp_data["class_mro"] = obj.__mro__
        app.env.temp_data["documented_attributes"] = {
            line.removeprefix(".. attribute:: ") for line in lines
            if line.startswith(".. attribute:: ")}
        if app.env.docname.rsplit("/", 1)[-1] == name:
            app.env.temp_data["class_bases"] = [name] + [
                f"{base.__module__}.{base.__qualname__}"
                for base in obj.__mro__[1:]]


def attach_bases(app, doctree):
    """Only summarise the page's own class, e.g. traced.monoidal.TraceTerm."""
    bases = app.env.temp_data.get("class_bases")
    if not bases:
        return
    for desc in doctree.findall(addnodes.desc):
        if bases[0] in desc[0].get("ids", ()):
            desc["class_bases"] = bases
            return


def index_members(app, env):
    """Index actual anchors once, after parallel readers have finished."""
    members = defaultdict(dict)
    for path, entry in env.get_domain("py").objects.items():
        owner, _, name = path.rpartition(".")
        if not name.startswith("_"):
            members[owner][name] = entry
    app.class_members = members


def summary(app, doctree, docname):
    for desc in doctree.findall(addnodes.desc):
        if not desc.get("class_bases"):
            continue
        targets = {}
        for path in desc["class_bases"]:
            for member, entry in app.class_members.get(path, {}).items():
                targets.setdefault(member, (path, entry))

        groups = {title: nodes.paragraph()
                  for title in ("Attributes", "Methods")}
        for member, (path, entry) in sorted(targets.items()):
            method = entry.objtype.endswith("method")
            group = groups["Methods" if method else "Attributes"]
            if group.children:
                group += nodes.Text(", ")
            group += make_refnode(app.builder, docname, entry.docname,
                                  entry.node_id, nodes.literal("", member),
                                  f"{path}.{member}")
        content = desc[-1]
        position = next((i for i, child in enumerate(content)
                         if isinstance(child, addnodes.desc)), len(content))
        for title, group in groups.items():
            if group.children:
                content.insert(position, nodes.rubric("", title))
                content.insert(position + 1, group)
                position += 2


def setup(app):
    app.connect("autodoc-skip-member", select_member)
    app.connect("autodoc-process-docstring", record_bases, priority=600)
    app.connect("doctree-read", attach_bases)
    app.connect("env-updated", index_members)
    app.connect("doctree-resolved", summary)
    return {"parallel_read_safe": True, "parallel_write_safe": True}
