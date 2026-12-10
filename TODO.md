> USER, live through Puck: "file and fix". File the issue for the Sphinx regression you found (the 2,220 "more than one target found" warnings from autodoc_typehints="description", and the axioms' type parameter X in abc.py linking to quantum.zx.X) and fix it. Take the cheap ty and pylint items with it: the 27 unused-ignore-comment, the 38 unsupported-base, and the 44 false undefined-variable on abc.py's PEP 695 bounds. A separate thread is starting a deep review of the documentation's content, so keep to the build warnings and links.

- [WIP] @T-01a26028-2026-12-10 14:10 Type hints link the object their name means in its module, and a type parameter links nothing (#1035)
- [x] Remove ty's 27 unused-ignore-comment
- [x] Fix ty's 38 unsupported-base, filed as #1036
- [x] Fix pylint's 44 false undefined-variable on abc.py's PEP 695 bounds
