> These repository-relative image URLs break the snake image when the published README is rendered on PyPI. Use absolute GitHub raw URLs for both theme assets so the README works outside the repository view.

> `save` writes relative to the working directory, so the documented root-level command creates assets at the repository root instead of `docs/_static/ribbon/`. Resolve output names relative to `__file__` before writing.

- [WIP] @T-8a1dbb66-916b-4692-9427-4b7e60822fce-2026-12-16 15:29 Verify published image URLs and regenerate beside the script from another directory.
