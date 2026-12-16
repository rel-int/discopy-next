> vulture: `unused variable 'templatename' (100% confidence)`, lint job exits 3 ([log](https://github.com/rel-int/discopy-next/actions/runs/49852085405/job/153614006823)). underscore it, like `_app` in `conf.py`'s `short_toctree_titles`:
>
> ```suggestion
> def source_button(app, pagename, _templatename, context, doctree):
> ```
>
> <!-- cubic:v=d3893452-9dc5-4a52-886a-9f7db78b170b -->
> <!-- cubic:review-run=ed420ef9-2fbe-5c4b-881d-126aced9754d -->
> <!-- metadata:{"confidence":9} -->
> P2: This regression test does not cover the documented viewcode behavior: a future source-link change could add a button to `_modules` pages while this test still passes. Enable `sphinx.ext.viewcode` and render a representative API page so its generated viewcode page is asserted to have no source button.

- [WIP] @T-008c86f9-2026-12-16 16:58 Check the source button callback against Vulture and a generated viewcode page.
