`docs/export_notebooks.py` runs each notebook as the Python file
`marimo convert` writes, not its Markdown: marimo runs that file as
`__main__`, which a worker spawned by `multiprocessing`, e.g. by cotengra's
optimizer, imports again, and a Markdown one failed it with a `SyntaxError`
([next#641](https://github.com/rel-int/discopy-next/pull/641)).
