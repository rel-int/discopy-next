# Upgrade from DisCoPy 1.x

Start by updating your imports, then rerun your own examples against the new version.
Use Python 3.12 or newer. DisCoPy does not keep aliases for renamed modules. In a
few cases, the old name still imports but means something different, so a
successful import is not enough to check your migration.

## Imports and extras

The first table applies both to the published 1.2.2 release and to the later
upstream `main`. Use only the second or third table, depending on your starting
point. In particular, `closed` meant different things on the two baselines.

```{include} upgrade-imports.inc
```

For example, use `from discopy.lambek.pregroup import Word` in place of
`from discopy.grammar.pregroup import Word`. A project using the old `markov`
module should start with `from discopy.copydiscard import Box, Copy, Discard`.
Choose the new `markov` category only if discarding the output of a box is
equivalent to discarding its input.

## Beyond imports

- **Types.** Use `Wire` for an atomic monoidal wire, and construct diagrams with
  the types of their own category. Convert explicitly when moving between
  levels. See [the type decision](adr/2026-12-01-types-of-two-levels-never-mix.md)
  and [the upstream `Ob` rename](https://github.com/discopy/discopy/pull/566).
  Construct a natural-number type with `Nat(n)` rather than `PRO(n)`
  ([upstream #727](https://github.com/discopy/discopy/pull/727)).
- **Functors.** Choose a functor that matches the structure of its codomain.
  A symmetric functor rejects a non-symmetric codomain when you construct it.
  Pass the maps as `ob_map` and `ar_map` if you supply them by keyword. When
  defining a category in a notebook, use `@category` rather than `@factory`
  ([#953](https://github.com/rel-int/discopy-next/pull/953)).
  See [the codomain decision](adr/2026-12-04-a-functor-requires-the-category-of-its-codomain.md).
- **Terms and drawings.** Evaluate terms to get diagrams; draw the diagram or
  its equation rather than relying on the representation of the old drawing
  object. `Equation` needs matching domains and codomains. Use
  `side_by_side(f, g, symbol=" and ").draw()` for pictures of non-parallel
  diagrams ([#1233](https://github.com/rel-int/discopy-next/pull/1233)).
  See [terms and diagrams](adr/2026-12-01-terms-are-not-diagrams.md) and
  [string and pasting diagrams](adr/2026-12-22-drawings-are-string-and-pasting-diagrams.md).
- **Circuit evaluation.** Specify `mixed=False` when differentiating a pure
  scalar amplitude. The mixed gradient instead differentiates its doubled
  channel. `measure_all=True` measures each open qubit into a fresh bit, so
  backend results can now have a bit axis where an old result was scalar.
  See the [scalar gradient change](https://github.com/rel-int/discopy-next/commit/23b5647d5)
  and the [measurement change](https://github.com/rel-int/discopy-next/commit/270d258f0).
  Write `Channel[Tensor[float]]` instead of `Channel[float]`: a channel is
  now parameterized by its underlying category
  ([#1121](https://github.com/rel-int/discopy-next/pull/1121)).
- **Saved data.** Keep your original environment and files until you have tested
  the migration. Trees and pickles naming a removed module do not load through
  its old path. A reused path can change the category on load: a saved
  `markov` diagram may load into the new Markov quotient. Rebuild it in
  `copydiscard` if you need the original equations. See
  [the alias policy](adr/2026-11-20-renames-take-no-alias.md) and
  [the Markov decision](adr/2026-12-10-markov-is-copydiscard.md).

## Reproduce the migration check

[`compatibility.toml`](https://github.com/rel-int/discopy-next/blob/main/docs/compatibility.toml)
drives the import table and stages old tests and notebooks. It changes imports
in copied files only, preserving old bindings and assertions. It does not
install compatibility aliases or import the old package into the test process.
The check covers pytest test files and notebook cells; it does not replay the
old library's implicit doctest namespaces or rewrite serialized fixture data.

From the next checkout, with the `quantum`, `lambek` and `notebooks` groups
installed, point the script at a separate checkout of the old source. Replace
`release` with `upstream` for the post-1.2.2 upstream checkout. Use a fresh
destination for each run.

```sh
next="$PWD"
stage="$PWD/.compat-check"
"$next/.venv/bin/python" docs/compatibility.py stage release ../discopy-1.2.2 "$stage"
cd "$stage"
MPLBACKEND=Agg "$next/.venv/bin/python" -m pytest --continue-on-collection-errors
MPLBACKEND=Agg "$next/.venv/bin/python" -m pytest --nbmake docs/notebooks/*.ipynb
```

Install `nbmake` into the same environment before running the notebooks. After
changing the import table, run `python docs/compatibility.py guide` to refresh
this page and `python docs/compatibility.py guide --check` to check for drift.

On the post-1.2.2 upstream suite, run
`test/symmetric.py::test_Diagram_permutation` in its own pytest process and use
`--deselect=test/symmetric.py::test_Diagram_permutation` for the rest. This old
test temporarily replaces the diagram's object class, but does not restore it
if an assertion fails. Running it in isolation prevents unrelated tests from
seeing the replacement.
