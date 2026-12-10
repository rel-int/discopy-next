> USER's ruling, given live through Puck on 2026-12-10: `discopy.optyx` is renamed to `discopy.photonic`.
>
> The module `discopy/optyx/photonic.py` (modes, beam splitters, dual rail, fusions) becomes `discopy.photonic.modes` (USER: "yes rename to modes"), so the package reads `qubits`, `modes`, `classical`.
>
> Defaults I gave USER that he did not object to:
> - No alias: `discopy.optyx` goes away, like earlier renames.
> - `test/optyx/`, the notebooks, and the docs follow the new name.
> - The Apache-2.0 `LICENSE` and `NOTICE` stay in the package directory.
> - The `optyx` extra or dependency group becomes `photonic`.
> - The docstring may still credit Optyx as the original project.
>
> Watch for `messages.py` names such as `OPTYX_FEEDFORWARD_DAGGER`, `api_names.py`, the proptest corpus, and notebook export.
>
> Open items this collides with: nightmare6728's #995 (dual rail functor, draft), giodefelice-agents' #461 (optyx notebook), our #997 (optyx boxes shadowing `function`), and the planned optyx names pull request from #939. Name them on the item, and record the ruling as the desire rules say for a ruling.

- [x] Move discopy/optyx to discopy/photonic and photonic.py to modes.py, no alias
- [x] Rename every import, string and name that says optyx: messages, extras, workflows, proptest, test/optyx, docs, notebooks
- [x] Record the ruling: an ADR, a changelog fragment, the colliding items
- [ ] Run next-checks, the proptest corpus and the photonic notebooks
