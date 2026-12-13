> cubic-dev-ai, review of #1160 (https://github.com/rel-int/discopy-next/pull/1160#pullrequestreview-6319284173):
>
> > P1 discopy/peirce/temporal.py:942: `fixed_point` can overwrite a user-supplied interpretation when its generated temporary name already exists in `self.ar`. Choose a name not present in the model before adding the temporary relation.
>
> > P2 discopy/peirce/temporal.py:729: `bound` now rejects any daggered modality, so guarded loop bodies containing a converse of `Next` fail during construction even though the previous API accepted them. Thread the line through daggered no-agent modalities, or reject them with an explicit documented constraint rather than silently narrowing valid guarded bodies.
>
> > P2 discopy/drawing/backend.py:817: `wire_colour` bypasses backend overrides by calling `Backend.foreground` directly. Dispatch through the concrete backend, such as a classmethod calling `cls.foreground`, so custom backends retain their foreground-color behavior.

- [WIP] @T-aa2e1bc2-2026-12-13 10:41 fixed_point picks a name the model does not have
- [WIP] @T-aa2e1bc2-2026-12-13 10:41 a converse bubble threads the line into the converse of its body
- [WIP] @T-aa2e1bc2-2026-12-13 10:42 wire_colour dispatches through the backend
