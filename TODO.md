> Ruling from toumix: in the discopy-next API docs, title each module's page with its whole path after `discopy`, such as `feedback.closed` instead of just `closed`. The generated pages come from the autosummary template (docs/_templates, module.rst), so the change probably belongs there. Check that the sidebar, toctrees and the architecture table links still work. Top-level modules keep their single name, such as `monoidal`.
>
> PR #1063 (branch amp/copydiscard) is changing docs/api/syntax.rst and the architecture table at the same time, so keep this change to the template where you can, to avoid conflicts.
>
> Build the docs to check for new warnings against main. Do the work yourself, then reply to thread T-01a2615e-406a-71e6-a4c5-96e028b8e986 with what changed.

- [x] Title module pages with their path after discopy in docs/_templates/module.rst
- [WIP] @T-515faec9-5915-4324-96b0-b68d13073435-2026-12-11 08:34 Check the sidebar, toctrees and architecture table links
- [x] Compare docs build warnings against main
