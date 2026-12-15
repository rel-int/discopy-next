> #1174 open head=91f4b0c2 Link public members on each API class page
> cubic: last review COMMENTED on 91f4b0c2 = head
> reviews: cubic-dev-ai[bot] COMMENTED@91f4b0c2
> threads: 3, unresolved 3, on us 3 (ccr route failed: resolution unknown)
>
> review 6353100620 cubic-dev-ai[bot] COMMENTED@91f4b0c2
> **3 issues found** across 5 files
>
> 1. docs/_templates/class.rst:8 [cubic-dev-ai[bot]] thread-root-id=4931029074
> [P2] `:undoc-members:` makes autodoc emit full entries for undocumented public members on each class page. Those names also appear in the new summary links, so they show up twice, against the "each name appears once" goal. Summary links need anchors, so consider linking undocumented members from the summary without rendering them as full entries.
>
> 2. docs/_ext/members.py:36 [cubic-dev-ai[bot]] thread-root-id=4931029088
> [P2] `summary` adds a full member list for every class description in a doctree. The `trace_term` template has two `autoclass` blocks on one page, so its generated member links are duplicated; deduplicate equivalent descriptions or render the summary once per page.
>
> 3. docs/_ext/members.py:51 [cubic-dev-ai[bot]] thread-root-id=4931029107
> [P2] The write-time summary depends on `app.class_members`, but `index_members` creates that state only in `env-updated` and never stores it in the environment. Make the index available to parallel writers through `env` with the required merge/version handling, or rebuild it from `app.env` in `summary`.

- [WIP] @amp-6f0020a6-2026-12-15 14:31 Verify summary anchors and parallel builds, and show only one summary per class page.
