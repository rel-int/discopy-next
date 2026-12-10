> cubic-dev-ai's review of bcc04bde (https://github.com/rel-int/discopy-next/pull/1038#pullrequestreview-6282199304):
>
> 1. docs/_ext/typehints.py:55 [P2] `checking` records `import quimb.tensor` under the wrong name, so annotations such as `quimb.tensor.TensorNetwork` cannot be resolved. Store no-alias imports under their top-level package name while preserving the submodule value for aliased imports.
> 2. changelog.d/amp-sphinx-typehint-links.fixed.md:4 [P3] The count is understated: the PR description reports 35 ambiguous-target warnings remaining, not "a handful". State the actual number, e.g. "from 2,220 to 35".
> 3. discopy/tensor.py:1379 [P3] Removing this `# ty: ignore` may re-expose an `invalid-argument-type` warning. Please confirm with `ty check` that the warning is gone, or restore the ignore.

- [WIP] @T-01a26028-2026-12-10 14:52 docs/_ext/typehints.py:55 bind a plain `import a.b` to `a`
- [ ] changelog.d fragment: from 2,220 to 35
- [ ] discopy/tensor.py:1379 confirm the ignore is unused
