# Tuples from monoidal up

## Context

[`2026-12-02-a-binder-for-feedback.md`](2026-12-02-a-binder-for-feedback.md) put terms side by
side, a `Tuple`, in `feedback` and the levels above it, because the body of a feedback binder
returns its outputs and its next state together. Nothing in a tuple needs feedback: `(a, b)` is
the identity on `X @ Y` applied to `a` and `b`, planar when the free variables of `a` are left of
those of `b`. Below `feedback`, a Python function abstracted into a term could not return a
tuple, and a diagram of several outputs did not read back as a term. The README recipe imported
`discopy.feedback.symmetric` for that reason alone, and the gap was one of those that kept
`Diagram.from_callable` from being deprecated (#1245). toumix asked, on 2026-12-21, in
[#1290](https://github.com/rel-int/discopy-next/pull/1290), why plain `symmetric` and
`copydiscard` terms cannot return a tuple, then, told there is no reason:

> move it inside

## Decision

- `Tuple` is a term of `monoidal` and every level above it, built by each level as any factory
  is. A Python function returns a tuple of terms at any of them; `cat` still refuses one, as a
  term of a category has one output.
- `Diagram.to_term` reads a diagram of several outputs as a tuple from `monoidal` up, and the
  reading law holds of it.
- `Let.canonical_form` inlines an expression of several outputs into a tuple that takes them in
  a block, in order, from `monoidal` up.
- The rest of the record superseded stands as written: the feedback binder, the trace binder,
  `wait`, the rewrites of feedback and its reading.

## Consequences

- `discopy.feedback.monoidal.Tuple` is the tuple of that level, a subclass of
  `discopy.monoidal.Tuple`, and keeps its name.
- `to_term` no longer raises on a diagram of several outputs below `feedback`.
- The README recipe uses `discopy.symmetric`.

## Status

Accepted, 2026-12-21, carried out by
[#1290](https://github.com/rel-int/discopy-next/pull/1290).
