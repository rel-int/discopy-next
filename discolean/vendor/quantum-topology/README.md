# Joyal–Street freeness from Quantum topology in Lean

The 62 files under `Canon/` that `Canon.Autonomous.DiagramCategory.Proofs` imports, copied from
[formal-math-library/quantum-topology](https://github.com/formal-math-library/quantum-topology/tree/4934c65b02a1a91fbdcd7ddc4a69bfd1e335ccbf)
at `4934c65`, path `library/Canon/`. Copyright 2026 Anthropic PBC, Apache License 2.0: see `LICENSE`
and `NOTICE`. The first commit that adds them is an unchanged copy, so `git log -p` on this folder
shows every change made here.

It states and proves that diagrams of the graphical language of autonomous categories, up to planar
isotopy, form the free autonomous category (Selinger's survey, Theorem 4.10). The library is not a
default target: build it with `lake build Canon`.
