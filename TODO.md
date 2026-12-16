> P2: This change removes `ComarkovCategory` from biproduct hypergraphs, so `Hypergraph[biproduct.Diagram].from_function(...)` disappears even though `function` and `noise` are explicitly restored here. Re-expose `from_function` as well to avoid breaking callers of the existing hypergraph API.
> P3: Replace the existing `Accepted...` status with the canonical `Superseded by [`2026-12-10-biproduct-merges-stay-boxes.md`](...)` line. Appending this sentence leaves the ADR with both accepted and superseded statuses and violates the ADR status convention.

- [WIP] @T-dc49bb58-f49b-47f1-bc62-a1dfd3066daf-2026-12-16 10:04 Keep from_function available on biproduct hypergraphs
- [WIP] @T-dc49bb58-f49b-47f1-bc62-a1dfd3066daf-2026-12-16 10:04 Mark the biproduct exception superseded
