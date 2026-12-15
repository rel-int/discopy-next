> P2: Daggering a mapped bubble can leave the result square: reconstruction runs `bubble_drawing` before this reversed map is assigned, so unequal-boundary bubbles lose their rounded rendering. Preserve the map during reconstruction or recompute the bubble drawing after assigning it.

- [WIP] @T-8ee4caad-2026-12-15 20:12 Preserve rounded drawing when daggering a mapped bubble
