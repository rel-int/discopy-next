### Both baselines

| Old import | Use in next | Why |
| --- | --- | --- |
| `discopy.grammar` | `discopy.lambek` | Rename the package and its submodules. Use the `lambek` extra in place of `grammar`. [#675](https://github.com/rel-int/discopy-next/pull/675). |
| `discopy.frobenius` | `discopy.hypergraph` | Use this for diagrams with spiders, cups and caps. [#1295](https://github.com/rel-int/discopy-next/pull/1295). |
| `discopy.hypergraph` | `discopy.cospan.hypergraph` | Use this for the cospan representation. The free category now occupies the old module name. [#1295](https://github.com/rel-int/discopy-next/pull/1295). |
| `discopy.markov` | `discopy.copydiscard` | Preserve copy and discard without assuming discard is natural. The new `markov` module imposes that equation. [#1063](https://github.com/rel-int/discopy-next/pull/1063). |
| `discopy.traced` | `discopy.traced.monoidal` | Use the monoidal level for the old planar trace; choose `traced.symmetric` if you need swaps. [#1131](https://github.com/rel-int/discopy-next/pull/1131). |
| `discopy.feedback` | `discopy.feedback.symmetric` | Delayed feedback is organised by categorical level; use the symmetric level for the old category. [#737](https://github.com/rel-int/discopy-next/pull/737). |
| `discopy.feedback.HeadOb` | `discopy.dataflow.symmetric.HeadOb` | Stream head and tail types and their operators belong to dataflow. [#737](https://github.com/rel-int/discopy-next/pull/737). |
| `discopy.feedback.TailOb` | `discopy.dataflow.symmetric.TailOb` | Use dataflow for access to a stream's tail. [#737](https://github.com/rel-int/discopy-next/pull/737). |
| `discopy.feedback.Head` | `discopy.dataflow.symmetric.Head` | Use dataflow for access to a stream's head. [#737](https://github.com/rel-int/discopy-next/pull/737). |
| `discopy.feedback.Tail` | `discopy.dataflow.symmetric.Tail` | Use dataflow for access to a stream's tail. [#737](https://github.com/rel-int/discopy-next/pull/737). |
| `discopy.feedback.FollowedBy` | `discopy.dataflow.symmetric.FollowedBy` | Use dataflow for stream initialization. [#737](https://github.com/rel-int/discopy-next/pull/737). |
| `discopy.drawing.drawing` | `discopy.drawing.string` | This is the intermediate string diagram used by the drawing pipeline. [#1343](https://github.com/rel-int/discopy-next/pull/1343). |
| `discopy.drawing.drawing.Drawing` | `discopy.drawing.string.Diagram` | Rename the intermediate drawing class. High-level `Diagram.draw()` remains the entry point. [#1343](https://github.com/rel-int/discopy-next/pull/1343). |
| `discopy.drawing.Drawing` | `discopy.drawing.string.Diagram` | Import the intermediate class from `drawing.string`. [#1343](https://github.com/rel-int/discopy-next/pull/1343). |

### 1.2.2 only

| Old import | Use in next | Why |
| --- | --- | --- |
| `discopy.closed` | `discopy.closed.monoidal` | In 1.2.2 `closed` was biclosed. Use the monoidal level for the two directed exponentials. [#743](https://github.com/rel-int/discopy-next/pull/743). |

### Post-1.2.2 upstream main only

| Old import | Use in next | Why |
| --- | --- | --- |
| `discopy.biclosed` | `discopy.closed.monoidal` | Use the monoidal level for the two directed exponentials. [#743](https://github.com/rel-int/discopy-next/pull/743). |
| `discopy.closed` | `discopy.closed.copydiscard` | On post-1.2.2 upstream `main`, `closed` added copy and discard. Use this level to preserve that structure. [#1063](https://github.com/rel-int/discopy-next/pull/1063). |
| `discopy.cmap.CMap` | `discopy.combinatorial.Map` | Rename both the module and the class. [#1295](https://github.com/rel-int/discopy-next/pull/1295). |
| `discopy.cmap` | `discopy.combinatorial` | Open combinatorial maps live here. [#1295](https://github.com/rel-int/discopy-next/pull/1295). |
