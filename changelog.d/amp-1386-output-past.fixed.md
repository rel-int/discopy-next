`photonic.compiler`: `compile_to_semm` no longer raises `RecursionError` on a
graph with gflow. An output is never measured, so it has no past: a node fused
to it waits for its photons only. When the minimum path cover still orders two
nodes each before the other, another path cover is compiled, and a graph with
none raises a `ValueError`
([next#1643](https://github.com/rel-int/discopy-next/pull/1643)).
