`string.Diagram.then` lines up wires by a scan from the composition boundary that moves each node
only as far as it must, sliding ports along their box before it moves the box, so that
composition is associative and keeps the margins of a single layer
([next#PR](https://github.com/rel-int/discopy-next/pull/PR)).
