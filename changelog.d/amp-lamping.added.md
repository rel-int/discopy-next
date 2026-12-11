Lamping's algorithm for optimal reduction in `discopy.interaction`: `lamping`,
the interaction system of Gonthier, Abadi and Lévy with fans, croissants and
brackets at each level, of which fans indexed by a level alone are a special
case, `Net.sharing`, the sharing graph of a lambda term, `Context`, the token
of the context semantics, under which the `Execution` into `Int` of partial
functions is invariant, and `readback`, which reads the beta normal form of
a term off the execution of its net, through the functor (`Net.readback`) or
by walking the net in place (`Rewriter.execute`, `Rewriter.readback`), reduced
or not ([next#1109](https://github.com/rel-int/discopy-next/pull/1109)).
