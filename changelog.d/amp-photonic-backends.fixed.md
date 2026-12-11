`discopy.photonic`: `EvalResult.density_matrix` of a pure state no longer
raises `AttributeError` when a backend returns a box, and lays its axes out as
that of a mixed state does, each output wire's ket axis followed by its bra
axis, which its docstring now says.
