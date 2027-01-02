`matrix.asarray` builds an array from nested entries by stacking the ones
the active backend already owns, so `Matrix([t], 1, 1)` keeps the gradient
of a PyTorch tensor `t` where converting it entry by entry read it as a
scalar and detached it.
