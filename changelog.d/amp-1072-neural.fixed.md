The backward pass of `neural.network.Lens.copy` sums the gradients and nothing
else: it returned `nan` on an infinite input and summed real gradients by XOR
on a boolean one. `neural.symmetrise.haar` with `d = 1` draws a sign per sample,
where it orthonormalised across the batch ([next#1394](https://github.com/rel-int/discopy-next/pull/1394)).
