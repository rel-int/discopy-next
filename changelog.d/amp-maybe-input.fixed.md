`Maybe` channels reject `None` as an ordinary input, reserving it for failure
so that composing with the identity preserves the result
([next#1195](https://github.com/rel-int/discopy-next/pull/1195)).
