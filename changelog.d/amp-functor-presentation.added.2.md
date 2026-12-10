A term folds itself along a functor: `cat.Functor.__call__` is `other.fold(self)`, with
`Ob.fold`, `Arrow.fold`, `Box.fold`, `Sum.fold` and `AlphaEquivalence.fold` in `cat` and
`Layer.fold`, `Box.fold` and `Box.unfold` in `monoidal`, and each box of plumbing says how the
functors of its level map it, `braided.BraidWord.fold`, `pivotal.TemperleyLieb.fold`,
`ribbon.Tangle.fold`, `frobenius.Cospan.fold`, `markov.Cofunction.fold`,
`comarkov.Function.fold` and `biproduct.Matrix.fold`.
