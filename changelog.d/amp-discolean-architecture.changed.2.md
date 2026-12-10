`discopy.lean` compiles each class of `discopy.abc` to a Lean class of its
own file, `discolean/DisCoLean/ABC/<Class>.lean`, written by
`python -m discopy.lean discolean/DisCoLean`: its operations take and return
typed arrows, its axioms are fields that compare raw arrows up to the
`Setoid` of the class, and the objects of a monoidal category are the arrows
of a `ColouredMonoid`, typed by the colours on either side. `lean.generate`
returns the files by path, and `lean.theory`, `lean.THEORIES` and the `Laws`
classes are removed: the theory of `monoidal.Diagram` on the nose is
`abc.PremonoidalCategory`
([next#670](https://github.com/rel-int/discopy-next/issues/670)).
