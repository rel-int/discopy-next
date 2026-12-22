`to_lean` compiles onto the typed classes of `DisCoLean/ABC/`: a category is
an instance `[cat : DaggerMonoidalCategory Unit C0 C1]` with one colour, a
box a typed arrow `f : Hom C1 X.val Y.val` rather than a raw one with its
boundary as a hypothesis, a law the field of its class, e.g.
`cat.associativity`, and a whiskering or tensor is cast to its types nested
on the right `by simp`. A bubble raises, as `abc.BubbleCategory` does not
compile yet. Rewrites are over the layer lists of
`DisCoLean/Premonoidal/Rewrite.lean`, moved from `Monoidal/`, whose
rewrites are an instance of the typed `ABC.Precategory`
([next#1163](https://github.com/rel-int/discopy-next/pull/1163)).
