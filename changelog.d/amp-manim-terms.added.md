`discopy.manim`, the scenes of manim as terms built without manim and printed as the code that renders them: `Rewrite.to_script` builds the scene that `Rewrite.to_manim` evaluates, and `to_manim(doctest=...)` checks a gif of the docs against the code of its script beside it, rendering it again only when that code changes
([next#1153](https://github.com/rel-int/discopy-next/pull/1153)).
