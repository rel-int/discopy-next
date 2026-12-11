import DisCoLean.Monoidal.Draw

/-!
# Drawing diagrams with DisCoPy

The terms of `Monoidal.Free S`, the free monoidal category on a signature,
drawn by DisCoPy itself: each is sent to `draw.py`, which interprets it in
`discopy.monoidal.Diagram` by the functor that is the identity on boxes and
draws it. Related terms are drawn as the same diagram, which is coherence.

Put the cursor on a `#draw`, or in the proof at the end, to see the drawings in
the infoview; shift-click a closed subterm of a goal and pick
"DisCoPy diagram" to draw it alone.

The signature is a recipe: crack an egg into a white and a yolk, beat the white
into foam, whisk the yolk with sugar into cream, fold the two together.
-/

namespace DisCoLean.Monoidal.Diagrams

inductive Ingredient
  | egg | white | yolk | sugar | foam | cream | mousse

instance : ToString Ingredient where
  toString
    | .egg => "egg" | .white => "white" | .yolk => "yolk" | .sugar => "sugar"
    | .foam => "foam" | .cream => "cream" | .mousse => "mousse"

inductive Step
  | crack | beat | whisk | fold

instance : ToString Step where
  toString | .crack => "crack" | .beat => "beat" | .whisk => "whisk" | .fold => "fold"

open Ingredient in
abbrev Recipe : Signature where
  Ob := Ingredient
  Box := Step
  dom | .crack => [egg] | .beat => [white] | .whisk => [yolk, sugar] | .fold => [foam, cream]
  cod | .crack => [white, yolk] | .beat => [foam] | .whisk => [cream] | .fold => [mousse]

instance : ToString Recipe.Ob := inferInstanceAs (ToString Ingredient)
instance : ToString Recipe.Box := inferInstanceAs (ToString Step)

local infixr:60 " ≫ " => Free.comp
local infixr:70 " ⊗ " => Free.tensor

abbrev box (b : Step) : Free Recipe := .box b
abbrev id (X : List Ingredient) : Free Recipe := .id X

#draw box .crack

/-- The recipe, as a term: `egg ⊗ sugar → mousse`. -/
def mousse : Free Recipe :=
  box .crack ⊗ id [.sugar] ≫ box .beat ⊗ box .whisk ≫ box .fold

#draw mousse

-- Two terms that differ by the interchange law are the same diagram.
#draw box .beat ⊗ box .whisk,
  box .beat ⊗ id [.yolk, .sugar] ≫ id [.foam] ⊗ box .whisk

attribute [local instance] Free.Axioms.none

/-- Beating and whisking happen in either order: the panel draws each goal of
the proof as an equation between its two sides. -/
example : Free.Rel (box .beat ⊗ box .whisk)
    (box .beat ⊗ id [.yolk, .sugar] ≫ id [.foam] ⊗ box .whisk) := by
  with_panel_widgets [DrawPanel]
    refine .trans (.tensor_congr (.symm (.comp_id (.box _))) (.symm (.id_comp (.box _)))) ?_
    exact .tensor_comp (.box _) (.id _) (.id _) (.box _)

end DisCoLean.Monoidal.Diagrams
