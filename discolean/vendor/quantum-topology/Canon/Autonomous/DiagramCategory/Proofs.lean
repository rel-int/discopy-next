/-
The freeness theorem of Joyal and Street for autonomous categories: proof.
-/
import Canon.Autonomous.DiagramCategory.Statements
import Canon.Lemmas.Autonomous.WordDiagrams

/-!
# Diagrams modulo planar isotopy form a free autonomous category: proof

The category is the category of words of an autonomous signature: its objects are the sequences
of wire labels, its morphisms are words of slabs (a box, a cup or a cap between two sequences of
wires) up to the interchange of two slabs and the two zig-zag relations.  It is free over the
signature by its construction.  A diagram gives a word by sweeping it from left to right, and a
word gives its standard diagram; the two are inverse to each other up to the relations of words
and up to planar isotopy.
-/

open CategoryTheory MonoidalCategory

namespace Autonomous

universe u u₂ v₂

open WordCat

/-- **The free planar autonomous category on a signature** is that of its diagrams up to planar
isotopy.

Route: the survey states the theorem without proof and refers to Joyal and Street; the
proof here follows their method for planar diagrams, cutting a diagram in general position into
slabs with one node each.  The category is the word category `WordCat.Obj S.wordSig` of the
signature: its morphisms are words of slabs (a box, a cup or a cap between wires) up to the
interchange of two slabs and the two zig-zag identities, and `wordInterp S` interprets the
variables by strands and boxes.  Freeness is `isFree_wordInterp`, the universal property of
generators and relations.  That it is the category of diagrams is
`isDiagramsModuloIsotopy_wordInterp`: diagrams and words are compared in
`isDiagramsModuloIsotopy_wordInterp_of`, which is fed with the following results.  The sweep of a
diagram from left to right is a typed word, `Diagram.isPath_sweep`.  Planar isotopic diagrams
have the same inputs and outputs and sweeps with the same class,
`Diagram.PlanarIsotopic.dom_eq`, `Diagram.PlanarIsotopic.cod_eq` and
`Diagram.PlanarIsotopic.homMk_sweep_eq`; the last one rests on `Diagram.Moves.eqv_sweep`, where
a motion changes the sweep by interchanges and zig-zags, `Cfg.Valid.eqv_sweepAt_of_tie`.  The
sweep turns drawing side by side into composition and drawing one above the other into the
tensor product, `Diagram.IsComp.sweep_eq` and `Diagram.IsTensor.homMk_sweep_eq`, and it is
known for a diagram with at most one node, `Diagram.sweep_eq_nil`,
`Diagram.sweep_eq_nil_or_turn` and `Diagram.sweep_eq_box`.  Every diagram is planar isotopic to
the standard diagram of a word, `Diagram.exists_planarIsotopic_std` (general position, then
cutting into slabs).  A relation between words is a planar isotopy of standard diagrams,
`Diagram.std_planarIsotopic_of_step`, through `Diagram.cslab_comp_cslab_interchange`,
`Diagram.cslab_comp_cslab_zig` and `Diagram.cslab_comp_cslab_zag`.  The standard diagram of a
word has the expected inputs, outputs and sweep, `Diagram.std_dom`, `Diagram.std_cod` and
`Diagram.std_sweep`, and words are drawn side by side and one above the other,
`Diagram.exists_isComp_of_isPath` and `Diagram.exists_isTensor_of_isPath`.
Departures: wires are polygonal and boxes are points, so general position is reached by moving
one vertex at a time, and the invariance of the sweep under a motion is proved by tilting the
direction of the sweep rather than by Morse theory; the free category is built from words of
slabs rather than from formal composites and tensor products of generators. -/
theorem diagrams_modulo_isotopy_free_proved (S : Signature.{u}) :
    ∃ (_ : Category.{u} (List (S.Obj × ℤ))) (_ : MonoidalCategory (List (S.Obj × ℤ)))
      (_ : RigidCategory (List (S.Obj × ℤ))) (i : Interpretation S (List (S.Obj × ℤ))),
      IsDiagramsModuloIsotopy i ∧ IsFree.{u, u, u, u₂, v₂} i :=
  ⟨inferInstanceAs (Category (Obj S.wordSig)), inferInstanceAs (MonoidalCategory (Obj S.wordSig)),
    inferInstanceAs (RigidCategory (Obj S.wordSig)), wordInterp S,
    isDiagramsModuloIsotopy_wordInterp S, isFree_wordInterp S⟩

end Autonomous
