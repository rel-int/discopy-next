/-
The word category of an autonomous signature is its category of diagrams modulo planar isotopy.
-/
import Canon.Lemmas.Autonomous.Assembly
import Canon.Lemmas.Autonomous.Reps
import Canon.Lemmas.Autonomous.StepIso
import Canon.Lemmas.Autonomous.Sweep.Soundness

/-!
# The word category is the category of diagrams

The word category of an autonomous signature has the sequences of wire labels as objects and
words of slabs, up to the interchange of two slabs and the two zig-zag relations, as morphisms.
With the interpretation of the variables by strands and boxes it is the category of diagrams
modulo planar isotopy: `Autonomous.isDiagramsModuloIsotopy_wordInterp` collects the comparison of
diagrams and words (the sweep of a diagram, the standard diagram of a word) into this one
statement, for every signature.
-/

namespace Autonomous

universe u

open CategoryTheory MonoidalCategory WordCat Diagram

/-- The word category of an autonomous signature, with the interpretation of the variables by
strands and boxes, is the category of diagrams modulo planar isotopy: a diagram represents the
class of the word read off by sweeping it from left to right, and a word is represented by its
standard diagram. -/
theorem isDiagramsModuloIsotopy_wordInterp (S : Signature.{u}) :
    @IsDiagramsModuloIsotopy S (inferInstanceAs (Category (Obj S.wordSig)))
      (inferInstanceAs (MonoidalCategory (Obj S.wordSig)))
      (inferInstanceAs (RigidCategory (Obj S.wordSig))) (wordInterp S) :=
  isDiagramsModuloIsotopy_wordInterp_of S Diagram.std Diagram.isPath_sweep
    (fun _ _ h => h.dom_eq) (fun _ _ h => h.cod_eq) (fun _ _ h => h.homMk_sweep_eq)
    (fun D _ _ h => h.sweep_eq D.isPath_sweep)
    (fun _ _ _ h => h.homMk_sweep_eq)
    Diagram.sweep_eq_nil Diagram.sweep_eq_nil_or_turn Diagram.sweep_eq_box
    (fun D => D.exists_planarIsotopic_std) (fun hw hs => std_planarIsotopic_of_step hw hs)
    (fun hw => std_dom hw) (fun hw => std_cod hw) (fun hw => std_sweep hw)
    (fun hw hw' => exists_isComp_of_isPath hw hw')
    (fun hw hw' => exists_isTensor_of_isPath hw hw')

end Autonomous
