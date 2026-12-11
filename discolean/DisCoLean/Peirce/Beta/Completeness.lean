import DisCoLean.Peirce.Beta.TermModel
import DisCoLean.Peirce.Beta.Chain

/-!
# Completeness

Every semantic inclusion of diagrams of a countable signature is derivable,
`complete_of_countable`: Gödel's completeness theorem for NPR, section 8 of
Bonchi, Di Giorgio, Haydon and Sobociński (arXiv:2505.05306).

If `d` does not derive `e`, the predicate of the tuples that `d` relates and
`e` does not is consistent, `le_neg_iff`, so it holds of a tuple of variables
of a Henkin theory, `exists_henkin`. The theory gives the tuple witnesses,
and its model, by the truth lemma `Henkin.eval_iff`, relates the two tuples
by `d` and not by `e`.
-/

namespace DisCoLean.Peirce.Beta

open Diagram

variable {S : Signature}

/-- **Completeness** for a countable signature: every semantic inclusion of
diagrams is derivable. -/
theorem complete_of_countable [Countable S.Box] {n m} (d e : Diagram S n m) (h : d ≦ e) :
    d ≲ e := by
  by_contra hde
  have hc : Consistent (pair d e.neg ⨾ cups .white m) := fun hf =>
    hde (by simpa using le_neg_iff.2 hf)
  obtain ⟨T, x, hx⟩ := exists_henkin hc
  obtain ⟨y, hy⟩ := T.mem_ex x _
    (T.mem_mono hx ((pair_cups_eqv_dom_conj d e.neg).1.trans (exists_graph_eqv_dom _).2))
  have h2 : T.model.eval (conj d e.neg) (T.cls x) (T.cls y) := (T.eval_iff _ x y).2 hy
  have hd := soundness (conj_le_left d e.neg) T.model _ _ (T.cls_length x) (T.cls_length y) h2
  have hn := soundness (conj_le_right d e.neg) T.model _ _ (T.cls_length x) (T.cls_length y) h2
  exact (Model.eval_neg e _ _).1 hn (h T.model _ _ (T.cls_length x) (T.cls_length y) hd)

end DisCoLean.Peirce.Beta
