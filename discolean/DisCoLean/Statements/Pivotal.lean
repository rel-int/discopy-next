import DisCoLean.Pivotal

/-!
# No pivotal diagram equal to a coloured one has fewer cups and caps

`discopy.pivotal.Diagram.straighten` rewrites a diagram to an equal one with
fewer cups and caps. Its output has a colouring of its regions where the
region inside each cup and cap is one above the region outside: a reading
that weighs as many as the diagram has cups and caps. Here such a diagram has
the fewest cups and caps among all those equal to it in the free pivotal
category, `optimal`, so that each output is checked by its colouring.

What is not proved here: that `straighten` returns a diagram equal to the one
it is given, and that the output has such a colouring. `test/pivotal.py`
checks both on random diagrams: neither the choice of the rotations nor the
yanking of snakes is modelled. The definitions are restated by `rfl`, and
`Audit.lean` covers this file.
-/

namespace DisCoLean.Statements.Pivotal

open _root_.DisCoLean.Monoidal (Signature)
open _root_.DisCoLean.Pivotal
open _root_.DisCoLean.Pivotal.Diagram (of wires cups caps leftTranspose
  rightTranspose)

/-! ## Definitions -/

variable {S : Signature}

/-- A wire is a generating object, dualised or not, and the dual of a list of
wires takes them in the reverse order. -/
theorem duals_def (x : Wire S) (xs : List (Wire S)) :
    x.dual = (x.1, !x.2) ∧ duals xs = (xs.map Wire.dual).reverse :=
  ⟨rfl, rfl⟩

/-- A box of the signature, upright or turned by a half turn, a cup and a
cap, with their domains and codomains. -/
theorem box_def (f : S.Box) (x : Wire S) :
    (Box.box f false).dom = (S.dom f).map (·, false)
    ∧ (Box.box f false).cod = (S.cod f).map (·, false)
    ∧ (Box.box f true).dom = duals ((S.cod f).map (·, false))
    ∧ (Box.box f true).cod = duals ((S.dom f).map (·, false))
    ∧ (Box.cup x).dom = [x, x.dual] ∧ (Box.cup x).cod = []
    ∧ (Box.cap x : Box S).dom = [] ∧ (Box.cap x).cod = [x, x.dual] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

variable [DecidableEq S.Ob]

/-- The nested cups and caps. -/
theorem cups_def (x : Wire S) (xs : List (Wire S)) :
    cups [] = wires ([] : List (Wire S))
    ∧ caps [] = wires ([] : List (Wire S))
    ∧ cups (x :: xs) = .comp (.whiskerLeft (S := signature S) [x]
        (.whiskerRight (S := signature S) (cups xs) [x.dual])) (of (.cup x))
    ∧ caps (x :: xs) = .comp (of (.cap x)) (.whiskerLeft (S := signature S) [x]
        (.whiskerRight (S := signature S) (caps xs) [x.dual])) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The two transposes of a diagram from `X` to `Y`. -/
theorem transpose_def (X Y : List (Wire S)) (f : Diagram S) :
    leftTranspose X Y f = .comp
        (.comp (.whiskerRight (S := signature S) (caps (duals X)) (duals Y))
          (.whiskerRight (S := signature S)
            (.whiskerLeft (S := signature S) (duals X) f) (duals Y)))
        (.whiskerLeft (S := signature S) (duals X) (cups Y))
    ∧ rightTranspose X Y f = .comp
        (.comp (.whiskerLeft (S := signature S) (duals Y) (caps X))
          (.whiskerLeft (S := signature S) (duals Y)
            (.whiskerRight (S := signature S) f (duals X))))
        (.whiskerRight (S := signature S) (cups (duals Y)) (duals X)) :=
  ⟨rfl, rfl⟩

/-- The equality of the free pivotal category holds the interchange law, the
two snake equations and, for each box, the turned box is both transposes of the
box. It is a congruence for the composition and the whiskering,
`Pivotal.Diagram.Eqv`. -/
theorem axioms_hold (f g : Diagram S) (x : Wire S) (b : S.Box) (t : Bool) :
    Diagram.Eqv
      (.comp (.whiskerRight (S := signature S) f g.dom)
        (.whiskerLeft (S := signature S) f.cod g))
      (.comp (.whiskerLeft (S := signature S) f.dom g)
        (.whiskerRight (S := signature S) f g.cod))
    ∧ Diagram.Eqv
      (.comp (.whiskerRight (S := signature S) (of (.cap x)) [x])
        (.whiskerLeft (S := signature S) [x] (of (.cup x.dual))))
      (wires [x])
    ∧ Diagram.Eqv
      (.comp (.whiskerLeft (S := signature S) [x.dual] (of (.cap x)))
        (.whiskerRight (S := signature S) (of (.cup x.dual)) [x.dual]))
      (wires [x.dual])
    ∧ Diagram.Eqv (of (.box b (!t)))
      (leftTranspose (Box.box b t).dom (Box.box b t).cod (of (.box b t)))
    ∧ Diagram.Eqv (of (.box b (!t)))
      (rightTranspose (Box.box b t).dom (Box.box b t).cod (of (.box b t))) :=
  ⟨.interchange f g, .snake_left x, .snake_right x, .rotate_left b t,
    .rotate_right b t⟩

omit [DecidableEq S.Ob] in
/-- What a box reads: any labels with equal sums, with no weight; a cup and a
cap read opposite labels and weigh the first. -/
theorem boxReads_def (f : S.Box) (t : Bool) (x : Wire S) (a : Flow)
    (u v : List Flow) (w : Int) :
    (BoxReads (.box f t) u v w
      ↔ u.length = (Box.box f t).dom.length
        ∧ v.length = (Box.box f t).cod.length ∧ total u = total v ∧ w = 0)
    ∧ BoxReads (.cup x) [a, -a] [] a.1
    ∧ BoxReads (.cap x : Box S) [] [a, -a] a.1 := by
  refine ⟨⟨fun h => ?_, ?_⟩, .cup x a, .cap x a⟩
  · cases h with
    | box _ _ hu hv h => exact ⟨hu, hv, h, rfl⟩
  · rintro ⟨hu, hv, h, rfl⟩
    exact .box f t hu hv h

omit [DecidableEq S.Ob] in
/-- A reading of a diagram reads its layers one after the other, adding their
weights, and a layer reads its box, keeping the labels on either side. -/
theorem reads_def (f : Diagram S) (l : Monoidal.Layer (signature S))
    (ls : List (Monoidal.Layer (signature S))) (u v : List Flow) (w : Int) :
    (Diagram.Reads f u v w ↔ u.length = f.dom.length ∧ Path f.inside u v w)
    ∧ (Path ([] : List (Monoidal.Layer (signature S))) u v w
      ↔ v = u ∧ w = 0)
    ∧ (Path (l :: ls) u v w
      ↔ ∃ m a b, LayerReads l u m a ∧ Path ls m v b ∧ w = a + b)
    ∧ (LayerReads l u v w ↔ ∃ p x y q, u = p ++ x ++ q ∧ v = p ++ y ++ q
      ∧ p.length = l.left.length ∧ q.length = l.right.length
      ∧ BoxReads (S := S) l.box x y w) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

omit [DecidableEq S.Ob] in
/-- The number of cups and caps of a diagram. -/
theorem bends_def (f : Diagram S) (b : S.Box) (t : Bool) (x : Wire S) :
    f.bends = f.inside.countP (fun l => Diagram.isBend (S := S) l.box)
    ∧ Diagram.isBend (.box b t : Box S) = false
    ∧ Diagram.isBend (.cup x : Box S) = true
    ∧ Diagram.isBend (.cap x : Box S) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## Theorems -/

/-- Equal diagrams have the same readings, with the same weights. -/
theorem invariance {f g : Diagram S} (h : Diagram.Eqv f g) (u v : List Flow)
    (w : Int) : Diagram.Reads f u v w ↔ Diagram.Reads g u v w :=
  (Diagram.eqv_reads h).2.2 u v w

omit [DecidableEq S.Ob] in
/-- No reading weighs more than the number of cups and caps. -/
theorem lower_bound {f : Diagram S} {u v : List Flow} {w : Int}
    (h : Diagram.Reads f u v w) : w ≤ f.bends :=
  Diagram.weight_le h

/-- A diagram with a reading that weighs its number of cups and caps has the
fewest among the diagrams equal to it in the free pivotal category. -/
theorem optimal {f g : Diagram S} (h : Diagram.Eqv f g) {u v : List Flow}
    (tight : Diagram.Reads f u v f.bends) : f.bends ≤ g.bends :=
  Diagram.optimal h tight

/-- A closed loop needs a cup and a cap, however it is drawn: the bound is
reached. -/
theorem loop_needs_two (x : Wire S) (g : Diagram S)
    (h : Diagram.Eqv (.comp (of (.cap x)) (of (.cup x))) g) : 2 ≤ g.bends := by
  have composable : (of (.cap x)).cod = (of (.cup x)).dom := rfl
  have two : Diagram.bends (S := S)
      (.comp (of (.cap x)) (of (.cup x))) = 2 := by
    unfold Diagram.bends
    rw [Monoidal.Diagram.inside_comp composable]
    rfl
  have one : ((⟨1, by decide⟩ : Flow)).1 = 1 := rfl
  have tight : Diagram.Reads (.comp (of (.cap x)) (of (.cup x))) [] [] 2 :=
    (Diagram.reads_comp composable).2 ⟨_, _, _,
      Diagram.reads_of.2 (.cap x ⟨1, by decide⟩),
      Diagram.reads_of.2 (.cup x ⟨1, by decide⟩), rfl⟩
  have := Diagram.optimal h (u := []) (v := []) (by simpa [two] using tight)
  omega

end DisCoLean.Statements.Pivotal
