import Lean
import DisCoLean

/-!
Fail unless every theorem of `DisCoLean.Statements`, its submodules and
`DisCoLean.Premonoidal.Rewrite` rests on nothing but `propext`,
`Quot.sound` and `Classical.choice`: `sorry` is the axiom `sorryAx` and each
`native_decide` an axiom of its own. Run it with `lake env lean Audit.lean`.

Then print what each module of DisCoPy proves: a table of the stages of
`Doctrine.Complete`, one row per module of `DisCoLean.lattice`, each stage the
instance of that name in its file, e.g. `DisCoLean.Braided.coherent`, or the
field of that name of its `Doctrine.Module`, e.g. `DisCoLean.Traced.module`,
marked `proved` or `admitted`, i.e. resting on `sorryAx`. Fail when a module
has no instance of a stage, when a stage is admitted that `admitted` below
does not list, and when one it lists is proved: the lists only shrink, and
the change that proves a stage removes it.
-/

/-- The modules of DisCoPy with a doctrine, by the namespace of their file:
those of the lattice of Python's free categories, and `Premonoidal`, which
`monoidal` implements with `abc.MonoidalCategory`. -/
def modules : List Lean.Name :=
  (`Premonoidal :: DisCoLean.lattice.map Prod.fst).mergeSort (·.toString ≤ ·.toString)

/-- The modules admitted as a whole, each a `Doctrine.Module`: those with a
bubble that no level has yet, `Curry` over swaps or copies, `Feedback` or
`Bang`. -/
def wholesale : List Lean.Name :=
  [`Closed.Symmetric, `Closed.CopyDiscard] ++
  [`Feedback.Closed, `Traced.Closed].flatMap
    (fun p => [`Monoidal, `Balanced, `Symmetric, `CopyDiscard].map (p ++ ·)) ++
  [`Feedback, `Traced].flatMap
    (fun p => [`Balanced, `Spacial, `Symmetric, `CopyDiscard, `Comarkov, `Biproduct].map
      (p ++ ·)) ++
  [`Feedback.Monoidal, `Traced.Monoidal, `Feedback.Cat, `Traced.Cat, `Linear.Cat,
    `Linear.Monoidal, `Linear.Symmetric, `Linear.CopyDiscard, `Dataflow.Symmetric,
    `Dataflow.CopyDiscard]

/-- The stages of `Doctrine.Complete`, by the name of their instance. -/
def stages : List Lean.Name :=
  [`doctrine, `diagrams, `coherent, `formal, `normalising, `plumbed, `rewriting, `terms]

/-- The stages that are admitted, each `module.stage`. -/
def admitted : List Lean.Name :=
  [`Cat.formal, `Cat.terms,
    `Premonoidal.formal, `Premonoidal.normalising, `Premonoidal.rewriting, `Premonoidal.terms,
    `Monoidal.formal, `Monoidal.normalising, `Monoidal.rewriting, `Monoidal.terms,
    `Closed.Monoidal.formal, `Closed.Monoidal.normalising, `Closed.Monoidal.rewriting,
    `Closed.Monoidal.terms] ++
  ([`Spacial, `Braided, `Balanced, `Rigid, `Pivotal, `Ribbon].flatMap fun m =>
    [m ++ `normalising, m ++ `rewriting, m ++ `terms]) ++
  ([`Symmetric, `Compact, `CopyDiscard, `Markov, `Cartesian, `Mergenoise, `Comarkov,
    `Cocartesian, `Biproduct, `Frobenius].flatMap
    fun m => [m ++ `normalising, m ++ `plumbed, m ++ `rewriting, m ++ `terms])

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames.zipIdx.filterMap fun (name, index) =>
    if (`DisCoLean.Statements).isPrefixOf name || name == `DisCoLean.Premonoidal.Rewrite
    then some index else none
  let allowed := [``propext, ``Quot.sound, ``Classical.choice]
  let mut audited := #[]
  for (name, info) in env.constants.map₁.toList do
    let stated := (env.getModuleIdxFor? name).any (modules.contains ·.toNat)
    if stated && info matches .thmInfo _ then
      for used in ← collectAxioms name do
        unless allowed.contains used do
          throwError "{name} depends on the axiom {used}"
      audited := audited.push name
  for root in [`DisCoLean.Statements, `DisCoLean.Premonoidal.Rewrite] do
    unless audited.any (fun name => root.isPrefixOf name) do
      throwError "{root} has no audited theorem"
  logInfo m!"{audited.size} theorems audited: {audited.qsort Name.lt}"

open Lean Elab Command in
run_cmd do
  let pad (s : String) (n : Nat) : String := s ++ "".pushn ' ' (n - s.length)
  let width := modules.foldl (fun n m => max n m.toString.length) 0
  let mut rows := #[String.intercalate " | "
    (pad "module" width :: stages.map fun stage => pad (toString stage) 11)]
  for m in modules do
    let mut row := #[pad (toString m) width]
    let whole := `DisCoLean ++ m ++ `module
    if (← getEnv).contains whole then
      unless wholesale.contains m do
        throwError "{whole} admits {m} as a whole: list it in `wholesale`"
      unless (← collectAxioms whole).contains ``sorryAx do
        throwError "{whole} is proved: give {m} an instance of each stage"
      let cells := stages.map fun _ => pad "admitted" 11
      rows := rows.push (String.intercalate " | " (row.toList ++ cells))
      continue
    if wholesale.contains m then
      throwError "{m} is listed in `wholesale` and has no {whole}: remove it"
    for stage in stages do
      let name := `DisCoLean ++ m ++ stage
      unless (← getEnv).contains name do
        throwError "{m} has no instance of the stage {stage}: {name}"
      let isAdmitted := (← collectAxioms name).contains ``sorryAx
      let listed := admitted.contains (m ++ stage)
      if isAdmitted && !listed then
        throwError "{name} is admitted: prove it, or list it in `admitted`"
      if listed && !isAdmitted then
        throwError "{name} is proved: remove it from `admitted`"
      row := row.push (pad (if isAdmitted then "admitted" else "proved") 11)
    rows := rows.push (String.intercalate " | " row.toList)
  logInfo m!"What each module proves:\n{String.intercalate "\n" rows.toList}"
