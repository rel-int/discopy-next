import Lean
import DisCoLean.Statements

/-!
Fail unless every theorem of `DisCoLean/Statements.lean` and of its submodules rests on nothing but `propext`,
`Quot.sound` and `Classical.choice`: `sorry` is the axiom `sorryAx` and each
`native_decide` an axiom of its own. Run it with `lake env lean Audit.lean`.

Then print what each module of DisCoPy proves: a table of the stages of
`Doctrine.Complete`, one row per module, each stage the instance of that name
in its file, e.g. `DisCoLean.Braided.coherent`, marked `proved` or
`admitted`, i.e. resting on `sorryAx`. Fail when a module has no instance of
a stage, when a stage is admitted that `admitted` below does not list, and
when one it lists is proved: the list only shrinks, and the change that
proves a stage removes it.
-/

/-- The modules of DisCoPy with a doctrine, by the namespace of their file. -/
def modules : List Lean.Name :=
  [`Cat, `Premonoidal, `Monoidal, `Spacial, `Braided, `Balanced, `Symmetric, `Rigid, `Pivotal,
    `Ribbon, `Compact]

/-- The stages of `Doctrine.Complete`, by the name of their instance. -/
def stages : List Lean.Name :=
  [`doctrine, `diagrams, `coherent, `formal, `normalising, `plumbed, `rewriting, `terms]

/-- The stages that are admitted, each `module.stage`. -/
def admitted : List Lean.Name :=
  [`Cat.formal, `Cat.terms,
    `Premonoidal.formal, `Premonoidal.normalising, `Premonoidal.rewriting, `Premonoidal.terms,
    `Monoidal.normalising, `Monoidal.rewriting, `Monoidal.terms] ++
  ([`Spacial, `Braided, `Balanced, `Rigid, `Pivotal, `Ribbon].flatMap fun m =>
    [m ++ `normalising, m ++ `rewriting, m ++ `terms]) ++
  ([`Symmetric, `Compact].flatMap fun m =>
    [m ++ `normalising, m ++ `plumbed, m ++ `rewriting, m ++ `terms])

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames.zipIdx.filterMap fun (name, index) =>
    if (`DisCoLean.Statements).isPrefixOf name then some index else none
  let allowed := [``propext, ``Quot.sound, ``Classical.choice]
  let mut audited := #[]
  for (name, info) in env.constants.map₁.toList do
    let stated := (env.getModuleIdxFor? name).any (modules.contains ·.toNat)
    if stated && info matches .thmInfo _ then
      for used in ← collectAxioms name do
        unless allowed.contains used do
          throwError "{name} depends on the axiom {used}"
      audited := audited.push name
  if audited.isEmpty then throwError "Statements has no theorem"
  logInfo m!"{audited.size} theorems audited: {audited.qsort Name.lt}"

open Lean Elab Command in
run_cmd do
  let pad (s : String) (n : Nat) : String := s ++ "".pushn ' ' (n - s.length)
  let mut rows := #[String.intercalate " | " ((["module"] ++ stages.map toString).map (pad · 11))]
  for m in modules do
    let mut row := #[pad (toString m) 11]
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
