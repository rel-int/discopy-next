import Lean.Data.Json
import DisCoLean.Monoidal.Normalisation

/-!
`Monoidal.Diagram` as an oracle, on wires named by strings. A diagram is
written as `Diagram.encode` writes it, its layers each the list of its boxes
with their offsets, `{"dom": ["x", "y"], "layers": [[{"name": "f", "dom":
["x"], "cod": ["y"], "offset": 0}, {"name": "g", "dom": [], "cod": ["z"],
"offset": 1}]]}`, and so is the answer, with its codomain. A case names an
operation and its arguments, as for staircases, e.g. `{"op": "interchange",
"f": ..., "i": 0, "j": 1, "left": false}`. Where Python raises the answer is
`null`.
-/

namespace DisCoLean.Monoidal.Oracle
open Lean

/-- Wires are strings and a box is its name, its domain and its codomain;
there is no bubble. -/
abbrev Named : Signature where
  Ob := String
  Box := String × List String × List String
  dom b := FreeMonoid.ofList b.2.1
  cod b := FreeMonoid.ofList b.2.2

instance : DecidableEq Named.Ob := inferInstanceAs (DecidableEq String)

instance : DecidableEq Named.Box :=
  inferInstanceAs (DecidableEq (String × List String × List String))

instance : DecidableEq Named.Bubble := inferInstanceAs (DecidableEq Empty)

instance : DecidableEq (Ty Named) := inferInstanceAs (DecidableEq (List String))

instance : Plumbing Named (Ty Named) := Plumbing.ty Named

abbrev NamedDiagram := Diagram Named (Ty Named)

abbrev Item := Layer.Component Named (Ty Named) × Nat

def parseBox (json : Json) : Except String Item := do
  return (.box (.box (← json.getObjValAs? String "name", ← json.getObjValAs? (List String) "dom",
    ← json.getObjValAs? (List String) "cod")), ← json.getObjValAs? Nat "offset")

/-- `Diagram.decode`, a layer at a time, checking the codomain if given. -/
def parse (json : Json) : Except String NamedDiagram := do
  let dom ← json.getObjValAs? (List String) "dom"
  let layers ← (← json.getObjValAs? (List Json) "layers").mapM fun layer => do
    (← layer.getArr?).toList.mapM parseBox
  let some diagram := Diagram.decode (P := Ty Named) (FreeMonoid.ofList dom) layers
    | throw "the layers do not make a diagram"
  if let .ok cod := json.getObjValAs? (List String) "cod" then
    if diagram.cod.toList ≠ cod then throw "the codomain is not the one given"
  return diagram

def encodeItem : Item → Json
  | (.box (.box b), offset) => Json.mkObj [("name", toJson b.1), ("dom", toJson b.2.1),
    ("cod", toJson b.2.2), ("offset", toJson offset)]
  | (.box (.bubble b _), _) => nomatch b
  | (.plumbing X, offset) => Json.mkObj [("wires", toJson X.toList), ("offset", toJson offset)]

/-- `Diagram.encode`, with the codomain. -/
def encode (f : NamedDiagram) : Json :=
  Json.mkObj [("dom", toJson f.dom.toList), ("cod", toJson f.cod.toList),
    ("layers", Json.arr (f.inside.toArray.map fun l =>
      Json.arr (l.boxes_and_offsets.toArray.map encodeItem)))]

def encode? : Option NamedDiagram → Json
  | some f => encode f
  | none => Json.null

def answer (op : String) (case : Json) : Except String Json := do
  let f ← parse (← case.getObjVal? "f")
  let left := (case.getObjValAs? Bool "left").toOption.getD false
  match op with
  | "encode" => return encode f
  | "then" =>
    let g ← parse (← case.getObjVal? "g")
    if h : f.cod = g.dom then return encode (f.comp g h)
    throw "the diagrams do not compose"
  | "tensor" => return encode (f.tensor (← parse (← case.getObjVal? "g")))
  | "whisker_left" =>
    let X : Ty Named := FreeMonoid.ofList (← case.getObjValAs? (List String) "ob")
    return encode (Diagram.whisker X f 1)
  | "whisker_right" =>
    let X : Ty Named := FreeMonoid.ofList (← case.getObjValAs? (List String) "ob")
    return encode (Diagram.whisker 1 f X)
  | "to_staircases" => return encode f.to_staircases
  | "interchange" =>
    let i ← case.getObjValAs? Nat "i"
    let j ← case.getObjValAs? Nat "j"
    if i < f.length ∧ j < f.length then return encode? (f.interchange? i j left)
    return Json.null
  | "normalize" => return Json.arr ((f.normalize left).toArray.map encode)
  | "normal_form" =>
    return if Diagram.normalisable f then encode f.normal_form else Json.null
  | "equal" =>
    let g ← parse (← case.getObjVal? "g")
    return toJson (Diagram.InterchangeEquation f g)
  | _ => throw s!"unknown operation {op}"

end DisCoLean.Monoidal.Oracle
