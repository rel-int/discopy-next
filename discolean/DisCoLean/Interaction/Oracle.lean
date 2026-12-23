import Lean.Data.Json
import DisCoLean.Interaction.Context

/-!
The context semantics as an oracle: a case names one of `push`, `pop` and
`lift`, an agent by the name it has in `discopy.interaction` and its level,
and for the first two a context, the stack of each level with its top first.
A mark is `["λ", 0]`, the name of a node and the port, or a pair of levels.
`push` answers the context once a token entered the auxiliary port `port`,
`pop` the port it exits through with its context, or `null` when it stops, and
`lift` the level of an agent at `above` once it crossed this one.
-/

namespace DisCoLean.Interaction
open Lean

mutual

partial def parseMark (json : Json) : Except String Mark := do
  let [first, second] := (← json.getArr?).toList | throw "a mark is a pair"
  match first with
  | .str "λ" => return .port .lam ((← second.getNat?) == 1)
  | .str "δ" => return .port .fan ((← second.getNat?) == 1)
  | .str name => throw s!"unknown mark {name}"
  | _ => return .pair (← parseLevel first) (← parseLevel second)

partial def parseLevel (json : Json) : Except String Level := do
  (← json.getArr?).toList.mapM parseMark

end

mutual

partial def encodeMark : Mark → Json
  | .port name right => Json.arr
    #[.str (match name with | .lam => "λ" | .fan => "δ"), toJson right.toNat]
  | .pair low high => Json.arr #[encodeLevel low, encodeLevel high]

partial def encodeLevel (level : Level) : Json :=
  Json.arr (level.map encodeMark).toArray

end

def parseShape : String → Except String Shape
  | "λ" | "@" => .ok (.node .lam)
  | "δ" => .ok (.node .fan)
  | "croissant" => .ok .croissant
  | "bracket" => .ok .bracket
  | "ε" => .ok .eraser
  | name => .error s!"unknown agent {name}"

def parsePort : (s : Shape) → Nat → Except String s.Port
  | .node _, 0 => .ok false
  | .node _, 1 => .ok true
  | .croissant, 0 => .ok ()
  | .bracket, 0 => .ok ()
  | _, port => .error s!"no port {port}"

def portIndex : (s : Shape) → s.Port → Nat
  | .node _, p => p.toNat
  | .croissant, _ => 0
  | .bracket, _ => 0
  | .eraser, p => p.elim

def answer (op : String) (case : Json) : Except String Json := do
  let shape ← parseShape (← case.getObjValAs? String "shape")
  let level ← case.getObjValAs? Nat "level"
  if op == "lift" then
    let above ← case.getObjValAs? Nat "above"
    return Json.mkObj [("level", toJson (lift shape level above))]
  let levels ← (← case.getObjValAs? (List Json) "context").mapM parseLevel
  let context : Context := fun n => levels.getD n []
  -- No agent leaves anything beyond two levels past the context or its own.
  let encode (c : Context) : Json := Json.arr
    ((List.range (max levels.length (level + 1) + 2)).map
      (encodeLevel ∘ c)).toArray
  match op with
  | "push" =>
    let port ← parsePort shape (← case.getObjValAs? Nat "port")
    return Json.mkObj [("context", encode (push shape level port context))]
  | "pop" =>
    return match pop shape level context with
    | none => Json.null
    | some (port, c) => Json.mkObj
      [("port", toJson (portIndex shape port)), ("context", encode c)]
  | _ => throw s!"unknown operation {op}"

end DisCoLean.Interaction
