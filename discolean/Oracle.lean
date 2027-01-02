import Lean.Data.Json
import DisCoLean.Monoidal.Oracle

/-!
The model as an executable: one JSON case per line on the standard input and
what the model gives for it on the standard output, each case an operation `op`
on diagrams, see `DisCoLean/Monoidal/Oracle.lean`.
-/

open Lean

def answer (line : String) : Except String Json := do
  let case ← Json.parse line
  let op ← case.getObjValAs? String "op"
  DisCoLean.Monoidal.answer op case

partial def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let rec loop : IO UInt32 := do
    let line ← stdin.getLine
    if line.isEmpty then return 0
    match answer line with
    | .ok json => stdout.putStrLn json.compress; loop
    | .error message => IO.eprintln s!"{message}: {line}"; return 1
  loop
