import Lean.Data.Json.Printer
import Std.Data.TreeMap.Raw.AdditionalOperations

/-!
# Writing the exported JSON

The exporter runs in Lean's interpreter, because its other modules import Mathlib.  What it does with every
node of the exported JSON is here, in a module that imports core Lean only: Lake compiles it to a library
(`precompileModules` in `lakefile.toml`), which `scripts/export.py` loads.  Without the library the exporter
interprets this code, slower and with the same result.

`renderAt` writes the text of `Json.pretty` without building a `Std.Format`: `OSRTest/ExportText.lean`
compares the two.
-/

namespace OSRText

open Lean

/-- A head without arguments (`nums1#i`) in the standard encoding of a constant: the symbol itself,
not an application to no arguments. -/
partial def constantHeads : Json → Json
  | .arr a => .arr (a.map constantHeads)
  | j@(.obj o) =>
    if j.getObjValD "kind" == Json.str "OMA" && j.getObjValD "arguments" matches .arr #[] &&
        (j.getObjValD "applicant").getObjValD "kind" == Json.str "OMS" then j.getObjValD "applicant"
    else .obj (o.map fun _ v => constantHeads v)
  | j => j

/-- The width of `j` on one line taken off `room`; `none` if it does not fit. -/
partial def fit (j : Json) (room : Nat) : Option Nat :=
  let take (n room : Nat) : Option Nat := if n ≤ room then some (room - n) else none
  match j with
  | .null => take 4 room
  | .bool b => take (if b then 4 else 5) room
  | .num n => take n.toString.length room
  | .str s => take (Json.renderString s).length room
  | .arr a => do
    -- Two brackets, and a comma and a space between the elements.
    let mut room ← take (2 + 2 * (a.size - 1)) room
    for x in a do room ← fit x room
    return room
  | .obj o => do
    let mut room ← take (2 + 2 * (o.size - 1)) room
    for (k, x) in o do
      room ← take ((Json.renderString k).length + 2) room
      room ← fit x room
    return room

/-- `j` on one line, after `acc`. -/
partial def flat (acc : String) : Json → String
  | .null => acc ++ "null"
  | .bool b => acc ++ (if b then "true" else "false")
  | .num n => acc ++ n.toString
  | .str s => Json.renderString s acc
  | .arr a => (a.foldl (init := (acc ++ "[", true)) fun (acc, first) x =>
      (flat (if first then acc else acc ++ ", ") x, false)).1 ++ "]"
  | .obj o => (o.foldr (init := (acc ++ "{", true)) fun k x (acc, first) =>
      (flat (Json.renderString k (if first then acc else acc ++ ", ") ++ ": ") x, false)).1 ++ "}"

def newLine (acc : String) (indent : Nat) : String := (acc.push '\n').pushn ' ' indent

/-- The line width of `Json.pretty`. -/
def lineWidth : Nat := 80

/-- `j` after `acc` as `Json.pretty` lays it out at column `column`, which is also the indentation, with
`trail` characters after it on its last line. -/
partial def renderAt (acc : String) (column trail : Nat) (j : Json) : String :=
  match j with
  | .arr a =>
    if (fit j (lineWidth - column - trail)).isSome then flat acc j else Id.run do
      let mut acc := acc.push '['
      for h : i in [0:a.size] do
        if i > 0 then acc := newLine (acc.push ',') (column + 1)
        acc := renderAt acc (column + 1) (if i + 1 < a.size then 1 else trail + 1) a[i]
      return acc.push ']'
  | .obj o =>
    if (fit j (lineWidth - column - trail)).isSome then flat acc j else
      let (acc, _) := o.foldr (init := (acc.push '{', 0)) fun k x (acc, i) =>
        let acc := if i > 0 then newLine (acc.push ',') (column + 1) else acc
        let trail := if i + 1 < o.size then 1 else trail + 1
        let key := Json.renderString k
        let acc := (acc ++ key).push ':'
        if (fit x (lineWidth - (column + 1) - trail - (key.length + 2))).isSome then
          (flat (acc.push ' ') x, i + 1)
        else (renderAt (newLine acc (column + 1)) (column + 1) trail x, i + 1)
      acc.push '}'
  | _ => flat acc j

/-- `Json.pretty`. -/
def pretty (j : Json) : String := renderAt "" 0 0 j

/-- The parts of `s` between the bytes `sep` (an ASCII character). -/
partial def splitByte (s : String) (sep : UInt8) : Array String :=
  let bytes := s.toUTF8
  let rec go (start i : Nat) (out : Array String) : Array String :=
    if i ≥ bytes.size then out.push (String.fromUTF8! (bytes.extract start i))
    else if bytes[i]! == sep then
      go (i + 1) (i + 1) (out.push (String.fromUTF8! (bytes.extract start i)))
    else go start (i + 1) out
  go 0 0 #[]

end OSRText
