import OSRText.Json
import OSRText.Table

/-!
# The exporter's JSON text is that of `Json.pretty`

`OSRText.renderAt` lays JSON out as `Json.pretty` does: compared for objects and arrays of many shapes whose
widths go in steps of one across the line width, and for elements inside a larger array.
-/

open Lean OSRText

/-- A value of a shape given by `seed`, with strings of about `width` characters. -/
partial def sample (seed width depth : Nat) : Json :=
  let next := (seed * 1103515245 + 12345) % 2147483648
  let pick := (next / 65536) % (if depth == 0 then 4 else 8)
  let child (i : Nat) := sample (next + 7919 * i) ((width + i) % 23) (depth - 1)
  match pick with
  | 0 => .str ("".pushn 'x' width)
  | 1 => .str ("é\"\\\n→".pushn 'y' (width / 2))
  | 2 => .num (JsonNumber.fromInt (Int.negSucc seed))
  | 3 => if width % 3 == 0 then .null else .bool (width % 3 == 1)
  | 4 => .arr ((Array.range (next % 4)).map child)
  | 5 => .arr #[child 1, .str ("".pushn 'z' width), child 2]
  | _ => Json.mkObj ((List.range (next % 5)).map fun i => ("".pushn 'k' (i + seed % 3), child i))

#guard (List.range 3000).all fun seed =>
  let j := sample seed (seed % 90) (seed % 5)
  OSRText.pretty j == j.pretty

/-- `renderAt` with 1 and 2 characters behind it, against `Json.pretty` of an array that cannot be on one line. -/
def inLongArray (j : Json) : Bool :=
  let pad := "".pushn 'A' 96
  (Json.mkObj [("k", .arr #[j, .str pad])]).pretty == s!"\{\"k\":\n [{renderAt "" 2 1 j},\n  \"{pad}\"]}" &&
  (Json.mkObj [("k", .arr #[.str pad, j])]).pretty == s!"\{\"k\":\n [\"{pad}\",\n  {renderAt "" 2 2 j}]}"

#guard (List.range 3000).all fun seed => inLongArray (sample seed (seed % 90) (seed % 5))
-- Every width around the end of the line, alone and as a value.
#guard (List.range 40).all fun i =>
  let s := Json.str ("".pushn 'x' (50 + i))
  inLongArray s && inLongArray (.arr #[s, 1]) && inLongArray (Json.mkObj [("key", s)]) &&
    inLongArray (Json.mkObj [("a", .arr #[s]), ("key", .arr #[1, s])])

#guard splitByte "a\tb\t\tç" 9 == #["a", "b", "", "ç"]
#guard splitByte "" 9 == #[""]
#guard tableRows "# c\nid\twhy\r\n\n1\t\n2\té" == #[#["id", "why"], #["1", ""], #["2", "é"]]
