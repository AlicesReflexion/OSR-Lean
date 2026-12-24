import Init.Data.String

/-!
# Reading the exporter's tables

The lines and cells of a tab-separated file (see `OSRText/Json.lean`).
-/

namespace OSRText

/-- The parts of `s` between the characters with the byte `sep` (an ASCII character). -/
partial def splitByte (s : String) (sep : UInt8) : Array String :=
  let bytes := s.toUTF8
  let rec go (start i : Nat) (out : Array String) : Array String :=
    if i ≥ bytes.size then out.push (String.fromUTF8! (bytes.extract start i))
    else if bytes[i]! == sep then go (i + 1) (i + 1) (out.push (String.fromUTF8! (bytes.extract start i)))
    else go start (i + 1) out
  go 0 0 #[]

/-- The cells of every line, without empty lines and comments (`#`).  Carriage returns are left out. -/
def tableRows (text : String) : Array (Array String) :=
  let text := if text.contains '\r' then "".intercalate (splitByte text 13).toList else text
  (splitByte text 10).filterMap fun line =>
    if line.isEmpty || line.startsWith "#" then none else some (splitByte line 9)

end OSRText
