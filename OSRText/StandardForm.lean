import Lean.Data.Json.Basic
import Std.Data.HashMap
import Std.Data.TreeMap.Raw.AdditionalOperations

/-!
# Rewriting `arith1#sum` and `calculus1#diff` in the exported JSON

The rewriting that `OSRExport/StandardForm.lean` describes, on JSON alone (see `OSRText/Json.lean`).
-/

namespace OSRText

open Lean

/-- The JSON objects of the symbols that change their form. -/
structure FormSymbols where
  sum : Json
  diff : Json
  integerInterval : Json

/-- An application: its applicant and its arguments. -/
def application? (j : Json) : Option (Json × Array Json) :=
  if j.getObjValD "kind" == Json.str "OMA" then
    match j.getObjVal? "applicant", j.getObjValD "arguments" with
    | .ok h, .arr args => some (h, args)
    | _, _ => none
  else none

def isBinding (j : Json) : Bool := j.getObjValD "kind" == Json.str "OMBIND"

/-- An application whose applicant is an object. -/
def apply (f : Json) (args : Array Json) : Json :=
  Json.mkObj [("kind", "OMA"), ("applicant", f), ("arguments", Json.arr args)]

/-- Apply `f` to every object inside `j`, the innermost first. -/
@[specialize] partial def everywhere (f : Json → Json) : Json → Json
  | .arr js => f (.arr (js.map (everywhere f)))
  | .obj kvs => f (.obj (kvs.map fun _ v => everywhere f v))
  | j => f j

/-- `sum(λk. u, a, b)` as `sum(integer_interval(a, b), λk. u)`, `diff(λx. u, t)` as `diff(λx. u)(t)`. -/
def standardForm (s : FormSymbols) : Json → Json := everywhere fun j =>
  match application? j with
  | some (h, #[f, a, b]) =>
    if h == s.sum && isBinding f then apply s.sum #[apply s.integerInterval #[a, b], f] else j
  | some (h, #[f, t]) => if h == s.diff && isBinding f then apply (apply s.diff #[f]) #[t] else j
  | _ => j

/-- The inverse of `standardForm`: the form in which a rule writes the two heads. -/
def ruleForm (s : FormSymbols) : Json → Json := everywhere fun j =>
  match application? j with
  | some (h, #[r, f]) =>
    match application? r with
    | some (i, #[a, b]) =>
      if h == s.sum && i == s.integerInterval && isBinding f then apply s.sum #[f, a, b] else j
    | _ => j
  | some (h, #[t]) =>
    match application? h with
    | some (d, #[f]) => if d == s.diff && isBinding f then apply s.diff #[f, t] else j
    | _ => j
  | _ => j

/-- The content dictionary and the name of a symbol. -/
def symbol? (j : Json) : Option (String × String) :=
  match j.getObjValD "kind", j.getObjValD "cd", j.getObjValD "name" with
  | .str "OMS", .str cd, .str name => some (cd, name)
  | _, _, _ => none

/-- The most arguments each symbol has in an OpenMath JSON object, added to `m`. -/
partial def addArities (m : Std.HashMap (String × String) Nat) (j : Json) :
    Std.HashMap (String × String) Nat :=
  let add (m : Std.HashMap (String × String) Nat) s n := m.insert s (max n (m.getD s 0))
  match j with
  | .arr js => js.foldl addArities m
  | .obj fields =>
    match symbol? j with
    | some s => add m s 0
    | none =>
      let m := match symbol? (j.getObjValD "applicant"), j.getObjValD "arguments" with
        | some s, .arr args => add m s args.size
        | _, _ => m
      fields.foldl (fun m _ v => addArities m v) m
  | _ => m

end OSRText
