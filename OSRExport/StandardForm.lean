import OSR.OMObject

/-!
# The exported form of `arith1#sum` and `calculus1#diff`

A rule of core v2 writes both as binder heads, and `Expr.toOMJson` puts the bound function first and the
other arguments behind it: `sum(λk. u, a, b)` and `diff(λx. u, t)`.  The content dictionaries ask for
another form, and a reader that knows them would misread ours:

* `arith1#sum` "takes two arguments, the first being the range of summation, e.g. an integral interval, the
  second being the function to be summed": `sum(integer_interval(a, b), λk. u)`;
* `calculus1#diff` takes "the single argument" that "is the unary function"; its value at a point is an
  application, as in the CMPs: `diff(λx. u)(t)`.

`standardForm` rewrites the exported JSON to these forms, and `ruleForm` undoes it.  The export fails if
`ruleForm (standardForm j)` is not `j` for an object `j` of a rule, so nothing is lost or merged.

The meaning is the one of `OSR/Heads/Sum.lean`: `interval1#integer_interval` has the integers `k` with
`a ≤ k ≤ b`, also if `b` is not an integer, and none if `b < a`; `sumRange_spec` proves this property
(`OSR/MappingEvidence/SumDiff.lean`).
-/

namespace OSRExport

open Lean OSR

def sumSymbol : OMSymbol := ⟨"arith1", "sum"⟩
def diffSymbol : OMSymbol := ⟨"calculus1", "diff"⟩
def integerIntervalSymbol : OMSymbol := ⟨"interval1", "integer_interval"⟩

/-- An application: its applicant and its arguments. -/
def application? (j : Json) : Option (Json × Array Json) := do
  guard ((j.getObjValAs? String "kind").toOption == some "OMA")
  return (← (j.getObjVal? "applicant").toOption, ← (j.getObjValAs? (Array Json) "arguments").toOption)

def isBinding (j : Json) : Bool := (j.getObjValAs? String "kind").toOption == some "OMBIND"

/-- An application whose applicant is an object. -/
def apply (f : Json) (args : List Json) : Json :=
  Json.mkObj [("kind", "OMA"), ("applicant", f), ("arguments", Json.arr args.toArray)]

/-- Apply `f` to every object inside `j`, the innermost first. -/
partial def everywhere (f : Json → Json) : Json → Json
  | .arr js => f (.arr (js.map (everywhere f)))
  | .obj kvs => f (Json.mkObj (kvs.toList.map fun (k, v) => (k, everywhere f v)))
  | j => f j

/-- `sum(λk. u, a, b)` as `sum(integer_interval(a, b), λk. u)`, `diff(λx. u, t)` as `diff(λx. u)(t)`. -/
def standardForm : Json → Json := everywhere fun j =>
  match application? j with
  | some (h, #[f, a, b]) =>
    if h == Expr.omsJson sumSymbol && isBinding f then
      Expr.omaJson sumSymbol [Expr.omaJson integerIntervalSymbol [a, b], f]
    else j
  | some (h, #[f, t]) =>
    if h == Expr.omsJson diffSymbol && isBinding f then apply (Expr.omaJson diffSymbol [f]) [t] else j
  | _ => j

/-- The inverse of `standardForm`: the form in which a rule writes the two heads. -/
def ruleForm : Json → Json := everywhere fun j =>
  match application? j with
  | some (h, #[r, f]) =>
    match application? r with
    | some (i, #[a, b]) =>
      if h == Expr.omsJson sumSymbol && i == Expr.omsJson integerIntervalSymbol && isBinding f then
        Expr.omaJson sumSymbol [f, a, b]
      else j
    | _ => j
  | some (h, #[t]) =>
    match application? h with
    | some (d, #[f]) =>
      if d == Expr.omsJson diffSymbol && isBinding f then Expr.omaJson diffSymbol [f, t] else j
    | _ => j
  | _ => j

/-- The symbols of the exported form, for a rule that uses `ss`. -/
def standardSymbols (ss : List OMSymbol) : List OMSymbol :=
  if ss.contains sumSymbol && !ss.contains integerIntervalSymbol then ss ++ [integerIntervalSymbol] else ss

end OSRExport
