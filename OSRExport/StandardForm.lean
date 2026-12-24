import OSR.OMObject
import OSRText.StandardForm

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

def formSymbols : OSRText.FormSymbols :=
  { sum := Expr.omsJson sumSymbol, diff := Expr.omsJson diffSymbol,
    integerInterval := Expr.omsJson integerIntervalSymbol }

/-- `sum(λk. u, a, b)` as `sum(integer_interval(a, b), λk. u)`, `diff(λx. u, t)` as `diff(λx. u)(t)`. -/
def standardForm : Json → Json := OSRText.standardForm formSymbols

/-- The inverse of `standardForm`: the form in which a rule writes the two heads. -/
def ruleForm : Json → Json := OSRText.ruleForm formSymbols

/-- The symbols of the exported form, for a rule that uses `ss`. -/
def standardSymbols (ss : List OMSymbol) : List OMSymbol :=
  if ss.contains sumSymbol && !ss.contains integerIntervalSymbol then ss ++ [integerIntervalSymbol] else ss

end OSRExport
