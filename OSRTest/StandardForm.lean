import OSRExport.StandardForm

/-!
# The exported form of sums and derivatives

`OSRExport.standardForm` gives `arith1#sum` and `calculus1#diff` the form of their content dictionaries, and
`OSRExport.ruleForm` undoes it.
-/

namespace OSRTest.StandardForm

open Lean OSR OSRExport

def v (n : String) : Json := Json.mkObj [("kind", "OMV"), ("name", n)]
def lam (x : String) (b : Json) : Json := Json.mkObj [("kind", "OMBIND"),
  ("binder", Expr.omsJson ⟨"fns1", "lambda"⟩), ("variables", Json.arr #[v x]), ("object", b)]

/-- `Σ_{k = a}^{b} k`, and `d/dx x²` at `t`, as a rule writes them. -/
def aSum : OSR.Expr := .bind sumSymbol "k" (.cons (.var "k") .nil) (.cons (.var "a") (.cons (.var "b") .nil))
def aDiff : OSR.Expr := .bind diffSymbol "x" (.cons (.pow (.var "x") (.int 2)) .nil) (.cons (.var "t") .nil)

#guard aSum.toOMJson == Expr.omaJson sumSymbol [lam "k" (v "k"), v "a", v "b"]
#guard standardForm aSum.toOMJson ==
  Expr.omaJson sumSymbol [Expr.omaJson integerIntervalSymbol [v "a", v "b"], lam "k" (v "k")]
#guard standardForm aDiff.toOMJson ==
  Json.mkObj [("kind", "OMA"), ("applicant", Expr.omaJson diffSymbol [lam "x" (OSR.Expr.pow (.var "x") (.int 2)).toOMJson]),
    ("arguments", Json.arr #[v "t"])]

/-- One inside the other: the derivative of a sum, at a point that is a sum. -/
def nested : OSR.Expr := .bind diffSymbol "x" (.cons aSum .nil) (.cons (.app2 .add aSum aDiff) .nil)
#guard ruleForm (standardForm nested.toOMJson) == nested.toOMJson
#guard standardForm nested.toOMJson != nested.toOMJson

-- The pattern `diff(λx. u)` of the rules for derivatives stays as it is, and so does a sum without a bound variable.
#guard standardForm (Expr.omaJson diffSymbol [lam "x" (v "x")]) == Expr.omaJson diffSymbol [lam "x" (v "x")]
#guard standardForm (Expr.omaJson sumSymbol [v "f", v "a", v "b"]) == Expr.omaJson sumSymbol [v "f", v "a", v "b"]

#guard standardSymbols [sumSymbol, diffSymbol] == [sumSymbol, diffSymbol, integerIntervalSymbol]
#guard standardSymbols [diffSymbol] == [diffSymbol]

end OSRTest.StandardForm
