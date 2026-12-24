module

public import OSR.Rubi.C8.S8_6.Stated
public import OSR.Toolkit.LogarithmSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 8.6: `Gamma (d (a + b ln(c x ^ n))) / x` (core v2 layout, docs/core-v2.md)

RUBI's result has no integral: it is `1/n Gamma (d (a + b ln(c x ^ n)))`, whose derivative is another
function.  With the integral, `1/n (∫ Gamma (d (a + b y)) dy)[y = ln(c x ^ n)]`, the formula holds. -/

namespace OSR.Rubi.S8_6

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- `Gamma (d (a + b y))`. -/
abbrev linearLn (y : Expr) : Expr :=
  .head ⟨"rubi1", "Gamma"⟩
    (.args [.var "p", (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") y)))])

/-- `rule22` with the integral that RUBI's result leaves out. -/
def rule22_corrected : CRule := {rule22 with
  id := rule22.id ++ "_corrected"
  shape := .antiderivSubst
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", linearLn (.var "x"))]
  substs := [("I1", (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))]
  conditions := [.ne (.var "c") (.int 0), .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]}

noncomputable def rule22_corrected.heads : List OSR.HeadSem := [OSR.Heads.incompleteGamma]

theorem rule22_corrected_v2fractional_real :
    CRule.HoldsFX rule22_corrected.heads rule22_corrected .real :=
  holdsFX_ln_real (H' := linearLn (.app1 .ln monomialE)) (H := linearLn (.var "x")) rfl
    (by simp [Supported, rule22_corrected.heads, Heads.incompleteGamma]) (by simp [rule22_corrected])
    fun E env v => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF]

theorem rule22_corrected_v2fractional_complex :
    CRule.HoldsFX rule22_corrected.heads rule22_corrected .complex :=
  holdsFX_ln_complex (H' := linearLn (.app1 .ln monomialE)) (H := linearLn (.var "x")) rfl (by decide)
    (by simp [Supported, rule22_corrected.heads, Heads.incompleteGamma]) (by simp [rule22_corrected])
    (by simp [rule22_corrected]) (by decide) (by decide)
    fun E env v => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF]

end

end OSR.Rubi.S8_6
