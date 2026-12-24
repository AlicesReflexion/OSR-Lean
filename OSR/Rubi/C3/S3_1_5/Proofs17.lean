module

public import OSR.Rubi.C3.S3_1_5.Stated
public import OSR.Toolkit.LogarithmWeights
public import OSR.Toolkit.OffLogLaws

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.5: the substitution `y = ln(c x ^ n)` -/

namespace OSR.Rubi.S3_1_5

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `(a + b y) ^ p (d + e y) ^ q`. -/
def twoLinearPowers (y : Expr) : Expr := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") y)) (.var "p"))
  (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") y)) (.var "q")))

theorem rule37_v2fractional_real : rule37.HoldsFX rule37.heads .real :=
  holdsFX_ln_real (H' := twoLinearPowers (.app1 .ln monomialE)) (H := twoLinearPowers (.var "x")) rfl
    (by simp [Supported, rule37.heads]) (by simp [rule37])
    fun E env v => by
      simp [twoLinearPowers, DefinedF, evalF]
      tauto

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule37_v2fractional_complex : rule37.HoldsFX rule37.heads .complex :=
  holdsFX_ln_complex (H' := twoLinearPowers (.app1 .ln monomialE)) (H := twoLinearPowers (.var "x")) rfl
    (by decide) (by simp [Supported, rule37.heads]) (by simp [rule37]) (by simp [rule37]) (by decide)
    (by decide)
    fun E env v => by
      simp [twoLinearPowers, DefinedF, evalF]
      tauto

end OSR.Rubi.S3_1_5
