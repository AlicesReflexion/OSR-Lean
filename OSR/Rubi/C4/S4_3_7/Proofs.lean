module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C4.S4_3_7.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_3_7

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem slope {a b θ : ℝ} (hab : a ≠ b) (hc : Real.cos θ ≠ 0)
    (hd : a + b * Real.tan θ ^ 2 ≠ 0) :
    (1 : ℝ) * (a + -b)⁻¹ + (-(b * (a + -b)⁻¹)) *
      ((Real.cos θ)⁻¹ ^ 2 * (a + b * Real.tan θ ^ 2)⁻¹) =
      (a + b * Real.tan θ ^ 2)⁻¹ := by
  have hp : a + -b ≠ 0 := sub_ne_zero.mpr hab
  have ht : Real.tan θ ^ 2 * Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, div_pow]
    field_simp
  field_simp
  linear_combination b * ht + b * Real.sin_sq_add_cos_sq θ

theorem rule4_source_real : rule4_source.Holds .real := by
  intro env guards t source
  have hab : env "a" ≠ env "b" := (guards _ (show (Cond.ne (.var "a") (.var "b")) ∈ rule4_source.conditions by simp [rule4_source])).2.2
  have hp : env "a" + -env "b" ≠ 0 := sub_ne_zero.mpr hab
  have pt := source.self_of_nhds
  simp [rule4_source, Defined, eval, Interp.real] at pt
  constructor
  · intro j hj
    simp only [rule4_source,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    filter_upwards [source] with v hv
    simpa [rule4_source, Defined, eval, Interp.real] using hv
  · intro Φ hpΦ
    have d := hpΦ rule4_source.integrals[0]! (by simp [rule4_source])
    simp [rule4_source, eval, Interp.real, Fn.sec] at d
    constructor
    · filter_upwards with v
      simp [rule4_source, Defined, eval, Interp.real, recEnv, hp]
    · have h := ((hasDerivAt_id' t).mul_const (env "a" + -env "b")⁻¹).add
        (d.const_mul (-(env "b" * (env "a" + -env "b")⁻¹)))
      have hs := slope hab pt.1 pt.2
      rw [inv_pow] at hs
      rw [hs] at h
      convert h using 1
      · ext v
        simp [rule4_source, eval, Interp.real, recEnv]
      · simp [rule4_source, eval, Interp.real]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.3.7 #4: rewriting as the same integral. -/
theorem rubi437r4_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule6.conditions
      rule6.body rule6.result
      rule6.integrals := by
  intro env _ t hF
  simp [rule6, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "e" = e, env "f" = f, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule6_fractional_real : rule6.HoldsF .real :=
  rubi437r4_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule6_fractional_complex : rule6.HoldsF .complex :=
  rubi437r4_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.3.7 #6: rewriting as the same integral. -/
theorem rubi437r6_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule12.conditions
      rule12.body rule12.result
      rule12.integrals := by
  intro env _ t hF
  simp [rule12, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule12_fractional_real : rule12.HoldsF .real :=
  rubi437r6_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule12_fractional_complex : rule12.HoldsF .complex :=
  rubi437r6_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.3.7 #9: rewriting as the same integral. -/
theorem rubi437r9_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule16.conditions
      rule16.body rule16.result
      rule16.integrals := by
  intro env _ t hF
  simp [rule16, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule16_fractional_real : rule16.HoldsF .real :=
  rubi437r9_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule16_fractional_complex : rule16.HoldsF .complex :=
  rubi437r9_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.3.7 #13: rewriting as the same integral. -/
theorem rubi437r13_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule24.conditions
      rule24.body rule24.result
      rule24.integrals := by
  intro env _ t hF
  simp [rule24, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule24_fractional_real : rule24.HoldsF .real :=
  rubi437r13_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule24_fractional_complex : rule24.HoldsF .complex :=
  rubi437r13_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

end OSR.Rubi.S4_3_7
