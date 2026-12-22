module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1.Lemmas
public import OSR.Rubi.C1.S1_1_1_2.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_1_2

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem rule15_logs_real : rule15_logs.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule15_logs.conditions rule15_logs.body rule15_logs.result
  refine antideriv_open Calc.real _ _ ?_
  intro env hcs t hF
  have hg := hcs (.ne Toolkit.Statements.det (.int 0)) (by simp [rule15_logs])
  norm_num [Cond.Holds, Toolkit.Statements.det, Defined, eval] at hg
  have h := hF.self_of_nhds
  norm_num [rule15_logs, Toolkit.Statements.productInv, Toolkit.Statements.linearParts_affine, Defined, eval, Toolkit.toInt_real_neg_one] at h
  obtain ⟨ha, hc⟩ := h
  have logDef : ∀ x, Interp.real.lnDefined x ↔ 0 < x := fun _ => Iff.rfl
  have logOk : ∀ x, Calc.real.lnOk x ↔ 0 < x := fun _ => Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  all_goals norm_num [rule15_logs, Toolkit.Statements.productInv, Toolkit.Statements.linearParts_affine, Toolkit.Statements.det, Toolkit.Statements.halfLog, Ok, d, Defined, eval,
    Expr.varList, Toolkit.toInt_real_neg_one, logDef, logOk, mul_self_pos.mpr ha, mul_self_pos.mpr hc, hg]
  have balance : env "b" * (env "c" + env "d" * t) - (env "a" + env "b" * t) * env "d" =
      env "b" * env "c" - env "a" * env "d" := by ring
  generalize env "a" + env "b" * t = u at ha balance ⊢
  generalize env "c" + env "d" * t = v at hc balance ⊢
  generalize env "b" * env "c" - env "a" * env "d" = D at hg balance ⊢
  field_simp
  linear_combination -2 * balance

/-- counterexample over ℂ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule15_logs_counterexample_complex : ¬ rule15_logs.Holds .complex := by
  show ¬ AntiderivHoldsUnder Interp.complex "x" rule15_logs.conditions rule15_logs.body rule15_logs.result
  intro h
  let env : String → ℂ := fun s => if s = "b" ∨ s = "c" then 1 else 0
  have hm : Interp.complex.toInt? (-1 : ℂ) = some (-1) := (Interp.complex.toInt?_eq _ _).mpr (by simp)
  have hc := h env (by simp [rule15_logs, Toolkit.Statements.det, Cond.Holds, Defined, eval, env]) Complex.I (by
    filter_upwards [eventually_ne_nhds Complex.I_ne_zero] with v hv
    norm_num [rule15_logs, Toolkit.Statements.productInv, Toolkit.Statements.linearParts_affine, Defined, eval, env, hv, hm])
  apply S1_1.cut
  convert hc.2.continuousAt using 1
  funext v
  have log : Interp.complex.ln = Complex.log := rfl
  norm_num [rule15_logs, Toolkit.Statements.linearParts_affine, Toolkit.Statements.det, Toolkit.Statements.halfLog, eval, env, hm, log]

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem doublePole_holds (C : Calc I) : rule15_coincident.HoldsIn I := by
  show AntiderivHoldsUnder I "x" rule15_coincident.conditions rule15_coincident.body rule15_coincident.result
  refine antideriv_open C _ _ ?_
  intro env hcs t hF
  have hg := hcs (.eq Toolkit.Statements.det (.int 0)) (by simp [rule15_coincident])
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [rule15_coincident])
  norm_num [Cond.Holds, Toolkit.Statements.det, Defined, eval] at hg hb
  have hm : I.toInt? (-1 : 𝕜) = some (-1) := (I.toInt?_eq _ _).mpr (by simp)
  have h2 : I.toInt? (-2 : 𝕜) = some (-2) := (I.toInt?_eq _ _).mpr (by simp)
  have h := hF.self_of_nhds
  norm_num [rule15_coincident, Toolkit.Statements.productInv, Toolkit.Statements.linearParts_affine, Defined, eval, hm] at h
  obtain ⟨ha, hc⟩ := h
  refine ⟨?_, ?_, ?_⟩
  all_goals norm_num [rule15_coincident, Toolkit.Statements.productInv, Toolkit.Statements.linearParts_affine, Ok, d, Defined, eval, Expr.varList, hm, h2, hb, hc]
  have balance : env "b" * (env "c" + env "d" * t) - (env "a" + env "b" * t) * env "d" =
      env "b" * env "c" - env "a" * env "d" := by ring
  generalize env "a" + env "b" * t = u at ha balance ⊢
  generalize env "c" + env "d" * t = v at hc balance ⊢
  rw [hg] at balance
  field_simp
  linear_combination balance

theorem rule15_coincident_real : rule15_coincident.Holds .real :=
  doublePole_holds Calc.real

theorem rule15_coincident_complex : rule15_coincident.Holds .complex :=
  doublePole_holds Calc.complex

theorem constantPoles_holds (C : Calc I) : rule15_constant.HoldsIn I := by
  show AntiderivHoldsUnder I "x" rule15_constant.conditions rule15_constant.body rule15_constant.result
  refine antideriv_open C _ _ ?_
  intro env hcs t hF
  have hb := hcs (.eq (.var "b") (.int 0)) (by simp [rule15_constant])
  have hd := hcs (.eq (.var "d") (.int 0)) (by simp [rule15_constant])
  norm_num [Cond.Holds, Defined, eval] at hb hd
  have hm : I.toInt? (-1 : 𝕜) = some (-1) := (I.toInt?_eq _ _).mpr (by simp)
  have h := hF.self_of_nhds
  norm_num [rule15_constant, Toolkit.Statements.productInv, Toolkit.Statements.linearParts_affine, Defined, eval, hm, hb, hd] at h
  refine ⟨?_, ?_, ?_⟩
  all_goals norm_num [rule15_constant, Toolkit.Statements.productInv, Toolkit.Statements.linearParts_affine, Ok, d, Defined, eval, Expr.varList, hm, hb, hd, h]

theorem rule15_constant_real : rule15_constant.Holds .real :=
  constantPoles_holds Calc.real

theorem rule15_constant_complex : rule15_constant.Holds .complex :=
  constantPoles_holds Calc.complex

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem r1112c5_proof (I : Interp K) : AntiderivRecHolds I "x"
    rule5.conditions rule5.body rule5.result rule5.integrals := by
  apply Toolkit.holds_of_residual_obligations
  intro env guards t source
  have E0 : ((env "b"*env "c")+(env "a"*env "d"))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int (0))) (by simp [rule5])).2.2
    simpa [eval] using H
  rcases hm : I.toInt? (env "m") with _|jm
  · have H := source.self_of_nhds
    normalise [rule5,Defined,eval,hm] at H
  have vm := (I.toInt?_eq _ _).1 hm
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some 3 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have factor (z:K) : ((env "a"*env "c")+(env "b"*env "d"*(z^2)))=(env "a"+(env "b"*z))*(env "c"+(env "d"*z)) := by
    linear_combination -z*E0
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    normalise [rule5,Defined,eval,hm,i2,i3,i4] at hz
    normalise [rule5,Defined,eval,hm,i2,i3,i4,factor,mul_eq_zero] 
    all_goals aesop
  · normalise [rule5,Defined,eval,hm,i2,i3,i4,factor,mul_zpow]

theorem rule5_real : rule5.Holds .real := r1112c5_proof Interp.real

theorem rule5_complex : rule5.Holds .complex := r1112c5_proof Interp.complex

theorem r1213c29_real : Toolkit.r1213c29.Holds .real := Toolkit.r1213c29_proof Interp.real

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.1.1.2 #1 when b (m + 2) ≠ 0 -/
def rule4_nondegenerate : CRule where
  id := "integration.rubi_1_1_1_2_r1_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:1"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 2))) (.int (-1))))
  independent := ["a", "b", "c", "d", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.var "m") (.int 2)))) (.int 0),
    .ne (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 2))) (.int 0)]
  priority := 7040
  description := "RUBI 1.1.1.2 #1 when b (m + 2) ≠ 0"
  provenance := S1_1.Helpers.migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:1" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#1"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.1.2 #1** with `b (m + 2) ≠ 0`. -/
theorem rubi1112r1Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" rule4_nondegenerate.conditions rule4_nondegenerate.body
      rule4_nondegenerate.result := by
  intro env hc t hF
  have hbm : env "b" * (env "m" + 2) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 2))) (.int 0))
      (by simp [rule4_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have heq : env "a" * env "d" + -1 * env "b" * env "c" * (env "m" + 2) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.var "m") (.int 2)))) (.int 0))
      (by simp [rule4_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hk : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule4_nondegenerate, Defined, eval, hk] at h
  have hmk : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk
  have hk1 : I.toInt? (env "m" + 1) = some (k + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hmk]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule4_nondegenerate.body ↔
      (k < 0 → env "a" + env "b" * w ≠ 0) := by
    intro w
    simp [rule4_nondegenerate, Defined, eval, hk]
  have hDG : ∀ w, Defined I (Function.update env "x" w) rule4_nondegenerate.result ↔
      (k + 1 < 0 → env "a" + env "b" * w ≠ 0) := by
    intro w
    simp [rule4_nondegenerate, Defined, eval, hk1, Toolkit.toInt_neg_one, hbm]
  have hE : ∀ w, eval I (Function.update env "x" w) rule4_nondegenerate.result =
      env "d" * w * (env "a" + env "b" * w) ^ (k + 1) * (env "b" * (env "m" + 2))⁻¹ := by
    intro w
    simp [rule4_nondegenerate, eval, hk1, Toolkit.toInt_neg_one]
  have hEF : eval I (Function.update env "x" t) rule4_nondegenerate.body =
      (env "a" + env "b" * t) ^ k * (env "c" + env "d" * t) := by
    simp [rule4_nondegenerate, eval, hk]
  have ht := (hD t).1 hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact (hDG w).2 fun h => (hD w).1 hw (by omega)
  · have hne : env "a" + env "b" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k + 1 < 0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have hne0 : env "a" + env "b" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (ht h)
      · exact Or.inr (by omega)
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rule4_nondegenerate.result) =
        fun w => env "d" * w * (env "a" + env "b" * w) ^ (k + 1) *
          (env "b" * (env "m" + 2))⁻¹ from funext hE]
    refine ((((hasDerivAt_id' t).const_mul (env "d")).mul (HasDerivAt.comp t
      (hasDerivAt_zpow (k + 1) _ hne)
      (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")))).mul_const _).congr_deriv ?_
    simp only [Function.comp_def]
    rw [add_sub_cancel_right, Toolkit.zpow_add_one_of _ _ hne0]
    rw [hmk] at hbm heq ⊢
    generalize (env "a" + env "b" * t) ^ k = P
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ hbm]
    linear_combination P * heq

theorem rule4_nondegenerate_real : rule4_nondegenerate.Holds .real :=
  rubi1112r1Nondeg_holds Interp.real

theorem rule4_nondegenerate_complex : rule4_nondegenerate.Holds .complex :=
  rubi1112r1Nondeg_holds Interp.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | exact Or.inl ⟨real_root_ne (by nlinarith), real_root_ne (by nlinarith)⟩
              | exact Or.inl (real_pow_ne _ (by nlinarith))
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.1.2 #5: lowering `m` by 1. -/
theorem rubi1112r5_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule6.conditions
      rule6.body rule6.result
      rule6.integrals := by
  intro env hcs t hF
  simp [rule6, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬2 * m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * v)
    hba.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => c + d * v) hbb.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + (-1)) = P.pow (a + b * t) m / (a + b * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_shift hbb0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t) (m + (-1)) = W1 at *
  generalize P.pow (c + d * t) (m + (-1)) = W2 at *
  generalize P.pow (a + b * t) m = W3 at *
  generalize P.pow (c + d * t) m = W4 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hw1 : 2 * m + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rule6_fractional_real : rule6.HoldsF .real :=
  rubi1112r5_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule6_fractional_complex : rule6.HoldsF .complex :=
  rubi1112r5_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.1.2 #17: rewriting as the same integral. -/
theorem r1112c17_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule17.conditions
      rule17.body rule17.result
      rule17.integrals := by
  intro env hcs t hF
  simp [rule17, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule17_fractional_real : rule17.HoldsF .real :=
  r1112c17_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule17_fractional_complex : rule17.HoldsF .complex :=
  r1112c17_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.1.2 #21: rewriting as the same integral. -/
theorem r1112c21_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule21.conditions
      rule21.body rule21.result
      rule21.integrals := by
  intro env hcs t hF
  simp [rule21, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule21_fractional_real : rule21.HoldsF .real :=
  r1112c21_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule21_fractional_complex : rule21.HoldsF .complex :=
  r1112c21_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.1.2 #22: rewriting as the same integral. -/
theorem r1112c22_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule22.conditions
      rule22.body rule22.result
      rule22.integrals := by
  intro env hcs t hF
  simp [rule22, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule22_fractional_real : rule22.HoldsF .real :=
  r1112c22_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule22_fractional_complex : rule22.HoldsF .complex :=
  r1112c22_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus

/-- `r1112c19` with the condition `b ≠ 0`. -/
def rule19_nondegenerate : CRule :=
  { rule19 with
    id := rule19.id ++ "_nondegenerate"
    conditions := [.int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .rat (.var "n"),
    .nint (.var "n"),
    .gt (.var "n") (.int 0)] ++ [.ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.2 #19: raising `m` by 1 and lowering `n` by 1. -/
theorem r1112c19Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule19_nondegenerate.conditions
      rule19_nondegenerate.body
        rule19_nondegenerate.result
      rule19_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule19_nondegenerate, rule19, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hi1, hl1, -, -, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => a + b * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => c + d * v) hbb.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (n + (-1)) = P.pow (c + d * t) n / (c + d * t) ^ 1 := by
    rw [K.pow_shift hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a + b * t) (m + 1) = P.pow (a + b * t) m * (a + b * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (c + d * t) (n + (-1)) = W1 at *
  generalize P.pow (a + b * t) (m + 1) = W2 at *
  generalize P.pow (c + d * t) n = W3 at *
  generalize P.pow (a + b * t) m = W4 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rule19_nondegenerate_fractional_real : rule19_nondegenerate.HoldsF .real :=
  r1112c19Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule19_nondegenerate_fractional_complex : rule19_nondegenerate.HoldsF .complex
  :=
  r1112c19Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `r1112c20` with the condition `b c - a d ≠ 0`. -/
def rule20_nondegenerate : CRule :=
  { rule20 with
    id := rule20.id ++ "_nondegenerate"
    conditions := [.int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .rat (.var "n"),
    .nint (.var "n"),
    .gt (.int 0) (.var "n")] ++ [.ne (.app2 .add (.app2 .mul (.var
      "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.2 #20: raising `m` by 1. -/
theorem r1112c20Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule20_nondegenerate.conditions
      rule20_nondegenerate.body
        rule20_nondegenerate.result
      rule20_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule20_nondegenerate, rule20, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hi1, hl1, -, -, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => a + b * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => c + d * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + 1) = P.pow (a + b * t) m * (a + b * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t) (m + 1) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (a + b * t) m = W3 at *
  generalize P.pow (c + d * t) n = W4 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rule20_nondegenerate_fractional_real : rule20_nondegenerate.HoldsF .real :=
  r1112c20Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule20_nondegenerate_fractional_complex : rule20_nondegenerate.HoldsF .complex
  :=
  r1112c20Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S1_1_1_2.rule4
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.16.1 #1: the integral has one term when `a d = b c (m + 2)`. -/
theorem rubi1112r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" rule4_nondegenerate.conditions
      rule4_nondegenerate.body
      rule4_nondegenerate.result := by
  intro env hcs t hF
  simp [rule4_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hrel, hb, hm⟩ := hcs
  have hA0 := K.ne_zero _ _ hF.self_of_nhds
  refine ⟨⟨hF.mono fun x h => K.defined_add_one h, Or.inl ⟨hb, hm⟩⟩, ?_⟩
  refine ((((hasDerivAt_id' t).const_mul d).mul (K.hasDerivAt_affine
    (K.defined_add_one hF.self_of_nhds))).mul_const _).congr_deriv ?_
  have hc : c = a * d * (b * (m + 2))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ (mul_ne_zero hb hm)]
    linear_combination -hrel
  rw [K.pow_add_one m hA0, hc]
  field_simp
  ring

theorem rule4_nondegenerate_fractional_real : rule4_nondegenerate.HoldsF .real :=
  rubi1112r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule4_nondegenerate_fractional_complex : rule4_nondegenerate.HoldsF .complex :=
  rubi1112r1Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #5: `(a + b x)^m (c + d x)^m = (a c + b d x^2)^m` when `b c + a d = 0`. -/
theorem r1112c5_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r) :
    AntiderivRecHoldsF I P "x" rule5.conditions rule5.body
      rule5.result rule5.integrals := by
  intro env hcs t hF
  simp [rule5, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_two] at *
  obtain ⟨hrel, h1, h2⟩ := hcs
  obtain ⟨hA, hC⟩ := hF
  have hs (x : 𝕜) : a * c + b * d * x ^ 2 = (a + b * x) * (c + d * x) := by
    linear_combination -x * hrel
  have hp (x : 𝕜) := product a c b d x m h1 h2 (by linear_combination hrel)
  simp only [hs]
  refine ⟨(hA.and hC).mono fun x h => (hp x h.1 h.2).1, fun Φ h3 => ?_⟩
  rwa [(hp t hA.self_of_nhds hC.self_of_nhds).2] at h3

theorem rule5_fractional_real : rule5.HoldsF .real :=
  r1112c5_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_pow_product

theorem rule5_fractional_complex : rule5.HoldsF .complex :=
  r1112c5_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_pow_product

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `rule15` for lines with different zeros. -/
def rule15_nondegenerate : CRule := {rule15 with
  id := rule15.id ++ "_nondegenerate"
  conditions := rule15.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c"))
    (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]}

/-- 1.1.1.2 #15: partial fractions. -/
theorem partialFractions_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule15_nondegenerate.conditions rule15_nondegenerate.body
      rule15_nondegenerate.result rule15_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule15_nondegenerate, rule15, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, -, hd⟩ := hcs
  have h (x : 𝕜) (hx : (¬a + b * x = 0 ∧ ¬c + d * x = 0) ∨
      P.powDefined ((a + b * x) * (c + d * x)) (-1)) : a + b * x ≠ 0 ∧ c + d * x ≠ 0 :=
    hx.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  refine ⟨⟨hF.mono fun x hx => Or.inl (h x hx).1, hF.mono fun x hx => Or.inl (h x hx).2⟩,
    fun Φ h1 h2 => ⟨Or.inl hd, ?_⟩⟩
  obtain ⟨h3, h4⟩ := h t hF.self_of_nhds
  refine ((h1.const_mul _).add (h2.const_mul _).neg).congr_deriv ?_
  generalize hu : a + b * t = u at *
  generalize hv : c + d * t = v at *
  generalize hw : b * c + -(a * d) = w at *
  field_simp
  subst hu hv hw
  ring

theorem rule15_nondegenerate_fractional_real : rule15_nondegenerate.HoldsF .real :=
  partialFractions_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule15_nondegenerate_fractional_complex : rule15_nondegenerate.HoldsF .complex :=
  partialFractions_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

end OSR.Rubi.S1_1_1_2

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_1_1_2.rule19_fractional_complex : OSR.Rubi.S1_1_1_2.rule19.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_1_2.rule19_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_1_2.rule19, OSR.Rubi.S1_1_1_2.rule19_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_1_2.rule19_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_1_2.rule19_fractional_real : OSR.Rubi.S1_1_1_2.rule19.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_1_2.rule19_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_1_2.rule19, OSR.Rubi.S1_1_1_2.rule19_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_1_2.rule19_nondegenerate_fractional_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_1_2

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule1_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule1, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d,
      env "n" = n at *
  obtain ⟨hq1, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : b = a * d / c := (eq_div_iff (H5)).2 (by linear_combination hq1)
  obtain ⟨H8, H9⟩ := hF
  have hz1 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_shift (n := k1) H5 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp1 := L.int_pow (v := a + a * d / c * x) (e := (k1 : 𝕜)) (r := a ^ k1 * (c + d * x) ^ k1
      * (c ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show a + a * d / c * x = a * (c + d * x) * c ^ (-1 : ℤ) by (field_simp), mul_zpow,
          mul_zpow, ← zpow_mul c, show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hn1 : a * d / c * d⁻¹ ≠ 0 := by
    rw [show a * d / c * d⁻¹ = (a) / (c) by (field_simp)]
    exact div_ne_zero (H2) (H5)
  have hp2 := L.int_pow (v := a * d / c * d⁻¹) (e := (k1 : 𝕜)) (r := a ^ k1 * (c ^ k1)⁻¹) k1 (hn1)
      (by ring) (by
      rw [show a * d / c * d⁻¹ = a * c ^ (-1 : ℤ) by (field_simp), mul_zpow, ← zpow_mul c,
          show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hb1 : (c + d * x) ^ k1 = (c + d * x) ^ k1 := rfl
  have hp3 := L.shift (v := c + d * x) (e := (k1 : 𝕜) + n) (r := P.pow (c + d * x) n * (c + d
      * x) ^ k1) 1 k1 H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨hp3.1, ⟨H6, hp2.1⟩, ?_⟩
  ring

theorem rule1_fractional_real : rule1.HoldsF .real := rule1_linear Laws.real

theorem rule1_fractional_complex : rule1.HoldsF .complex := rule1_linear Laws.complex

theorem rule2_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body rule2.result rule2.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule2, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d,
      env "n" = n at *
  obtain ⟨hq1, ⟨H1, Hg1⟩, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : b = a * d / c := (eq_div_iff (H6)).2 (by linear_combination hq1)
  obtain ⟨H9, H10⟩ := hF
  have hc_1 : (∃ k : ℤ, m = k) ∨ (I.lt 0 (a * d / c * d⁻¹)) := by
    refine Or.inr ?_
    · rw [show a * d / c * d⁻¹ = (a * d / c * d⁻¹) by (field_simp)]
      exact Hg1
  have hs_1 : a + a * d / c * x = (a * d / c * d⁻¹) * ((c + d * x)) := by field_simp
  have hk1 := L.scale (a * d / c * d⁻¹) ((c + d * x)) m hc_1 (by rw [← hs_1]; exact H9)
  have hp1 : P.powDefined (a + a * d / c * x) m ∧ P.pow (a + a * d / c * x) m = P.pow (a * d / c
      * d⁻¹) m * P.pow (c + d * x) m :=
      ⟨H9, by rw [hs_1, hk1.2.2]⟩
  have hp2 := L.shift₂ (v := c + d * x) (e := m + n) (r := P.pow (c + d * x) m * P.pow (c + d
      * x) n) 1 1 0 hk1.2.1 H10
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  refine ⟨hp2.1, ⟨H7, hk1.1⟩, ?_⟩
  ring

theorem rule2_fractional_real : rule2.HoldsF .real := rule2_linear NearLaws.real

theorem rule2_fractional_complex : rule2.HoldsF .complex := rule2_linear NearLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule8_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule8.conditions rule8.body rule8.result rule8.integrals := by
  refine L.reduction (derivative% rule8) rfl (by decide) fun env hc x hF => ?_
  simp only [rule8, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d at *
  obtain ⟨hq1, ⟨k1, hi1⟩, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : m = (k1 : 𝕜) - 3 / 2 := by linear_combination hi1
  obtain rfl : a = -(b * c) / d := (eq_div_iff (H5)).2 (by linear_combination hq1)
  obtain ⟨H6, H7⟩ := hF
  have hr1 := L.root_of_half _ _ (k1 - 1) H6 (by push_cast; ring)
  have hz1 : b ^ (k1 - 2) = b ^ k1
      * (b ^ 2)⁻¹ := zpow_shift (n := k1) H2 1 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hn1 : -c + d * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by
    rw [show -(b * c) / d + b * x = (-c + d * x) * (b / d) by (field_simp), h, zero_mul])
  have hz2 : (-c + d * x) ^ (k1 - 2) = (-c + d * x) ^ k1 * ((-c + d
      * x) ^ 2)⁻¹ := zpow_shift (n := k1) hn1 1 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hz3 : d ^ (2 - k1) = (d ^ k1)⁻¹
      * d ^ 2 := zpow_shift (n := k1) H5 (-1) 2 (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hb1 : (-(b * c) / d + b * x) ^ (k1 - 2) = b ^ k1 * (b ^ 2)⁻¹ * ((-c + d * x) ^ k1
      * ((-c + d * x) ^ 2)⁻¹) * ((d ^ k1)⁻¹ * d ^ 2) := by
    rw [show -(b * c) / d + b * x = b * (-c + d * x) * d ^ (-1 : ℤ) by (field_simp), mul_zpow,
        mul_zpow, ← zpow_mul d, show (-1 : ℤ) * (k1 - 2) = 2 - k1 by ring, hz1, hz2, hz3]
  have hp1 := L.half_pow (v := -(b * c) / d + b * x) (e := (k1 : 𝕜) - 3 / 2) (r := I.root (-(b
      * c) / d + b * x) 2 * (b ^ k1 * (b ^ 2)⁻¹ * ((-c + d * x) ^ k1 * ((-c + d * x) ^ 2)⁻¹)
      * ((d ^ k1)⁻¹ * d ^ 2))) (k1 - 2) H6
      (by push_cast; ring) (by rw [hb1])
  have hr2 := L.root_of_half _ _ (k1 - 1) H7 (by push_cast; ring)
  have hz4 : (c + d * x) ^ (k1 - 2) = (c + d * x) ^ k1 * ((c + d
      * x) ^ 2)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb2 : (c + d * x) ^ (k1 - 2) = (c + d * x) ^ k1 * ((c + d * x) ^ 2)⁻¹ := hz4
  have hp2 := L.half_pow (v := c + d * x) (e := (k1 : 𝕜) - 3 / 2) (r := I.root (c + d * x) 2
      * ((c + d * x) ^ k1 * ((c + d * x) ^ 2)⁻¹)) (k1 - 2) H7
      (by push_cast; ring) (by rw [hb2])
  have hz5 : b ^ (k1 - 1) = b ^ k1
      * b⁻¹ := zpow_shift (n := k1) H2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hz6 : (-c + d * x) ^ (k1 - 1) = (-c + d * x) ^ k1 * (-c + d
      * x)⁻¹ := zpow_shift (n := k1) hn1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hz7 : d ^ (1 - k1) = (d ^ k1)⁻¹
      * d := zpow_shift (n := k1) H5 (-1) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb3 : (-(b * c) / d + b * x) ^ (k1 - 1) = b ^ k1 * b⁻¹ * ((-c + d * x) ^ k1 * (-c + d
      * x)⁻¹) * ((d ^ k1)⁻¹ * d) := by
    rw [show -(b * c) / d + b * x = b * (-c + d * x) * d ^ (-1 : ℤ) by (field_simp), mul_zpow,
        mul_zpow, ← zpow_mul d, show (-1 : ℤ) * (k1 - 1) = 1 - k1 by ring, hz5, hz6, hz7]
  have hp3 := L.half_pow (v := -(b * c) / d + b
      * x) (e := (k1 : 𝕜) - 3 / 2 + 1) (r := I.root (-(b * c) / d + b * x) 2 * (b ^ k1 * b⁻¹
      * ((-c + d * x) ^ k1 * (-c + d * x)⁻¹) * ((d ^ k1)⁻¹
      * d))) (k1 - 1) (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (by rw [hb3])
  have hz8 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d
      * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb4 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d * x)⁻¹ := hz8
  have hp4 := L.half_pow (v := c + d * x) (e := (k1 : 𝕜) - 3 / 2 + 1) (r := I.root (c + d * x) 2
      * ((c + d * x) ^ k1 * (c + d * x)⁻¹)) (k1 - 1) (L.root_pow _ _ hr2 (L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by rw [hb4])
  have hp5 := L.half_pow (v := -(b * c) / d + b
      * x) (e := (k1 : 𝕜) - 3 / 2 + 1 + -1) (r := I.root (-(b * c) / d + b * x) 2 * (b ^ k1
      * (b ^ 2)⁻¹ * ((-c + d * x) ^ k1 * ((-c + d * x) ^ 2)⁻¹) * ((d ^ k1)⁻¹
      * d ^ 2))) (k1 - 2) (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (by rw [hb1])
  have hp6 := L.half_pow (v := c + d * x) (e := (k1 : 𝕜) - 3 / 2 + 1 + -1) (r := I.root (c + d
      * x) 2 * ((c + d * x) ^ k1 * ((c + d
      * x) ^ 2)⁻¹)) (k1 - 2) (L.root_pow _ _ hr2 (L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by rw [hb2])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : 2 * (k1 : 𝕜) - 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 1 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : 2 * (-(b * c) / d) * c * ((k1 : 𝕜) - 3 / 2 + 1) ≠ 0 := by
    rw [show 2 * (-(b * c) / d) * c * ((k1 : 𝕜) - 3 / 2 + 1) = ((-1) * b * (2 * (k1 : 𝕜) - 1)
        * c ^ 2) / (d) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (hn2))
        (pow_ne_zero _ H4)) (H5)
  refine ⟨⟨hp3.1, hp4.1⟩, ⟨⟨⟨hp3.1, hp4.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H5)
  have hn4 : -c + d * x ≠ 0 := fun h => hn1 (by linear_combination h)
  have hx2 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn5 : (k1 : 𝕜) - 3 / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) - 3 / 2 + 1 = (1 / 2) * (2 * (k1 : 𝕜) - 1) by (field_simp; ring)]
    exact mul_ne_zero (by norm_num) (hn2)
  generalize I.root (-(b * c) / d + b * x) 2 = X1 at *
  generalize b ^ k1 = X2 at *
  generalize (-c + d * x) ^ k1 = X3 at *
  generalize d ^ k1 = X4 at *
  generalize I.root (c + d * x) 2 = X5 at *
  generalize (c + d * x) ^ k1 = X6 at *
  generalize eD1 : -c + d * x = D1 at *
  generalize eD2 : c + d * x = D2 at *
  generalize eD3 : (k1 : 𝕜) - 3 / 2 + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule8_fractional_real : rule8.HoldsF .real := rule8_reduction Laws.real .real

theorem rule8_fractional_complex : rule8.HoldsF .complex := rule8_reduction Laws.complex .complex

/-- `rule23` where the denominators of the result are not zero. -/
def rule23_nondegenerate : CRule := {rule23 with
  id := rule23.id ++ "_nondegenerate"
  conditions := rule23.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "a") (.var "d"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0)]}

theorem rule23_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule23_nondegenerate.conditions rule23_nondegenerate.body
        rule23_nondegenerate.result rule23_nondegenerate.integrals := by
  refine L.reduction (derivative% rule23_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule23_nondegenerate, rule23, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨⟨k1, hi1⟩, Ho1, H1, -, -, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = -n + (k1 : 𝕜) - 2 := by linear_combination hi1
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := -n + (k1 : 𝕜) - 2 + 1) (r := P.pow (a + b
      * x) (-n + (k1 : 𝕜) - 2) * (a + b * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x) (e := -n + (k1 : 𝕜) - 2 + 1 + -1) (r := P.pow (a + b
      * x) (-n + (k1 : 𝕜) - 2)) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : n - (k1 : 𝕜) + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination -1 * h)
  have hn2 : a * d - b * c ≠ 0 := fun h => H6 (by linear_combination h)
  have hn3 : (b * c + -1 * a * d) * (-n + (k1 : 𝕜) - 2 + 1) ≠ 0 := by
    rw [show (b * c + -1 * a * d) * (-n + (k1 : 𝕜) - 2 + 1) = (n - (k1 : 𝕜) + 1) * (a * d - b
        * c) by ring]
    exact mul_ne_zero (hn1) (hn2)
  refine ⟨⟨hp1.1, H8⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hn4 : b * c + -1 * a * d ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn5 : -n + (k1 : 𝕜) - 2 + 1 ≠ 0 := fun h => hn1 (by linear_combination -h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x) (-n + (k1 : 𝕜) - 2) = X2 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : -n + (k1 : 𝕜) - 2 + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule23_nondegenerate_fractional_real : rule23_nondegenerate.HoldsF .real :=
    rule23_nondegenerate_reduction Laws.real

theorem rule23_nondegenerate_fractional_complex : rule23_nondegenerate.HoldsF .complex :=
    rule23_nondegenerate_reduction Laws.complex

theorem rule24_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule24.conditions rule24.body rule24.result rule24.integrals := by
  refine L.reduction (derivative% rule24) rfl (by decide) fun env hc x hF => ?_
  simp only [rule24, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hq1, -, H1, H2, H3, H4⟩ := hc
  obtain rfl : a = -(b * c) / d := (eq_div_iff (H4)).2 (by linear_combination hq1)
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  replace H5 := H5.resolve_left (Laws.not_int 9 4 (by decide) (by norm_num))
  replace H6 := H6.resolve_left (Laws.not_int 1 4 (by decide) (by norm_num))
  have hp1 := L.shift (v := -(b * c) / d + b * x) (e := 5 * 4⁻¹) (r := P.pow (-(b * c) / d + b
      * x) (9 * 4⁻¹) * (-(b * c) / d + b * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := -(b * c) / d + b * x) (e := 5 * 4⁻¹ + -1) (r := P.pow (-(b
      * c) / d + b * x) (9 * 4⁻¹) * ((-(b * c) / d + b * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x) (e := 1 * 4⁻¹ + -1) (r := P.pow (c + d * x) (1 * 4⁻¹)
      * (c + d * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one, one_mul])
  have hp4 := L.shift (v := c + d * x) (e := 5 * 4⁻¹) (r := P.pow (c + d * x) (1 * 4⁻¹) * (c + d
      * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨Or.inr hp1.1, Or.inr hp4.1⟩,
      mul_ne_zero (mul_ne_zero ((L.pow_ne H5)) (inv_ne_zero ((L.pow.ne_zero _ _ H5)))) (mul_ne_zero
          ((L.pow_ne H6)) ((L.pow.ne_zero _ _ H6)))⟩, ⟨⟨⟨Or.inr hp1.1, Or.inr H6⟩, mul_ne_zero
          (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (mul_ne_zero ((L.pow_ne H5)) (inv_ne_zero
          ((L.pow.ne_zero _ _ H5))))) ((L.pow_ne H6))⟩, mul_ne_zero (by norm_num) (H2)⟩, ?_⟩
  have hx1 : P.pow (-(b * c) / d + b * x) (9 * 4⁻¹) ≠ 0 := (L.pow_ne H5)
  have hx2 : P.pow (c + d * x) (1 * 4⁻¹) ≠ 0 := (L.pow_ne H6)
  have hx3 : -(b * c) / d + b * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx4 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (c + d * x) (1 * 4⁻¹) = X1 at *
  generalize P.pow (-(b * c) / d + b * x) (9 * 4⁻¹) = X2 at *
  generalize eD1 : -(b * c) / d + b * x = D1 at *
  generalize eD2 : c + d * x = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule24_fractional_real : rule24.HoldsF .real := rule24_reduction Laws.real

theorem rule24_fractional_complex : rule24.HoldsF .complex := rule24_reduction Laws.complex

theorem rule26_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule26.conditions rule26.body rule26.result rule26.integrals := by
  refine L.reduction (derivative% rule26) rfl (by decide) fun env hc x hF => ?_
  simp only [rule26, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hq1, -, H1, H2, H3, H4⟩ := hc
  obtain rfl : a = -(b * c) / d := (eq_div_iff (H4)).2 (by linear_combination hq1)
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  replace H5 := H5.resolve_left (Laws.not_int 5 4 (by decide) (by norm_num))
  replace H6 := H6.resolve_left (Laws.not_int 1 4 (by decide) (by norm_num))
  have hp1 := L.shift (v := -(b * c) / d + b * x) (e := 1 * 4⁻¹) (r := P.pow (-(b * c) / d + b
      * x) (5 * 4⁻¹) * (-(b * c) / d + b * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := -(b * c) / d + b * x) (e := 1 * 4⁻¹ + -1) (r := P.pow (-(b
      * c) / d + b * x) (5 * 4⁻¹) * ((-(b * c) / d + b * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x) (e := 1 * 4⁻¹ + -1) (r := P.pow (c + d * x) (1 * 4⁻¹)
      * (c + d * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one, one_mul])
  have hp4 := L.shift (v := c + d * x) (e := 5 * 4⁻¹) (r := P.pow (c + d * x) (1 * 4⁻¹) * (c + d
      * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨Or.inr H5, Or.inr hp4.1⟩,
      mul_ne_zero ((L.pow_ne H5)) (mul_ne_zero ((L.pow_ne H6)) ((L.pow.ne_zero _ _ H6)))⟩,
      ⟨⟨Or.inr hp1.1, Or.inr H6⟩,
      mul_ne_zero (mul_ne_zero (H2) (mul_ne_zero ((L.pow_ne H5)) (inv_ne_zero
          ((L.pow.ne_zero _ _ H5))))) ((L.pow_ne H6))⟩, ?_⟩
  have hx1 : P.pow (-(b * c) / d + b * x) (5 * 4⁻¹) ≠ 0 := (L.pow_ne H5)
  have hx2 : P.pow (c + d * x) (1 * 4⁻¹) ≠ 0 := (L.pow_ne H6)
  have hx3 : -(b * c) / d + b * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx4 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (c + d * x) (1 * 4⁻¹) = X1 at *
  generalize P.pow (-(b * c) / d + b * x) (5 * 4⁻¹) = X2 at *
  generalize eD1 : -(b * c) / d + b * x = D1 at *
  generalize eD2 : c + d * x = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule26_fractional_real : rule26.HoldsF .real := rule26_reduction Laws.real

theorem rule26_fractional_complex : rule26.HoldsF .complex := rule26_reduction Laws.complex

theorem rule27_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule27.conditions rule27.body rule27.result rule27.integrals := by
  refine L.reduction (derivative% rule27) rfl (by decide) fun env hc x hF => ?_
  simp only [rule27, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, ⟨k1, hi1⟩, Hg1, ⟨k2, hi2⟩, Hg2, Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain rfl : n = (k2 : 𝕜) - 1 / 2 := by linear_combination hi2
  obtain rfl : a = -(b * c) / d := (eq_div_iff (H5)).2 (by linear_combination hq1)
  obtain ⟨H7, H8⟩ := hF
  have hr1 := L.root_of_half _ _ k1 H7 (by ring)
  have hz1 : b ^ (k1 - 1) = b ^ k1
      * b⁻¹ := zpow_shift (n := k1) H2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hn1 : -c + d * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by
    rw [show -(b * c) / d + b * x = (-c + d * x) * (b / d) by (field_simp), h, zero_mul])
  have hz2 : (-c + d * x) ^ (k1 - 1) = (-c + d * x) ^ k1 * (-c + d
      * x)⁻¹ := zpow_shift (n := k1) hn1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hz3 : d ^ (1 - k1) = (d ^ k1)⁻¹
      * d := zpow_shift (n := k1) H5 (-1) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (-(b * c) / d + b * x) ^ (k1 - 1) = b ^ k1 * b⁻¹ * ((-c + d * x) ^ k1 * (-c + d
      * x)⁻¹) * ((d ^ k1)⁻¹ * d) := by
    rw [show -(b * c) / d + b * x = b * (-c + d * x) * d ^ (-1 : ℤ) by (field_simp), mul_zpow,
        mul_zpow, ← zpow_mul d, show (-1 : ℤ) * (k1 - 1) = 1 - k1 by ring, hz1, hz2, hz3]
  have hp1 := L.half_pow (v := -(b * c) / d + b * x) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (-(b
      * c) / d + b * x) 2 * (b ^ k1 * b⁻¹ * ((-c + d * x) ^ k1 * (-c + d * x)⁻¹) * ((d ^ k1)⁻¹
      * d))) (k1 - 1) H7
      (by push_cast; ring) (by rw [hb1])
  have hr2 := L.root_of_half _ _ k2 H8 (by ring)
  have hz4 : (c + d * x) ^ (k2 - 1) = (c + d * x) ^ k2 * (c + d
      * x)⁻¹ := zpow_shift (n := k2) (L.pow.ne_zero _ _ H8) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb2 : (c + d * x) ^ (k2 - 1) = (c + d * x) ^ k2 * (c + d * x)⁻¹ := hz4
  have hp2 := L.half_pow (v := c + d * x) (e := (k2 : 𝕜) - 1 / 2) (r := I.root (c + d * x) 2
      * ((c + d * x) ^ k2 * (c + d * x)⁻¹)) (k2 - 1) H8
      (by push_cast; ring) (by rw [hb2])
  have hz5 : d ^ (-k1) = (d ^ k1)⁻¹ := zpow_shift (n := k1) H5 (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb3 : (-(b * c) / d + b * x) ^ k1 = b ^ k1 * (-c + d * x) ^ k1 * (d ^ k1)⁻¹ := by
    rw [show -(b * c) / d + b * x = b * (-c + d * x) * d ^ (-1 : ℤ) by (field_simp), mul_zpow,
        mul_zpow, ← zpow_mul d, show (-1 : ℤ) * k1 = -k1 by ring, hz5]
  have hp3 := L.half_pow (v := -(b * c) / d + b
      * x) (e := (k1 : 𝕜) - 1 / 2 + 1) (r := I.root (-(b * c) / d + b * x) 2 * (b ^ k1 * (-c + d
      * x) ^ k1 * (d ^ k1)⁻¹)) k1 (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ H7))
      (by ring) (by rw [hb3])
  have hp4 := L.half_pow (v := -(b * c) / d + b
      * x) (e := (k1 : 𝕜) - 1 / 2 + 1 + -1) (r := I.root (-(b * c) / d + b * x) 2 * (b ^ k1 * b⁻¹
      * ((-c + d * x) ^ k1 * (-c + d * x)⁻¹) * ((d ^ k1)⁻¹
      * d))) (k1 - 1) (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by rw [hb1])
  have hz6 : (c + d * x) ^ (k2 - 2) = (c + d * x) ^ k2 * ((c + d
      * x) ^ 2)⁻¹ := zpow_shift (n := k2) (L.pow.ne_zero _ _ H8) 1 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb4 : (c + d * x) ^ (k2 - 2) = (c + d * x) ^ k2 * ((c + d * x) ^ 2)⁻¹ := hz6
  have hp5 := L.half_pow (v := c + d * x) (e := (k2 : 𝕜) - 1 / 2 + -1) (r := I.root (c + d * x) 2
      * ((c + d * x) ^ k2 * ((c + d
      * x) ^ 2)⁻¹)) (k2 - 2) (L.root_pow _ _ hr2 (L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by rw [hb4])
  have hp6 := L.half_pow (v := c + d * x) (e := (k2 : 𝕜) - 1 / 2 + -1 * 1) (r := I.root (c + d
      * x) 2 * ((c + d * x) ^ k2 * ((c + d
      * x) ^ 2)⁻¹)) (k2 - 2) (L.root_pow _ _ hr2 (L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by rw [hb4])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : (k1 : 𝕜) + (k2 : 𝕜) ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Hg1 Hg2
      (by push_cast; linear_combination h)
  have hn3 : b * ((k1 : 𝕜) - 1 / 2 + ((k2 : 𝕜) - 1 / 2) + 1) ≠ 0 := by
    rw [show b * ((k1 : 𝕜) - 1 / 2 + ((k2 : 𝕜) - 1 / 2) + 1) = b
        * ((k1 : 𝕜) + (k2 : 𝕜)) by (field_simp; ring)]
    exact mul_ne_zero (H2) (hn2)
  have hn4 : (k1 : 𝕜) - 1 / 2 + ((k2 : 𝕜) - 1 / 2) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  refine ⟨⟨hp1.1, hp6.1⟩, ⟨⟨⟨hp3.1, hp2.1⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H5)
  have hn5 : -c + d * x ≠ 0 := fun h => hn1 (by linear_combination h)
  have hx2 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize I.root (-(b * c) / d + b * x) 2 = X1 at *
  generalize b ^ k1 = X2 at *
  generalize (-c + d * x) ^ k1 = X3 at *
  generalize d ^ k1 = X4 at *
  generalize I.root (c + d * x) 2 = X5 at *
  generalize (c + d * x) ^ k2 = X6 at *
  generalize eD1 : -c + d * x = D1 at *
  generalize eD2 : c + d * x = D2 at *
  generalize eD3 : (k1 : 𝕜) - 1 / 2 + ((k2 : 𝕜) - 1 / 2) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule27_fractional_real : rule27.HoldsF .real := rule27_reduction Laws.real .real

theorem rule27_fractional_complex : rule27.HoldsF .complex := rule27_reduction Laws.complex .complex

end

end OSR.Rubi.S1_1_1_2
