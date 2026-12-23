module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C4.S4_7_9.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_7_9

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false
open OSR.Lp47AlgebraWeighted
variable {K : Type} [NontriviallyNormedField K]

/-- The reduction is pointwise in the arbitrary weight. -/
theorem r479c53_step (I : Interp K) :
    WeightedStep I rule53.conditions rule53.body rule53.integrals[0].2 (.int 1) :=
  Toolkit.join_step I (.app1 .sin) I.sin (fun _ => True) (fun _ _ => rfl) (fun _ _ => by simp [Defined])

theorem rule53_real : rule53.Holds .real := single (r479c53_step _)

theorem rule53_complex : rule53.Holds .complex := single (r479c53_step _)

/-- The reduction is pointwise in the arbitrary weight. -/
theorem r479c54_step (I : Interp K) :
    WeightedStep I rule54.conditions rule54.body rule54.integrals[0].2 (.int 1) :=
  Toolkit.join_step I (.app1 .cos) I.cos (fun _ => True) (fun _ _ => rfl) (fun _ _ => by simp [Defined])

theorem rule54_real : rule54.Holds .real := single (r479c54_step _)

theorem rule54_complex : rule54.Holds .complex := single (r479c54_step _)

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false
open OSR.Lp47AlgebraWeighted
variable {K : Type} [NontriviallyNormedField K]
variable [CharZero K]

theorem double_step (I : Interp K)
    (angle : ∀ a, I.sin (2*a)=2*I.sin a*I.cos a) :
    WeightedStep I rule59.conditions rule59.body rule59.integrals[0].2 Toolkit.lp49HyperProducts_coeff := by
  intro env guards z weight src
  have eq := guards Toolkit.equalArg (by simp [rule59])
  simp [Cond.Holds,Defined,eval] at eq
  have hp := guards (.int (Toolkit.lp49HyperProducts_v "p")) (by simp [rule59])
  simp [Cond.Holds,Defined,eval] at hp
  rcases h : I.toInt? (env "p") with _|n
  · simp [h] at hp
  have hi := I.toInt?_cast (-1)
  have im : I.toInt? (-1:K)=some (-1) := by simpa using hi
  simp [rule59,Defined,eval,weightedEnv,h,eq] at src
  obtain ⟨dn,de⟩ := Toolkit.double_power _ _ _ n (angle (env "v")) src.1 src.2
  have nz : (2:K)^n ≠ 0 := zpow_ne_zero _ two_ne_zero
  have fact : weight*(I.sin (env "v"))^n*(I.cos (env "v"))^n =
      ((2:K)^n)⁻¹*(weight*(I.sin (2*env "v"))^n) := by
    linear_combination weight*de
  simpa [rule59,Defined,eval,weightedEnv,h,eq,im,nz] using And.intro dn fact

theorem rule59_real : rule59.Holds .real := scaled (by decide)
  (double_step .real (fun a => Real.sin_two_mul a))

theorem rule59_complex : rule59.Holds .complex := scaled (by decide)
  (double_step .complex (fun a => Complex.sin_two_mul a))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem formula69 (a b z : ℝ) : (2*a+b)+-(b*Real.cos (2*z)) = 2*(a+b*(Real.sin z)^2) := by
  rw [Real.cos_two_mul_eq_one_sub]
  ring

theorem rule71_source_real : rule71_source.Holds .real := by
  apply Toolkit.residualScale rule71_source.body (rule71_source.integrals[0]!).2 (Toolkit.sourceDoubleAngles_coefficient rule71_source.result) (by decide)
  intro env guards t source
  have gm := guards _ (show rule71_source.conditions[1]! ∈ rule71_source.conditions by simp [rule71_source])
  have gn := guards _ (show rule71_source.conditions[3]! ∈ rule71_source.conditions by simp [rule71_source])
  normalise [rule71_source,Cond.Holds, Defined, eval, Interp.real] at gm gn
  obtain ⟨j,hj⟩ := gm
  obtain ⟨k,hk⟩ := gn
  have dbl (w : ℝ) : 2*env "c" + 2*env "d"*w = 2*(env "c"+env "d"*w) := by ring
  have htwo : (2:ℝ)^k ≠ 0 := zpow_ne_zero _ (by norm_num)
  refine ⟨?_,?_,?_⟩
  · normalise [rule71_source,Toolkit.sourceDoubleAngles_coefficient,Defined,eval,Interp.real,hk,htwo]
  · filter_upwards [source] with w hw
    normalise [rule71_source,Defined,eval,Interp.real,hj,hk,dbl,formula69] at hw ⊢
    tauto
  · normalise [rule71_source,Toolkit.sourceDoubleAngles_coefficient,eval,Interp.real,hj,hk,dbl,formula69,mul_zpow]
    field_simp [htwo]

theorem formula70 (a b z : ℝ) : (2*a+b)+b*Real.cos (2*z) = 2*(a+b*(Real.cos z)^2) := by
  rw [Real.cos_two_mul]
  ring

theorem rule72_source_real : rule72_source.Holds .real := by
  apply Toolkit.residualScale rule72_source.body (rule72_source.integrals[0]!).2 (Toolkit.sourceDoubleAngles_coefficient rule72_source.result) (by decide)
  intro env guards t source
  have gm := guards _ (show rule72_source.conditions[1]! ∈ rule72_source.conditions by simp [rule72_source])
  have gn := guards _ (show rule72_source.conditions[3]! ∈ rule72_source.conditions by simp [rule72_source])
  normalise [rule72_source,Cond.Holds, Defined, eval, Interp.real] at gm gn
  obtain ⟨j,hj⟩ := gm
  obtain ⟨k,hk⟩ := gn
  have dbl (w : ℝ) : 2*env "c" + 2*env "d"*w = 2*(env "c"+env "d"*w) := by ring
  have htwo : (2:ℝ)^k ≠ 0 := zpow_ne_zero _ (by norm_num)
  refine ⟨?_,?_,?_⟩
  · normalise [rule72_source,Toolkit.sourceDoubleAngles_coefficient,Defined,eval,Interp.real,hk,htwo]
  · filter_upwards [source] with w hw
    normalise [rule72_source,Defined,eval,Interp.real,hj,hk,dbl,formula70] at hw ⊢
    tauto
  · normalise [rule72_source,Toolkit.sourceDoubleAngles_coefficient,eval,Interp.real,hj,hk,dbl,formula70,mul_zpow]
    field_simp [htwo]

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `sin u cos u = sin(2 u)/2` proves `rule70`. -/
theorem sinCosDouble_holds (I : Interp 𝕜) (h2 : (2 : 𝕜) ≠ 0)
    (hS : ∀ b c d w : 𝕜, b * I.sin (2 * c + 2 * d * w) * 2⁻¹ =
      b * I.sin (c + d * w) * I.cos (c + d * w)) :
    AntiderivRecHolds I "x" rule70.conditions rule70.body rule70.result
      rule70.integrals := by
  intro env _ t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule70, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule70, Defined, eval, Toolkit.toInt_neg_one, hS, h2] at hw ⊢
    exact hw
  · exact Eventually.of_forall fun _ => by simp [rule70, Defined]
  · simp only [rule70, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule70.integrals.map (·.1)) Φ "x" w)
        rule70.result) = Φ "I1" := by
      funext w
      simp [rule70, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [rule70, eval, Toolkit.toInt_neg_one, hS]

theorem rule70_real : rule70.Holds .real := by
  refine sinCosDouble_holds Interp.real two_ne_zero fun b c d w => ?_
  simp only [Interp.real]
  rw [show 2 * c + 2 * d * w = 2 * (c + d * w) by ring, Real.sin_two_mul]
  ring

theorem rule70_complex : rule70.Holds .complex := by
  refine sinCosDouble_holds Interp.complex two_ne_zero fun b c d w => ?_
  simp only [Interp.complex]
  rw [show 2 * c + 2 * d * w = 2 * (c + d * w) by ring, Complex.sin_two_mul]
  ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule74_real : rule74.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule74.conditions rule74.body rule74.result rule74.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have hc2 : ∀ w : ℝ, Real.cos (2 * env "d" + 2 * env "e" * w) = 2 * Real.cos (env "d" + env "e" * w) ^ 2 - 1 := by
    intro w; rw [show 2 * env "d" + 2 * env "e" * w = 2 * (env "d" + env "e" * w) by ring, Real.cos_two_mul]
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule74, Defined, eval, Interp.real, hk_m] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule74, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule74, Defined, eval, Interp.real, i2, im1, hk_m, hc2, Fn.sec, Fn.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢
    have hSC := Real.sin_sq_add_cos_sq (env "d" + env "e" * w)
    generalize Real.sin (env "d" + env "e" * w) = S at *
    generalize Real.cos (env "d" + env "e" * w) = C at *
    have hSUB : S ^ 2 = 1 - C ^ 2 := by linarith
    obtain ⟨⟨hf, hZ⟩, -, hX⟩ := hw
    simp only [div_pow, hSUB] at hX ⊢
    have hZ2 : C ^ 2 ≠ 0 := pow_ne_zero 2 hZ
    have key : env "b" + env "c" * ((1 - C ^ 2) / C ^ 2) = (env "b" + env "c" + (env "b" + -env "c") * (2 * C ^ 2 - 1)) / (2 * (C ^ 2)) := by field_simp; ring
    rw [key] at hX
    have hN : env "b" + env "c" + (env "b" + -env "c") * (2 * C ^ 2 - 1) ≠ 0 := by intro h; apply hX; rw [h, zero_div]
    exact ⟨hf, hN⟩
  · exact Eventually.of_forall fun w => by simp [rule74, Defined, eval, recEnv]
  · simp only [rule74, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval Interp.real (recEnv env (rule74.integrals.map (·.1)) Φ "x" w) rule74.result) = fun w => 2 * Φ "I1" w := by
      funext w; simp [rule74, eval, recEnv]
    rw [hfun]
    have ht := hF.self_of_nhds
    refine (hΦ.const_mul 2).congr_deriv ?_
    simp [rule74, Defined, eval, Interp.real, i2, im1, hk_m, hc2, Fn.sec, Fn.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at ht ⊢
    have hSC := Real.sin_sq_add_cos_sq (env "d" + env "e" * t)
    generalize Real.sin (env "d" + env "e" * t) = S at *
    generalize Real.cos (env "d" + env "e" * t) = C at *
    have hSUB : S ^ 2 = 1 - C ^ 2 := by linarith
    obtain ⟨⟨hf, hZ⟩, -, hX⟩ := ht
    simp only [div_pow, hSUB] at hX ⊢
    have hZ2 : C ^ 2 ≠ 0 := pow_ne_zero 2 hZ
    have key : env "b" + env "c" * ((1 - C ^ 2) / C ^ 2) = (env "b" + env "c" + (env "b" + -env "c") * (2 * C ^ 2 - 1)) / (2 * (C ^ 2)) := by field_simp; ring
    rw [key] at hX
    have hN : env "b" + env "c" + (env "b" + -env "c") * (2 * C ^ 2 - 1) ≠ 0 := by intro h; apply hX; rw [h, zero_div]
    rw [key]
    field_simp

theorem rule75_real : rule75.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule75.conditions rule75.body rule75.result rule75.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have hc2 : ∀ w : ℝ, Real.cos (2 * env "d" + 2 * env "e" * w) = 2 * Real.cos (env "d" + env "e" * w) ^ 2 - 1 := by
    intro w; rw [show 2 * env "d" + 2 * env "e" * w = 2 * (env "d" + env "e" * w) by ring, Real.cos_two_mul]
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule75, Defined, eval, Interp.real, hk_m] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule75, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule75, Defined, eval, Interp.real, i2, im1, hk_m, hc2, Fn.sec, Fn.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢
    have hSC := Real.sin_sq_add_cos_sq (env "d" + env "e" * w)
    generalize Real.sin (env "d" + env "e" * w) = S at *
    generalize Real.cos (env "d" + env "e" * w) = C at *
    have hSUB : S ^ 2 = 1 - C ^ 2 := by linarith
    obtain ⟨⟨hf, hZ⟩, -, hX⟩ := hw
    simp only [div_pow, hSUB] at hX ⊢
    have hZ2 : C ^ 2 ≠ 0 := pow_ne_zero 2 hZ
    have key : env "b" + env "a" * (C ^ 2)⁻¹ + env "c" * ((1 - C ^ 2) / C ^ 2) = (2 * env "a" + env "b" + env "c" + (env "b" + -env "c") * (2 * C ^ 2 - 1)) / (2 * (C ^ 2)) := by field_simp; ring
    rw [key] at hX
    have hN : 2 * env "a" + env "b" + env "c" + (env "b" + -env "c") * (2 * C ^ 2 - 1) ≠ 0 := by intro h; apply hX; rw [h, zero_div]
    exact ⟨hf, hN⟩
  · exact Eventually.of_forall fun w => by simp [rule75, Defined, eval, recEnv]
  · simp only [rule75, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval Interp.real (recEnv env (rule75.integrals.map (·.1)) Φ "x" w) rule75.result) = fun w => 2 * Φ "I1" w := by
      funext w; simp [rule75, eval, recEnv]
    rw [hfun]
    have ht := hF.self_of_nhds
    refine (hΦ.const_mul 2).congr_deriv ?_
    simp [rule75, Defined, eval, Interp.real, i2, im1, hk_m, hc2, Fn.sec, Fn.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at ht ⊢
    have hSC := Real.sin_sq_add_cos_sq (env "d" + env "e" * t)
    generalize Real.sin (env "d" + env "e" * t) = S at *
    generalize Real.cos (env "d" + env "e" * t) = C at *
    have hSUB : S ^ 2 = 1 - C ^ 2 := by linarith
    obtain ⟨⟨hf, hZ⟩, -, hX⟩ := ht
    simp only [div_pow, hSUB] at hX ⊢
    have hZ2 : C ^ 2 ≠ 0 := pow_ne_zero 2 hZ
    have key : env "b" + env "a" * (C ^ 2)⁻¹ + env "c" * ((1 - C ^ 2) / C ^ 2) = (2 * env "a" + env "b" + env "c" + (env "b" + -env "c") * (2 * C ^ 2 - 1)) / (2 * (C ^ 2)) := by field_simp; ring
    rw [key] at hX
    have hN : 2 * env "a" + env "b" + env "c" + (env "b" + -env "c") * (2 * C ^ 2 - 1) ≠ 0 := by intro h; apply hX; rw [h, zero_div]
    rw [key]
    field_simp

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `2 (a + b cos² u + c sin² u) = 2a + b + c + (b - c) cos 2u`. -/
theorem powOverTrigSq_holds [CharZero 𝕜] (I : Interp 𝕜)
    (hpy : ∀ u : 𝕜, I.sin u ^ 2 + I.cos u ^ 2 = 1)
    (hc2 : ∀ u : 𝕜, I.cos (2 * u) = 2 * I.cos u ^ 2 - 1) :
    AntiderivRecHolds I "x" rule73.conditions rule73.body rule73.result
      rule73.integrals := by
  intro env _ t hF
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have key : ∀ w : 𝕜, 2 * env "a" + env "b" + env "c" +
      (env "b" + -env "c") * I.cos (2 * env "d" + 2 * env "e" * w) =
      2 * (env "a" + env "b" * I.cos (env "d" + env "e" * w) ^ 2 +
        env "c" * I.sin (env "d" + env "e" * w) ^ 2) := by
    intro w
    have h := hc2 (env "d" + env "e" * w)
    have hp := hpy (env "d" + env "e" * w)
    rw [show 2 * env "d" + 2 * env "e" * w = 2 * (env "d" + env "e" * w) by ring, h]
    linear_combination (-2 * env "c") * hp
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule73, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule73, Defined, eval, Toolkit.toInt_neg_one I, Toolkit.toInt_two I] at hw ⊢
    exact ⟨hw.1, by rw [key]; exact mul_ne_zero h2 hw.2⟩
  · exact Eventually.of_forall fun _ => by simp [rule73, Defined]
  · simp only [rule73, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule73.integrals.map (·.1)) Φ "x" w)
        rule73.result) = fun w => 2 * Φ "I1" w := by
      funext w
      simp [rule73, eval, recEnv]
    rw [hfun]
    refine (hΦ.const_mul _).congr_deriv ?_
    have ht := hF.self_of_nhds
    simp [rule73, eval, Toolkit.toInt_neg_one I, Toolkit.toInt_two I]
    rw [key]
    generalize (match I.toInt? (env "m") with
      | some n => (env "f" + env "g" * t) ^ n
      | none => 0) = M
    rw [mul_inv]
    linear_combination (M * (env "a" + env "b" * I.cos (env "d" + env "e" * t) ^ 2 +
      env "c" * I.sin (env "d" + env "e" * t) ^ 2)⁻¹) * mul_inv_cancel₀ h2

theorem rule73_real : rule73.Holds .real :=
  powOverTrigSq_holds Interp.real (fun u => Real.sin_sq_add_cos_sq u) (fun u => Real.cos_two_mul u)

theorem rule73_complex : rule73.Holds .complex :=
  powOverTrigSq_holds Interp.complex (fun u => Complex.sin_sq_add_cos_sq u)
    (fun u => Complex.cos_two_mul u)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.7.9 #53: rewriting as another integral. -/
theorem r479c53_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" rule53.conditions
      rule53.body rule53.result
      rule53.integrals := by
  intro env hcs t hF
  simp [rule53, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "p" = p, env "q" = q, env "u" = u, env "v" = v_, env "w" = w at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  have he1 := hcs
  subst he1
  have hb10 := K.ne_zero _ _ hb1
  have hb20 := K.ne_zero _ _ hb2
  have hd1 : P.powDefined (I.sin w) (p + q) := by
    have h := hb1
    exact (PowerAlg.combo K al (1) (1) (0) (p + q) h hb2 (by push_cast; ring)).1
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hb1w := al.ne_zero _ _ hb1
  have hb2w := al.ne_zero _ _ hb2
  have hp1 : P.pow (I.sin w) (p + q) = P.pow (I.sin w) p * P.pow (I.sin w) q := by
    have h := (PowerAlg.combo K al (1) (1) (0) (p + q) hb1 hb2 (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1]
  clear h1 hp1
  generalize P.pow (I.sin w) (p + q) = W1 at *
  generalize P.pow (I.sin w) p = W2 at *
  generalize P.pow (I.sin w) q = W3 at *
  have hsc3 := fc.sq w
  generalize I.sin w = sn1 at *
  generalize I.cos w = cs1 at *
  field_simp

theorem rule53_fractional_real : rule53.HoldsF .real :=
  r479c53_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real

theorem rule53_fractional_complex : rule53.HoldsF .complex :=
  r479c53_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex PowerAlg.complex

omit [CharZero 𝕜] in
/-- 4.7.9 #54: rewriting as another integral. -/
theorem r479c54_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" rule54.conditions
      rule54.body rule54.result
      rule54.integrals := by
  intro env hcs t hF
  simp [rule54, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "p" = p, env "q" = q, env "u" = u, env "v" = v_, env "w" = w at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  have he1 := hcs
  subst he1
  have hb10 := K.ne_zero _ _ hb1
  have hb20 := K.ne_zero _ _ hb2
  have hd1 : P.powDefined (I.cos w) (p + q) := by
    have h := hb1
    exact (PowerAlg.combo K al (1) (1) (0) (p + q) h hb2 (by push_cast; ring)).1
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hb1w := al.ne_zero _ _ hb1
  have hb2w := al.ne_zero _ _ hb2
  have hp1 : P.pow (I.cos w) (p + q) = P.pow (I.cos w) p * P.pow (I.cos w) q := by
    have h := (PowerAlg.combo K al (1) (1) (0) (p + q) hb1 hb2 (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1]
  clear h1 hp1
  generalize P.pow (I.cos w) (p + q) = W1 at *
  generalize P.pow (I.cos w) p = W2 at *
  generalize P.pow (I.cos w) q = W3 at *
  have hsc3 := fc.sq w
  generalize I.sin w = sn1 at *
  generalize I.cos w = cs1 at *
  field_simp

theorem rule54_fractional_real : rule54.HoldsF .real :=
  r479c54_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real

theorem rule54_fractional_complex : rule54.HoldsF .complex :=
  r479c54_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex PowerAlg.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule70_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule70.conditions rule70.body rule70.result rule70.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp [rule70, Doms, Dom, val, withHoles, Expr.closed] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
      env "m" = m, env "n" = n at *
  have e1 : a + b * I.sin (2 * c + 2 * d * x) * 2⁻¹ = a + b * I.sin (c + d * x) * I.cos
      (c + d * x) := by
    rw [show 2 * c + 2 * d * x = 2 * (c + d * x) by ring, L.fn.sin_two]; ring
  rw [e1]
  tauto

theorem rule70_fractional_real : rule70.HoldsF .real := rule70_linear Laws.real

theorem rule70_fractional_complex : rule70.HoldsF .complex := rule70_linear Laws.complex

end

end OSR.Rubi.S4_7_9
