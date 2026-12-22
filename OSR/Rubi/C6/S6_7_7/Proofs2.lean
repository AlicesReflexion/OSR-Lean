module

public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.LinearCombination
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.RecLin
public import OSR.Registry
public import OSR.Rubi.C6.S6_7_7.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionExponent
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S6_7_7

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

noncomputable def pole (s : String) : ℂ := if s = "d" then (Real.pi : ℂ)*Complex.I else 0

/-- Both source exponents are zero, while the evaluated residual still needs a defined tangent. -/
theorem rule32_counterexample_complex : ¬ rule32.Holds .complex := by
  apply not_antiderivRecHolds_integrand pole (0:ℂ)
  · norm_num [rule32,Cond.Holds, Defined, eval, Interp.complex,pole]
  · apply Eventually.of_forall
    intro w
    norm_num [rule32,Defined,eval,Interp.complex,pole]
  · refine ⟨rule32.integrals[0]!, by simp [rule32], ?_⟩
    norm_num [rule32,Defined,eval,Interp.complex,pole]
    convert Toolkit.complex_cosh_half_pi_mul_I using 2
    ring

end

section
open OSR OSR.Calculus Filter Topology

def noMovingZero : Cond :=
  .or (.ne (.var "n") (.int 0)) (.eq (.var "e") (.int 0))

def noConstantPole : Cond :=
  .or (.ne (.var "n") (.int 0)) (.ne (.app1 .cosh (.app2 .mul (.var "d") (.pow (.int 2) (.int (-1)))) ) (.int 0))

def rule32_nondegenerate : CRule := { rule32 with
  id := rule32.id ++ "_nondegenerate"
  conditions := rule32.conditions ++ [noMovingZero,noConstantPole] }

theorem rule32_nondegenerate_complex : rule32_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule32_nondegenerate.conditions rule32.body rule32.result rule32.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule32, Defined, eval, Interp.complex, hk_n] at h
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule32, Defined, eval, Interp.complex, hk_m] at h
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq _ _).1 hk_n
  have n2 : intValue? (2 * env "n") = some (2 * kn) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have hfg : env "f" = env "g" := by
    have h := hc (.eq (.app2 .add (.var "f") (.app2 .mul (.int (-1)) (.var "g"))) (.int 0)) (by simp [rule32_nondegenerate,rule32])
    simp [Cond.Holds, Defined, eval] at h; linear_combination h
  have hkm : env "m" = (km : ℂ) := (intValue?_eq _ _).1 hk_m
  have hmn : km = -kn := by
    have h := hc (.eq (.app2 .add (.var "m") (.var "n")) (.int 0)) (by simp [rule32_nondegenerate,rule32])
    simp [Cond.Holds, Defined, eval, hkm, hkn] at h
    have : ((km + kn : ℤ) : ℂ) = 0 := by push_cast; linear_combination h
    have : km + kn = 0 := by exact_mod_cast this
    omega
  have hv : ∀ w : ℂ, env "d" + env "e" * w = 2 * (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) := fun w => by ring
  have hc1 : ∀ w : ℂ, Complex.cosh (env "d" + env "e" * w) = 2 * Complex.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) ^ 2 - 1 := by
    intro w; rw [hv, Complex.cosh_two_mul]; linear_combination -Complex.cosh_sq_sub_sinh_sq (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)
  have hc2 : ∀ w : ℂ, Complex.cosh (env "d" + env "e" * w) = 2 * Complex.sinh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) ^ 2 + 1 := by
    intro w; rw [hv, Complex.cosh_two_mul]; linear_combination Complex.cosh_sq_sub_sinh_sq (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)
  have hs1 : ∀ w : ℂ, Complex.sinh (env "d" + env "e" * w) = 2 * Complex.sinh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) * Complex.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) := by
    intro w; rw [hv, Complex.sinh_two_mul]
  have hfac : ∀ w : ℂ, env "f" + env "g" * Complex.cosh (env "d" + env "e" * w) = 2 * env "g" * (Complex.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) * Complex.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)) := by
    intro w; rw [hfg, hc1]; ring
  have ga := hc _ (show noMovingZero ∈ rule32_nondegenerate.conditions by simp [rule32_nondegenerate])
  have gb := hc _ (show noConstantPole ∈ rule32_nondegenerate.conditions by simp [rule32_nondegenerate])
  norm_num [noMovingZero,noConstantPole,Cond.Holds,Defined,eval,Interp.complex,im1] at ga gb
  have poleFree (w:ℂ) (hm : km<0 → Complex.sinh (env "d"+env "e"*w)≠0)
      (hn : kn<0 → env "f"+env "g"*Complex.cosh (env "d"+env "e"*w)≠0) :
      Complex.cosh (env "d"*2⁻¹+env "e"*w*2⁻¹)≠0 := by
    intro hz
    rcases lt_trichotomy kn 0 with h | h | h
    · apply hn h
      rw [hfac, hz]; ring
    · have hzero : env "n"=0 := by simp [hkn,h]
      have hE := ga.resolve_left (by simp [hzero])
      have hC := gb.resolve_left (by simp [hzero])
      simp [hE] at hz
      exact hC (by simpa only [one_div] using hz)
    · apply hm (by omega)
      rw [hs1,hz]; ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule32, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    rcases hq : intValue? (env "c" * (env "a" + env "b" * w)) with _ | q <;>
      simp [rule32, Defined, eval, Interp.complex, im1, hk_n, hk_m, hq] at hw ⊢
    have hc0 := poleFree w hw.1.2 hw.2
    refine ⟨hw.1.1,hc0,?_⟩
    intro hk h0
    rw [Complex.tanh_eq_sinh_div_cosh, div_eq_zero_iff] at h0
    have hz := h0.resolve_right hc0
    apply hw.1.2 hk
    rw [hs1,hz]; ring
  · filter_upwards [hF] with w hw
    simp [rule32, Defined, eval, recEnv, Interp.complex, hk_n, hk_m] at hw ⊢
    intro hk hg
    rw [hfac, hg] at hw
    exact hw.2 (by omega) (by ring)
  · simp only [rule32, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    rcases hq : intValue? (env "c" * (env "a" + env "b" * t)) with _ | q <;>
    simp [rule32, Defined, eval, recEnv, Interp.complex, im1, hk_n, hk_m, hq] at ht hΦ ⊢
    refine (hΦ.const_mul _).congr_deriv ?_
    have hc0 := poleFree t ht.1.2 ht.2
    rw [hfac, hs1]
    subst hmn
    rw [Complex.tanh_eq_sinh_div_cosh]
    generalize Complex.sinh (env "d" * 2⁻¹ + env "e" * t * 2⁻¹) = s at *
    generalize Complex.cosh (env "d" * 2⁻¹ + env "e" * t * 2⁻¹) = c at *
    rcases eq_or_ne s 0 with hs | hs
    · subst hs
      rcases eq_or_ne kn 0 with h | h
      · subst h; simp
      · simp [zero_zpow _ (neg_ne_zero.2 h)]
    · simp only [mul_zpow, div_zpow, zpow_neg]
      field_simp

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule32_real : rule32.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule32.conditions rule32.body rule32.result rule32.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule32, Defined, eval, Interp.real, hk_n] at h
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule32, Defined, eval, Interp.real, hk_m] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq _ _).1 hk_n
  have n2 : intValue? (2 * env "n") = some (2 * kn) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have hfg : env "f" = env "g" := by
    have h := hc (.eq (.app2 .add (.var "f") (.app2 .mul (.int (-1)) (.var "g"))) (.int 0)) (by simp [rule32])
    simp [Cond.Holds, Defined, eval] at h; linear_combination h
  have hkm : env "m" = (km : ℝ) := (intValue?_eq _ _).1 hk_m
  have hmn : km = -kn := by
    have h := hc (.eq (.app2 .add (.var "m") (.var "n")) (.int 0)) (by simp [rule32])
    simp [Cond.Holds, Defined, eval, hkm, hkn] at h
    have : ((km + kn : ℤ) : ℝ) = 0 := by push_cast; linear_combination h
    have : km + kn = 0 := by exact_mod_cast this
    omega
  have hv : ∀ w : ℝ, env "d" + env "e" * w = 2 * (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) := fun w => by ring
  have hc1 : ∀ w : ℝ, Real.cosh (env "d" + env "e" * w) = 2 * Real.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) ^ 2 - 1 := by
    intro w; rw [hv, Real.cosh_two_mul]; linear_combination -Real.cosh_sq_sub_sinh_sq (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)
  have hc2 : ∀ w : ℝ, Real.cosh (env "d" + env "e" * w) = 2 * Real.sinh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) ^ 2 + 1 := by
    intro w; rw [hv, Real.cosh_two_mul]; linear_combination Real.cosh_sq_sub_sinh_sq (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)
  have hs1 : ∀ w : ℝ, Real.sinh (env "d" + env "e" * w) = 2 * Real.sinh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) * Real.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) := by
    intro w; rw [hv, Real.sinh_two_mul]
  have hfac : ∀ w : ℝ, env "f" + env "g" * Real.cosh (env "d" + env "e" * w) = 2 * env "g" * (Real.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) * Real.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)) := by
    intro w; rw [hfg, hc1]; ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule32, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    rcases hq : intValue? (env "c" * (env "a" + env "b" * w)) with _ | q <;>
    simp [rule32, Defined, eval, Interp.real, i2, im1, hk_n, n2, hk_m, hq] at hw ⊢
    rw [hfac] at hw
    refine ⟨hw.1.1, ?_⟩
    intro hk h0
    first
      | (exact (hw.2 (by omega)) (by rw [h0]; simp))
      | (exact (hw.2 (by omega)) (by rw [show (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) = 0 from h0]; simp))
      | (apply hw.2 (by omega); rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff] at h0
         rcases h0 with h0 | h0
         · rw [h0]; ring
         · rw [h0]; ring)
      | (apply hw.1.2 (by omega); rw [hs1]
         rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff] at h0
         rcases h0 with h0 | h0
         · rw [h0]; ring
         · rw [h0]; ring)
      | (apply hw.1.2 (by omega); rw [show (env "d" + env "e" * w) = 2 * (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) by ring, show (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) = 0 from (by
           rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff, Real.sinh_eq_zero] at h0
           rcases h0 with h0 | h0
           · exact h0
           · exact absurd h0 (Real.cosh_pos _).ne')]; ring)
      | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rule32, Defined, eval, recEnv, Interp.real, i2, im1, hk_n, n2, hk_m] at hw ⊢
    intro hk hg
    rw [hfac, hg] at hw
    first | exact hw.2 (by omega) (by ring) | (simp at hw; omega) | (trace_state; sorry)
  · simp only [rule32, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    rcases hq : intValue? (env "c" * (env "a" + env "b" * t)) with _ | q <;>
    simp [rule32, Defined, eval, recEnv, Interp.real, i2, im1, hk_n, n2, hk_m, hq] at ht hΦ ⊢
    refine (hΦ.const_mul _).congr_deriv ?_
    rw [hfac, hs1]
    subst hmn
    rw [Real.tanh_eq_sinh_div_cosh]
    have hc0 : Real.cosh (env "d" * 2⁻¹ + env "e" * t * 2⁻¹) ≠ 0 := (Real.cosh_pos _).ne'
    generalize Real.sinh (env "d" * 2⁻¹ + env "e" * t * 2⁻¹) = s at *
    generalize Real.cosh (env "d" * 2⁻¹ + env "e" * t * 2⁻¹) = c at *
    rcases eq_or_ne s 0 with hs | hs
    · subst hs
      rcases eq_or_ne kn 0 with h | h
      · subst h; simp
      · simp [zero_zpow _ (neg_ne_zero.2 h)]
    · simp only [mul_zpow, div_zpow, zpow_neg]
      field_simp

end

section
open OSR OSR.Calculus Filter Topology

theorem rule32_nondegenerate_real : rule32_nondegenerate.Holds .real := by
  intro env guards t source
  apply rule32_real env _ t source
  exact fun g hg => guards g (List.mem_append_left _ hg)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
attribute [-simp] _root_.OSR.FractionalPower.toInt?_ofNat _root_.OSR.FractionalPower.toInt?_neg_ofNat _root_.OSR.FractionalPower.toInt?_one _root_.OSR.FractionalPower.toInt?_neg_one _root_.OSR.FractionalPower.toInt?_zero _root_.OSR.TrinomialProofs.readNegOne _root_.OSR.TrinomialProofs.readTwo _root_.OSR.TrinomialProofs.readNegTwo
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi677r33_holds :
    AntiderivRecHolds Interp.real "x" rule35.conditions rule35.body rule35.result rule35.integrals := by
  intro env hc t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule35, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> filter_upwards [hF] with w hw <;> simp [rule35, Defined, eval, Toolkit.toInt_real_zero Interp.real, Toolkit.integrationRec129_ti1 Interp.real, Toolkit.toInt_real_two Interp.real, Toolkit.integrationRec129_ti3 Interp.real, Toolkit.integrationRec129_ti4 Interp.real, Toolkit.toInt_real_neg_one Interp.real, Toolkit.integrationRec129_tim2 Interp.real, Toolkit.integrationRec129_tim3 Interp.real, Toolkit.integrationRec129_tim4 Interp.real, Interp.real] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun w => by simp [rule35, Defined, eval, recEnv, Toolkit.toInt_real_zero Interp.real, Toolkit.integrationRec129_ti1 Interp.real, Toolkit.toInt_real_two Interp.real, Toolkit.integrationRec129_ti3 Interp.real, Toolkit.integrationRec129_ti4 Interp.real, Toolkit.toInt_real_neg_one Interp.real, Toolkit.integrationRec129_tim2 Interp.real, Toolkit.integrationRec129_tim3 Interp.real, Toolkit.integrationRec129_tim4 Interp.real, Interp.real]
  · simp only [rule35, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval Interp.real (recEnv env (rule35.integrals.map (·.1)) Φ "x" w) rule35.result) =
        fun w => eval Interp.real env (.app2 .mul (.int 2) (.var "i")) * Φ "I1" w + eval Interp.real env (.int 1) * Φ "I2" w := by
      funext w; simp [rule35, eval, recEnv, Toolkit.toInt_real_zero Interp.real, Toolkit.integrationRec129_ti1 Interp.real, Toolkit.toInt_real_two Interp.real, Toolkit.integrationRec129_ti3 Interp.real, Toolkit.integrationRec129_ti4 Interp.real, Toolkit.toInt_real_neg_one Interp.real, Toolkit.integrationRec129_tim2 Interp.real, Toolkit.integrationRec129_tim3 Interp.real, Toolkit.integrationRec129_tim4 Interp.real]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rule35, eval, Toolkit.toInt_real_zero Interp.real, Toolkit.integrationRec129_ti1 Interp.real, Toolkit.toInt_real_two Interp.real, Toolkit.integrationRec129_ti3 Interp.real, Toolkit.integrationRec129_ti4 Interp.real, Toolkit.toInt_real_neg_one Interp.real, Toolkit.integrationRec129_tim2 Interp.real, Toolkit.integrationRec129_tim3 Interp.real, Toolkit.integrationRec129_tim4 Interp.real, Interp.real, Fn.sec, Fn.csc, Fn.coth, Fn.sech, Fn.csch, Real.tanh_eq_sinh_div_cosh, Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos]
    first | ring1 | (field_simp; ring1) | (field_simp; done) | simp

theorem rule35_real : rule35.Holds .real := rubi677r33_holds

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem rule35_complex : rule35.Holds .complex := by
  change AntiderivRecHolds Interp.complex "x" rule35.conditions
    rule35.body rule35.result rule35.integrals
  intro env _ t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule35, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> filter_upwards [hF] with w hw <;>
      simp [rule35, Defined, Interp.complex] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun w => by simp [rule35, Defined]
  · simp only [rule35, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have heval : (fun w => eval Interp.complex
        (recEnv env (rule35.integrals.map (·.1)) Φ "x" w) rule35.result) =
        fun w => (2 * env "i") * Φ "I1" w + Φ "I2" w := by
      funext w
      simp [rule35, eval, recEnv]
    rw [heval]
    apply ((h1.const_mul _).add h2).congr_deriv
    simp [rule35, eval]
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 6.7.7 #33: splitting into two integrals. -/
theorem rubi677r33_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule35.conditions
      rule35.body rule35.result
      rule35.integrals := by
  intro env hcs t hF
  simp [rule35, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "i" = i at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨he1, he2, he3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb40 := K.ne_of_closed_neg_one hb4.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add h2).congr_deriv ?_
  clear hb1 hb2 hb3 hb4 h1 h2
  generalize P.pow F (c * (a + b * t)) = W1 at *
  have hsc1 := fc.hsq (d + e * t)
  generalize I.fn Op1.sinh (d + e * t) = sh1 at *
  generalize I.fn Op1.cosh (d + e * t) = ch1 at *
  generalize hz4 : f + g * ch1 = z4 at *
  field_simp
  subst hz4
  grind

theorem rule35_fractional_real : rule35.HoldsF .real :=
  rubi677r33_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule35_fractional_complex : rule35.HoldsF .complex :=
  rubi677r33_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 6.7.7 #30: a half-angle formula, with integer powers. -/
theorem rubi677r30_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule32.conditions
      rule32.body rule32.result
      rule32.integrals := by
  intro env hcs t hF
  simp [rule32, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, -, hb3⟩, -, hb2⟩ := hF
  obtain ⟨he1, ⟨k, hk⟩, -, he2⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  subst hk
  have hn : n = ((-k : ℤ) : 𝕜) := by push_cast; linear_combination he2
  subst hn
  have hs (x : 𝕜) : f + g * I.fn .cosh (d + e * x) = 2 * g * I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by
    have h1 := (fc.hdouble (d + e * x) (d * 2⁻¹ + e * x * 2⁻¹) (by field_simp)).1
    have h2 := fc.hsq (d * 2⁻¹ + e * x * 2⁻¹)
    rw [h1]
    linear_combination he1 - 2 * g * h2
  have hS (x : 𝕜) : I.fn .sinh (d + e * x) =
      2 * I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) * I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) :=
    (fc.hdouble (d + e * x) (d * 2⁻¹ + e * x * 2⁻¹) (by field_simp)).2
  simp only [hs, hS] at hb2 hb3 ⊢
  have hC (x : 𝕜) (h : P.powDefined (2 * g * I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) ^ 2)
    ((-k : ℤ) : 𝕜)) :
      g ≠ 0 ∧ I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) ≠ 0 := by
    have h0 := K.ne_zero _ _ h
    constructor <;> intro h1 <;> simp [h1] at h0
  have hT (x : 𝕜) (h : P.powDefined (2 * I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) *
      I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹)) k) : I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) ≠ 0 := by
    have h0 := K.ne_zero _ _ h
    intro h1
    simp [h1] at h0
  obtain ⟨hg, hC0⟩ := hC t hb2.self_of_nhds
  have hS0 := hT t hb3.self_of_nhds
  refine ⟨⟨hb1, hb2.mono fun x h => fc.tanh_of _ (hC x h).2, (hb2.and hb3).mono fun x h =>
    K.int_defined _ _ ?_⟩, fun Φ h1 => ⟨K.int_defined _ _ hg, ?_⟩⟩
  · rw [fc.tanh_eq]
    exact mul_ne_zero (hT x h.2) (inv_ne_zero (hC x h.1).2)
  refine (h1.const_mul _).congr_deriv ?_
  simp only [K.pow_int, fc.tanh_eq, mul_zpow, zpow_neg, inv_zpow]
  rw [← zpow_natCast, zpow_comm]
  field_simp
  simp only [zpow_natCast]
  field_simp

theorem rule32_fractional_real : rule32.HoldsF .real :=
  rubi677r30_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule32_fractional_complex : rule32.HoldsF .complex :=
  rubi677r30_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 6.7.7 #30: a half-angle formula, with integer powers. -/
theorem rubi677r30Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule32_nondegenerate.conditions
      rule32_nondegenerate.body rule32_nondegenerate.result
      rule32_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule32_nondegenerate, rule32, CondF, DefinedF, evalF,
    recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, -, hb3⟩, -, hb2⟩ := hF
  obtain ⟨he1, ⟨k, hk⟩, -, he2, -⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  subst hk
  have hn : n = ((-k : ℤ) : 𝕜) := by push_cast; linear_combination he2
  subst hn
  have hs (x : 𝕜) : f + g * I.fn .cosh (d + e * x) = 2 * g * I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by
    have h1 := (fc.hdouble (d + e * x) (d * 2⁻¹ + e * x * 2⁻¹) (by field_simp)).1
    have h2 := fc.hsq (d * 2⁻¹ + e * x * 2⁻¹)
    rw [h1]
    linear_combination he1 - 2 * g * h2
  have hS (x : 𝕜) : I.fn .sinh (d + e * x) =
      2 * I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) * I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) :=
    (fc.hdouble (d + e * x) (d * 2⁻¹ + e * x * 2⁻¹) (by field_simp)).2
  simp only [hs, hS] at hb2 hb3 ⊢
  have hC (x : 𝕜) (h : P.powDefined (2 * g * I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) ^ 2)
    ((-k : ℤ) : 𝕜)) :
      g ≠ 0 ∧ I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) ≠ 0 := by
    have h0 := K.ne_zero _ _ h
    constructor <;> intro h1 <;> simp [h1] at h0
  have hT (x : 𝕜) (h : P.powDefined (2 * I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) *
      I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹)) k) : I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) ≠ 0 := by
    have h0 := K.ne_zero _ _ h
    intro h1
    simp [h1] at h0
  obtain ⟨hg, hC0⟩ := hC t hb2.self_of_nhds
  have hS0 := hT t hb3.self_of_nhds
  refine ⟨⟨hb1, hb2.mono fun x h => fc.tanh_of _ (hC x h).2, (hb2.and hb3).mono fun x h =>
    K.int_defined _ _ ?_⟩, fun Φ h1 => ⟨K.int_defined _ _ hg, ?_⟩⟩
  · rw [fc.tanh_eq]
    exact mul_ne_zero (hT x h.2) (inv_ne_zero (hC x h.1).2)
  refine (h1.const_mul _).congr_deriv ?_
  simp only [K.pow_int, fc.tanh_eq, mul_zpow, zpow_neg, inv_zpow]
  rw [← zpow_natCast, zpow_comm]
  field_simp
  simp only [zpow_natCast]
  field_simp

theorem rule32_nondegenerate_fractional_real : rule32_nondegenerate.HoldsF .real :=
  rubi677r30Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule32_nondegenerate_fractional_complex : rule32_nondegenerate.HoldsF .complex :=
  rubi677r30Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 6.7.7 #32: splitting into two integrals. -/
theorem rubi677r32_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule34.conditions
      rule34.body rule34.result
      rule34.integrals := by
  intro env hcs t hF
  simp [rule34, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "i" = i at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, he2, he3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add h2).congr_deriv ?_
  clear hba hbb hbc hbd h1 h2
  generalize P.pow F (c * (a + b * t)) = W1 at *
  have hsc1 := fc.hsq (d + e * t)
  generalize I.fn Op1.sinh (d + e * t) = sh1 at *
  generalize I.fn Op1.cosh (d + e * t) = ch1 at *
  generalize hz4 : f + g * sh1 = z4 at *
  field_simp
  subst hz4
  grind

theorem rule34_fractional_complex : rule34.HoldsF .complex :=
  rubi677r32_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule39` where the denominators of the result are not zero. -/
def rule39_nondegenerate : CRule := {rule39 with
  id := rule39.id ++ "_nondegenerate"
  conditions := rule39.conditions ++ [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)]}

theorem rule39_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (K : ExpBase I P) :
    AntiderivRecHoldsF I P "x" rule39_nondegenerate.conditions rule39_nondegenerate.body
        rule39_nondegenerate.result rule39_nondegenerate.integrals := by
  refine L.reduction_exp (derivative% rule39_nondegenerate) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule39_nondegenerate, rule39, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, Smooth, ExpSmooth] at hc hF hN ⊢
  generalize env "f" = f, env "m" = m, env "F" = F, env "c" = c, env "a" = a, env "b" = b,
      env "d" = d, env "e" = e at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : b * c ≠ 0 := by
    rw [show b * c = b * c by ring]
    exact mul_ne_zero (H4) (H3)
  obtain ⟨hb1, hb1p⟩ := K.defined F (a * c) (b * c) 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.1.2) (Or.inl hn1)
  refine ⟨⟨⟨⟨hp1.1, H9⟩, L.cosh_defined _⟩, ⟨hp1.1, H9⟩, L.sinh_defined _⟩, ⟨⟨⟨⟨⟨⟨hp1.1,
      mul_ne_zero (H1) (H7)⟩, H9⟩, L.sinh_defined _⟩, mul_ne_zero (H1) (H7)⟩, hb1,
      mul_ne_zero (H1) (H7)⟩, fun h => absurd h (by decide), ⟨⟨⟨fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, fun _ => ⟨rfl, hb1, hb1p⟩⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, ?_⟩
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow F (c * (a + b * x)) = X2 at *
  generalize I.fn .sinh (d + e * x) = X3 at *
  generalize I.ln F = X4 at *
  generalize I.fn .cosh (d + e * x) = X5 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule39_nondegenerate_fractional_real : rule39_nondegenerate.HoldsF .real :=
    rule39_nondegenerate_reduction Laws.real (.real .none)

theorem rule39_nondegenerate_fractional_complex : rule39_nondegenerate.HoldsF .complex :=
    rule39_nondegenerate_reduction Laws.complex (.complex .none)

/-- `rule40` where the denominators of the result are not zero. -/
def rule40_nondegenerate : CRule := {rule40 with
  id := rule40.id ++ "_nondegenerate"
  conditions := rule40.conditions ++ [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)]}

theorem rule40_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (K : ExpBase I P) :
    AntiderivRecHoldsF I P "x" rule40_nondegenerate.conditions rule40_nondegenerate.body
        rule40_nondegenerate.result rule40_nondegenerate.integrals := by
  refine L.reduction_exp (derivative% rule40_nondegenerate) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule40_nondegenerate, rule40, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, Smooth, ExpSmooth] at hc hF hN ⊢
  generalize env "f" = f, env "m" = m, env "F" = F, env "c" = c, env "a" = a, env "b" = b,
      env "d" = d, env "e" = e at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : b * c ≠ 0 := by
    rw [show b * c = b * c by ring]
    exact mul_ne_zero (H4) (H3)
  obtain ⟨hb1, hb1p⟩ := K.defined F (a * c) (b * c) 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.1.2) (Or.inl hn1)
  refine ⟨⟨⟨⟨hp1.1, H9⟩, L.sinh_defined _⟩, ⟨hp1.1, H9⟩, L.cosh_defined _⟩, ⟨⟨⟨⟨⟨⟨hp1.1,
      mul_ne_zero (H1) (H7)⟩, H9⟩, L.cosh_defined _⟩, mul_ne_zero (H1) (H7)⟩, hb1,
      mul_ne_zero (H1) (H7)⟩, fun h => absurd h (by decide), ⟨⟨⟨fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, fun _ => ⟨rfl, hb1, hb1p⟩⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, ?_⟩
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow F (c * (a + b * x)) = X2 at *
  generalize I.fn .cosh (d + e * x) = X3 at *
  generalize I.ln F = X4 at *
  generalize I.fn .sinh (d + e * x) = X5 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule40_nondegenerate_fractional_real : rule40_nondegenerate.HoldsF .real :=
    rule40_nondegenerate_reduction Laws.real (.real .none)

theorem rule40_nondegenerate_fractional_complex : rule40_nondegenerate.HoldsF .complex :=
    rule40_nondegenerate_reduction Laws.complex (.complex .none)

end

end OSR.Rubi.S6_7_7

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S6_7_7

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule33_linear [CharZero 𝕜] (L : FunLaws I P) :
    AntiderivRecHoldsF I P "x" rule33.conditions rule33.body rule33.result rule33.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule33, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e,
      env "m" = m, env "f" = f, env "g" = g, env "n" = n at *
  obtain ⟨hf, ⟨k, rfl⟩, -, hn, -, -, -, -, -, hg, -⟩ := hc
  obtain ⟨⟨h1, -, h2⟩, -, h3⟩ := hF
  obtain rfl : n = ((-k : ℤ) : 𝕜) := by push_cast; linear_combination hn
  obtain rfl : f = -g := by linear_combination hf
  have hy : d + e * x = d * 2⁻¹ + e * x * 2⁻¹ + (d * 2⁻¹ + e * x * 2⁻¹) := by ring
  have hs2 := L.sinh_add (d * 2⁻¹ + e * x * 2⁻¹) (d * 2⁻¹ + e * x * 2⁻¹)
  have hc2 := L.cosh_add (d * 2⁻¹ + e * x * 2⁻¹) (d * 2⁻¹ + e * x * 2⁻¹)
  have h4 := L.fn.hsq (d * 2⁻¹ + e * x * 2⁻¹)
  rw [← hy] at hs2 hc2
  have hv := L.pow.ne_zero _ _ h2
  have hw := L.pow.ne_zero _ _ h3
  have hcoth := L.fn.coth_of (d * 2⁻¹ + e * x * 2⁻¹)
  rw [L.fn.coth_eq]
  generalize I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) = s at *
  generalize I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) = c' at *
  have e1 : -g + g * I.fn .cosh (d + e * x) = 2 * g * s ^ 2 := by
    rw [hc2]; linear_combination g * h4
  have e2 : I.fn .sinh (d + e * x) = 2 * s * c' := by rw [hs2]; ring
  rw [e1] at hw ⊢
  rw [e2] at hv ⊢
  have hs : s ≠ 0 := fun h => hv (by rw [h]; ring)
  have hc' : c' ≠ 0 := fun h => hv (by rw [h]; ring)
  have p1 := L.int_pow (e := (k : 𝕜)) k (mul_ne_zero hc' (inv_ne_zero hs)) rfl rfl
  have p2 := L.int_pow (e := ((-k : ℤ) : 𝕜)) (-k) hg rfl rfl
  have p3 := L.int_pow (e := (k : 𝕜)) k hv rfl rfl
  have p4 := L.int_pow (e := ((-k : ℤ) : 𝕜)) (-k) hw rfl rfl
  rw [p1.2, p2.2, p3.2, p4.2]
  refine ⟨⟨h1, hcoth hs, p1.1⟩, p2.1, ?_⟩
  have e3 : (2 * s * c') ^ k * (2 * g * s ^ 2) ^ (-k) = g ^ (-k) * (c' * s⁻¹) ^ k := by
    rw [zpow_neg, zpow_neg, ← inv_zpow, ← inv_zpow, ← mul_zpow, ← mul_zpow]
    congr 1
    field_simp
  linear_combination -P.pow F (c * (a + b * x)) * e3

theorem rule33_fractional_real : rule33.HoldsF .real := rule33_linear FunLaws.real

theorem rule33_fractional_complex : rule33.HoldsF .complex := rule33_linear FunLaws.complex

end

end OSR.Rubi.S6_7_7
