module

public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C5.S5_3_7.Stated
public import OSR.Rubi.C7.S7_3.Lemmas
public import OSR.Rubi.C7.S7_3_7.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.HyperbolicSine
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.InverseHyperbolicTangent
public import OSR.Toolkit.MiscellaneousHyperbolic
public import OSR.Toolkit.Provenance
public import OSR.Toolkit.Statements
public import OSRTest.Calculus
public import OSR.Rubi.C7.S7_3_7.RuleLemmas
public import OSR.Rubi.C5.S5_3_7.RuleLemmas

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_3_7

section
open OSR OSR.Calculus Filter Topology

/-- After writing tanh or coth as an exponential Toolkit.quotient, the exceptional
guard (c-d)²=1 cancels one factor in the derivative of artanh. -/
theorem derivative {s z c d : ℝ} (hs : s^2=1)
    (guard : (c-d)^2=1) (nonzero : Toolkit.lp37InverseHyper_E z+s ≠ 0)
    (lo : -1 < c+d*Toolkit.quotient s z) (hi : c+d*Toolkit.quotient s z < 1) :
    c-d + s*c*Toolkit.lp37InverseHyper_E z ≠ 0 ∧ HasDerivAt (fun v => Real.artanh (c+d*Toolkit.quotient s v))
      (-(c-d + s*c*Toolkit.lp37InverseHyper_E z)⁻¹) z := by
  have pe : 0 < Toolkit.lp37InverseHyper_E z := Real.exp_pos _
  have ok : 1 - (c+d*Toolkit.quotient s z)^2 ≠ 0 := by nlinarith
  have core : (1-(c+d*Toolkit.quotient s z)^2)*(Toolkit.lp37InverseHyper_E z+s)^2 =
      -4*d*s*Toolkit.lp37InverseHyper_E z*(c-d+s*c*Toolkit.lp37InverseHyper_E z) := by
    rw [Toolkit.quotient]
    field_simp [nonzero]
    grobner
  have denom : c-d+s*c*Toolkit.lp37InverseHyper_E z ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at core
    exact (mul_ne_zero ok (pow_ne_zero _ nonzero)) core
  have ed : HasDerivAt Toolkit.lp37InverseHyper_E (2 * Toolkit.lp37InverseHyper_E z) z := by
    refine ((Real.hasDerivAt_exp (2*z)).comp z ((hasDerivAt_id z).const_mul 2)).congr_deriv ?_
    dsimp [Toolkit.lp37InverseHyper_E]; ring
  have dq := (ed.sub_const s).div (ed.add_const s) nonzero
  have du := (dq.const_mul d).const_add c
  change HasDerivAt (fun v => c + d*Toolkit.quotient s v) _ z at du
  have outer := Toolkit.hasDerivAt_artanh_of_mem (x := c+d*Toolkit.quotient s z) lo hi
  have hd := outer.comp z du
  refine ⟨denom, ?_⟩
  change HasDerivAt (Real.artanh ∘ fun v => c+d*Toolkit.quotient s v) _ z
  apply hd.congr_deriv
  exact Toolkit.cancelExceptional nonzero ok denom core

end

section
attribute [local simp] _root_.OSR.Toolkit.tanh_one _root_.OSR.Toolkit.real_sinh_one_ne_zero _root_.OSR.Toolkit.sin_at _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.coth_one _root_.OSR.Toolkit.cot_at _root_.OSR.Toolkit.cos_at
open OSR OSR.Calculus Filter Topology

theorem cot_inv (z : ℝ) : Real.cot z = (Real.tan z)⁻¹ := by
  rw [Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,inv_div]

theorem tan_near (a : ℝ) {s : Set ℝ} (hs : s ∈ 𝓝 a) : ∀ᶠ w in 𝓝 (0:ℝ), Real.tan (Real.arctan a+w) ∈ s := by
  have c : ContinuousAt (fun w:ℝ => Real.tan (Real.arctan a+w)) 0 :=
    ContinuousAt.comp (g := Real.tan)
      (by simpa using Real.continuousAt_tan.2 (Real.cos_arctan_pos a).ne') (by fun_prop)
  exact c (by simpa [Real.tan_arctan] using hs)

/-- All parameters 1, except `a`. -/
noncomputable def weightedSample (a : ℝ) (s : String) : ℝ := if s="a" then a else 1

theorem weightedCotTanh_nonzero : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ S5_3_7.rule50.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) S5_3_7.rule50.body) ∧
    eval Interp.real (Function.update env "x" t) S5_3_7.rule50.body ≠ 0 := by
  refine ⟨weightedSample 1,0,?_,?_,?_⟩
  · norm_num [S5_3_7.rule50,Cond.Holds,Defined,eval,Interp.real,weightedSample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · filter_upwards [lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with w hw
    norm_num [S5_3_7.rule50,Cond.Holds,Defined,eval,Interp.real,weightedSample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
    have p : 0 < Real.tanh (1+w) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.2 (by linarith)) (Real.cosh_pos _)
    exact p.ne'
  · norm_num [S5_3_7.rule50,Cond.Holds,Defined,eval,Interp.real,weightedSample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]

theorem weightedCotTanh_nonempty : ∃ (env:String→ℝ) (t:ℝ), (∀ g ∈ S5_3_7.rule50.conditions, g.Holds Interp.real env) ∧
    ∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) S5_3_7.rule50.body :=
  let ⟨env,t,h,d,_⟩ := weightedCotTanh_nonzero
  ⟨env,t,h,d⟩

theorem weightedCotTanhNondeg_nonzero : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ Toolkit.weightedCotTanhNondeg.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) Toolkit.weightedCotTanhNondeg.body) ∧
    eval Interp.real (Function.update env "x" t) Toolkit.weightedCotTanhNondeg.body ≠ 0 :=
  let ⟨env,t,h,d,z⟩ := weightedCotTanh_nonzero
  ⟨env,t,fun g hg => h g (by simp [Toolkit.weightedCotTanhNondeg,Toolkit.lp41HyperRules_corrected,Toolkit.slopeGuard,S5_3_7.rule50] at hg ⊢; tauto),d,z⟩

theorem weightedCotTanhNondeg_nonempty : ∃ (env:String→ℝ) (t:ℝ), (∀ g ∈ Toolkit.weightedCotTanhNondeg.conditions, g.Holds Interp.real env) ∧
    ∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) Toolkit.weightedCotTanhNondeg.body :=
  let ⟨env,t,h,d,_⟩ := weightedCotTanhNondeg_nonzero
  ⟨env,t,h,d⟩

theorem weightedCotCoth_nonzero : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ S5_3_7.rule52.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) S5_3_7.rule52.body) ∧
    eval Interp.real (Function.update env "x" t) S5_3_7.rule52.body ≠ 0 := by
  refine ⟨weightedSample 1,0,?_,?_,?_⟩
  · norm_num [S5_3_7.rule52,Cond.Holds,Defined,eval,Interp.real,weightedSample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · filter_upwards [lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with w hw
    norm_num [S5_3_7.rule52,Cond.Holds,Defined,eval,Interp.real,weightedSample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
    have p : 0 < Real.tanh (1+w) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.2 (by linarith)) (Real.cosh_pos _)
    exact ⟨by linarith, by simp [Fn.coth, p.ne']⟩
  · norm_num [S5_3_7.rule52,Cond.Holds,Defined,eval,Interp.real,weightedSample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]

theorem weightedCotCoth_nonempty : ∃ (env:String→ℝ) (t:ℝ), (∀ g ∈ S5_3_7.rule52.conditions, g.Holds Interp.real env) ∧
    ∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) S5_3_7.rule52.body :=
  let ⟨env,t,h,d,_⟩ := weightedCotCoth_nonzero
  ⟨env,t,h,d⟩

theorem weightedCotCothNondeg_nonzero : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ Toolkit.weightedCotCothNondeg.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) Toolkit.weightedCotCothNondeg.body) ∧
    eval Interp.real (Function.update env "x" t) Toolkit.weightedCotCothNondeg.body ≠ 0 :=
  let ⟨env,t,h,d,z⟩ := weightedCotCoth_nonzero
  ⟨env,t,fun g hg => h g (by simp [Toolkit.weightedCotCothNondeg,Toolkit.lp41HyperRules_corrected,Toolkit.slopeGuard,S5_3_7.rule52] at hg ⊢; tauto),d,z⟩

theorem weightedCotCothNondeg_nonempty : ∃ (env:String→ℝ) (t:ℝ), (∀ g ∈ Toolkit.weightedCotCothNondeg.conditions, g.Holds Interp.real env) ∧
    ∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) Toolkit.weightedCotCothNondeg.body :=
  let ⟨env,t,h,d,_⟩ := weightedCotCothNondeg_nonzero
  ⟨env,t,h,d⟩

theorem weightedCothTan_nonzero : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ rule48.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) rule48.body) ∧
    eval Interp.real (Function.update env "x" t) rule48.body ≠ 0 := by
  refine ⟨weightedSample (Real.arctan 2),0,?_,?_,?_⟩
  · norm_num [rule48,Cond.Holds,Defined,eval,Interp.real,weightedSample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · filter_upwards [tan_near 2 (lt_mem_nhds (show (1:ℝ) < 2 by norm_num))] with w hw
    norm_num [rule48,Cond.Holds,Defined,eval,Interp.real,weightedSample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
    have p : 0 < Real.tan (Real.arctan 2+w) := by linarith
    rw [cot_inv]
    exact ⟨⟨fun z => p.ne' (by rw [Real.tan_eq_sin_div_cos,z,div_zero]), p.ne'⟩,
      by linarith [inv_pos.2 p], inv_lt_one_of_one_lt₀ hw⟩
  · norm_num [rule48,Cond.Holds,Defined,eval,Interp.real,weightedSample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]

theorem weightedCothTan_nonempty : ∃ (env:String→ℝ) (t:ℝ), (∀ g ∈ rule48.conditions, g.Holds Interp.real env) ∧
    ∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) rule48.body :=
  let ⟨env,t,h,d,_⟩ := weightedCothTan_nonzero
  ⟨env,t,h,d⟩

theorem weightedCothCot_nonzero : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ rule50.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) rule50.body) ∧
    eval Interp.real (Function.update env "x" t) rule50.body ≠ 0 := by
  refine ⟨weightedSample (Real.arctan (1/2)),0,?_,?_,?_⟩
  · norm_num [rule50,Cond.Holds,Defined,eval,Interp.real,weightedSample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · filter_upwards [tan_near (1/2) (Ioo_mem_nhds (show (0:ℝ) < 1/2 by norm_num) (show (1/2:ℝ) < 1 by norm_num))] with w hw
    norm_num [rule50,Cond.Holds,Defined,eval,Interp.real,weightedSample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
    rw [cot_inv]
    exact ⟨⟨fun z => hw.1.ne' (by rw [Real.tan_eq_sin_div_cos,z,zero_div]), inv_ne_zero hw.1.ne'⟩,
      by linarith [hw.1], hw.2⟩
  · norm_num [rule50,Cond.Holds,Defined,eval,Interp.real,weightedSample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]

theorem weightedCothCot_nonempty : ∃ (env:String→ℝ) (t:ℝ), (∀ g ∈ rule50.conditions, g.Holds Interp.real env) ∧
    ∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) rule50.body :=
  let ⟨env,t,h,d,_⟩ := weightedCothCot_nonzero
  ⟨env,t,h,d⟩

theorem cotTanh_nonempty : ∃ (env:String→ℝ) (t:ℝ), (∀ g ∈ S5_3_7.rule46.conditions, g.Holds Interp.real env) ∧
    ∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) S5_3_7.rule46.body := by
  refine ⟨weightedSample 1,0,?_,?_⟩
  · norm_num [S5_3_7.rule46,Cond.Holds,Defined,eval,Interp.real,weightedSample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · filter_upwards [lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with w hw
    norm_num [S5_3_7.rule46,Cond.Holds,Defined,eval,Interp.real,weightedSample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
    have p : 0 < Real.tanh (1+w) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.2 (by linarith)) (Real.cosh_pos _)
    exact p.ne'

theorem cotCoth_nonempty : ∃ (env:String→ℝ) (t:ℝ), (∀ g ∈ S5_3_7.rule48.conditions, g.Holds Interp.real env) ∧
    ∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) S5_3_7.rule48.body := by
  refine ⟨weightedSample 1,0,?_,?_⟩
  · norm_num [S5_3_7.rule48,Cond.Holds,Defined,eval,Interp.real,weightedSample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · filter_upwards [lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with w hw
    norm_num [S5_3_7.rule48,Cond.Holds,Defined,eval,Interp.real,weightedSample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
    have p : 0 < Real.tanh (1+w) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.2 (by linarith)) (Real.cosh_pos _)
    exact ⟨by linarith, by simp [Fn.coth, p.ne']⟩

theorem cothTan_nonempty : ∃ (env:String→ℝ) (t:ℝ), (∀ g ∈ rule44.conditions, g.Holds Interp.real env) ∧
    ∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) rule44.body := by
  refine ⟨Toolkit.lp41HyperSamples_sample (Real.arctan 2) 1,0,?_,?_⟩
  · norm_num [rule44,Toolkit.lp41HyperRules_corrected,Toolkit.slopeGuard,Cond.Holds,Defined,eval,Interp.real,Toolkit.lp41HyperSamples_sample]
  · apply Filter.Eventually.of_forall
    intro w
    norm_num [rule44,Toolkit.lp41HyperRules_corrected,Toolkit.slopeGuard,Cond.Holds,Defined,eval,Interp.real,Toolkit.lp41HyperSamples_sample]

theorem cothCot_nonempty : ∃ (env:String→ℝ) (t:ℝ), (∀ g ∈ rule46.conditions, g.Holds Interp.real env) ∧
    ∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) rule46.body := by
  refine ⟨Toolkit.lp41HyperSamples_sample (Real.arctan (1/2)) 1,0,?_,?_⟩
  · norm_num [rule46,Toolkit.lp41HyperRules_corrected,Toolkit.slopeGuard,Cond.Holds,Defined,eval,Interp.real,Toolkit.lp41HyperSamples_sample]
  · apply Filter.Eventually.of_forall
    intro w
    norm_num [rule46,Toolkit.lp41HyperRules_corrected,Toolkit.slopeGuard,Cond.Holds,Defined,eval,Interp.real,Toolkit.lp41HyperSamples_sample]

/-- The nonempty witnesses also have a nonzero integrand at the centre, including
the environments where the unguarded weighted output divides by zero. -/
theorem cotTanh_nonzero : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ S5_3_7.rule46.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) S5_3_7.rule46.body) ∧
    eval Interp.real (Function.update env "x" t) S5_3_7.rule46.body ≠ 0 := by
  refine ⟨weightedSample 1,0,?_,?_,?_⟩
  · norm_num [S5_3_7.rule46,Cond.Holds,Defined,eval,Interp.real,weightedSample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · filter_upwards [lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with w hw
    norm_num [S5_3_7.rule46,Cond.Holds,Defined,eval,Interp.real,weightedSample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
    have p : 0 < Real.tanh (1+w) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.2 (by linarith)) (Real.cosh_pos _)
    exact p.ne'
  · norm_num [S5_3_7.rule46,Cond.Holds,Defined,eval,Interp.real,weightedSample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]

theorem cotCoth_nonzero : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ S5_3_7.rule48.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) S5_3_7.rule48.body) ∧
    eval Interp.real (Function.update env "x" t) S5_3_7.rule48.body ≠ 0 := by
  refine ⟨weightedSample 1,0,?_,?_,?_⟩
  · norm_num [S5_3_7.rule48,Cond.Holds,Defined,eval,Interp.real,weightedSample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · filter_upwards [lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with w hw
    norm_num [S5_3_7.rule48,Cond.Holds,Defined,eval,Interp.real,weightedSample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
    have p : 0 < Real.tanh (1+w) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.2 (by linarith)) (Real.cosh_pos _)
    exact ⟨by linarith, by simp [Fn.coth, p.ne']⟩
  · norm_num [S5_3_7.rule48,Cond.Holds,Defined,eval,Interp.real,weightedSample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]

theorem cothTan_nonzero : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ rule44.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) rule44.body) ∧
    eval Interp.real (Function.update env "x" t) rule44.body ≠ 0 := by
  refine ⟨Toolkit.lp41HyperSamples_sample (Real.arctan 2) 1,0,?_,?_,?_⟩
  · norm_num [rule44,Toolkit.lp41HyperRules_corrected,Toolkit.slopeGuard,Cond.Holds,Defined,eval,Interp.real,Toolkit.lp41HyperSamples_sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · apply Filter.Eventually.of_forall
    intro w
    norm_num [rule44,Toolkit.lp41HyperRules_corrected,Toolkit.slopeGuard,Cond.Holds,Defined,eval,Interp.real,Toolkit.lp41HyperSamples_sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · norm_num [rule44,Toolkit.lp41HyperRules_corrected,Toolkit.slopeGuard,Cond.Holds,Defined,eval,Interp.real,Toolkit.lp41HyperSamples_sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]

theorem cothCot_nonzero : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ rule46.conditions, g.Holds Interp.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined Interp.real (Function.update env "x" w) rule46.body) ∧
    eval Interp.real (Function.update env "x" t) rule46.body ≠ 0 := by
  refine ⟨Toolkit.lp41HyperSamples_sample (Real.arctan (1/2)) 1,0,?_,?_,?_⟩
  · norm_num [rule46,Toolkit.lp41HyperRules_corrected,Toolkit.slopeGuard,Cond.Holds,Defined,eval,Interp.real,Toolkit.lp41HyperSamples_sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · apply Filter.Eventually.of_forall
    intro w
    norm_num [rule46,Toolkit.lp41HyperRules_corrected,Toolkit.slopeGuard,Cond.Holds,Defined,eval,Interp.real,Toolkit.lp41HyperSamples_sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]
  · norm_num [rule46,Toolkit.lp41HyperRules_corrected,Toolkit.slopeGuard,Cond.Holds,Defined,eval,Interp.real,Toolkit.lp41HyperSamples_sample,Real.arctan_eq_zero_iff,Real.artanh_eq_zero_iff]

end

end OSR.Rubi.S7_3_7
