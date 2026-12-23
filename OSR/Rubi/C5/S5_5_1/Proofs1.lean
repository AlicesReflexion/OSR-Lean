module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import OSR.Calculus
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C5.S5_5.Lemmas
public import OSR.Rubi.C5.S5_5_1.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.General
public import OSR.Toolkit.InverseTrigonometric
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RealRule
public import OSR.Toolkit.ReciprocalSubstitution
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 5.5.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_5_1

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- If `(c x)⁻¹` stays in `[-1, 1]` near `t`, then it is inside `(-1, 1)` there. -/
theorem inv_strict {c t : ℝ} (hw : ∀ᶠ x in 𝓝 t, c * x ≠ 0)
    (h : ∀ᶠ x in 𝓝 t, -1 ≤ (c * x)⁻¹ ∧ (c * x)⁻¹ ≤ 1) :
    ∀ᶠ x in 𝓝 t, 1 < (c * x) ^ 2 := by
  have h1 : ∀ᶠ x in 𝓝 t, 1 ≤ (c * x) ^ 2 := by
    filter_upwards [hw, h] with x h0 h
    have h2 : (c * x)⁻¹ ^ 2 ≤ 1 := by nlinarith [h.1, h.2]
    have h3 : 0 < (c * x) ^ 2 := by positivity
    have h4 : (c * x)⁻¹ ^ 2 * (c * x) ^ 2 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ h0, one_pow]
    nlinarith
  have hc : c ≠ 0 := left_ne_zero_of_mul hw.self_of_nhds
  filter_upwards [h1.eventually_nhds, hw] with y hy h0
  refine lt_of_le_of_ne hy.self_of_nhds fun he => ?_
  have hm : IsLocalMin (fun x => (c * x) ^ 2) y := by
    filter_upwards [hy] with x hx
    rw [← he]
    exact hx
  have hd : HasDerivAt (fun x => (c * x) ^ 2) (2 * (c * y) * c) y := by
    simpa using ((hasDerivAt_id' y).const_mul c).fun_pow 2
  exact mul_ne_zero (mul_ne_zero two_ne_zero h0) hc (hm.hasDerivAt_eq_zero hd)

theorem arc_inv_d {c t : ℝ} (h0 : c * t ≠ 0) (h : 1 < (c * t) ^ 2) :
    HasDerivAt (fun v => Real.arcsin (c * v)⁻¹)
      (-((c * t ^ 2)⁻¹ * (√(1 + -(c ^ 2 * t ^ 2)⁻¹))⁻¹)) t ∧
    HasDerivAt (fun v => Real.arccos (c * v)⁻¹)
      ((c * t ^ 2)⁻¹ * (√(1 + -(c ^ 2 * t ^ 2)⁻¹))⁻¹) t := by
  have hi : HasDerivAt (fun v => (c * v)⁻¹) (-c / (c * t) ^ 2) t := by
    simpa using ((hasDerivAt_id' t).const_mul c).fun_inv h0
  have h3 : (c * t)⁻¹ ^ 2 < 1 := by
    rw [inv_pow]
    exact inv_lt_one_of_one_lt₀ h
  have n1 : (c * t)⁻¹ ≠ -1 := fun e => by norm_num [e] at h3
  have n2 : (c * t)⁻¹ ≠ 1 := fun e => by norm_num [e] at h3
  have e : 1 - (c * t)⁻¹ ^ 2 = 1 + -(c ^ 2 * t ^ 2)⁻¹ := by
    rw [inv_pow, mul_pow]
    ring
  have c0 : c ≠ 0 := left_ne_zero_of_mul h0
  have t0 : t ≠ 0 := right_ne_zero_of_mul h0
  have a1 := (Real.hasDerivAt_arcsin n1 n2).comp t hi
  have a2 := (Real.hasDerivAt_arccos n1 n2).comp t hi
  rw [e] at a1 a2
  constructor
  · refine a1.congr_deriv ?_
    generalize √(1 + -(c ^ 2 * t ^ 2)⁻¹) = R
    field_simp
  · refine a2.congr_deriv ?_
    generalize √(1 + -(c ^ 2 * t ^ 2)⁻¹) = R
    field_simp

/-- 5.5.1 #1: integration by parts for `arccos (1/(c x))`. -/
theorem rule1_fractional_real : rule1.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule1.conditions
    rule1.body rule1.result
      rule1.integrals
  intro env hcs t hF
  simp [rule1, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "c" = c at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_powDefined_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff, Toolkit.real_arccos_eq, S5_5.acosD_r] at *
  obtain ⟨h1, h2⟩ := hF
  have hw : ∀ᶠ x in 𝓝 t, c * x ≠ 0 :=
    h1.mono fun x h => Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h
  have c0 : c ≠ 0 := left_ne_zero_of_mul hw.self_of_nhds
  have hx : ∀ᶠ x in 𝓝 t, x ≠ 0 := hw.mono fun x h => right_ne_zero_of_mul h
  have hs := inv_strict hw h2
  have hq : ∀ᶠ x in 𝓝 t, 0 < 1 + -(c ^ 2 * x ^ 2)⁻¹ := by
    filter_upwards [hs] with x h
    rw [← mul_pow]
    linarith [inv_lt_one_of_one_lt₀ h]
  have hcx : ∀ᶠ x in 𝓝 t, ¬c ^ 2 = 0 ∧ ¬x ^ 2 = 0 ∨ (0 < c ^ 2 * x ^ 2 ∨
      c ^ 2 * x ^ 2 ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k) :=
    hx.mono fun x h => Or.inl ⟨pow_ne_zero 2 c0, pow_ne_zero 2 h⟩
  have t0 := hx.self_of_nhds
  have r0 := (Real.sqrt_pos.2 hq.self_of_nhds).ne'
  have dA := arc_inv_d hw.self_of_nhds hs.self_of_nhds
  refine ⟨⟨⟨hcx, hq.mono fun x h => h.le⟩, ?_⟩, fun Φ i => ⟨⟨⟨h1, h2⟩, Or.inl c0⟩, ?_⟩⟩
  · filter_upwards [hx, hq] with x h h'
    exact Or.inl ⟨h, (Real.sqrt_pos.2 h').ne'⟩
  refine (((hasDerivAt_id' t).fun_mul dA.2).fun_add ((i.const_mul c⁻¹).fun_neg)).congr_deriv ?_
  generalize √(1 + -(c ^ 2 * t ^ 2)⁻¹) = R at *
  field_simp
  ring

/-- 5.5.1 #2: integration by parts for `arcsin (1/(c x))`. -/
theorem rule2_fractional_real : rule2.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule2.conditions
    rule2.body rule2.result
      rule2.integrals
  intro env hcs t hF
  simp [rule2, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "c" = c at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_powDefined_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff, Toolkit.real_arcsin_eq, S5_5.asinD_r] at *
  obtain ⟨h1, h2⟩ := hF
  have hw : ∀ᶠ x in 𝓝 t, c * x ≠ 0 :=
    h1.mono fun x h => Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h
  have c0 : c ≠ 0 := left_ne_zero_of_mul hw.self_of_nhds
  have hx : ∀ᶠ x in 𝓝 t, x ≠ 0 := hw.mono fun x h => right_ne_zero_of_mul h
  have hs := inv_strict hw h2
  have hq : ∀ᶠ x in 𝓝 t, 0 < 1 + -(c ^ 2 * x ^ 2)⁻¹ := by
    filter_upwards [hs] with x h
    rw [← mul_pow]
    linarith [inv_lt_one_of_one_lt₀ h]
  have hcx : ∀ᶠ x in 𝓝 t, ¬c ^ 2 = 0 ∧ ¬x ^ 2 = 0 ∨ (0 < c ^ 2 * x ^ 2 ∨
      c ^ 2 * x ^ 2 ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k) :=
    hx.mono fun x h => Or.inl ⟨pow_ne_zero 2 c0, pow_ne_zero 2 h⟩
  have t0 := hx.self_of_nhds
  have r0 := (Real.sqrt_pos.2 hq.self_of_nhds).ne'
  have dA := arc_inv_d hw.self_of_nhds hs.self_of_nhds
  refine ⟨⟨⟨hcx, hq.mono fun x h => h.le⟩, ?_⟩, fun Φ i => ⟨⟨⟨h1, h2⟩, Or.inl c0⟩, ?_⟩⟩
  · filter_upwards [hx, hq] with x h h'
    exact Or.inl ⟨h, (Real.sqrt_pos.2 h').ne'⟩
  refine (((hasDerivAt_id' t).fun_mul dA.1).fun_add ((i.const_mul c⁻¹))).congr_deriv ?_
  generalize √(1 + -(c ^ 2 * t ^ 2)⁻¹) = R at *
  field_simp
  ring

/-- 5.5.1 #7: integration by parts for `(d x)^m (a + b arccos (1/(c x)))`. -/
theorem rule7_fractional_real : rule7.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule7.conditions
    rule7.body rule7.result
      rule7.integrals
  intro env hcs t hF
  simp [rule7, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff, Toolkit.real_arccos_eq, S5_5.acosD_r] at *
  obtain ⟨h0, h1, h2⟩ := hF
  have hw : ∀ᶠ x in 𝓝 t, c * x ≠ 0 :=
    h1.mono fun x h => Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h
  have c0 : c ≠ 0 := left_ne_zero_of_mul hw.self_of_nhds
  have hx : ∀ᶠ x in 𝓝 t, x ≠ 0 := hw.mono fun x h => right_ne_zero_of_mul h
  have hs := inv_strict hw h2
  have hq : ∀ᶠ x in 𝓝 t, 0 < 1 + -(c ^ 2 * x ^ 2)⁻¹ := by
    filter_upwards [hs] with x h
    rw [← mul_pow]
    linarith [inv_lt_one_of_one_lt₀ h]
  have hcx : ∀ᶠ x in 𝓝 t, ¬c ^ 2 = 0 ∧ ¬x ^ 2 = 0 ∨ (0 < c ^ 2 * x ^ 2 ∨
      c ^ 2 * x ^ 2 ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k) :=
    hx.mono fun x h => Or.inl ⟨pow_ne_zero 2 c0, pow_ne_zero 2 h⟩
  have t0 := hx.self_of_nhds
  have r0 := (Real.sqrt_pos.2 hq.self_of_nhds).ne'
  have dA := arc_inv_d hw.self_of_nhds hs.self_of_nhds
  have hd : ∀ᶠ x in 𝓝 t, d * x ≠ 0 := h0.mono fun x h => K.ne_zero _ _ h
  have dt := hd.self_of_nhds
  have d0 : d ≠ 0 := left_ne_zero_of_mul dt
  have m1 : m + 1 ≠ 0 := fun h => hcs (by linarith)
  have h0' : ∀ᶠ x in 𝓝 t, PowerExt.real.powDefined (d * x) (m + 1) :=
    h0.mono fun x h => K.defined_add_one h
  refine ⟨⟨h0.mono fun x h => K.defined_add_neg_one h, ⟨hcx, hq.mono fun x h => h.le⟩,
    hq.mono fun x h => Or.inl (Real.sqrt_pos.2 h).ne'⟩,
    fun Φ i => ⟨⟨⟨⟨h0', h1, h2⟩, Or.inl ⟨d0, m1⟩⟩, Or.inl ⟨c0, m1⟩⟩, ?_⟩⟩
  have e1 := K.hasDerivAt_comp' (f := fun v => d * v) h0'.self_of_nhds
    ((hasDerivAt_id' t).const_mul d)
  have e2 := K.pow_add_one m dt
  have e3 := K.pow_add_neg_one m dt
  simp only [Toolkit.real_pow_eq] at e1 e2 e3
  refine (((e1.fun_mul ((dA.2.const_mul b).const_add a)).mul_const _).fun_add
    ((i.const_mul _).fun_neg)).congr_deriv ?_
  rw [e2, e3]
  generalize (d * t) ^ m = W
  generalize √(1 + -(c ^ 2 * t ^ 2)⁻¹) = R at *
  generalize Real.arccos (c * t)⁻¹ = X
  field_simp
  ring

/-- 5.5.1 #8: integration by parts for `(d x)^m (a + b arcsin (1/(c x)))`. -/
theorem rule8_fractional_real : rule8.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule8.conditions
    rule8.body rule8.result
      rule8.integrals
  intro env hcs t hF
  simp [rule8, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff, Toolkit.real_arcsin_eq, S5_5.asinD_r] at *
  obtain ⟨h0, h1, h2⟩ := hF
  have hw : ∀ᶠ x in 𝓝 t, c * x ≠ 0 :=
    h1.mono fun x h => Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h
  have c0 : c ≠ 0 := left_ne_zero_of_mul hw.self_of_nhds
  have hx : ∀ᶠ x in 𝓝 t, x ≠ 0 := hw.mono fun x h => right_ne_zero_of_mul h
  have hs := inv_strict hw h2
  have hq : ∀ᶠ x in 𝓝 t, 0 < 1 + -(c ^ 2 * x ^ 2)⁻¹ := by
    filter_upwards [hs] with x h
    rw [← mul_pow]
    linarith [inv_lt_one_of_one_lt₀ h]
  have hcx : ∀ᶠ x in 𝓝 t, ¬c ^ 2 = 0 ∧ ¬x ^ 2 = 0 ∨ (0 < c ^ 2 * x ^ 2 ∨
      c ^ 2 * x ^ 2 ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k) :=
    hx.mono fun x h => Or.inl ⟨pow_ne_zero 2 c0, pow_ne_zero 2 h⟩
  have t0 := hx.self_of_nhds
  have r0 := (Real.sqrt_pos.2 hq.self_of_nhds).ne'
  have dA := arc_inv_d hw.self_of_nhds hs.self_of_nhds
  have hd : ∀ᶠ x in 𝓝 t, d * x ≠ 0 := h0.mono fun x h => K.ne_zero _ _ h
  have dt := hd.self_of_nhds
  have d0 : d ≠ 0 := left_ne_zero_of_mul dt
  have m1 : m + 1 ≠ 0 := fun h => hcs (by linarith)
  have h0' : ∀ᶠ x in 𝓝 t, PowerExt.real.powDefined (d * x) (m + 1) :=
    h0.mono fun x h => K.defined_add_one h
  refine ⟨⟨h0.mono fun x h => K.defined_add_neg_one h, ⟨hcx, hq.mono fun x h => h.le⟩,
    hq.mono fun x h => Or.inl (Real.sqrt_pos.2 h).ne'⟩,
    fun Φ i => ⟨⟨⟨⟨h0', h1, h2⟩, Or.inl ⟨d0, m1⟩⟩, Or.inl ⟨c0, m1⟩⟩, ?_⟩⟩
  have e1 := K.hasDerivAt_comp' (f := fun v => d * v) h0'.self_of_nhds
    ((hasDerivAt_id' t).const_mul d)
  have e2 := K.pow_add_one m dt
  have e3 := K.pow_add_neg_one m dt
  simp only [Toolkit.real_pow_eq] at e1 e2 e3
  refine (((e1.fun_mul ((dA.1.const_mul b).const_add a)).mul_const _).fun_add
    ((i.const_mul _))).congr_deriv ?_
  rw [e2, e3]
  generalize (d * t) ^ m = W
  generalize √(1 + -(c ^ 2 * t ^ 2)⁻¹) = R at *
  generalize Real.arcsin (c * t)⁻¹ = X
  field_simp
  ring

end

/-! Rules whose substitution is `y = 1/x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule5_substF {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (K : PowerCalc I P) (A : PowerAlg I P) (R : PowerReciprocal P) :
    AntiderivSubstHoldsF I P rule5.x rule5.conditions rule5.body rule5.result
      rule5.integrals rule5.substs :=
  antiderivSubstHoldsF_reciprocal K (.inr rfl)
    fun env hc v hd => have hv := K.ne_zero_of_inv (by decide) hd; ⟨hv, .mul_left (.app2 _ (.var
    rfl) (.app2 _ (.var rfl) (.app1 _ (.inv_mul K)))) (.inv_one K hv)⟩

theorem rule5_fractional_real : CRule.HoldsF rule5 .real :=
  rule5_substF PowerCalc.real PowerAlg.real PowerReciprocal.real

theorem rule5_fractional_complex : CRule.HoldsF rule5 .complex :=
  rule5_substF PowerCalc.complex PowerAlg.complex PowerReciprocal.complex

theorem rule6_substF {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (K : PowerCalc I P) (A : PowerAlg I P) (R : PowerReciprocal P) :
    AntiderivSubstHoldsF I P rule6.x rule6.conditions rule6.body rule6.result
      rule6.integrals rule6.substs :=
  antiderivSubstHoldsF_reciprocal K (.inr rfl)
    fun env hc v hd => have hv := K.ne_zero_of_inv (by decide) hd; ⟨hv, .mul_left (.app2 _ (.var
    rfl) (.app2 _ (.var rfl) (.app1 _ (.inv_mul K)))) (.inv_one K hv)⟩

theorem rule6_fractional_real : CRule.HoldsF rule6 .real :=
  rule6_substF PowerCalc.real PowerAlg.real PowerReciprocal.real

theorem rule6_fractional_complex : CRule.HoldsF rule6 .complex :=
  rule6_substF PowerCalc.complex PowerAlg.complex PowerReciprocal.complex

end

/-! Substitutions with a factor that is constant over ℝ -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule19_fractional_real : CRule.HoldsF rule19 .real :=
  antiderivSubstHoldsF_sign (by decide) fun env H₀ => by
    have hc : env "c" ≠ 0 := value_ne_zero (e := .var "c") (H₀ _ (List.mem_of_getElem? (i := 8)
      rfl))
    have hp₁ : ∃ k : ℤ, env "p" + 2⁻¹ = k := by
      simpa [evalF, RealRule.pow_eq, Real.rpow_neg_one] using RealRule.int (H₀ _
        (List.mem_of_getElem? (i := 3) rfl))
    refine ⟨-1, fun v => v⁻¹, fun v hF => ?_⟩
    dsimp only [rule19] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_nat, RealRule.def_quarter, RealRule.def_root,
      RealRule.def_funs, RealRule.def_ratios, RealRule.def_pow, evalF, RealRule.casts,
      RealRule.pow_eq, RealRule.evals, RealRule.eval_ratios, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have hF₀ := hF.self_of_nhds
    obtain ⟨k₁, ⟨hcv, w⟩, k⟩ := hF₀
    have hv : v ≠ 0 := right_ne_zero_of_mul hcv
    have hp := RealRule.half_not_int hp₁
    have hU := RealRule.pos_of_not_int hp k₁
    have hv' := abs_pos.2 hv
    have eU : env "d" + env "e" * v ^ 2 = v ^ 2 * (env "e" + env "d" * (v ^ 2)⁻¹) := by
      field_simp
      ring
    have hB : 0 < env "e" + env "d" * (v ^ 2)⁻¹ := by
      rw [eU] at hU
      exact (mul_pos_iff_of_pos_left (by positivity)).1 hU
    have hk : ∃ k : ℤ, 2 * (env "p" + 1) = k := by
      obtain ⟨j, hj⟩ := hp₁
      exact ⟨2 * j + 1, by push_cast; rw [← hj]; ring⟩
    have e₁ : (env "d" + env "e" * v ^ 2) ^ env "p" = (v ^ 2) ^ env "p" * (env "e" + env "d" * (v⁻¹)
      ^ 2) ^ env "p" := by
      rw [eU, Real.mul_rpow (by positivity) hB.le, inv_pow]
    have e₂ : (v⁻¹) ^ (2 * (env "p" + 1)) = ((v ^ 2) ^ env "p")⁻¹ * (v⁻¹ * |v|⁻¹) := by
      rw [RealRule.rpow_odd (inv_ne_zero hv) hk hp, inv_pow, Real.inv_rpow (by positivity), abs_inv]
    have e₃ : v⁻¹ * (env "c")⁻¹ = (env "c" * v)⁻¹ := by rw [mul_inv, mul_comm]
    have p₁ := Real.rpow_pos_of_pos (show 0 < v ^ 2 by positivity) (env "p")
    have hB' : 0 < env "e" + env "d" * (v⁻¹) ^ 2 := by rwa [inv_pow]
    rw [e₁, e₂, e₃]
    refine ⟨hv, hv, fun E hE hx => ?_, ⟨⟨.inl hB', ⟨hc, w⟩, k⟩, .inr ⟨inv_ne_zero hv, hk⟩, by
      positivity⟩, _,
      RealRule.hasStrictDerivAt_inv hv, by simp [hv], ?_⟩
    · rw [hx, Real.sqrt_sq_eq_abs]
      exact ⟨⟨sq_nonneg v, hv⟩, by ring⟩
    · generalize (v ^ 2) ^ env "p" = Q at *
      generalize (env "e" + env "d" * (v⁻¹) ^ 2) ^ env "p" = B
      generalize (env "a" + env "b" * Real.arccos (env "c" * v)⁻¹) ^ env "n" = T
      have a₁ := abs_mul_abs_self v
      generalize |v| = a at *
      field_simp
      linear_combination -(B * T) * a₁

theorem rule20_fractional_real : CRule.HoldsF rule20 .real :=
  antiderivSubstHoldsF_sign (by decide) fun env H₀ => by
    have hc : env "c" ≠ 0 := value_ne_zero (e := .var "c") (H₀ _ (List.mem_of_getElem? (i := 8)
      rfl))
    have hp₁ : ∃ k : ℤ, env "p" + 2⁻¹ = k := by
      simpa [evalF, RealRule.pow_eq, Real.rpow_neg_one] using RealRule.int (H₀ _
        (List.mem_of_getElem? (i := 3) rfl))
    refine ⟨-1, fun v => v⁻¹, fun v hF => ?_⟩
    dsimp only [rule20] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_nat, RealRule.def_quarter, RealRule.def_root,
      RealRule.def_funs, RealRule.def_ratios, RealRule.def_pow, evalF, RealRule.casts,
      RealRule.pow_eq, RealRule.evals, RealRule.eval_ratios, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have hF₀ := hF.self_of_nhds
    obtain ⟨k₁, ⟨hcv, w⟩, k⟩ := hF₀
    have hv : v ≠ 0 := right_ne_zero_of_mul hcv
    have hp := RealRule.half_not_int hp₁
    have hU := RealRule.pos_of_not_int hp k₁
    have hv' := abs_pos.2 hv
    have eU : env "d" + env "e" * v ^ 2 = v ^ 2 * (env "e" + env "d" * (v ^ 2)⁻¹) := by
      field_simp
      ring
    have hB : 0 < env "e" + env "d" * (v ^ 2)⁻¹ := by
      rw [eU] at hU
      exact (mul_pos_iff_of_pos_left (by positivity)).1 hU
    have hk : ∃ k : ℤ, 2 * (env "p" + 1) = k := by
      obtain ⟨j, hj⟩ := hp₁
      exact ⟨2 * j + 1, by push_cast; rw [← hj]; ring⟩
    have e₁ : (env "d" + env "e" * v ^ 2) ^ env "p" = (v ^ 2) ^ env "p" * (env "e" + env "d" * (v⁻¹)
      ^ 2) ^ env "p" := by
      rw [eU, Real.mul_rpow (by positivity) hB.le, inv_pow]
    have e₂ : (v⁻¹) ^ (2 * (env "p" + 1)) = ((v ^ 2) ^ env "p")⁻¹ * (v⁻¹ * |v|⁻¹) := by
      rw [RealRule.rpow_odd (inv_ne_zero hv) hk hp, inv_pow, Real.inv_rpow (by positivity), abs_inv]
    have e₃ : v⁻¹ * (env "c")⁻¹ = (env "c" * v)⁻¹ := by rw [mul_inv, mul_comm]
    have p₁ := Real.rpow_pos_of_pos (show 0 < v ^ 2 by positivity) (env "p")
    have hB' : 0 < env "e" + env "d" * (v⁻¹) ^ 2 := by rwa [inv_pow]
    rw [e₁, e₂, e₃]
    refine ⟨hv, hv, fun E hE hx => ?_, ⟨⟨.inl hB', ⟨hc, w⟩, k⟩, .inr ⟨inv_ne_zero hv, hk⟩, by
      positivity⟩, _,
      RealRule.hasStrictDerivAt_inv hv, by simp [hv], ?_⟩
    · rw [hx, Real.sqrt_sq_eq_abs]
      exact ⟨⟨sq_nonneg v, hv⟩, by ring⟩
    · generalize (v ^ 2) ^ env "p" = Q at *
      generalize (env "e" + env "d" * (v⁻¹) ^ 2) ^ env "p" = B
      generalize (env "a" + env "b" * Real.arcsin (env "c" * v)⁻¹) ^ env "n" = T
      have a₁ := abs_mul_abs_self v
      generalize |v| = a at *
      field_simp
      linear_combination -(B * T) * a₁

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule13_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule13.conditions rule13.body rule13.result rule13.integrals := by
  refine L.reduction_near (derivative% rule13) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule13, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7, H8⟩ := hF
  simp only [show (1 + -1 * 1 * (c ^ 2 * x ^ 2)⁻¹ : 𝕜) = 1 + -(c * x)⁻¹ ^ 2 from by ring]
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : 1 - (c * x)⁻¹ ^ 2 ≠ 0 := arccos_inv ic (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccos) (by ring)) hv.2.2) H5 (fun h => H7
          (by linear_combination h)) (by ring)
  have hn2 : (c * x) ^ 2 - 1 ≠ 0 := inv_sq_sub_ne (fun h => H7 (by linear_combination h)) hn1
      (by ring)
  have hn3 : c * x - 1 ≠ 0 := fun h => hn2 (by linear_combination (c * x + 1) * h)
  have hn4 : c * x - 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : c * x + 1 ≠ 0 := fun h => hn2 (by linear_combination (c * x - 1) * h)
  have hn6 : x ≠ 0 := fun h => H7 (by linear_combination c * h)
  have hn7 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x)⁻¹ ^ 2 = ((c * x - 1) * (c * x + 1)) / (c ^ 2
        * x ^ 2) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (hn4) (hn5)) (mul_ne_zero (pow_ne_zero _ H5) (pow_ne_zero _ hn6))
  have hn8 : x ^ 2 * I.root (1 + -(c * x)⁻¹ ^ 2) 2 ≠ 0 := by
    rw [show x ^ 2 * I.root (1 + -(c * x)⁻¹ ^ 2) 2 = I.root (1 + -(c * x)⁻¹ ^ 2) 2 * x ^ 2 by ring]
    exact mul_ne_zero ((L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _
        ((ic.arccos_iff _).1 H8))) hn7)) (pow_ne_zero _ hn6)
  have hn9 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn10 : e * (m + 1) ≠ 0 := by
    rw [show e * (m + 1) = e * (m + 1) by ring]
    exact mul_ne_zero (H2) (hn9)
  have hn11 : c * e * (m + 1) ≠ 0 := by
    rw [show c * e * (m + 1) = c * e * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H5) (H2)) (hn9)
  refine ⟨⟨hp1.1, ⟨(by rw [← mul_pow]; exact pow_ne_zero 2 H7),
      (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _
          ((ic.arccos_iff _).1 H8)))⟩, hn8⟩, ⟨⟨⟨⟨hp1.1, H7, H8⟩, hn10⟩, hn11⟩,
          fun _ => FnDeriv.arccos ic H8 hn1 rfl⟩, ?_⟩
  have hx1 : I.root (1 + -(c
      * x)⁻¹ ^ 2) 2 ≠ 0 := (L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ ((ic.arccos_iff _).1 H8))) hn7)
  have hn12 : m + 1 ≠ 0 := fun h => hn9 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize I.fn .arccos (c * x)⁻¹ = X2 at *
  generalize I.root (1 + -(c * x)⁻¹ ^ 2) 2 = X3 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule13_fractional_real : rule13.HoldsF .real := rule13_reduction Laws.real .real

theorem rule13_fractional_complex : rule13.HoldsF .complex := rule13_reduction Laws.complex .complex

theorem rule14_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule14.conditions rule14.body rule14.result rule14.integrals := by
  refine L.reduction_near (derivative% rule14) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule14, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7, H8⟩ := hF
  simp only [show (1 + -1 * 1 * (c ^ 2 * x ^ 2)⁻¹ : 𝕜) = 1 + -(c * x)⁻¹ ^ 2 from by ring]
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : 1 - (c * x)⁻¹ ^ 2 ≠ 0 := arcsin_inv ic (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arcsin) (by ring)) hv.2.2) H5 (fun h => H7
          (by linear_combination h)) (by ring)
  have hn2 : (c * x) ^ 2 - 1 ≠ 0 := inv_sq_sub_ne (fun h => H7 (by linear_combination h)) hn1
      (by ring)
  have hn3 : c * x - 1 ≠ 0 := fun h => hn2 (by linear_combination (c * x + 1) * h)
  have hn4 : c * x - 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : c * x + 1 ≠ 0 := fun h => hn2 (by linear_combination (c * x - 1) * h)
  have hn6 : x ≠ 0 := fun h => H7 (by linear_combination c * h)
  have hn7 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x)⁻¹ ^ 2 = ((c * x - 1) * (c * x + 1)) / (c ^ 2
        * x ^ 2) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (hn4) (hn5)) (mul_ne_zero (pow_ne_zero _ H5) (pow_ne_zero _ hn6))
  have hn8 : x ^ 2 * I.root (1 + -(c * x)⁻¹ ^ 2) 2 ≠ 0 := by
    rw [show x ^ 2 * I.root (1 + -(c * x)⁻¹ ^ 2) 2 = I.root (1 + -(c * x)⁻¹ ^ 2) 2 * x ^ 2 by ring]
    exact mul_ne_zero ((L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
        (ic.arcsin_root _ H8)) hn7)) (pow_ne_zero _ hn6)
  have hn9 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn10 : e * (m + 1) ≠ 0 := by
    rw [show e * (m + 1) = e * (m + 1) by ring]
    exact mul_ne_zero (H2) (hn9)
  have hn11 : c * e * (m + 1) ≠ 0 := by
    rw [show c * e * (m + 1) = c * e * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H5) (H2)) (hn9)
  refine ⟨⟨hp1.1, ⟨(by rw [← mul_pow]; exact pow_ne_zero 2 H7),
      (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _ H8))⟩, hn8⟩, ⟨⟨⟨⟨hp1.1, H7,
      H8⟩, hn10⟩, hn11⟩, fun _ => FnDeriv.arcsin ic H8 hn1 rfl⟩, ?_⟩
  have hx1 : I.root (1 + -(c
      * x)⁻¹ ^ 2) 2 ≠ 0 := (L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H8)) hn7)
  have hn12 : m + 1 ≠ 0 := fun h => hn9 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize I.fn .arcsin (c * x)⁻¹ = X2 at *
  generalize I.root (1 + -(c * x)⁻¹ ^ 2) 2 = X3 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule14_fractional_real : rule14.HoldsF .real := rule14_reduction Laws.real .real

theorem rule14_fractional_complex : rule14.HoldsF .complex := rule14_reduction Laws.complex .complex

end

end OSR.Rubi.S5_5_1
