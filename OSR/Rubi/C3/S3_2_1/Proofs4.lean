module

public import OSR.Rubi.C3.S3_2_1.Stated
public import OSR.Toolkit.LogarithmRatios
public import OSR.Toolkit.PowerWeight

@[expose] public section
noncomputable section

namespace OSR.Rubi.S3_2_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Rubi 4.17.3.0, 3.2.1 #16, by the substitution `y = (a + b x)/(c + d x)`. -/
theorem rule17_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivSubstHoldsF I P rule17.x rule17.conditions rule17.body rule17.result rule17.integrals
      rule17.substs := by
  have K := L.pow
  refine antiderivSubstHoldsF_deriv (x := "x") (N := "I1") (by decide) fun env hc => ?_
  replace hc := fun c h => (L.cond env c).1 (hc c h)
  simp [rule17, Dom, val, CondVal] at hc
  simp only [rule17, L.read]
  simp [Dom, val, Expr.closed]
  obtain ⟨hs, ⟨j, hn⟩, -, h0, ⟨k, hm⟩, hq, hb⟩ := hc
  have i1 : (k : 𝕜) + 1 = ((k + 1 : ℤ) : 𝕜) := by push_cast; rfl
  have i2 : (k : 𝕜) + 2 = ((k + 2 : ℤ) : 𝕜) := by push_cast; rfl
  simp only [int_ratio K hn hs, hm, i2]
  refine ⟨fun _ => (env "b" * env "c" + -(env "a" * env "d")) ^ (k + 1) * (env "g" * (env "b")⁻¹) ^ k,
    fun v => (env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹, fun v h1 hu hv hl hp => ?_⟩
  replace hu := K.ne_zero _ _ hu
  replace hv := K.ne_zero _ _ hv
  have hy := mul_ne_zero hu (inv_ne_zero hv)
  have hw := mul_ne_zero h0 (inv_ne_zero hv)
  rw [linear_multiple v hb hq] at h1 ⊢
  have hg := left_ne_zero_of_mul (K.ne_zero _ _ h1)
  refine ⟨hasDerivAt_const _ _, ⟨hv, rfl⟩, fun E hE _ => ?_, ?_, _, strict_ratio _ _ hv,
    mul_ne_zero h0 (inv_ne_zero (pow_ne_zero 2 hv)), ?_⟩
  · simp only [Off] at hE
    simp only [hE, hm, i1, K.pow_int, ne_eq, String.reduceEq, not_false_eq_true, and_true]
    exact ⟨K.int_defined _ _ h0, hb, K.int_defined _ _ hg⟩
  · rw [ratio_complement hv, K.pow_int]
    exact ⟨⟨K.int_defined _ _ hy, ⟨hn ▸ K.int_defined _ _ hy, hl⟩, hp⟩, K.int_defined _ _ hw, zpow_ne_zero _ hw⟩
  · rw [ratio_complement hv]
    simp only [K.pow_int]
    generalize P.pow (env "A" + _) (env "p") = T
    generalize env "b" * env "c" + -(env "a" * env "d") = D at h0 ⊢
    generalize env "c" + env "d" * v = V at hv ⊢
    simp only [mul_zpow, inv_zpow, zpow_add₀ h0, zpow_add₀ hv, zpow_ofNat]
    field_simp

/-- Rubi 4.17.3.0, 3.2.1 #18, by the substitution `y = (a + b x)/(c + d x)`. -/
theorem rule19_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivSubstHoldsF I P rule19.x rule19.conditions rule19.body rule19.result rule19.integrals
      rule19.substs := by
  have K := L.pow
  refine antiderivSubstHoldsF_deriv (x := "x") (N := "I1") (by decide) fun env hc => ?_
  replace hc := fun c h => (L.cond env c).1 (hc c h)
  simp [rule19, Dom, val, CondVal] at hc
  simp only [rule19, L.read]
  simp [Dom, val, Expr.closed]
  obtain ⟨hs, ⟨j, hn⟩, -, h0, ⟨k, hm⟩, hq, hd⟩ := hc
  have i1 : (k : 𝕜) + 1 = ((k + 1 : ℤ) : 𝕜) := by push_cast; rfl
  have i2 : (k : 𝕜) + 2 = ((k + 2 : ℤ) : 𝕜) := by push_cast; rfl
  simp only [int_ratio K hn hs, hm, i2]
  refine ⟨fun _ => (env "b" * env "c" + -(env "a" * env "d")) ^ (k + 1) * (env "g" * (env "d")⁻¹) ^ k,
    fun v => (env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹, fun v h1 hu hv hl hp => ?_⟩
  replace hu := K.ne_zero _ _ hu
  replace hv := K.ne_zero _ _ hv
  have hy := mul_ne_zero hu (inv_ne_zero hv)
  have hw := mul_ne_zero h0 (inv_ne_zero hv)
  rw [linear_multiple v hd hq] at h1 ⊢
  have hg := left_ne_zero_of_mul (K.ne_zero _ _ h1)
  refine ⟨hasDerivAt_const _ _, ⟨hv, rfl⟩, fun E hE _ => ?_, ?_, _, strict_ratio _ _ hv,
    mul_ne_zero h0 (inv_ne_zero (pow_ne_zero 2 hv)), ?_⟩
  · simp only [Off] at hE
    simp only [hE, hm, i1, K.pow_int, ne_eq, String.reduceEq, not_false_eq_true, and_true]
    exact ⟨K.int_defined _ _ h0, hd, K.int_defined _ _ hg⟩
  · rw [ratio_complement hv, K.pow_int]
    exact ⟨⟨⟨hn ▸ K.int_defined _ _ hy, hl⟩, hp⟩, K.int_defined _ _ hw, zpow_ne_zero _ hw⟩
  · rw [ratio_complement hv]
    simp only [K.pow_int]
    generalize P.pow (env "A" + _) (env "p") = T
    generalize env "b" * env "c" + -(env "a" * env "d") = D at h0 ⊢
    generalize env "c" + env "d" * v = V at hv ⊢
    simp only [mul_zpow, inv_zpow, zpow_add₀ h0, zpow_add₀ hv, zpow_ofNat]
    field_simp

/-- Rubi 4.17.3.0, 3.2.1 #19, by the substitution `y = (a + b x)/(c + d x)`. -/
theorem rule20_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivSubstHoldsF I P rule20.x rule20.conditions rule20.body rule20.result rule20.integrals
      rule20.substs := by
  have K := L.pow
  refine antiderivSubstHoldsF_deriv (x := "x") (N := "I1") (by decide) fun env hc => ?_
  replace hc := fun c h => (L.cond env c).1 (hc c h)
  simp [rule20, Dom, val, CondVal] at hc
  simp only [rule20, L.read]
  simp [Dom, val, Expr.closed]
  obtain ⟨h0, ⟨k, hm⟩⟩ := hc
  have i2 : (k : 𝕜) + 2 = ((k + 2 : ℤ) : 𝕜) := by push_cast; rfl
  simp only [hm, i2]
  refine ⟨fun _ => env "b" * env "c" + -(env "a" * env "d"),
    fun v => (env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹, fun v h1 hv hy hl hp => ?_⟩
  have hw := mul_ne_zero h0 (inv_ne_zero hv)
  refine ⟨hasDerivAt_const _ _, ⟨hv, rfl⟩, fun E hE _ => ?_, ?_, _, strict_ratio _ _ hv,
    mul_ne_zero h0 (inv_ne_zero (pow_ne_zero 2 hv)), ?_⟩
  · simp only [Off] at hE
    simp [hE]
  · rw [ratio_complement hv, ratio_linear _ _ hv, K.pow_int]
    exact ⟨⟨K.int_defined _ _ (mul_ne_zero (mul_ne_zero h0 (K.ne_zero _ _ h1)) (inv_ne_zero hv)), ⟨hy, hl⟩, hp⟩,
      K.int_defined _ _ hw, zpow_ne_zero _ hw⟩
  · rw [ratio_complement hv, ratio_linear _ _ hv]
    simp only [K.pow_int]
    generalize P.pow (env "A" + _) (env "p") = T
    generalize env "b" * env "c" + -(env "a" * env "d") = D at h0 ⊢
    generalize env "c" + env "d" * v = V at hv ⊢
    simp only [mul_zpow, inv_zpow, zpow_add₀ h0, zpow_add₀ hv, zpow_ofNat]
    field_simp
/-- Rubi 4.17.3.0, 3.2.1 #20, by the substitution `y = (a + b x)/(c + d x)`. -/
theorem rule21_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivSubstHoldsF I P rule21.x rule21.conditions rule21.body rule21.result rule21.integrals
      rule21.substs := by
  have K := L.pow
  refine antiderivSubstHoldsF_deriv (x := "x") (N := "I1") (by decide) fun env hc => ?_
  replace hc := fun c h => (L.cond env c).1 (hc c h)
  simp [rule21, Dom, val, CondVal] at hc
  simp only [rule21, L.read]
  simp [Dom, val, Expr.closed]
  obtain ⟨hs, ⟨j, hn⟩, h0, ⟨k, hm⟩⟩ := hc
  have i2 : (k : 𝕜) + 2 = ((k + 2 : ℤ) : 𝕜) := by push_cast; rfl
  simp only [int_ratio K hn hs, hm, i2]
  refine ⟨fun _ => env "b" * env "c" + -(env "a" * env "d"),
    fun v => (env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹, fun v h1 hu hv hl hp => ?_⟩
  replace hu := K.ne_zero _ _ hu
  replace hv := K.ne_zero _ _ hv
  have hy := mul_ne_zero hu (inv_ne_zero hv)
  have hw := mul_ne_zero h0 (inv_ne_zero hv)
  refine ⟨hasDerivAt_const _ _, ⟨hv, rfl⟩, fun E hE _ => ?_, ?_, _, strict_ratio _ _ hv,
    mul_ne_zero h0 (inv_ne_zero (pow_ne_zero 2 hv)), ?_⟩
  · simp only [Off] at hE
    simp [hE]
  · rw [ratio_complement hv, ratio_linear _ _ hv, K.pow_int]
    exact ⟨⟨K.int_defined _ _ (mul_ne_zero (mul_ne_zero h0 (K.ne_zero _ _ h1)) (inv_ne_zero hv)), ⟨hn ▸ K.int_defined _ _ hy, hl⟩, hp⟩,
      K.int_defined _ _ hw, zpow_ne_zero _ hw⟩
  · rw [ratio_complement hv, ratio_linear _ _ hv]
    simp only [K.pow_int]
    generalize P.pow (env "A" + _) (env "p") = T
    generalize env "b" * env "c" + -(env "a" * env "d") = D at h0 ⊢
    generalize env "c" + env "d" * v = V at hv ⊢
    simp only [mul_zpow, inv_zpow, zpow_add₀ h0, zpow_add₀ hv, zpow_ofNat]
    field_simp
theorem rule17_fractional_real : rule17.HoldsF .real := rule17_subst Laws.real

theorem rule17_fractional_complex : rule17.HoldsF .complex := rule17_subst Laws.complex

theorem rule19_fractional_real : rule19.HoldsF .real := rule19_subst Laws.real

theorem rule19_fractional_complex : rule19.HoldsF .complex := rule19_subst Laws.complex

theorem rule20_fractional_real : rule20.HoldsF .real := rule20_subst Laws.real

theorem rule20_fractional_complex : rule20.HoldsF .complex := rule20_subst Laws.complex

theorem rule21_fractional_real : rule21.HoldsF .real := rule21_subst Laws.real

theorem rule21_fractional_complex : rule21.HoldsF .complex := rule21_subst Laws.complex

end OSR.Rubi.S3_2_1
