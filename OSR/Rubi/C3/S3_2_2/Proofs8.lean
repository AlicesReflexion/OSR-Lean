module

public import OSR.Rubi.C3.S3_2_2.Stated
public import OSR.Toolkit.LogarithmRatios
public import OSR.Toolkit.PowerWeight

@[expose] public section
noncomputable section

namespace OSR.Rubi.S3_2_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Rubi 4.17.3.0, 3.2.2 #4, by the substitution `y = (a + b x)/(c + d x)`. -/
theorem rule4_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivSubstHoldsF I P rule4.x rule4.conditions rule4.body rule4.result rule4.integrals
      rule4.substs := by
  have K := L.pow
  refine antiderivSubstHoldsF_deriv (x := "x") (N := "I1") (by decide) fun env hc => ?_
  replace hc := fun c h => (L.cond env c).1 (hc c h)
  simp [rule4, Dom, val, CondVal] at hc
  simp only [rule4, L.read]
  simp [Dom, val, Expr.closed]
  obtain ⟨hs, ⟨j, hn⟩, h0, hq, hr, ⟨k, hm⟩, ⟨j', hq'⟩, hb, hd⟩ := hc
  have i1 : (k : 𝕜) + j' + 1 = ((k + j' + 1 : ℤ) : 𝕜) := by push_cast; rfl
  have i2 : (k : 𝕜) + j' + 2 = ((k + j' + 2 : ℤ) : 𝕜) := by push_cast; rfl
  simp only [int_ratio K hn hs, hm, hq', i2]
  refine ⟨fun _ => (env "b" * env "c" + -(env "a" * env "d")) ^ (k + j' + 1) * (env "g" * (env "b")⁻¹) ^ k *
      (env "i" * (env "d")⁻¹) ^ j',
    fun v => (env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹, fun v h1 h2 hu hv hl hp => ?_⟩
  replace hu := K.ne_zero _ _ hu
  replace hv := K.ne_zero _ _ hv
  have hy := mul_ne_zero hu (inv_ne_zero hv)
  have hw := mul_ne_zero h0 (inv_ne_zero hv)
  rw [linear_multiple v hb hq] at h1 ⊢
  rw [linear_multiple v hd hr] at h2 ⊢
  have hg := left_ne_zero_of_mul (K.ne_zero _ _ h1)
  have hi := left_ne_zero_of_mul (K.ne_zero _ _ h2)
  refine ⟨hasDerivAt_const _ _, ⟨hv, rfl⟩, fun E hE _ => ?_, ?_, _, strict_ratio _ _ hv,
    mul_ne_zero h0 (inv_ne_zero (pow_ne_zero 2 hv)), ?_⟩
  · simp only [Off] at hE
    simp only [hE, hm, hq', i1, K.pow_int, ne_eq, String.reduceEq, not_false_eq_true, and_true]
    exact ⟨⟨K.int_defined _ _ h0, hb, K.int_defined _ _ hg⟩, hd, K.int_defined _ _ hi⟩
  · rw [ratio_complement hv, K.pow_int]
    exact ⟨⟨K.int_defined _ _ hy, ⟨hn ▸ K.int_defined _ _ hy, hl⟩, hp⟩, K.int_defined _ _ hw, zpow_ne_zero _ hw⟩
  · rw [ratio_complement hv]
    simp only [K.pow_int]
    generalize P.pow (env "A" + _) (env "p") = T
    generalize env "b" * env "c" + -(env "a" * env "d") = D at h0 ⊢
    generalize env "c" + env "d" * v = V at hv ⊢
    simp only [mul_zpow, inv_zpow, zpow_add₀ h0, zpow_add₀ hv, zpow_ofNat]
    field_simp

/-- Rubi 4.17.3.0, 3.2.2 #8, by the substitution `y = (a + b x)/(c + d x)`. -/
theorem rule9_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivSubstHoldsF I P rule9.x rule9.conditions rule9.body rule9.result rule9.integrals
      rule9.substs := by
  have K := L.pow
  refine antiderivSubstHoldsF_deriv (x := "x") (N := "I1") (by decide) fun env hc => ?_
  replace hc := fun c h => (L.cond env c).1 (hc c h)
  simp [rule9, Dom, val, CondVal] at hc
  simp only [rule9, L.read]
  simp [Dom, val, Expr.closed]
  obtain ⟨hs, ⟨j, hn⟩, -, h0, ⟨k, hm⟩, ⟨j', hq'⟩, hq, hd⟩ := hc
  have i1 : (j' : 𝕜) + 1 = ((j' + 1 : ℤ) : 𝕜) := by push_cast; rfl
  have i2 : (k : 𝕜) + j' + 2 = ((k + j' + 2 : ℤ) : 𝕜) := by push_cast; rfl
  simp only [int_ratio K hn hs, hm, hq', i2]
  refine ⟨fun _ => (env "b" * env "c" + -(env "a" * env "d")) ^ (j' + 1) * (env "i" * (env "d")⁻¹) ^ j',
    fun v => (env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹, fun v h1 h2 hu hv hl hp => ?_⟩
  replace hu := K.ne_zero _ _ hu
  replace hv := K.ne_zero _ _ hv
  have hy := mul_ne_zero hu (inv_ne_zero hv)
  have hw := mul_ne_zero h0 (inv_ne_zero hv)
  rw [linear_multiple v hd hq] at h2 ⊢
  have hg := left_ne_zero_of_mul (K.ne_zero _ _ h2)
  refine ⟨hasDerivAt_const _ _, ⟨hv, rfl⟩, fun E hE _ => ?_, ?_, _, strict_ratio _ _ hv,
    mul_ne_zero h0 (inv_ne_zero (pow_ne_zero 2 hv)), ?_⟩
  · simp only [Off] at hE
    simp only [hE, hq', i1, K.pow_int, ne_eq, String.reduceEq, not_false_eq_true, and_true]
    exact ⟨K.int_defined _ _ h0, hd, K.int_defined _ _ hg⟩
  · rw [ratio_complement hv, ratio_linear _ _ hv, K.pow_int]
    exact ⟨⟨K.int_defined _ _ (mul_ne_zero (mul_ne_zero h0 (K.ne_zero _ _ h1)) (inv_ne_zero hv)),
      ⟨hn ▸ K.int_defined _ _ hy, hl⟩, hp⟩, K.int_defined _ _ hw, zpow_ne_zero _ hw⟩
  · rw [ratio_complement hv, ratio_linear _ _ hv]
    simp only [K.pow_int]
    generalize P.pow (env "A" + _) (env "p") = T
    generalize env "b" * env "c" + -(env "a" * env "d") = D at h0 ⊢
    generalize env "c" + env "d" * v = V at hv ⊢
    simp only [mul_zpow, inv_zpow, zpow_add₀ h0, zpow_add₀ hv, zpow_ofNat]
    field_simp

/-- Rubi 4.17.3.0, 3.2.2 #9, by the substitution `y = (a + b x)/(c + d x)`. -/
theorem rule10_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivSubstHoldsF I P rule10.x rule10.conditions rule10.body rule10.result rule10.integrals
      rule10.substs := by
  have K := L.pow
  refine antiderivSubstHoldsF_deriv (x := "x") (N := "I1") (by decide) fun env hc => ?_
  replace hc := fun c h => (L.cond env c).1 (hc c h)
  simp [rule10, Dom, val, CondVal] at hc
  simp only [rule10, L.read]
  simp [Dom, val, Expr.closed]
  obtain ⟨h0, ⟨k, hm⟩, ⟨j', hq'⟩⟩ := hc
  have i2 : (k : 𝕜) + j' + 2 = ((k + j' + 2 : ℤ) : 𝕜) := by push_cast; rfl
  simp only [hm, hq', i2]
  refine ⟨fun _ => env "b" * env "c" + -(env "a" * env "d"),
    fun v => (env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹, fun v h1 h2 hv hy hl hp => ?_⟩
  have hw := mul_ne_zero h0 (inv_ne_zero hv)
  refine ⟨hasDerivAt_const _ _, ⟨hv, rfl⟩, fun E hE _ => ?_, ?_, _, strict_ratio _ _ hv,
    mul_ne_zero h0 (inv_ne_zero (pow_ne_zero 2 hv)), ?_⟩
  · simp only [Off] at hE
    simp [hE]
  · rw [ratio_complement hv, ratio_linear (env "f") _ hv, ratio_linear (env "h") _ hv, K.pow_int]
    exact ⟨⟨⟨K.int_defined _ _ (mul_ne_zero (mul_ne_zero h0 (K.ne_zero _ _ h1)) (inv_ne_zero hv)),
      K.int_defined _ _ (mul_ne_zero (mul_ne_zero h0 (K.ne_zero _ _ h2)) (inv_ne_zero hv))⟩, ⟨hy, hl⟩, hp⟩,
      K.int_defined _ _ hw, zpow_ne_zero _ hw⟩
  · rw [ratio_complement hv, ratio_linear (env "f") _ hv, ratio_linear (env "h") _ hv]
    simp only [K.pow_int]
    generalize P.pow (env "A" + _) (env "p") = T
    generalize env "b" * env "c" + -(env "a" * env "d") = D at h0 ⊢
    generalize env "c" + env "d" * v = V at hv ⊢
    simp only [mul_zpow, inv_zpow, zpow_add₀ h0, zpow_add₀ hv, zpow_ofNat]
    field_simp
/-- Rubi 4.17.3.0, 3.2.2 #10, by the substitution `y = (a + b x)/(c + d x)`. -/
theorem rule11_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivSubstHoldsF I P rule11.x rule11.conditions rule11.body rule11.result rule11.integrals
      rule11.substs := by
  have K := L.pow
  refine antiderivSubstHoldsF_deriv (x := "x") (N := "I1") (by decide) fun env hc => ?_
  replace hc := fun c h => (L.cond env c).1 (hc c h)
  simp [rule11, Dom, val, CondVal] at hc
  simp only [rule11, L.read]
  simp [Dom, val, Expr.closed]
  obtain ⟨hs, ⟨j, hn⟩, h0, ⟨k, hm⟩, ⟨j', hq'⟩⟩ := hc
  have i2 : (k : 𝕜) + j' + 2 = ((k + j' + 2 : ℤ) : 𝕜) := by push_cast; rfl
  simp only [int_ratio K hn hs, hm, hq', i2]
  refine ⟨fun _ => env "b" * env "c" + -(env "a" * env "d"),
    fun v => (env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹, fun v h1 h2 hu hv hl hp => ?_⟩
  replace hu := K.ne_zero _ _ hu
  replace hv := K.ne_zero _ _ hv
  have hy := mul_ne_zero hu (inv_ne_zero hv)
  have hw := mul_ne_zero h0 (inv_ne_zero hv)
  refine ⟨hasDerivAt_const _ _, ⟨hv, rfl⟩, fun E hE _ => ?_, ?_, _, strict_ratio _ _ hv,
    mul_ne_zero h0 (inv_ne_zero (pow_ne_zero 2 hv)), ?_⟩
  · simp only [Off] at hE
    simp [hE]
  · rw [ratio_complement hv, ratio_linear (env "f") _ hv, ratio_linear (env "h") _ hv, K.pow_int]
    exact ⟨⟨⟨K.int_defined _ _ (mul_ne_zero (mul_ne_zero h0 (K.ne_zero _ _ h1)) (inv_ne_zero hv)),
      K.int_defined _ _ (mul_ne_zero (mul_ne_zero h0 (K.ne_zero _ _ h2)) (inv_ne_zero hv))⟩, ⟨hn ▸ K.int_defined _ _ hy, hl⟩, hp⟩,
      K.int_defined _ _ hw, zpow_ne_zero _ hw⟩
  · rw [ratio_complement hv, ratio_linear (env "f") _ hv, ratio_linear (env "h") _ hv]
    simp only [K.pow_int]
    generalize P.pow (env "A" + _) (env "p") = T
    generalize env "b" * env "c" + -(env "a" * env "d") = D at h0 ⊢
    generalize env "c" + env "d" * v = V at hv ⊢
    simp only [mul_zpow, inv_zpow, zpow_add₀ h0, zpow_add₀ hv, zpow_ofNat]
    field_simp
theorem rule4_fractional_real : rule4.HoldsF .real := rule4_subst Laws.real

theorem rule4_fractional_complex : rule4.HoldsF .complex := rule4_subst Laws.complex

theorem rule9_fractional_real : rule9.HoldsF .real := rule9_subst Laws.real

theorem rule9_fractional_complex : rule9.HoldsF .complex := rule9_subst Laws.complex

theorem rule10_fractional_real : rule10.HoldsF .real := rule10_subst Laws.real

theorem rule10_fractional_complex : rule10.HoldsF .complex := rule10_subst Laws.complex

theorem rule11_fractional_real : rule11.HoldsF .real := rule11_subst Laws.real

theorem rule11_fractional_complex : rule11.HoldsF .complex := rule11_subst Laws.complex

end OSR.Rubi.S3_2_2
