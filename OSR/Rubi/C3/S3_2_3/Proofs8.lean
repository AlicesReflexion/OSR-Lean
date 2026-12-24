module

public import OSR.Rubi.C3.S3_2_3.Stated
public import OSR.Toolkit.LogarithmRatios
public import OSR.Toolkit.PowerWeight

@[expose] public section
noncomputable section

namespace OSR.Rubi.S3_2_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `√(a + b x)` for both domains. -/
theorem strict_root_linear {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {a b t : 𝕜}
    (h : I.rootDefined (a + b * t) 2) (hu : a + b * t ≠ 0) :
    HasStrictDerivAt (fun v => I.root (a + b * v) 2) (2⁻¹ * I.root (a + b * t) 2 * (a + b * t)⁻¹ * b) t := by
  have hf := hasStrictDerivAt_affine a b t
  have hp := L.root_pow _ 2⁻¹ h hu
  have h1 := (L.pow.hasStrictDerivAt hp).comp t hf
  refine HasStrictDerivAt.congr_of_eventuallyEq (f := fun v => P.pow (a + b * v) 2⁻¹) (h1.congr_deriv ?_)
    ((hf.hasDerivAt.continuousAt.eventually_ne hu).mono fun v h => L.pow_half _ h)
  rw [L.pow.pow_sub_one _ hu, L.pow_half _ hu]
  ring

/-- `√u/√v` for `u = d + e x`, `v = f + g x`. -/
theorem root_ratio {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {d e f g t : 𝕜}
    (h1 : I.rootDefined (d + e * t) 2) (h2 : I.rootDefined (f + g * t) 2) (hu : d + e * t ≠ 0)
    (hv : f + g * t ≠ 0) :
    HasStrictDerivAt (fun v => I.root (d + e * v) 2 * (I.root (f + g * v) 2)⁻¹)
      (I.root (d + e * t) 2 * (I.root (f + g * t) 2)⁻¹ * (e * f + -(d * g)) *
        (2 * ((d + e * t) * (f + g * t)))⁻¹) t := by
  have hr : I.root (f + g * t) 2 ≠ 0 := fun h => hv (by rw [← L.root_sq _ h2, h]; ring)
  refine ((strict_root_linear L h1 hu).fun_mul
    (show HasStrictDerivAt (fun v => (I.root (f + g * v) 2)⁻¹) _ t from
      (hasStrictDerivAt_inv hr).comp t (strict_root_linear L h2 hv))).congr_deriv ?_
  have h3 : e * f + -(d * g) = e * (f + g * t) - g * (d + e * t) := by ring
  rw [h3]
  generalize d + e * t = u at *
  generalize f + g * t = w at *
  field_simp
  ring

theorem rule15_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivSubstHoldsF I P rule15.x rule15.conditions rule15.body rule15.result rule15.integrals
      rule15.substs := by
  have K := L.pow
  refine antiderivSubstHoldsF_deriv (x := "x") (N := "I1") (by decide) fun env hc => ?_
  replace hc := fun c h => (L.cond env c).1 (hc c h)
  simp [rule15, Dom, val, CondVal] at hc
  simp only [rule15, L.read]
  simp [Dom, val, Expr.closed]
  obtain ⟨q1, q2, hD, hC, he, hg⟩ := hc
  refine ⟨fun _ => 2 * env "e" * env "g" * ((env "e" * env "f" + -(env "d" * env "g"))⁻¹ * (env "C")⁻¹), fun v => I.root (env "d" + env "e" * v) 2 * (I.root (env "f" + env "g" * v) 2)⁻¹,
    fun v h1 h2 hv hl hp hQ => ?_⟩
  have e1 : env "e" * env "g" * (env "A" + env "B" * v + env "C" * v ^ 2) = env "C" * ((env "d" + env "e" * v) * (env "f" + env "g" * v)) := by
    linear_combination v * q2 - q1
  have h0 := mul_ne_zero (mul_ne_zero he hg) hQ
  rw [e1] at h0
  have hu' := left_ne_zero_of_mul (right_ne_zero_of_mul h0)
  have hv' := right_ne_zero_of_mul (right_ne_zero_of_mul h0)
  have hr : I.root (env "d" + env "e" * v) 2 ≠ 0 := fun h => hu' (by rw [← L.root_sq _ h1, h]; ring)
  rw [mul_assoc (env "c")] at hl hp ⊢
  refine ⟨hasDerivAt_const _ _, ⟨⟨h1, h2, hv⟩, rfl⟩, fun E hE _ => ?_, ⟨⟨hl, hp⟩, mul_ne_zero hr (inv_ne_zero hv)⟩,
    _, root_ratio L h1 h2 hu' hv', ?_, ?_⟩
  · simp only [Off] at hE
    simp only [hE, ne_eq, String.reduceEq, not_false_eq_true, and_true]
    exact ⟨hC, hD⟩
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hr (inv_ne_zero hv)) hD)
      (inv_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero hu' hv')))
  · dsimp only
    have e2 : (env "A" + env "B" * v + env "C" * v ^ 2)⁻¹ = env "e" * env "g" *
        (env "C" * ((env "d" + env "e" * v) * (env "f" + env "g" * v)))⁻¹ := by
      rw [← e1]
      field_simp
    rw [e2]
    generalize P.pow _ (env "n") = T
    generalize I.root (env "d" + env "e" * v) 2 = r1 at hr ⊢
    generalize I.root (env "f" + env "g" * v) 2 = r2 at hv ⊢
    generalize env "d" + env "e" * v = u at hu' ⊢
    generalize env "f" + env "g" * v = w at hv' ⊢
    generalize env "e" * env "f" + -(env "d" * env "g") = D at hD ⊢
    field_simp

theorem rule16_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivSubstHoldsF I P rule16.x rule16.conditions rule16.body rule16.result rule16.integrals
      rule16.substs := by
  have K := L.pow
  refine antiderivSubstHoldsF_deriv (x := "x") (N := "I1") (by decide) fun env hc => ?_
  replace hc := fun c h => (L.cond env c).1 (hc c h)
  simp [rule16, Dom, val, CondVal] at hc
  simp only [rule16, L.read]
  simp [Dom, val, Expr.closed]
  obtain ⟨q1, q2, hf, hC, he, hg⟩ := hc
  have hD2 : env "e" * env "f" + -(env "d" * env "g") = 2 * env "e" * env "f" := by linear_combination -q2
  have hD : env "e" * env "f" + -(env "d" * env "g") ≠ 0 := hD2 ▸ mul_ne_zero (mul_ne_zero two_ne_zero he) hf
  refine ⟨fun _ => env "g" * ((env "f")⁻¹ * (env "C")⁻¹), fun v => I.root (env "d" + env "e" * v) 2 * (I.root (env "f" + env "g" * v) 2)⁻¹,
    fun v h1 h2 hv hl hp hQ => ?_⟩
  have e1 : env "e" * env "g" * (env "A" + env "C" * v ^ 2) = env "C" * ((env "d" + env "e" * v) * (env "f" + env "g" * v)) := by
    linear_combination -q1 - env "C" * v * q2
  have h0 := mul_ne_zero (mul_ne_zero he hg) hQ
  rw [e1] at h0
  have hu' := left_ne_zero_of_mul (right_ne_zero_of_mul h0)
  have hv' := right_ne_zero_of_mul (right_ne_zero_of_mul h0)
  have hr : I.root (env "d" + env "e" * v) 2 ≠ 0 := fun h => hu' (by rw [← L.root_sq _ h1, h]; ring)
  rw [mul_assoc (env "c")] at hl hp ⊢
  refine ⟨hasDerivAt_const _ _, ⟨⟨h1, h2, hv⟩, rfl⟩, fun E hE _ => ?_, ⟨⟨hl, hp⟩, mul_ne_zero hr (inv_ne_zero hv)⟩,
    _, root_ratio L h1 h2 hu' hv', ?_, ?_⟩
  · simp only [Off] at hE
    simp only [hE, ne_eq, String.reduceEq, not_false_eq_true, and_true]
    exact ⟨hC, hf⟩
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hr (inv_ne_zero hv)) hD)
      (inv_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero hu' hv')))
  · dsimp only
    have e2 : (env "A" + env "C" * v ^ 2)⁻¹ = env "e" * env "g" *
        (env "C" * ((env "d" + env "e" * v) * (env "f" + env "g" * v)))⁻¹ := by
      rw [← e1]
      field_simp
    rw [e2]
    generalize P.pow _ (env "n") = T
    generalize I.root (env "d" + env "e" * v) 2 = r1 at hr ⊢
    generalize I.root (env "f" + env "g" * v) 2 = r2 at hv ⊢
    generalize env "d" + env "e" * v = u at hu' ⊢
    generalize env "f" + env "g" * v = w at hv' ⊢
    rw [hD2]
    field_simp

theorem rule15_fractional_real : rule15.HoldsF .real := rule15_subst Laws.real

theorem rule15_fractional_complex : rule15.HoldsF .complex := rule15_subst Laws.complex

theorem rule16_fractional_real : rule16.HoldsF .real := rule16_subst Laws.real

theorem rule16_fractional_complex : rule16.HoldsF .complex := rule16_subst Laws.complex

end OSR.Rubi.S3_2_3
