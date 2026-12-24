module

public import OSR.Toolkit.ConjugatePowers

@[expose] public section

/-! # Quotients of two conjugate factors

`y = A^q/B^q` is the variable of substitutions that turn `exp(n arctan(w))` or `exp(n arctanh(w))` into a rational function of a
power of `y`: `y^(1/q) = A/B` for a real `q` from -1 to 1.  The other lemmas are about `1 + z`, `-1 + z`, and `1 ± 1/z`. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

/-- `(A^q/B^q)^(1/q) = A/B` for a real `q ≠ 0` from -1 to 1, if the arguments of `A` and `B` differ by less than `π`. -/
theorem quotient_power_root {A B q r : ℂ} (hA : A ≠ 0) (hB : B ≠ 0)
    (h : Complex.arg A - Complex.arg B ∈ Set.Ioo (-Real.pi) Real.pi) (h0 : q ≠ 0) (hi : q.im = 0) (h1 : |q.re| ≤ 1)
    (hr : r = q⁻¹) :
    A ^ q * (B ^ q)⁻¹ ∈ Complex.slitPlane ∧ (A ^ q * (B ^ q)⁻¹) ^ r = A * B⁻¹ := by
  have e : A ^ q * (B ^ q)⁻¹ = Complex.exp (q * (Complex.log A - Complex.log B)) := by
    rw [Complex.cpow_def_of_ne_zero hA, Complex.cpow_def_of_ne_zero hB, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1
    ring
  have im : (q * (Complex.log A - Complex.log B)).im = q.re * (Complex.arg A - Complex.arg B) := by
    simp [Complex.mul_im, hi, Complex.log_im]
  have hb : |q.re * (Complex.arg A - Complex.arg B)| < Real.pi := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans_lt (abs_lt.2 h)
  obtain ⟨b1, b2⟩ := abs_lt.1 hb
  have hl : Complex.log (A ^ q * (B ^ q)⁻¹) = q * (Complex.log A - Complex.log B) := by
    rw [e]
    exact Complex.log_exp (by rw [im]; exact b1) (by rw [im]; exact b2.le)
  have n0 : A ^ q * (B ^ q)⁻¹ ≠ 0 := by rw [e]; exact Complex.exp_ne_zero _
  refine ⟨Complex.mem_slitPlane_iff_arg.2 ⟨?_, n0⟩, ?_⟩
  · rw [← Complex.log_im, hl, im]
    exact b2.ne
  · rw [Complex.cpow_def_of_ne_zero n0, hl, hr, show q * (Complex.log A - Complex.log B) * q⁻¹ = Complex.log A - Complex.log B by
      field_simp, Complex.exp_sub, Complex.exp_log hA, Complex.exp_log hB, div_eq_mul_inv]

theorem hasStrictDerivAt_quotient_power {A B : ℂ → ℂ} {A' B' q t : ℂ} (hA : HasStrictDerivAt A A' t) (hB : HasStrictDerivAt B B' t)
    (sA : A t ∈ Complex.slitPlane) (sB : B t ∈ Complex.slitPlane) :
    HasStrictDerivAt (fun v => A v ^ q * (B v ^ q)⁻¹)
      (A t ^ q * (B t ^ q)⁻¹ * (q * (A' * (A t)⁻¹ - B' * (B t)⁻¹))) t := by
  have a0 := Complex.slitPlane_ne_zero sA
  have b0 := Complex.slitPlane_ne_zero sB
  have b1 : B t ^ q ≠ 0 := by simp [Complex.cpow_eq_zero_iff, b0]
  refine ((hA.cpow_const (c := q) sA).mul ((hasStrictDerivAt_inv b1).comp t (hB.cpow_const (c := q) sB))).congr_deriv ?_
  rw [Complex.cpow_sub _ _ a0, Complex.cpow_sub _ _ b0, Complex.cpow_one, Complex.cpow_one]
  simp only [Function.comp_apply]
  field_simp
  ring

/-- `-1 + z` is off the cut where `z` and `1 - 1/z` are. -/
theorem slitPlane_sub_one {z : ℂ} (h : z ∈ Complex.slitPlane) (h1 : 1 + -z⁻¹ ∈ Complex.slitPlane) :
    -1 + z ∈ Complex.slitPlane := by
  by_cases hi : z.im = 0
  · have hr : 0 < z.re := by simpa [Complex.mem_slitPlane_iff, hi] using h
    have e : z = (z.re : ℂ) := Complex.ext rfl (by simp [hi])
    rw [e, show 1 + -((z.re : ℂ))⁻¹ = ((1 + -(z.re)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_mem_slitPlane] at h1
    rw [e, show -1 + (z.re : ℂ) = ((-1 + z.re : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_mem_slitPlane]
    have := mul_pos hr h1
    rw [mul_add, mul_neg, mul_inv_cancel₀ hr.ne'] at this
    linarith
  · exact .inr (by simpa using hi)

theorem slitPlane_add_one {z : ℂ} (h : z ∈ Complex.slitPlane) : 1 + z ∈ Complex.slitPlane := by
  rcases h with h | h
  · exact .inl (by simp; linarith)
  · exact .inr (by simpa using h)

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `(1 + z)^p = z^p (1 + 1/z)^p`. -/
theorem PowerIdentities.add_one (J : PowerIdentities I P) (L : Laws I P) {z p : 𝕜} (h : P.powDefined z p)
    (h1 : P.powDefined (1 + z) p) :
    P.powDefined (1 + z⁻¹) p ∧ P.pow (1 + z) p = P.pow z p * P.pow (1 + z⁻¹) p := by
  have z0 := L.pow.ne_zero _ _ h
  have z1 := L.pow.ne_zero _ _ h1
  have h2 := J.quot 1 z (-p) J.one (L.dom_neg h) (L.dom_neg h1)
  obtain ⟨h3, h4⟩ := J.inv _ _ h2.1
  rw [neg_neg, show (z * (1 + z)⁻¹)⁻¹ = 1 + z⁻¹ by field_simp; ring] at h3 h4
  refine ⟨h3, ?_⟩
  rw [h4, h2.2, L.pow_neg h, L.pow_neg h1]
  have := L.pow_ne h
  field_simp

/-- `(-1 + z)^p = z^p (1 - 1/z)^p`. -/
theorem PowerIdentities.sub_one (J : PowerIdentities I P) (L : Laws I P) {z p : 𝕜} (h : P.powDefined z p)
    (h1 : P.powDefined (-1 + z) p) :
    P.powDefined (1 + -z⁻¹) p ∧ P.pow (-1 + z) p = P.pow z p * P.pow (1 + -z⁻¹) p := by
  have z0 := L.pow.ne_zero _ _ h
  have h2 := J.quot 1 (-1 + z) p J.one h1 (by rwa [add_neg_cancel_left])
  rw [add_neg_cancel_left, show (-1 + z) * z⁻¹ = 1 + -z⁻¹ by field_simp; ring] at h2
  refine ⟨h2.1, ?_⟩
  rw [h2.2]
  have := L.pow_ne h
  field_simp

/-- `(1/u)^p = 1/u^p` where `u^p` has a value. -/
theorem PowerIdentities.inv_pow (J : PowerIdentities I P) (L : Laws I P) {u p : 𝕜} (h : P.powDefined u p) :
    P.powDefined u⁻¹ p ∧ P.pow u⁻¹ p = (P.pow u p)⁻¹ := by
  obtain ⟨h1, h2⟩ := J.inv _ _ (L.dom_neg h)
  rw [neg_neg] at h1 h2
  exact ⟨h1, by rw [h2, L.pow_neg h]⟩

/-- `z^p (1 + 1/z)^p/(1 + z)^p = 1`, and `(1 + z)^p/(-1 + z)^p = (1 + 1/z)^p/(1 - 1/z)^p`. -/
theorem PowerIdentities.quotient_one (J : PowerIdentities I P) (L : Laws I P) {z p : 𝕜} (h : P.powDefined z p)
    (h1 : P.powDefined (1 + z) p) (h2 : P.powDefined (-1 + z) p) :
    P.pow z p * P.pow (1 + z⁻¹) p * (P.pow (1 + z) p)⁻¹ = 1 ∧
      P.pow (1 + z) p * (P.pow (-1 + z) p)⁻¹ = P.pow (1 + z⁻¹) p * (P.pow (1 + -z⁻¹) p)⁻¹ := by
  obtain ⟨a1, a2⟩ := J.add_one L h h1
  obtain ⟨b1, b2⟩ := J.sub_one L h h2
  have z0 := L.pow_ne h
  have a0 := L.pow_ne a1
  have b0 := L.pow_ne b1
  rw [a2, b2]
  generalize P.pow (1 + z⁻¹) p = a, P.pow (1 + -z⁻¹) p = b at *
  constructor <;> field_simp

/-- `(z/(1 + z))^p ((1 + z)/z)^p = 1`. -/
theorem PowerIdentities.quotient_inverse (J : PowerIdentities I P) (L : Laws I P) {z p : 𝕜} (h : P.powDefined z p)
    (h1 : P.powDefined (1 + z) p) :
    P.powDefined (z * (1 + z)⁻¹) p ∧ P.powDefined ((1 + z) * z⁻¹) p ∧
      P.pow (z * (1 + z)⁻¹) p * P.pow ((1 + z) * z⁻¹) p = 1 := by
  obtain ⟨a1, a2⟩ := J.add_one L h h1
  obtain ⟨b1, b2⟩ := J.quot 1 z p J.one h h1
  have z0 := L.pow_ne h
  have a0 := L.pow_ne a1
  rw [show (1 + z) * z⁻¹ = 1 + z⁻¹ by have := L.pow.ne_zero _ _ h; field_simp; ring]
  refine ⟨b1, a1, ?_⟩
  rw [b2, a2]
  generalize P.pow (1 + z⁻¹) p = a at *
  field_simp

/-- `1 - i w` and `1 + i w` off the cut of `1 + w²`. -/
theorem slitPlane_arctan_factors {w : ℂ} (h : 1 + w ^ 2 ∈ Complex.slitPlane) :
    1 + -(Complex.I * w) ∈ Complex.slitPlane ∧ 1 + Complex.I * w ∈ Complex.slitPlane := by
  have e : 1 + w ^ 2 = (1 + -(Complex.I * w)) * (1 + Complex.I * w) := by linear_combination w ^ 2 * Complex.I_sq
  obtain ⟨h1, h2, -⟩ := slitPlane_conjugate (u := 1 + -(Complex.I * w)) (v := 1 + Complex.I * w) (by ring) (e ▸ h)
  exact ⟨h1, h2⟩

/-- `z` is not real where neither `1 - z` nor `-1 + z` is on the cut. -/
theorem slitPlane_of_both {z : ℂ} (h : 1 + -z ∈ Complex.slitPlane) (h1 : -1 + z ∈ Complex.slitPlane) :
    z ∈ Complex.slitPlane := by
  refine .inr fun hi => ?_
  rcases h with h | h
  · rcases h1 with h1 | h1
    · simp at h h1
      linarith
    · exact h1 (by simpa using hi)
  · exact h (by simpa using hi)

end OSR.Toolkit
