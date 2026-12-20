module

public import OSR.FractionalPower.Toolkit

@[expose] public section

/-! # Powers of a linear factor times powers of a quadratic

Derivatives and factorings shared by the `fractional_powers/1` proofs of RUBI §1.2.1. -/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The derivative of a product of integer shifts of two given powers. -/
theorem hasDerivAt_pair {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    {d e t m m' p p' q' : 𝕜} {f : 𝕜 → 𝕜} (i j : ℤ) (hD : P.powDefined (d + e * t) m)
    (hQ : P.powDefined (f t) p) (hf : HasDerivAt f q' t) (hm : m' = m + i) (hp : p' = p + j) :
    HasDerivAt (fun v => P.pow (d + e * v) m' * P.pow (f v) p')
      (P.pow (d + e * t) m * P.pow (f t) p * (d + e * t) ^ i * (f t) ^ j *
        (m' * e / (d + e * t) + p' * q' / f t)) t := by
  have h1 := K.hasDerivAt_affine (K.defined_of_eq i hD hm)
  have h2 := K.hasDerivAt_comp' (K.defined_of_eq j hQ hp) hf
  convert h1.mul h2 using 1
  rw [K.pow_eq i (K.ne_zero _ _ hD) hm, K.pow_eq j (K.ne_zero _ _ hQ) hp]
  ring

theorem hasDerivAt_trinomial (a b c t : 𝕜) :
    HasDerivAt (fun v => a + b * v + c * v ^ 2) (b + 2 * c * t) t := by
  convert (((hasDerivAt_id' t).const_mul b).const_add a).add
    (((hasDerivAt_id' t).pow 2).const_mul c) using 1
  simp; ring

theorem hasDerivAt_binomial (a c t : 𝕜) :
    HasDerivAt (fun v => a + c * v ^ 2) (2 * c * t) t := by
  convert ((((hasDerivAt_id' t).pow 2).const_mul c).const_add a) using 1
  simp; ring

theorem hasDerivAt_line (r s t : 𝕜) : HasDerivAt (fun v => r + s * v) s t := by
  simpa using ((hasDerivAt_id' t).const_mul s).const_add r

theorem shift_neg_one (u : 𝕜) : u ^ (-1 : ℤ) = u⁻¹ := zpow_neg_one u

theorem inv_sq (v : 𝕜) : (v ^ 2)⁻¹ = v⁻¹ * v⁻¹ := by
  rw [sq, mul_inv]

theorem div_inv (u v : 𝕜) : u / v = u * v⁻¹ := div_eq_mul_inv u v

/-- The derivative of an integer shift of a given power of an affine function. -/
theorem hasDerivAt_lin {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    {d e t m m' : 𝕜} (i : ℤ) (hD : P.powDefined (d + e * t) m) (hm : m' = m + i) :
    HasDerivAt (fun v => P.pow (d + e * v) m')
      (P.pow (d + e * t) m * (d + e * t) ^ i * (m' * e / (d + e * t))) t := by
  convert K.hasDerivAt_affine (K.defined_of_eq i hD hm) using 1
  rw [K.pow_eq i (K.ne_zero _ _ hD) hm]
  ring

/-- The derivative of the next power of a function. -/
theorem hasDerivAt_next {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    {t p q' : 𝕜} {f : 𝕜 → 𝕜} (hQ : P.powDefined (f t) p) (hf : HasDerivAt f q' t) :
    HasDerivAt (fun v => P.pow (f v) (p + 1)) (P.pow (f t) p * ((p + 1) * q')) t := by
  have hn := K.ne_zero _ _ hQ
  convert K.hasDerivAt_comp' (K.defined_add_one hQ) hf using 1
  rw [K.pow_add_one p hn]
  field_simp

theorem eq_intCast {I : Interp 𝕜} {p : 𝕜} (h : ∃ n, I.toInt? p = some n) :
    ∃ n : ℤ, p = n := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, (I.toInt?_eq _ _).mp hn⟩

/-- An integer power of a product, with one factor absorbed into another power. -/
theorem pow_split {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    {u v w m p : 𝕜} (hp : ∃ n : ℤ, p = n) (hu : u ≠ 0) (h : w = u * v) :
    P.pow u (m + p) * P.pow v p = P.pow u m * P.pow w p := by
  obtain ⟨n, rfl⟩ := hp
  rw [K.pow_add_int _ _ _ hu, K.pow_int, K.pow_int, h, mul_zpow]
  ring

/-- `a + c t^2 = (d + e t) (a / d + c t / e)` splits under a non-integer exponent `p` when `a` and `d`
are positive. -/
def SplitsPower (I : Interp 𝕜) (P : PowerExt I) : Prop :=
  ∀ a c d e m p t : 𝕜, c * d ^ 2 + a * e ^ 2 = 0 → I.lt 0 a → I.lt 0 d → e ≠ 0 →
    (¬ ∃ n : ℤ, p = n) → P.powDefined (d + e * t) m →
    P.powDefined (a + c * t ^ 2) p →
    P.powDefined (d + e * t) (m + p) ∧ P.powDefined (a * d⁻¹ + c * e⁻¹ * t) p ∧
      P.pow (d + e * t) (m + p) * P.pow (a * d⁻¹ + c * e⁻¹ * t) p =
        P.pow (d + e * t) m * P.pow (a + c * t ^ 2) p

theorem binomial_factor {a c d e : 𝕜} (h0 : c * d ^ 2 + a * e ^ 2 = 0) (hd : d ≠ 0)
    (he : e ≠ 0) (x : 𝕜) : a + c * x ^ 2 = (d + e * x) * (a * d⁻¹ + c * e⁻¹ * x) := by
  field_simp
  linear_combination (-x) * h0

theorem splitsPower_real : SplitsPower Interp.real PowerExt.real := by
  intro a c d e m p t h0 ha hd he hp hD hQ
  have hDn := PowerCalc.real.ne_zero _ _ hD
  simp only [PowerExt.real, hp, and_false, or_false] at hQ ⊢
  replace ha : 0 < a := ha
  replace hd : 0 < d := hd
  have hf := binomial_factor h0 hd.ne' he t
  have hYe : a * d⁻¹ + c * e⁻¹ * t = a * d⁻¹ ^ 2 * (d - e * t) := by
    field_simp
    linear_combination t * h0
  have hpos : 0 < a * d⁻¹ ^ 2 := by positivity
  have hD : 0 < d + e * t := by
    rcases hDn.lt_or_gt with h | h
    · have hY : 0 < a * d⁻¹ + c * e⁻¹ * t := by
        rw [hYe]
        exact mul_pos hpos (by linarith)
      rw [hf] at hQ
      exact absurd hQ (mul_neg_of_neg_of_pos h hY).le.not_gt
    · exact h
  have hY : 0 < a * d⁻¹ + c * e⁻¹ * t := by
    rw [hf] at hQ
    exact (pos_iff_pos_of_mul_pos hQ).mp hD
  refine ⟨Or.inl hD, hY, ?_⟩
  rw [hf, Real.mul_rpow hD.le hY.le, Real.rpow_add hD]
  ring

theorem splitsPower_complex : SplitsPower Interp.complex PowerExt.complex := by
  intro a c d e m p t h0 ha hd he hp _ hQ
  simp only [PowerExt.complex, hp, and_false, or_false] at hQ ⊢
  obtain ⟨-, hai, har⟩ := ha
  obtain ⟨-, hdi, hdr⟩ := hd
  obtain ⟨α, rfl⟩ : ∃ α : ℝ, a = α := ⟨a.re, Complex.ext rfl (by simpa using hai)⟩
  obtain ⟨δ, rfl⟩ : ∃ δ : ℝ, d = δ := ⟨d.re, Complex.ext rfl (by simpa using hdi)⟩
  replace har : 0 < α := by simpa using har
  replace hdr : 0 < δ := by simpa using hdr
  have hδ : (δ : ℂ) ≠ 0 := by exact_mod_cast hdr.ne'
  have hf := binomial_factor h0 hδ he t
  have hYe : (α : ℂ) * (δ : ℂ)⁻¹ + c * e⁻¹ * t =
      ((α * δ⁻¹ : ℝ) : ℂ) - ((α * (δ⁻¹) ^ 2 : ℝ) : ℂ) * (e * t) := by
    push_cast
    field_simp
    linear_combination t * h0
  have hpos : 0 < α * δ⁻¹ ^ 2 := by positivity
  set w := e * t with hw
  set Y := (α : ℂ) * (δ : ℂ)⁻¹ + c * e⁻¹ * t with hYd
  have hDim : ((δ : ℂ) + w).im = w.im := by simp
  have hYim : Y.im = -(α * δ⁻¹ ^ 2 * w.im) := by
    rw [hYe, Complex.sub_im, Complex.im_ofReal_mul, Complex.ofReal_im, zero_sub]
  have hD : (δ : ℂ) + w ∈ Complex.slitPlane := by
    by_contra hD
    rw [Complex.mem_slitPlane_iff, not_or, not_not] at hD
    obtain ⟨hDr, hDi⟩ := hD
    have hwi : w.im = 0 := hDim ▸ hDi
    have hYi : Y.im = 0 := by rw [hYim, hwi]; simp
    have hYr : 0 < Y.re := by
      have : Y.re = α * δ⁻¹ - α * δ⁻¹ ^ 2 * w.re := by
        rw [hYe, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re]
      have hwr : w.re < 0 := by
        simp only [Complex.add_re, Complex.ofReal_re, not_lt] at hDr
        linarith
      rw [this]
      have := mul_neg_of_pos_of_neg hpos hwr
      have : 0 < α * δ⁻¹ := by positivity
      linarith
    rw [hf] at hQ
    rcases Complex.mem_slitPlane_iff.mp hQ with h | h
    · rw [Complex.mul_re, hYi, mul_zero, sub_zero] at h
      exact hDr ((pos_iff_pos_of_mul_pos h).mpr hYr)
    · exact h (by rw [Complex.mul_im, hYi, hDi]; ring)
  have hY : Y ∈ Complex.slitPlane := by
    by_cases hwi : w.im = 0
    · have hDre : 0 < ((δ : ℂ) + w).re := by
        rcases Complex.mem_slitPlane_iff.mp hD with h | h
        · exact h
        · exact absurd (hDim.trans hwi) h
      have hYi : Y.im = 0 := by rw [hYim, hwi]; simp
      have hQre : 0 < ((δ : ℂ) + w).re * Y.re := by
        rw [hf] at hQ
        rcases Complex.mem_slitPlane_iff.mp hQ with h | h
        · simpa [Complex.mul_re, hYi] using h
        · exact absurd (by rw [Complex.mul_im, hYi, hDim, hwi]; ring) h
      exact Complex.mem_slitPlane_iff.mpr (Or.inl ((pos_iff_pos_of_mul_pos hQre).mp hDre))
    · exact Complex.mem_slitPlane_iff.mpr (Or.inr (by
        rw [hYim]; exact neg_ne_zero.mpr (mul_ne_zero hpos.ne' hwi)))
  have hD0 := Complex.slitPlane_ne_zero hD
  have hY0 := Complex.slitPlane_ne_zero hY
  have harg : ((δ : ℂ) + w).arg + Y.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    have d1 := Complex.neg_pi_lt_arg ((δ : ℂ) + w)
    have d2 := Complex.arg_le_pi ((δ : ℂ) + w)
    have y1 := Complex.neg_pi_lt_arg Y
    have y2 := Complex.arg_le_pi Y
    rcases lt_or_ge w.im 0 with h | h
    · have hd' : ((δ : ℂ) + w).arg < 0 := Complex.arg_neg_iff.mpr (hDim ▸ h)
      have hy' : 0 ≤ Y.arg := Complex.arg_nonneg_iff.mpr (by rw [hYim]; nlinarith)
      constructor <;> linarith
    · have hd' : 0 ≤ ((δ : ℂ) + w).arg := Complex.arg_nonneg_iff.mpr (hDim ▸ h)
      have hy' : Y.arg ≤ 0 := by
        rcases h.eq_or_lt with h' | h'
        · have hYi : Y.im = 0 := by rw [hYim, ← h']; simp
          have hYr : 0 < Y.re := by
            rcases Complex.mem_slitPlane_iff.mp hY with g | g
            · exact g
            · exact absurd hYi g
          exact (Complex.arg_eq_zero_iff.mpr ⟨hYr.le, hYi⟩).le
        · exact (Complex.arg_neg_iff.mpr (by rw [hYim]; nlinarith)).le
      constructor <;> linarith
  refine ⟨Or.inl hD, hY, ?_⟩
  rw [hf, Complex.cpow_add _ _ hD0, Complex.cpow_def_of_ne_zero (mul_ne_zero hD0 hY0),
    (Complex.log_mul_eq_add_log_iff hD0 hY0).mpr harg, add_mul, Complex.exp_add,
    ← Complex.cpow_def_of_ne_zero hD0, ← Complex.cpow_def_of_ne_zero hY0]
  ring

end OSR.FractionalPower
