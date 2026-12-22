module

public import OSR.FractionalPower.WithExt
public import OSR.FractionalPower.Functions
public import OSR.Heads.Atan2

@[expose] public section

/-! # `x cos u + y sin u` as one cosine

RUBI rewrites `x cos u + y sin u` as `√(x² + y²) cos (u - Atan2[x, y])`.  `PhaseCalc` states this, and
the version with a sine, for an interpretation that reads `Atan2`; one proof then serves ℝ and ℂ. -/

namespace OSR.Toolkit

open OSR OSR.Heads OSR.FractionalPower

/-- `I` reads the head `s` as the angle of `(x, y)`. -/
structure PhaseCalc {𝕜 : Type} [Field 𝕜] (I : Interp 𝕜) (s : OMSymbol) : Prop where
  dom : ∀ x y, I.ext.headDefined s [x, y] ↔ x ^ 2 + y ^ 2 ≠ 0
  cos_sub : ∀ x y u, x ^ 2 + y ^ 2 ≠ 0 →
    I.root (x ^ 2 + y ^ 2) 2 * I.cos (u + -I.ext.head s [x, y]) = x * I.cos u + y * I.sin u
  sin_add : ∀ x y u, x ^ 2 + y ^ 2 ≠ 0 →
    I.root (x ^ 2 + y ^ 2) 2 * I.sin (I.ext.head s [x, y] + u) = x * I.sin u + y * I.cos u

theorem atan2_supported_real : Supported HeadSem.real [atan2] := by simp [Supported, atan2]

theorem atan2_supported_complex : Supported HeadSem.complex [atan2] := by simp [Supported, atan2]

theorem PhaseCalc.real {E : Ext ℝ} (hE : E.Admits HeadSem.real [atan2]) :
    PhaseCalc (Interp.real.withExt E) ⟨"rubi1", "Atan2"⟩ := by
  have h := hE atan2 (by simp) _ rfl
  simp only [Ext.Gives, atan2] at h
  refine ⟨fun x y => (h [x, y]).2, fun x y u h0 => ?_, fun x y u h0 => ?_⟩
  · change √(x ^ 2 + y ^ 2) * Real.cos (u + -E.head _ [x, y]) = x * Real.cos u + y * Real.sin u
    rw [(h [x, y]).1, Real.cos_add, Real.cos_neg, Real.sin_neg]
    linear_combination Real.cos u * sqrt_mul_cos_realAtan2 h0
      + Real.sin u * sqrt_mul_sin_realAtan2 h0
  · change √(x ^ 2 + y ^ 2) * Real.sin (E.head _ [x, y] + u) = x * Real.sin u + y * Real.cos u
    rw [(h [x, y]).1, Real.sin_add]
    linear_combination Real.sin u * sqrt_mul_cos_realAtan2 h0
      + Real.cos u * sqrt_mul_sin_realAtan2 h0

theorem PhaseCalc.complex {E : Ext ℂ} (hE : E.Admits HeadSem.complex [atan2]) :
    PhaseCalc (Interp.complex.withExt E) ⟨"rubi1", "Atan2"⟩ := by
  have h := hE atan2 (by simp) _ rfl
  simp only [Ext.Gives, atan2] at h
  refine ⟨fun x y => (h [x, y]).2, fun x y u h0 => ?_, fun x y u h0 => ?_⟩
  · change complexRadius x y * Complex.cos (u + -E.head _ [x, y]) =
      x * Complex.cos u + y * Complex.sin u
    rw [(h [x, y]).1, Complex.cos_add, Complex.cos_neg, Complex.sin_neg]
    linear_combination Complex.cos u * radius_mul_cos_complexAtan2 h0
      + Complex.sin u * radius_mul_sin_complexAtan2 h0
  · change complexRadius x y * Complex.sin (E.head _ [x, y] + u) =
      x * Complex.sin u + y * Complex.cos u
    rw [(h [x, y]).1, Complex.sin_add]
    linear_combination Complex.sin u * radius_mul_cos_complexAtan2 h0
      + Complex.cos u * radius_mul_sin_complexAtan2 h0

/-- A power of `√r w`, for `r > 0`. -/
structure ScaledPow {𝕜 : Type} [Field 𝕜] (I : Interp 𝕜) (P : PowerExt I) : Prop where
  ne : ∀ r, I.lt 0 r → r ≠ 0
  base : ∀ r n, I.lt 0 r → P.powDefined r n
  dom : ∀ r w n, I.lt 0 r → (P.powDefined (I.root r 2 * w) n ↔ P.powDefined w n)
  pow : ∀ r w n, I.lt 0 r → P.powDefined w n →
    P.pow (I.root r 2 * w) n = P.pow r (n * 2⁻¹) * P.pow w n

theorem ScaledPow.real (E : Ext ℝ) :
    ScaledPow (Interp.real.withExt E) (PowerExt.realWith E) := by
  have hdom : ∀ r w n : ℝ, 0 < r →
      ((0 < √r * w ∨ (√r * w ≠ 0 ∧ ∃ k : ℤ, n = k)) ↔ (0 < w ∨ (w ≠ 0 ∧ ∃ k : ℤ, n = k))) :=
    fun r w n hr => by
      have h := Real.sqrt_pos.2 hr
      simp [h.ne', mul_pos_iff_of_pos_left h]
  refine ⟨fun r hr => ne_of_gt hr, fun r n hr => Or.inl hr, hdom, fun r w n hr hw => ?_⟩
  replace hr : 0 < r := hr
  have h := Real.sqrt_pos.2 hr
  change (√r * w) ^ n = r ^ (n * 2⁻¹) * w ^ n
  have e : r ^ (n * 2⁻¹) = √r ^ n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le, one_div, mul_comm]
  rw [e]
  rcases hw with hw | ⟨hw, k, rfl⟩
  · exact Real.mul_rpow h.le (le_of_lt hw)
  · simp only [Real.rpow_intCast, mul_zpow]

theorem ScaledPow.complex (E : Ext ℂ) :
    ScaledPow (Interp.complex.withExt E) (PowerExt.complexWith E) := by
  have hpos : ∀ c : ℂ, Interp.complex.lt 0 c → ∃ r : ℝ, 0 < r ∧ c = r := fun c hc =>
    ⟨c.re, by simpa using hc.2.2, Complex.ext (by simp) (by simpa using hc.2.1)⟩
  have hs : ∀ r : ℝ, 0 < r → FnC.sqrt r = (√r : ℝ) := fun r hr => by
    rw [FnC.sqrt, Real.sqrt_eq_rpow, Complex.ofReal_cpow hr.le]
    norm_num
  refine ⟨fun c hc => ?_, fun c n hc => ?_, fun c w n hc => ?_, fun c w n hc hw => ?_⟩ <;>
    obtain ⟨r, hr, rfl⟩ := hpos c hc
  · exact_mod_cast hr.ne'
  · exact Or.inl (Or.inl (by simpa using hr))
  · have h := Real.sqrt_pos.2 hr
    change (FnC.sqrt r * w ∈ Complex.slitPlane ∨ (FnC.sqrt r * w ≠ 0 ∧ ∃ k : ℤ, n = k)) ↔
      (w ∈ Complex.slitPlane ∨ (w ≠ 0 ∧ ∃ k : ℤ, n = k))
    rw [hs r hr]
    simp [Complex.mem_slitPlane_iff, mul_pos_iff_of_pos_left h, h.ne']
  · have h := Real.sqrt_pos.2 hr
    change (FnC.sqrt r * w) ^ n = (r : ℂ) ^ (n * 2⁻¹) * w ^ n
    have e : (r : ℂ) ^ (n * 2⁻¹) = ((√r : ℝ) : ℂ) ^ n := by
      rw [← hs r hr, FnC.sqrt, mul_comm, Complex.cpow_mul] <;>
        rw [← Complex.ofReal_log hr.le, show ((2 : ℂ)⁻¹) = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_mul, Complex.ofReal_im]
      · linarith [Real.pi_pos]
      · exact Real.pi_pos.le
    rw [e, hs r hr]
    have hw0 : w ≠ 0 := hw.elim Complex.slitPlane_ne_zero (·.1)
    have hs0 : ((√r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hs0 hw0), Complex.cpow_def_of_ne_zero hs0,
      Complex.cpow_def_of_ne_zero hw0, Complex.log_ofReal_mul h hw0, Complex.ofReal_log h.le,
      ← Complex.exp_add, add_mul]

end OSR.Toolkit
