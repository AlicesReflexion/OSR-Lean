module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.WithExt
public import OSR.HeadSemantics
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.SlopeIntegral

@[expose] public section

/-! # Lemmas for the rules with `Si`, `Ci`, `Shi`, `Chi`, and `Ei`

Each of these functions `G` has the derivative `f u / u`, with `f = sin, cos, sinh, cosh, exp`.
`IntegralCalc` says so in the form `G' u · u = f u`, which holds at `u = 0` too for the entire
functions `Si` and `Shi`.  The lemmas below are the integrations by parts of RUBI's sections 8.3,
8.4, and 8.5, once for all five functions and both domains. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `I` reads the head `s` as `G`, defined on `D`, with `G' u · u = f u` there. -/
structure IntegralCalc (I : Interp 𝕜) (s : OMSymbol) (G f : 𝕜 → 𝕜) (D : Set 𝕜) : Prop where
  head : ∀ z, I.ext.head s [z] = G z
  dom : ∀ z, I.ext.headDefined s [z] ↔ z ∈ D
  deriv : ∀ z ∈ D, ∃ G', HasDerivAt G G' z ∧ G' * z = f z

/-- The derivative of a slope integral, in the form of `IntegralCalc`. -/
theorem slope_mul {f G : 𝕜 → 𝕜} {z : 𝕜} (h0 : f 0 = 0) (h : HasDerivAt G (dslope f 0 z) z) :
    ∃ G', HasDerivAt G G' z ∧ G' * z = f z := by
  refine ⟨_, h, ?_⟩
  simpa [h0, mul_comm] using sub_smul_dslope f 0 z

/-- The derivative `f z / z`, in the form of `IntegralCalc`. -/
theorem quotient_mul {f G : 𝕜 → 𝕜} {z : 𝕜} (hz : z ≠ 0) (h : HasDerivAt G (f z / z) z) :
    ∃ G', HasDerivAt G G' z ∧ G' * z = f z := ⟨_, h, div_mul_cancel₀ _ hz⟩

theorem lt_zero_add_one_ne_real {m : ℝ} (h : 0 < m) : m + 1 ≠ 0 := by positivity

theorem lt_zero_add_one_ne_complex {E : Ext ℂ} {m : ℂ} (h : (Interp.complex.withExt E).lt 0 m) :
    m + 1 ≠ 0 := by
  intro h1
  have h2 : (0 : ℂ).re < m.re := h.2.2
  have h3 := congrArg Complex.re h1
  simp at h2 h3
  linarith

namespace IntegralCalc

variable {I : Interp 𝕜} {P : PowerExt I} {s : OMSymbol} {G f : 𝕜 → 𝕜} {D : Set 𝕜}

/-- `x^m G(b x)²`, by parts. -/
theorem parts_sq (ic : IntegralCalc I s G f D) (K : PowerCalc I P) {m b t : 𝕜} {Φ : 𝕜 → 𝕜}
    (hp : P.powDefined t m) (hD : b * t ∈ D) (hm : m + 1 ≠ 0)
    (hΦ : HasDerivAt Φ (P.pow t m * f (b * t) * G (b * t)) t) :
    HasDerivAt (fun v => P.pow v (m + 1) * G (b * v) ^ 2 * (m + 1)⁻¹ + -(2 * (m + 1)⁻¹ * Φ v))
      (P.pow t m * G (b * t) ^ 2) t := by
  obtain ⟨G', hG, hf⟩ := ic.deriv _ hD
  have h1 := K.deriv t (m + 1) (by simpa using K.shift_defined t m 1 hp)
  have h2 := hG.comp t ((hasDerivAt_id' t).const_mul b)
  have h3 : P.pow t (m + 1) = P.pow t m * t := by
    simpa using K.pow_add_int t m 1 (K.ne_zero _ _ hp)
  refine (((h1.fun_mul (h2.fun_pow 2)).mul_const _).fun_add
    (hΦ.const_mul (2 * (m + 1)⁻¹)).fun_neg).congr_deriv ?_
  rw [← hf, h3, add_sub_cancel_right]
  simp only [Function.comp]
  field_simp
  push_cast
  ring

/-- The derivative of `G (d (a + b ln (c x^n)))`. -/
theorem log_arg (ic : IntegralCalc I s G f D) (K : PowerCalc I P) (Lc : LogCalc I)
    {a b c d n t : 𝕜} (hp : P.powDefined t n) (hl : I.lnDefined (c * P.pow t n))
    (hD : d * (a + b * I.ln (c * P.pow t n)) ∈ D)
    (h0 : d * (a + b * I.ln (c * P.pow t n)) ≠ 0) :
    HasDerivAt (fun v => G (d * (a + b * I.ln (c * P.pow v n))))
      (f (d * (a + b * I.ln (c * P.pow t n))) * (d * (a + b * I.ln (c * P.pow t n)))⁻¹ *
        (b * d * n * t⁻¹)) t := by
  obtain ⟨G', hG, hf⟩ := ic.deriv _ hD
  have hc := Lc.ln_ne _ hl
  have hc0 := left_ne_zero_of_mul hc
  have hx0 := right_ne_zero_of_mul hc
  have ht := K.ne_zero _ _ hp
  have h1 := (Lc.ln _ hl).comp t ((K.hasDerivAt_var hp).const_mul c)
  refine (hG.comp t (((h1.const_mul b).const_add a).const_mul d)).congr_deriv ?_
  rw [← hf, mul_assoc G', mul_inv_cancel₀ h0]
  field_simp

end IntegralCalc

end OSR.Toolkit
