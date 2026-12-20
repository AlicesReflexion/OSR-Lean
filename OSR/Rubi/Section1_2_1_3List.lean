module

public import OSR.FractionalPower.QuadraticToolkit
public import OSR.IntegrationNum1.TrinomialProducts
public import OSR.IntegrationRec108
public import OSR.IntegrationRec40
public import OSR.IntegrationRec43
public import OSR.IntegrationRec44
public import OSR.IntegrationRec45
public import OSR.IntegrationRec46
public import OSR.IntegrationRec48
public import OSR.Rubi.Stated.Section1_2_1_3

@[expose] public section

/-! # RUBI 4.16.1 §1.2.1.3: two linear factors times a power of a quadratic

Proofs under `fractional_powers/1` of rules whose v1 proofs cover integer exponents only.
`(d + e x)^m (f + g x) (a + b x + c x^2)^p` in the numbering of RUBI 4.16.1. -/

namespace OSR.Rubi.Section1_2_1_3List

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

private theorem hasDerivAt_sq (t : 𝕜) : HasDerivAt (fun v => v ^ 2) (2 * t) t := by
  simpa using hasDerivAt_pow 2 t

variable [CharZero 𝕜]

/-- #14: two linear factors times a power of a binomial quadratic, closed form. -/
private theorem rubi1213r14Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" IntegrationRec43.rubi1213r14Nondeg.conditions
      IntegrationRec43.rubi1213r14Nondeg.body IntegrationRec43.rubi1213r14Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationRec43.rubi1213r14Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, -, ⟨hc, hp⟩, hp3⟩ := hcs
  have hQ0 := hF.self_of_nhds
  have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hF.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, ?_⟩
  have h := ((hasDerivAt_next K (f := fun v => a + c * v ^ 2) hQ0
    (hasDerivAt_binomial a c t)).mul (hasDerivAt_line ((e * f + d * g) * (2 * p + 3))
      (2 * e * g * (p + 1)) t)).const_mul (2 * c * (p + 1) * (2 * p + 3))⁻¹
  convert h using 1
  · funext v; simp only [Pi.mul_apply]; ring
  simp only [K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := 2 * c * (p + 1) * (2 * p + 3))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) hp) hp3)
  generalize (2 * c * (p + 1) * (2 * p + 3))⁻¹ = k0 at hk0 ⊢
  generalize P.pow (a + c * t ^ 2) p = W
  linear_combination (-((d + e * t) * (f + g * t) * W)) * hk0 - 2 * k0 * (p + 1) * W * h0

theorem rubi1213r14Nondeg_holdsF_real : IntegrationRec43.rubi1213r14Nondeg.HoldsF .real :=
  rubi1213r14Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1213r14Nondeg_holdsF_complex : IntegrationRec43.rubi1213r14Nondeg.HoldsF .complex :=
  rubi1213r14Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #13: two linear factors times a power of a quadratic, closed form. -/
private theorem rubi1213r13Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" IntegrationRec44.rubi1213r13Nondeg.conditions
      IntegrationRec44.rubi1213r13Nondeg.body IntegrationRec44.rubi1213r13Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationRec44.rubi1213r13Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g"
    = g, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, -, ⟨hc, hp⟩, hp3⟩ := hcs
  have hQ0 := hF.self_of_nhds
  have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hF.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, ?_⟩
  have h := ((hasDerivAt_next K (f := fun v => a + b * v + c * v ^ 2) hQ0
    (hasDerivAt_trinomial a b c t)).mul (hasDerivAt_line
      (-(b * e * g * (p + 2) + -(c * (e * f + d * g) * (2 * p + 3)))) (2 * c * e * g * (p + 1))
      t)).const_mul (2 * c ^ 2 * (p + 1) * (2 * p + 3))⁻¹
  convert h using 1
  · funext v; simp only [Pi.mul_apply]; ring
  simp only [K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := 2 * c ^ 2 * (p + 1) * (2 * p + 3))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) hp) hp3)
  generalize (2 * c ^ 2 * (p + 1) * (2 * p + 3))⁻¹ = k0 at hk0 ⊢
  generalize P.pow (a + b * t + c * t ^ 2) p = W
  linear_combination (-((d + e * t) * (f + g * t) * W)) * hk0 + k0 * (p + 1) * W * h0

theorem rubi1213r13Nondeg_holdsF_real : IntegrationRec44.rubi1213r13Nondeg.HoldsF .real :=
  rubi1213r13Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1213r13Nondeg_holdsF_complex : IntegrationRec44.rubi1213r13Nondeg.HoldsF .complex :=
  rubi1213r13Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #18: the residual version of #14. -/
private theorem rubi1213r18Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1213r18Nondeg.conditions
      IntegrationNum1.rubi1213r18Nondeg.body IntegrationNum1.rubi1213r18Nondeg.result
      IntegrationNum1.rubi1213r18Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1213r18Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, ⟨hc, hp⟩, hp3⟩ := hcs
  have hQ0 := hF.self_of_nhds
  have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hF.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((hasDerivAt_next K (f := fun v => a + c * v ^ 2) hQ0
    (hasDerivAt_binomial a c t)).mul (hasDerivAt_line ((e * f + d * g) * (2 * p + 3))
      (2 * e * g * (p + 1)) t)).const_mul (2 * c * (p + 1) * (2 * p + 3))⁻¹).add
    (hΦ.const_mul (-((a * e * g + -(c * d * f * (2 * p + 3))) * (c * (2 * p + 3))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := 2 * c * (p + 1) * (2 * p + 3))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) hp) hp3)
  generalize (2 * c * (p + 1) * (2 * p + 3))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ (a := c * (2 * p + 3))
    (mul_ne_zero hc hp3)
  generalize (c * (2 * p + 3))⁻¹ = k1 at hk1 ⊢
  generalize P.pow (a + c * t ^ 2) p = W
  have hk : k1 = 2 * (p + 1) * k0 := by
    linear_combination (2 * (p + 1) * k0) * hk1 - k1 * hk0
  linear_combination (-((d + e * t) * (f + g * t) * W)) * hk0 +
    (a * e * g + -(c * d * f * (2 * p + 3))) * W * hk

theorem rubi1213r18Nondeg_holdsF_real : IntegrationNum1.rubi1213r18Nondeg.HoldsF .real :=
  rubi1213r18Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1213r18Nondeg_holdsF_complex : IntegrationNum1.rubi1213r18Nondeg.HoldsF .complex :=
  rubi1213r18Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #17: the residual version of #13. -/
private theorem rubi1213r17Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1213r17Nondeg.conditions
      IntegrationNum1.rubi1213r17Nondeg.body IntegrationNum1.rubi1213r17Nondeg.result
      IntegrationNum1.rubi1213r17Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1213r17Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g"
    = g, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, ⟨hc, hp⟩, hp3⟩ := hcs
  have hQ0 := hF.self_of_nhds
  have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hF.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((hasDerivAt_next K (f := fun v => a + b * v + c * v ^ 2) hQ0
    (hasDerivAt_trinomial a b c t)).mul (hasDerivAt_line
      (-(b * e * g * (p + 2) + -(c * (e * f + d * g) * (2 * p + 3)))) (2 * c * e * g * (p + 1))
      t)).const_mul (2 * c ^ 2 * (p + 1) * (2 * p + 3))⁻¹).add
    (hΦ.const_mul ((b ^ 2 * e * g * (p + 2) + -(2 * a * c * e * g) + c *
      (2 * c * d * f + -(b * (e * f + d * g))) * (2 * p + 3)) * (2 * c ^ 2 * (2 * p + 3))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := 2 * c ^ 2 * (p + 1) * (2 * p + 3))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) hp) hp3)
  generalize (2 * c ^ 2 * (p + 1) * (2 * p + 3))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ (a := 2 * c ^ 2 * (2 * p + 3))
    (mul_ne_zero (mul_ne_zero two_ne_zero hc) hp3)
  generalize (2 * c ^ 2 * (2 * p + 3))⁻¹ = k1 at hk1 ⊢
  generalize P.pow (a + b * t + c * t ^ 2) p = W
  have hk : k1 = (p + 1) * k0 := by linear_combination ((p + 1) * k0) * hk1 - k1 * hk0
  linear_combination (-((d + e * t) * (f + g * t) * W)) * hk0 -
    (b ^ 2 * e * g * (p + 2) + -(2 * a * c * e * g) + c * (2 * c * d * f + -(b * (e * f + d * g)))
    * (2 * p + 3)) * W * hk

theorem rubi1213r17Nondeg_holdsF_real : IntegrationNum1.rubi1213r17Nondeg.HoldsF .real :=
  rubi1213r17Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1213r17Nondeg_holdsF_complex : IntegrationNum1.rubi1213r17Nondeg.HoldsF .complex :=
  rubi1213r17Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #16: raising the exponent of a binomial quadratic. -/
private theorem rubi1213r16Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1213r16Nondeg.conditions
      IntegrationNum1.rubi1213r16Nondeg.body IntegrationNum1.rubi1213r16Nondeg.result
      IntegrationNum1.rubi1213r16Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1213r16Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, ⟨ha, hc⟩, hp⟩ := hcs
  have hQ0 := hF.self_of_nhds
  have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hF.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((hasDerivAt_next K (f := fun v => a + c * v ^ 2) hQ0
    (hasDerivAt_binomial a c t)).mul (hasDerivAt_line (a * (e * f + d * g))
      (-(c * d * f + -(a * e * g))) t)).const_mul (2 * a * c * (p + 1))⁻¹).add
    (hΦ.const_mul (-((a * e * g + -(c * d * f * (2 * p + 3))) * (2 * a * c * (p + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := 2 * a * c * (p + 1))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ha) hc) hp)
  generalize (2 * a * c * (p + 1))⁻¹ = k0 at hk0 ⊢
  generalize P.pow (a + c * t ^ 2) p = W
  linear_combination (-((d + e * t) * (f + g * t) * W)) * hk0

theorem rubi1213r16Nondeg_holdsF_real : IntegrationNum1.rubi1213r16Nondeg.HoldsF .real :=
  rubi1213r16Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1213r16Nondeg_holdsF_complex : IntegrationNum1.rubi1213r16Nondeg.HoldsF .complex :=
  rubi1213r16Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #15: raising the exponent of the quadratic. -/
private theorem rubi1213r15Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1213r15Nondeg.conditions
      IntegrationNum1.rubi1213r15Nondeg.body IntegrationNum1.rubi1213r15Nondeg.result
      IntegrationNum1.rubi1213r15Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1213r15Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g"
    = g, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, ⟨hc, hp⟩, hd⟩ := hcs
  have hQ0 := hF.self_of_nhds
  have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hF.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((hasDerivAt_next K (f := fun v => a + b * v + c * v ^ 2) hQ0
    (hasDerivAt_trinomial a b c t)).mul (hasDerivAt_line
      (-(2 * a * c * (e * f + d * g) + -(b * (c * d * f + a * e * g))))
      (b ^ 2 * e * g + -(b * c * (e * f + d * g)) + 2 * c * (c * d * f + -(a * e * g)))
      t)).const_mul (c * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹).add
    (hΦ.const_mul (-((b ^ 2 * e * g * (p + 2) + -(2 * a * c * e * g) + c *
      (2 * c * d * f + -(b * (e * f + d * g))) * (2 * p + 3)) *
      (c * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := c * (p + 1) * (b ^ 2 + -(4 * a * c)))
    (mul_ne_zero (mul_ne_zero hc hp) hd)
  generalize (c * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹ = k0 at hk0 ⊢
  generalize P.pow (a + b * t + c * t ^ 2) p = W
  linear_combination (-((d + e * t) * (f + g * t) * W)) * hk0

theorem rubi1213r15Nondeg_holdsF_real : IntegrationNum1.rubi1213r15Nondeg.HoldsF .real :=
  rubi1213r15Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1213r15Nondeg_holdsF_complex : IntegrationNum1.rubi1213r15Nondeg.HoldsF .complex :=
  rubi1213r15Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #34: raising the exponent of the quadratic under `x^2`. -/
private theorem rubi1213r34Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1213r34Nondeg.conditions
      IntegrationNum1.rubi1213r34Nondeg.body IntegrationNum1.rubi1213r34Nondeg.result
      IntegrationNum1.rubi1213r34Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1213r34Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "f" = f, env "g" = g, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, ⟨ha, hc⟩, hp⟩ := hcs
  have hQ0 := hF.self_of_nhds
  have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hF.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((((hasDerivAt_next K (f := fun v => a + c * v ^ 2) hQ0
    (hasDerivAt_binomial a c t)).mul (hasDerivAt_line (a * g) (-(c * f)) t)).mul
      (hasDerivAt_sq t)).const_mul (2 * a * c * (p + 1))⁻¹).add
    (hΦ.const_mul (-(2 * a * c * (p + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply, K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := 2 * a * c * (p + 1))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ha) hc) hp)
  generalize (2 * a * c * (p + 1))⁻¹ = k0 at hk0 ⊢
  generalize P.pow (a + c * t ^ 2) p = W
  linear_combination (-(t ^ 2 * (f + g * t) * W)) * hk0

theorem rubi1213r34Nondeg_holdsF_real : IntegrationNum1.rubi1213r34Nondeg.HoldsF .real :=
  rubi1213r34Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1213r34Nondeg_holdsF_complex : IntegrationNum1.rubi1213r34Nondeg.HoldsF .complex :=
  rubi1213r34Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #35: `x^2` as a multiple of the quadratic and a constant. -/
private theorem rubi1213r35Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1213r35Nondeg.conditions
      IntegrationNum1.rubi1213r35Nondeg.body IntegrationNum1.rubi1213r35Nondeg.result
      IntegrationNum1.rubi1213r35Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1213r35Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "f" = f, env "g" = g, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hc⟩ := hcs
  have hQ0 := hF.self_of_nhds
  have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hF.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul c⁻¹).add (h2.const_mul (-(a * c⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_one p hQn]
  have hk := mul_inv_cancel₀ hc
  linear_combination (-(t ^ 2 * (f + g * t) * P.pow (a + c * t ^ 2) p)) * hk

theorem rubi1213r35Nondeg_holdsF_real : IntegrationNum1.rubi1213r35Nondeg.HoldsF .real :=
  rubi1213r35Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1213r35Nondeg_holdsF_complex : IntegrationNum1.rubi1213r35Nondeg.HoldsF .complex :=
  rubi1213r35Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #24: the closed form when `e` times the linear factor divides the quadratic. -/
private theorem rubi1213r24Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" IntegrationRec46.rubi1213r24Nondeg.conditions
      IntegrationRec46.rubi1213r24Nondeg.body IntegrationRec46.rubi1213r24Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationRec46.rubi1213r24Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g"
    = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, hm, ⟨hc, hn⟩, he⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, ?_⟩
  have h := ((K.hasDerivAt_affine hD0).mul (hasDerivAt_next K (f := fun v => a + b * v + c * v ^ 2)
    hQ0
    (hasDerivAt_trinomial a b c t))).const_mul (g * (c * (m + 2 * p + 2))⁻¹)
  convert h using 1
  · funext v; simp only [Pi.mul_apply]; ring
  simp only [K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := c * (m + 2 * p + 2))
    (mul_ne_zero hc hn)
  generalize (c * (m + 2 * p + 2))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  simp only [div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  have hX : e ^ 2 * ((a + b * t + c * t ^ 2) * Di) = c * e * t + b * e + -(c * d) := by
    linear_combination Di * h0 + (c * e * t + b * e + -(c * d)) * hDi
  apply mul_left_cancel₀ he
  linear_combination (-(e * (f + g * t) * U * W)) * hk0 - k0 * g * m * U * W * hX + k0 * U * W * hm

theorem rubi1213r24Nondeg_holdsF_real : IntegrationRec46.rubi1213r24Nondeg.HoldsF .real :=
  rubi1213r24Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1213r24Nondeg_holdsF_complex : IntegrationRec46.rubi1213r24Nondeg.HoldsF .complex :=
  rubi1213r24Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #25: the case `b = 0` of #24. -/
private theorem rubi1213r25Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" IntegrationRec45.rubi1213r25Nondeg.conditions
      IntegrationRec45.rubi1213r25Nondeg.body IntegrationRec45.rubi1213r25Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationRec45.rubi1213r25Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, hm, ⟨hc, hn⟩, he⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, ?_⟩
  have h := ((K.hasDerivAt_affine hD0).mul (hasDerivAt_next K (f := fun v => a + c * v ^ 2) hQ0
    (hasDerivAt_binomial a c t))).const_mul (g * (c * (m + 2 * p + 2))⁻¹)
  convert h using 1
  · funext v; simp only [Pi.mul_apply]; ring
  simp only [K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := c * (m + 2 * p + 2))
    (mul_ne_zero hc hn)
  generalize (c * (m + 2 * p + 2))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  simp only [div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  have hX : e ^ 2 * ((a + c * t ^ 2) * Di) = c * e * t + -(c * d) := by
    linear_combination Di * h0 + (c * e * t + -(c * d)) * hDi
  apply mul_left_cancel₀ he
  linear_combination (-(e * (f + g * t) * U * W)) * hk0 - k0 * g * m * U * W * hX + c * k0 * U * W
    * hm

theorem rubi1213r25Nondeg_holdsF_real : IntegrationRec45.rubi1213r25Nondeg.HoldsF .real :=
  rubi1213r25Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1213r25Nondeg_holdsF_complex : IntegrationRec45.rubi1213r25Nondeg.HoldsF .complex :=
  rubi1213r25Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #32: the residual version of #24. -/
private theorem rubi1213r32Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1213r32Nondeg.conditions
      IntegrationNum1.rubi1213r32Nondeg.body IntegrationNum1.rubi1213r32Nondeg.result
      IntegrationNum1.rubi1213r32Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1213r32Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g"
    = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, -, -, ⟨hc, hn⟩, ⟨-, he⟩, -⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((K.hasDerivAt_affine hD0).mul (hasDerivAt_next K
    (f := fun v => a + b * v + c * v ^ 2) hQ0
    (hasDerivAt_trinomial a b c t))).const_mul (g * (c * (m + 2 * p + 2))⁻¹)).add
    (hΦ.const_mul ((m * (g * (c * d + -(b * e)) + c * e * f) + e * (p + 1) *
      (2 * c * f + -(b * g))) * (c * e * (m + 2 * p + 2))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := c * (m + 2 * p + 2))
    (mul_ne_zero hc hn)
  generalize (c * (m + 2 * p + 2))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ (a := c * e * (m + 2 * p + 2))
    (mul_ne_zero (mul_ne_zero hc he) hn)
  generalize (c * e * (m + 2 * p + 2))⁻¹ = k1 at hk1 ⊢
  have hDi := mul_inv_cancel₀ hDn
  simp only [div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  have hX : e ^ 2 * ((a + b * t + c * t ^ 2) * Di) = c * e * t + b * e + -(c * d) := by
    linear_combination Di * h0 + (c * e * t + b * e + -(c * d)) * hDi
  have hk : k0 = e * k1 := by linear_combination (e * k1) * hk0 - k0 * hk1
  apply mul_left_cancel₀ he
  linear_combination (-(e * (f + g * t) * U * W)) * hk0 - k0 * g * m * U * W * hX +
    (m * (g * (c * d + -(b * e)) + c * e * f) + e * (p + 1) * (2 * c * f + -(b * g))) * U * W * hk

theorem rubi1213r32Nondeg_holdsF_real : IntegrationNum1.rubi1213r32Nondeg.HoldsF .real :=
  rubi1213r32Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1213r32Nondeg_holdsF_complex : IntegrationNum1.rubi1213r32Nondeg.HoldsF .complex :=
  rubi1213r32Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #33: the residual version of #25. -/
private theorem rubi1213r33Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1213r33Nondeg.conditions
      IntegrationNum1.rubi1213r33Nondeg.body IntegrationNum1.rubi1213r33Nondeg.result
      IntegrationNum1.rubi1213r33Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1213r33Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, -, -, ⟨hc, hn⟩, he, -⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((K.hasDerivAt_affine hD0).mul (hasDerivAt_next K (f := fun v => a + c * v ^ 2) hQ0
    (hasDerivAt_binomial a c t))).const_mul (g * (c * (m + 2 * p + 2))⁻¹)).add
    (hΦ.const_mul ((m * (d * g + e * f) + 2 * e * f * (p + 1)) * (e * (m + 2 * p + 2))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := c * (m + 2 * p + 2))
    (mul_ne_zero hc hn)
  generalize (c * (m + 2 * p + 2))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ (a := e * (m + 2 * p + 2))
    (mul_ne_zero he hn)
  generalize (e * (m + 2 * p + 2))⁻¹ = k1 at hk1 ⊢
  have hDi := mul_inv_cancel₀ hDn
  simp only [div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  have hX : e ^ 2 * ((a + c * t ^ 2) * Di) = c * e * t + -(c * d) := by
    linear_combination Di * h0 + (c * e * t + -(c * d)) * hDi
  have hk : c * k0 = e * k1 := by linear_combination (e * k1) * hk0 - (c * k0) * hk1
  apply mul_left_cancel₀ he
  linear_combination (-(e * (f + g * t) * U * W)) * hk0 - k0 * g * m * U * W * hX +
    (m * (d * g + e * f) + 2 * e * f * (p + 1)) * U * W * hk

theorem rubi1213r33Nondeg_holdsF_real : IntegrationNum1.rubi1213r33Nondeg.HoldsF .real :=
  rubi1213r33Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1213r33Nondeg_holdsF_complex : IntegrationNum1.rubi1213r33Nondeg.HoldsF .complex :=
  rubi1213r33Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #26: raising the exponent of the quadratic and lowering that of the linear factor. -/
private theorem rubi1213r26Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationRec108.rubi1213r26Nondeg.conditions
      IntegrationRec108.rubi1213r26Nondeg.body IntegrationRec108.rubi1213r26Nondeg.result
      IntegrationRec108.rubi1213r26Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationRec108.rubi1213r26Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g"
    = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, -, -, ⟨hc, hp⟩, hL⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hDm1 := hD.mono fun v hv => K.defined_add_neg_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((K.hasDerivAt_affine hD0).mul (hasDerivAt_next K
    (f := fun v => a + b * v + c * v ^ 2) hQ0
    (hasDerivAt_trinomial a b c t))).const_mul ((g * (c * d + -(b * e)) + c * e * f) *
      (c * (p + 1) * (2 * c * d + -(b * e)))⁻¹)).add
    (hΦ.const_mul (-(e * (m * (g * (c * d + -(b * e)) + c * e * f) + e * (p + 1) *
      (2 * c * f + -(b * g))) * (c * (p + 1) * (2 * c * d + -(b * e)))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_neg_one m hDn, K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := c * (p + 1) * (2 * c * d + -(b * e)))
    (mul_ne_zero (mul_ne_zero hc hp) hL)
  generalize (c * (p + 1) * (2 * c * d + -(b * e)))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  simp only [div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  have hX : e ^ 2 * ((a + b * t + c * t ^ 2) * Di) = c * e * t + b * e + -(c * d) := by
    linear_combination Di * h0 + (c * e * t + b * e + -(c * d)) * hDi
  linear_combination (-((f + g * t) * U * W)) * hk0 +
    k0 * (p + 1) * (2 * c * f + -(b * g)) * U * W * hX

theorem rubi1213r26Nondeg_holdsF_real : IntegrationRec108.rubi1213r26Nondeg.HoldsF .real :=
  rubi1213r26Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1213r26Nondeg_holdsF_complex : IntegrationRec108.rubi1213r26Nondeg.HoldsF .complex :=
  rubi1213r26Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #27: the case `b = 0` of #26. -/
private theorem rubi1213r27Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1213r27Nondeg.conditions
      IntegrationNum1.rubi1213r27Nondeg.body IntegrationNum1.rubi1213r27Nondeg.result
      IntegrationNum1.rubi1213r27Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1213r27Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, -, -, ⟨hc, hd⟩, hp⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hDm1 := hD.mono fun v hv => K.defined_add_neg_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((K.hasDerivAt_affine hD0).mul (hasDerivAt_next K (f := fun v => a + c * v ^ 2) hQ0
    (hasDerivAt_binomial a c t))).const_mul ((d * g + e * f) * (2 * c * d * (p + 1))⁻¹)).add
    (hΦ.const_mul (-(e * (m * (d * g + e * f) + 2 * e * f * (p + 1)) * (2 * c * d * (p + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_neg_one m hDn, K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := 2 * c * d * (p + 1))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) hd) hp)
  generalize (2 * c * d * (p + 1))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  simp only [div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  have hX : e ^ 2 * ((a + c * t ^ 2) * Di) = c * e * t + -(c * d) := by
    linear_combination Di * h0 + (c * e * t + -(c * d)) * hDi
  linear_combination (-((f + g * t) * U * W)) * hk0 + 2 * k0 * (p + 1) * f * U * W * hX

theorem rubi1213r27Nondeg_holdsF_real : IntegrationNum1.rubi1213r27Nondeg.HoldsF .real :=
  rubi1213r27Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1213r27Nondeg_holdsF_complex : IntegrationNum1.rubi1213r27Nondeg.HoldsF .complex :=
  rubi1213r27Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #59: raising the exponent of the quadratic, with a linear residual factor. -/
private theorem rubi1213r59Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1213r59Nondeg.conditions
      IntegrationNum1.rubi1213r59Nondeg.body IntegrationNum1.rubi1213r59Nondeg.result
      IntegrationNum1.rubi1213r59Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1213r59Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, -, -, -, ⟨ha, hc⟩, hp⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hDm1 := hD.mono fun v hv => K.defined_add_neg_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((((K.hasDerivAt_affine hD0).mul (hasDerivAt_next K (f := fun v => a + c * v ^ 2) hQ0
    (hasDerivAt_binomial a c t))).mul
      (hasDerivAt_line (a * g) (-(c * f)) t)).const_mul ((2 * a * c * (p + 1))⁻¹)).add
    (hΦ.const_mul (-(2 * a * c * (p + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply, K.pow_add_neg_one m hDn, K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := 2 * a * c * (p + 1))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ha) hc) hp)
  generalize (2 * a * c * (p + 1))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  simp only [div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  linear_combination (-((f + g * t) * U * W)) * hk0 -
    k0 * U * W * (a + c * t ^ 2) * c * f * (2 * p + 3) * hDi

theorem rubi1213r59Nondeg_holdsF_real : IntegrationNum1.rubi1213r59Nondeg.HoldsF .real :=
  rubi1213r59Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1213r59Nondeg_holdsF_complex : IntegrationNum1.rubi1213r59Nondeg.HoldsF .complex :=
  rubi1213r59Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #61: raising the exponent of the quadratic, keeping that of the linear factor. -/
private theorem rubi1213r61Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1213r61Nondeg.conditions
      IntegrationNum1.rubi1213r61Nondeg.body IntegrationNum1.rubi1213r61Nondeg.result
      IntegrationNum1.rubi1213r61Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1213r61Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, -, -, ⟨⟨ha, hc⟩, hp⟩, hr⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((((hasDerivAt_next K (f := fun v => d + e * v) hD0 (hasDerivAt_line d e t)).mul
    (hasDerivAt_next K (f := fun v => a + c * v ^ 2) hQ0
    (hasDerivAt_binomial a c t))).mul
      (hasDerivAt_line (f * a * c * e + -(a * g * c * d)) (c * (c * d * f + a * e * g))
        t)).const_mul (-(2 * a * c * (p + 1) * (c * d ^ 2 + a * e ^ 2))⁻¹)).add
    (hΦ.const_mul ((2 * a * c * (p + 1) * (c * d ^ 2 + a * e ^ 2))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply, K.pow_add_one m hDn, K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := 2 * a * c * (p + 1) * (c * d ^ 2 + a * e ^ 2))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ha) hc) hp) hr)
  generalize (2 * a * c * (p + 1) * (c * d ^ 2 + a * e ^ 2))⁻¹ = k0 at hk0 ⊢
  generalize P.pow (d + e * t) m = U, P.pow (a + c * t ^ 2) p = W
  linear_combination (-((f + g * t) * U * W)) * hk0

theorem rubi1213r61Nondeg_holdsF_real : IntegrationNum1.rubi1213r61Nondeg.HoldsF .real :=
  rubi1213r61Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1213r61Nondeg_holdsF_complex : IntegrationNum1.rubi1213r61Nondeg.HoldsF .complex :=
  rubi1213r61Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #1: the closed form with a monomial factor. -/
private theorem rubi1213r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" IntegrationRec40.rubi1213r1Nondeg.conditions
      IntegrationRec40.rubi1213r1Nondeg.body IntegrationRec40.rubi1213r1Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationRec40.rubi1213r1Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "e" = e, env "f" = f, env "g" = g, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, -, hc, hn⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, ?_⟩
  have hq : HasDerivAt (fun v => b * v + c * v ^ 2) (b + 2 * c * t) t := by
    simpa using hasDerivAt_trinomial 0 b c t
  have h := ((K.hasDerivAt_scale hD0).mul (hasDerivAt_next K hQ0 hq)).const_mul
    (g * (c * (m + 2 * p + 2))⁻¹)
  convert h using 1
  · funext v; simp only [Pi.mul_apply]; ring
  simp only [K.pow_add_one p hQn]
  have hk := mul_inv_cancel₀ (mul_ne_zero hc hn)
  generalize (c * (m + 2 * p + 2))⁻¹ = k at hk ⊢
  have hDi := mul_inv_cancel₀ hDn
  simp only [div_inv]
  generalize P.pow (e * t) m = U, P.pow (b * t + c * t ^ 2) p = W
  generalize (e * t)⁻¹ = Di at hDi ⊢
  linear_combination (-((f + g * t) * U * W)) * hk - k * U * W * h0 -
    g * k * m * U * W * (b + c * t) * hDi

theorem rubi1213r1Nondeg_holdsF_real : IntegrationRec40.rubi1213r1Nondeg.HoldsF .real :=
  rubi1213r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1213r1Nondeg_holdsF_complex : IntegrationRec40.rubi1213r1Nondeg.HoldsF .complex :=
  rubi1213r1Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #20: the quadratic factors as `(d + e x) (a / d + c x / e)`. -/
private theorem rubi1213r20Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationRec48.rubi1213r20Nondeg.conditions
      IntegrationRec48.rubi1213r20Nondeg.body IntegrationRec48.rubi1213r20Nondeg.result
      IntegrationRec48.rubi1213r20Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationRec48.rubi1213r20Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g"
    = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, hp, hd, he⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  obtain ⟨n, rfl⟩ := eq_intCast hp
  have hfac : ∀ x : 𝕜, a + b * x + c * x ^ 2 = (d + e * x) * (a * d⁻¹ + c * e⁻¹ * x) := by
    intro x
    field_simp
    linear_combination (-x) * h0
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (a * d⁻¹ + c * e⁻¹ * x) n := hQ.mono fun x hx =>
    K.int_defined _ n (right_ne_zero_of_mul (hfac x ▸ K.ne_zero _ _ hx))
  have hDp := hD.mono fun x hx => K.defined_add_int n hx
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  linear_combination (-(f + g * t)) * pow_split K ⟨n, rfl⟩ (K.ne_zero _ _ hD.self_of_nhds) (hfac t)
    (m := m)

theorem rubi1213r20Nondeg_holdsF_real : IntegrationRec48.rubi1213r20Nondeg.HoldsF .real :=
  rubi1213r20Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1213r20Nondeg_holdsF_complex : IntegrationRec48.rubi1213r20Nondeg.HoldsF .complex :=
  rubi1213r20Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #36: the quadratic factors as `(f + g x) (a / f + c x / g)`. -/
private theorem rubi1213r36Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1213r36Nondeg.conditions
      IntegrationNum1.rubi1213r36Nondeg.body IntegrationNum1.rubi1213r36Nondeg.result
      IntegrationNum1.rubi1213r36Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1213r36Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g"
    = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, hp, hf, hg⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  obtain ⟨n, rfl⟩ := eq_intCast hp
  have hfac : ∀ x : 𝕜, a + b * x + c * x ^ 2 = (f + g * x) * (a * f⁻¹ + c * g⁻¹ * x) := by
    intro x
    field_simp
    linear_combination (-x) * h0
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (a * f⁻¹ + c * g⁻¹ * x) n := hQ.mono fun x hx =>
    K.int_defined _ n (right_ne_zero_of_mul (hfac x ▸ K.ne_zero _ _ hx))
  have hL : ∀ᶠ x in 𝓝 t, f + g * x ≠ 0 := hQ.mono fun x hx =>
    left_ne_zero_of_mul (hfac x ▸ K.ne_zero _ _ hx)
  have hLp : ∀ᶠ x in 𝓝 t, P.powDefined (f + g * x) (n + 1) := hL.mono fun x hx => by
    exact_mod_cast K.int_defined _ (n + 1) hx
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  rw [K.pow_add_one _ hL.self_of_nhds, K.pow_int, K.pow_int, K.pow_int, hfac t, mul_zpow]
  ring

theorem rubi1213r36Nondeg_holdsF_real : IntegrationNum1.rubi1213r36Nondeg.HoldsF .real :=
  rubi1213r36Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1213r36Nondeg_holdsF_complex : IntegrationNum1.rubi1213r36Nondeg.HoldsF .complex :=
  rubi1213r36Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #37: the case `b = 0` of #36. The conditions force `p` to be an integer. -/
private theorem rubi1213r37Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1213r37Nondeg.conditions
      IntegrationNum1.rubi1213r37Nondeg.body IntegrationNum1.rubi1213r37Nondeg.result
      IntegrationNum1.rubi1213r37Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1213r37Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, -, -, hp, hf, hg⟩ := hcs
  replace hp : ∃ n, I.toInt? p = some n :=
    hp.elim id fun h => ⟨-1, h ▸ toInt?_neg_one I⟩
  obtain ⟨hD, hQ⟩ := hF
  obtain ⟨n, rfl⟩ := eq_intCast hp
  have hfac : ∀ x : 𝕜, a + c * x ^ 2 = (f + g * x) * (a * f⁻¹ + c * g⁻¹ * x) := by
    intro x
    field_simp
    linear_combination (-x) * h0
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (a * f⁻¹ + c * g⁻¹ * x) n := hQ.mono fun x hx =>
    K.int_defined _ n (right_ne_zero_of_mul (hfac x ▸ K.ne_zero _ _ hx))
  have hL : ∀ᶠ x in 𝓝 t, f + g * x ≠ 0 := hQ.mono fun x hx =>
    left_ne_zero_of_mul (hfac x ▸ K.ne_zero _ _ hx)
  have hLp : ∀ᶠ x in 𝓝 t, P.powDefined (f + g * x) (n + 1) := hL.mono fun x hx => by
    exact_mod_cast K.int_defined _ (n + 1) hx
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  rw [K.pow_add_one _ hL.self_of_nhds, K.pow_int, K.pow_int, K.pow_int, hfac t, mul_zpow]
  ring

theorem rubi1213r37Nondeg_holdsF_real : IntegrationNum1.rubi1213r37Nondeg.HoldsF .real :=
  rubi1213r37Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1213r37Nondeg_holdsF_complex : IntegrationNum1.rubi1213r37Nondeg.HoldsF .complex :=
  rubi1213r37Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #21: the case `b = 0` of #20, also at a non-integer exponent. -/
private theorem rubi1213r21Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
  (S : SplitsPower I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1213r21Nondeg.conditions
      IntegrationNum1.rubi1213r21Nondeg.body IntegrationNum1.rubi1213r21Nondeg.result
      IntegrationNum1.rubi1213r21Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1213r21Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, h1, h2, -, hd, he⟩ := hcs
  have key : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + p) ∧
      P.powDefined (a * d⁻¹ + c * e⁻¹ * x) p ∧
      P.pow (d + e * x) (m + p) * P.pow (a * d⁻¹ + c * e⁻¹ * x) p =
        P.pow (d + e * x) m * P.pow (a + c * x ^ 2) p := by
    refine (hF.1.and hF.2).mono fun x ⟨hD, hQ⟩ => ?_
    by_cases hp : ∃ n, I.toInt? p = some n
    · obtain ⟨n, rfl⟩ := eq_intCast hp
      have hfac := binomial_factor h0 hd he x
      exact ⟨K.defined_add_int n hD,
        K.int_defined _ n (right_ne_zero_of_mul (hfac ▸ K.ne_zero _ _ hQ)),
        pow_split K ⟨n, rfl⟩ (K.ne_zero _ _ hD) hfac⟩
    · exact S a c d e m p x h0 (h1.resolve_left hp) (h2.resolve_left hp) he
        (fun ⟨n, hn⟩ => hp ⟨n, (I.toInt?_eq _ _).2 hn⟩) hD hQ
  refine ⟨⟨key.mono fun x h => h.1, by tauto, key.mono fun x h => h.2.1⟩, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  linear_combination (-(f + g * t)) * key.self_of_nhds.2.2

theorem rubi1213r21Nondeg_holdsF_real : IntegrationNum1.rubi1213r21Nondeg.HoldsF .real :=
  rubi1213r21Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real splitsPower_real

theorem rubi1213r21Nondeg_holdsF_complex : IntegrationNum1.rubi1213r21Nondeg.HoldsF .complex :=
  rubi1213r21Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex splitsPower_complex

omit [CharZero 𝕜] in
/-- #19: the quadratic factors as `(e x) (b + c x) / e`. -/
private theorem rubi1213r19Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationRec48.rubi1213r19Nondeg.conditions
      IntegrationRec48.rubi1213r19Nondeg.body IntegrationRec48.rubi1213r19Nondeg.result
      IntegrationRec48.rubi1213r19Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationRec48.rubi1213r19Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "e" = e, env "f" = f, env "g" = g, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hp, hep, hep0⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  obtain ⟨n, rfl⟩ := eq_intCast hp
  have hfac : ∀ x : 𝕜, b * x + c * x ^ 2 = x * (b + c * x) := fun x => by ring
  have hDp := hD.mono fun x hx => K.defined_add_int n hx
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (b + c * x) n := hQ.mono fun x hx =>
    K.int_defined _ n (right_ne_zero_of_mul (hfac x ▸ K.ne_zero _ _ hx))
  refine ⟨⟨hDp, hY⟩, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  convert hΦ.const_mul (P.pow e n)⁻¹ using 1
  rw [K.pow_add_int _ _ _ (K.ne_zero _ _ hD.self_of_nhds), hfac t]
  simp only [K.pow_int] at hep0 ⊢
  rw [mul_zpow, mul_zpow]
  field_simp

theorem rubi1213r19Nondeg_holdsF_real : IntegrationRec48.rubi1213r19Nondeg.HoldsF .real :=
  rubi1213r19Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1213r19Nondeg_holdsF_complex : IntegrationRec48.rubi1213r19Nondeg.HoldsF .complex :=
  rubi1213r19Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #102: the quadratic factors as `x (b + c x)`. -/
private theorem rubi1213r102_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section1_2_1_3.rubi1213r102.conditions
      Rubi.Section1_2_1_3.rubi1213r102.body Rubi.Section1_2_1_3.rubi1213r102.result
      Rubi.Section1_2_1_3.rubi1213r102.integrals := by
  intro env hcs t hF
  simp [Rubi.Section1_2_1_3.rubi1213r102, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m"
    = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨hp, -, -, -⟩ := hcs
  obtain ⟨hDF, hQ⟩ := hF
  obtain ⟨n', rfl⟩ := eq_intCast hp
  have hfac : ∀ x : 𝕜, b * x + c * x ^ 2 = x * (b + c * x) := fun x => by ring
  have hx : ∀ᶠ x in 𝓝 t, P.powDefined x n' := hQ.mono fun x hx =>
    K.int_defined _ n' (left_ne_zero_of_mul (hfac x ▸ K.ne_zero _ _ hx))
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (b + c * x) n' := hQ.mono fun x hx =>
    K.int_defined _ n' (right_ne_zero_of_mul (hfac x ▸ K.ne_zero _ _ hx))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  rw [K.pow_int, K.pow_int, K.pow_int, hfac t, mul_zpow]
  ring

theorem rubi1213r102_holdsF_real : Rubi.Section1_2_1_3.rubi1213r102.HoldsF .real :=
  rubi1213r102_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1213r102_holdsF_complex : Rubi.Section1_2_1_3.rubi1213r102.HoldsF .complex :=
  rubi1213r102_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end OSR.Rubi.Section1_2_1_3List
