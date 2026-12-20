module

public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationRec40
public import OSR.IntegrationRec93
public import OSR.IntegrationRec10
public import OSR.IntegrationRec48
public import OSR.IntegrationRec2
public import OSR.Handoff.ConstantFactor
public import OSR.Handoff.Lp53QuadraticRepair
public import OSR.IntegrationRec42
public import OSR.IntegrationRec47
public import OSR.IntegrationRec119
public import OSR.IntegrationRec101
public import OSR.IntegrationRec23
public import OSR.IntegrationNum1.TrinomialProducts

@[expose] public section

/-! # RUBI 4.17.3.0 §1.2.1.2: a power of a linear times a power of a quadratic

Proofs under `fractional_powers/1` of rules whose v1 proofs cover integer exponents only.
Most are recurrences: the result is a product of shifted powers of `d + e x` and of the
quadratic, plus a multiple of the residual integral.  `hasDerivAt_pair` differentiates the
product, and what remains is a polynomial identity. -/

namespace OSR.Rubi.Section1_2_1_2

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The derivative of a product of integer shifts of two given powers. -/
private theorem hasDerivAt_pair {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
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

private theorem hasDerivAt_trinomial (a b c t : 𝕜) :
    HasDerivAt (fun v => a + b * v + c * v ^ 2) (b + 2 * c * t) t := by
  convert (((hasDerivAt_id' t).const_mul b).const_add a).add
    (((hasDerivAt_id' t).pow 2).const_mul c) using 1
  simp; ring

private theorem hasDerivAt_binomial (a c t : 𝕜) :
    HasDerivAt (fun v => a + c * v ^ 2) (2 * c * t) t := by
  convert ((((hasDerivAt_id' t).pow 2).const_mul c).const_add a) using 1
  simp; ring

private theorem hasDerivAt_line (r s t : 𝕜) : HasDerivAt (fun v => r + s * v) s t := by
  simpa using ((hasDerivAt_id' t).const_mul s).const_add r

private theorem shift_neg_one (u : 𝕜) : u ^ (-1 : ℤ) = u⁻¹ := zpow_neg_one u

private theorem inv_sq (v : 𝕜) : (v ^ 2)⁻¹ = v⁻¹ * v⁻¹ := by
  rw [sq, mul_inv]

private theorem div_inv (u v : 𝕜) : u / v = u * v⁻¹ := div_eq_mul_inv u v

variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #35: lowering the exponent of the quadratic. -/
private theorem rubi1212r35Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1212r35Nondeg.conditions
      IntegrationNum1.rubi1212r35Nondeg.body
      IntegrationNum1.rubi1212r35Nondeg.result IntegrationNum1.rubi1212r35Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1212r35Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, -, -, h1, -, he, -⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have he2 := pow_ne_zero 2 he
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  have hD2 := hD.mono fun v hv => K.defined_add_two hv
  have hQm1 := hQ.mono fun v hv => K.defined_add_neg_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m + 1) (p' := p) (1) (0) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul ((e * (m + p + 1))⁻¹)).add
    (hΦ.const_mul (-(c * p * (e ^ 2 * (m + p + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_two m hDn, K.pow_add_neg_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := e * (m + p + 1)) (mul_ne_zero he h1)
  generalize (e * (m + p + 1))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ (a := e ^ 2 * (m + p + 1)) (mul_ne_zero he2 h1)
  generalize (e ^ 2 * (m + p + 1))⁻¹ = k1 at hk1 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_zero, mul_one, zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  obtain rfl : k0 = e * k1 := by linear_combination (e * k1) * hk0 - k0 * hk1
  clear * - hk0 hk1 hDi hQi h0
  linear_combination (-(U * W)) * hk1 - e ^ 2 * k1 * (m + 1) * U * W * hDi -
    p * k1 * U * W * e ^ 2 * hQi + p * k1 * U * W * Qi * h0

theorem rubi1212r35Nondeg_holdsF_real : IntegrationNum1.rubi1212r35Nondeg.HoldsF .real :=
  rubi1212r35Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1212r35Nondeg_holdsF_complex : IntegrationNum1.rubi1212r35Nondeg.HoldsF .complex :=
  rubi1212r35Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #41: lowering the exponent of the linear factor by two. -/
private theorem rubi1212r41Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1212r41Nondeg.conditions
      IntegrationNum1.rubi1212r41Nondeg.body
      IntegrationNum1.rubi1212r41Nondeg.result IntegrationNum1.rubi1212r41Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1212r41Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, -, -, -, hc, hp⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hDm1 := hD.mono fun v hv => K.defined_add_neg_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  have hDm2 := hD.mono fun v hv => K.defined_add_neg_two hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m + -1) (p' := p + 1) (-1) (1) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul (e * (c * (p + 1))⁻¹)).add
    (hΦ.const_mul (-(e ^ 2 * (m + p) * (c * (p + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_neg_two m hDn, K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := c * (p + 1)) (mul_ne_zero hc hp)
  generalize (c * (p + 1))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, shift_neg_one, inv_sq, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  clear * - hk0 hDi hQi h0
  grind

theorem rubi1212r41Nondeg_holdsF_real : IntegrationNum1.rubi1212r41Nondeg.HoldsF .real :=
  rubi1212r41Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1212r41Nondeg_holdsF_complex : IntegrationNum1.rubi1212r41Nondeg.HoldsF .complex :=
  rubi1212r41Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #43: lowering the exponent of the linear factor. -/
private theorem rubi1212r43Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1212r43Nondeg.conditions
      IntegrationNum1.rubi1212r43Nondeg.body
      IntegrationNum1.rubi1212r43Nondeg.result IntegrationNum1.rubi1212r43Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1212r43Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, -, h1, -, hc, -⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hDm1 := hD.mono fun v hv => K.defined_add_neg_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m + -1) (p' := p + 1) (-1) (1) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul (e * (c * (m + 2 * p + 1))⁻¹)).add
    (hΦ.const_mul ((m + p) * (2 * c * d + -(b * e)) * (c * (m + 2 * p + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_neg_one m hDn]
  have hk0 := mul_inv_cancel₀ (a := c * (m + 2 * p + 1)) (mul_ne_zero hc h1)
  generalize (c * (m + 2 * p + 1))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, shift_neg_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  clear * - hk0 hDi hQi h0
  grind

theorem rubi1212r43Nondeg_holdsF_real : IntegrationNum1.rubi1212r43Nondeg.HoldsF .real :=
  rubi1212r43Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1212r43Nondeg_holdsF_complex : IntegrationNum1.rubi1212r43Nondeg.HoldsF .complex :=
  rubi1212r43Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #44: the case `b = 0` of #43. -/
private theorem rubi1212r44Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1212r44Nondeg.conditions
      IntegrationNum1.rubi1212r44Nondeg.body
      IntegrationNum1.rubi1212r44Nondeg.result IntegrationNum1.rubi1212r44Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1212r44Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, -, h1, -, hc, -⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hDm1 := hD.mono fun v hv => K.defined_add_neg_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m + -1) (p' := p + 1) (-1) (1) hD0 hQ0
    (hasDerivAt_binomial a c t) (by simp) (by simp)).const_mul (e * (c * (m + 2 * p + 1))⁻¹)).add
    (hΦ.const_mul (2 * c * d * (m + p) * (c * (m + 2 * p + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_neg_one m hDn]
  have hk0 := mul_inv_cancel₀ (a := c * (m + 2 * p + 1)) (mul_ne_zero hc h1)
  generalize (c * (m + 2 * p + 1))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, shift_neg_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  clear * - hk0 hDi hQi h0
  grind

theorem rubi1212r44Nondeg_holdsF_real : IntegrationNum1.rubi1212r44Nondeg.HoldsF .real :=
  rubi1212r44Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1212r44Nondeg_holdsF_complex : IntegrationNum1.rubi1212r44Nondeg.HoldsF .complex :=
  rubi1212r44Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #45: raising the exponent of the linear factor. -/
private theorem rubi1212r45Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1212r45Nondeg.conditions
      IntegrationNum1.rubi1212r45Nondeg.body
      IntegrationNum1.rubi1212r45Nondeg.result IntegrationNum1.rubi1212r45Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1212r45Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, -, h1, -, -, h2⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m) (p' := p + 1) (0) (1) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul
      (-(e * ((m + p + 1) * (2 * c * d + -(b * e)))⁻¹))).add
    (hΦ.const_mul (c * (m + 2 * p + 2) * ((m + p + 1) * (2 * c * d + -(b * e)))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_one m hDn]
  have hk0 := mul_inv_cancel₀ (a := (m + p + 1) * (2 * c * d + -(b * e))) (mul_ne_zero h1 h2)
  generalize ((m + p + 1) * (2 * c * d + -(b * e)))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_zero, mul_one, zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  clear * - hk0 hDi hQi h0
  grind

theorem rubi1212r45Nondeg_holdsF_real : IntegrationNum1.rubi1212r45Nondeg.HoldsF .real :=
  rubi1212r45Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1212r45Nondeg_holdsF_complex : IntegrationNum1.rubi1212r45Nondeg.HoldsF .complex :=
  rubi1212r45Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #55: a linear factor proportional to the derivative of the quadratic. -/
private theorem rubi1212r55Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" IntegrationRec42.rubi1212r55Nondeg.conditions
      IntegrationRec42.rubi1212r55Nondeg.body
      IntegrationRec42.rubi1212r55Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationRec42.rubi1212r55Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, hm, -, ⟨he, hp⟩, hd⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, ?_⟩
  have h := (hasDerivAt_pair K (m' := m + 1) (p' := p + 1) (1) (1) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul
      (2 * c * (e * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹)
  convert h using 1
  · funext v; ring
  have hk0 := mul_inv_cancel₀ (a := e * (p + 1) * (b ^ 2 + -(4 * a * c)))
    (mul_ne_zero (mul_ne_zero he hp) hd)
  generalize (e * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  obtain rfl : m = -2 * p - 3 := by linear_combination hm
  clear * - hk0 hDi hQi h0
  grind

theorem rubi1212r55Nondeg_holdsF_real : IntegrationRec42.rubi1212r55Nondeg.HoldsF .real :=
  rubi1212r55Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1212r55Nondeg_holdsF_complex : IntegrationRec42.rubi1212r55Nondeg.HoldsF .complex :=
  rubi1212r55Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #59: lowering the exponent of a linear factor proportional to the derivative. -/
private theorem rubi1212r59Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1212r59Nondeg.conditions
      IntegrationNum1.rubi1212r59Nondeg.body
      IntegrationNum1.rubi1212r59Nondeg.result IntegrationNum1.rubi1212r59Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1212r59Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, -, -, -, -, hb, hp⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hDm1 := hD.mono fun v hv => K.defined_add_neg_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  have hDm2 := hD.mono fun v hv => K.defined_add_neg_two hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m + -1) (p' := p + 1) (-1) (1) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul (d * (b * (p + 1))⁻¹)).add
    (hΦ.const_mul (-(d * e * (m + -1) * (b * (p + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_neg_two m hDn, K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := b * (p + 1)) (mul_ne_zero hb hp)
  generalize (b * (p + 1))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, shift_neg_one, inv_sq, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  clear * - hk0 hDi hQi h0
  grind

theorem rubi1212r59Nondeg_holdsF_real : IntegrationNum1.rubi1212r59Nondeg.HoldsF .real :=
  rubi1212r59Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1212r59Nondeg_holdsF_complex : IntegrationNum1.rubi1212r59Nondeg.HoldsF .complex :=
  rubi1212r59Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #93: lowering the exponent of the quadratic when `m + 2 p + 2 = 0`. -/
private theorem rubi1212r93_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
  (hlt : ¬ I.lt 0 (-1 / 2)) :
    AntiderivRecHoldsF I P "x" IntegrationRec119.rubi1212r93.conditions
      IntegrationRec119.rubi1212r93.body
      IntegrationRec119.rubi1212r93.result IntegrationRec119.rubi1212r93.integrals := by
  intro env hcs t hF
  simp [IntegrationRec119.rubi1212r93, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h2, -, hm, h3⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have h1 : m + 1 ≠ 0 := fun h => hlt (by
    rwa [show p = -1 / 2 by linear_combination (hm - h) / 2] at h3)
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  have hD2 := hD.mono fun v hv => K.defined_add_two hv
  have hQm1 := hQ.mono fun v hv => K.defined_add_neg_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((hasDerivAt_pair K (m' := m + 1) (p' := p) (1) (0) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).mul
      (hasDerivAt_line (d * b + -(2 * a * e)) (2 * c * d + -(b * e)) t)).const_mul
        (-(2 * (m + 1) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2))⁻¹)).add
    (hΦ.const_mul (p * (b ^ 2 + -(4 * a * c)) * (2 * (m + 1) *
      (c * d ^ 2 + -(b * d * e) + a * e ^ 2))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_one m hDn, K.pow_add_two m hDn, K.pow_add_neg_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := 2 * (m + 1) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2))
    (mul_ne_zero (mul_ne_zero two_ne_zero h1) h2)
  generalize (2 * (m + 1) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_zero, mul_one, zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  obtain rfl : m = -2 * p - 2 := by linear_combination hm
  clear * - hk0 hDi hQi 
  grind

theorem rubi1212r93_holdsF_real : IntegrationRec119.rubi1212r93.HoldsF .real :=
  rubi1212r93_holdsF Interp.real PowerExt.real PowerCalc.real (by norm_num [Interp.real])

theorem rubi1212r93_holdsF_complex : IntegrationRec119.rubi1212r93.HoldsF .complex :=
  rubi1212r93_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    (by norm_num [Interp.complex])

/-- #94: the case `b = 0` of #93. -/
private theorem rubi1212r94_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
  (hlt : ¬ I.lt 0 (-1 / 2)) :
    AntiderivRecHoldsF I P "x" IntegrationRec119.rubi1212r94.conditions
      IntegrationRec119.rubi1212r94.body
      IntegrationRec119.rubi1212r94.result IntegrationRec119.rubi1212r94.integrals := by
  intro env hcs t hF
  simp [IntegrationRec119.rubi1212r94, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h2, hm, h3⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have h1 : m + 1 ≠ 0 := fun h => hlt (by
    rwa [show p = -1 / 2 by linear_combination (hm - h) / 2] at h3)
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  have hD2 := hD.mono fun v hv => K.defined_add_two hv
  have hQm1 := hQ.mono fun v hv => K.defined_add_neg_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((hasDerivAt_pair K (m' := m + 1) (p' := p) (1) (0) hD0 hQ0
    (hasDerivAt_binomial a c t) (by simp) (by simp)).mul
      (hasDerivAt_line (-(2 * a * e)) (2 * c * d) t)).const_mul
        (-(2 * (m + 1) * (c * d ^ 2 + a * e ^ 2))⁻¹)).add
    (hΦ.const_mul (-(4 * a * c * p * (2 * (m + 1) * (c * d ^ 2 + a * e ^ 2))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_one m hDn, K.pow_add_two m hDn, K.pow_add_neg_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := 2 * (m + 1) * (c * d ^ 2 + a * e ^ 2))
    (mul_ne_zero (mul_ne_zero two_ne_zero h1) h2)
  generalize (2 * (m + 1) * (c * d ^ 2 + a * e ^ 2))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_zero, mul_one, zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  obtain rfl : m = -2 * p - 2 := by linear_combination hm
  clear * - hk0 hDi hQi 
  grind

theorem rubi1212r94_holdsF_real : IntegrationRec119.rubi1212r94.HoldsF .real :=
  rubi1212r94_holdsF Interp.real PowerExt.real PowerCalc.real (by norm_num [Interp.real])

theorem rubi1212r94_holdsF_complex : IntegrationRec119.rubi1212r94.HoldsF .complex :=
  rubi1212r94_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    (by norm_num [Interp.complex])

/-- #95: raising the exponent of the quadratic when `m + 2 p + 2 = 0`. -/
private theorem rubi1212r95_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
  (hlt : ¬ I.lt (-1) (-1)) :
    AntiderivRecHoldsF I P "x" IntegrationRec119.rubi1212r95.conditions
      IntegrationRec119.rubi1212r95.body
      IntegrationRec119.rubi1212r95.result IntegrationRec119.rubi1212r95.integrals := by
  intro env hcs t hF
  simp [IntegrationRec119.rubi1212r95, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hd, -, -, hm, h3⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hp : p + 1 ≠ 0 := fun h => hlt (by rwa [eq_neg_of_add_eq_zero_left h] at h3)
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hDm1 := hD.mono fun v hv => K.defined_add_neg_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  have hDm2 := hD.mono fun v hv => K.defined_add_neg_two hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((hasDerivAt_pair K (m' := m + -1) (p' := p + 1) (-1) (1) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).mul
      (hasDerivAt_line (d * b + -(2 * a * e)) (2 * c * d + -(b * e)) t)).const_mul
        (((p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹)).add
    (hΦ.const_mul (-(2 * (2 * p + 3) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2) *
      ((p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_neg_two m hDn, K.pow_add_neg_one m hDn, K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := (p + 1) * (b ^ 2 + -(4 * a * c))) (mul_ne_zero hp hd)
  generalize ((p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, shift_neg_one, inv_sq, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  obtain rfl : m = -2 * p - 2 := by linear_combination hm
  clear * - hk0 hDi hQi 
  grind

theorem rubi1212r95_holdsF_real : IntegrationRec119.rubi1212r95.HoldsF .real :=
  rubi1212r95_holdsF Interp.real PowerExt.real PowerCalc.real (by norm_num [Interp.real])

theorem rubi1212r95_holdsF_complex : IntegrationRec119.rubi1212r95.HoldsF .complex :=
  rubi1212r95_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    (by norm_num [Interp.complex])

/-- #96: the case `b = 0` of #95. -/
private theorem rubi1212r96Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationRec101.rubi1212r96Nondeg.conditions
      IntegrationRec101.rubi1212r96Nondeg.body
      IntegrationRec101.rubi1212r96Nondeg.result
        IntegrationRec101.rubi1212r96Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationRec101.rubi1212r96Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hm, -, ⟨ha, hc⟩, hp⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hDm1 := hD.mono fun v hv => K.defined_add_neg_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  have hDm2 := hD.mono fun v hv => K.defined_add_neg_two hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((hasDerivAt_pair K (m' := m + -1) (p' := p + 1) (-1) (1) hD0 hQ0
    (hasDerivAt_binomial a c t) (by simp) (by simp)).mul
      (hasDerivAt_line (a * e) (-(c * d)) t)).const_mul ((2 * a * c * (p + 1))⁻¹)).add
    (hΦ.const_mul ((2 * p + 3) * (c * d ^ 2 + a * e ^ 2) * (2 * a * c * (p + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_neg_two m hDn, K.pow_add_neg_one m hDn, K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := 2 * a * c * (p + 1))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ha) hc) hp)
  generalize (2 * a * c * (p + 1))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, shift_neg_one, inv_sq, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  obtain rfl : m = -2 * p - 2 := by linear_combination hm
  clear * - hk0 hDi hQi 
  grind

theorem rubi1212r96Nondeg_holdsF_real : IntegrationRec101.rubi1212r96Nondeg.HoldsF .real :=
  rubi1212r96Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1212r96Nondeg_holdsF_complex : IntegrationRec101.rubi1212r96Nondeg.HoldsF .complex
  :=
  rubi1212r96Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #101: raising the exponent of the quadratic when `m + 2 p + 3 = 0`. -/
private theorem linQuadPowEqReduce_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
  (hlt : ¬ I.lt (-1) (-1)) :
    AntiderivRecHoldsF I P "x" IntegrationRec23.linQuadPowEqReduce.conditions
      IntegrationRec23.linQuadPowEqReduce.body
      IntegrationRec23.linQuadPowEqReduce.result
        IntegrationRec23.linQuadPowEqReduce.integrals := by
  intro env hcs t hF
  simp [IntegrationRec23.linQuadPowEqReduce, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hd, -, -, hm, h3⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hp : p + 1 ≠ 0 := fun h => hlt (by rwa [eq_neg_of_add_eq_zero_left h] at h3)
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  have hDm1 := hD.mono fun v hv => K.defined_add_neg_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((hasDerivAt_pair K (m' := m) (p' := p + 1) (0) (1) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).mul
      (hasDerivAt_line (b) (2 * c) t)).const_mul (((p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹)).add
    (hΦ.const_mul (m * (2 * c * d + -(b * e)) * ((p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_neg_one m hDn, K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := (p + 1) * (b ^ 2 + -(4 * a * c))) (mul_ne_zero hp hd)
  generalize ((p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_zero, mul_one, zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  obtain rfl : m = -2 * p - 3 := by linear_combination hm
  clear * - hk0 hDi hQi 
  grind

theorem linQuadPowEqReduce_holdsF_real : IntegrationRec23.linQuadPowEqReduce.HoldsF .real :=
  linQuadPowEqReduce_holdsF Interp.real PowerExt.real PowerCalc.real (by norm_num [Interp.real])

theorem linQuadPowEqReduce_holdsF_complex : IntegrationRec23.linQuadPowEqReduce.HoldsF .complex
  :=
  linQuadPowEqReduce_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    (by norm_num [Interp.complex])

/-- #102: the case `b = 0` of #101. -/
private theorem rubi1212r102Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1212r102Nondeg.conditions
      IntegrationNum1.rubi1212r102Nondeg.body
      IntegrationNum1.rubi1212r102Nondeg.result
        IntegrationNum1.rubi1212r102Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1212r102Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hm, -, ⟨ha, hc⟩, hp⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  have hDm1 := hD.mono fun v hv => K.defined_add_neg_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((hasDerivAt_pair K (m' := m) (p' := p + 1) (0) (1) hD0 hQ0
    (hasDerivAt_binomial a c t) (by simp) (by simp)).mul
      (hasDerivAt_line (0) (2 * c) t)).const_mul (-(4 * a * c * (p + 1))⁻¹)).add
    (hΦ.const_mul (-(m * 2 * c * d * (4 * a * c * (p + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_neg_one m hDn, K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := 4 * a * c * (p + 1))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4 : 𝕜) ≠ 0) ha) hc) hp)
  generalize (4 * a * c * (p + 1))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_zero, mul_one, zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  obtain rfl : m = -2 * p - 3 := by linear_combination hm
  clear * - hk0 hDi hQi 
  grind

theorem rubi1212r102Nondeg_holdsF_real : IntegrationNum1.rubi1212r102Nondeg.HoldsF .real :=
  rubi1212r102Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1212r102Nondeg_holdsF_complex : IntegrationNum1.rubi1212r102Nondeg.HoldsF .complex
  :=
  rubi1212r102Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #103: raising the exponent of the linear factor when `m + 2 p + 3 = 0`. -/
private theorem rubi1212r103Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationRec47.rubi1212r103Nondeg.conditions
      IntegrationRec47.rubi1212r103Nondeg.body
      IntegrationRec47.rubi1212r103Nondeg.result
        IntegrationRec47.rubi1212r103Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationRec47.rubi1212r103Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h2, -, hm, h1, -⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m + 1) (p' := p + 1) (1) (1) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul
      (e * ((m + 1) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2))⁻¹)).add
    (hΦ.const_mul ((2 * c * d + -(b * e)) * (2 * (c * d ^ 2 + -(b * d * e) + a * e ^ 2))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_one m hDn]
  have hk0 := mul_inv_cancel₀ (a := (m + 1) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2))
    (mul_ne_zero h1 h2)
  generalize ((m + 1) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ (a := 2 * (c * d ^ 2 + -(b * d * e) + a * e ^ 2))
    (mul_ne_zero two_ne_zero h2)
  generalize (2 * (c * d ^ 2 + -(b * d * e) + a * e ^ 2))⁻¹ = k1 at hk1 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  obtain rfl : m = -2 * p - 3 := by linear_combination hm
  clear * - hk0 hk1 hDi hQi 
  grind

theorem rubi1212r103Nondeg_holdsF_real : IntegrationRec47.rubi1212r103Nondeg.HoldsF .real :=
  rubi1212r103Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1212r103Nondeg_holdsF_complex : IntegrationRec47.rubi1212r103Nondeg.HoldsF .complex
  :=
  rubi1212r103Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #104: the case `b = 0` of #103. -/
private theorem rubi1212r104Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationRec47.rubi1212r104Nondeg.conditions
      IntegrationRec47.rubi1212r104Nondeg.body
      IntegrationRec47.rubi1212r104Nondeg.result
        IntegrationRec47.rubi1212r104Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationRec47.rubi1212r104Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h2, hm, h1, -⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m + 1) (p' := p + 1) (1) (1) hD0 hQ0
    (hasDerivAt_binomial a c t) (by simp) (by simp)).const_mul
      (e * ((m + 1) * (c * d ^ 2 + a * e ^ 2))⁻¹)).add
    (hΦ.const_mul (c * d * (c * d ^ 2 + a * e ^ 2)⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_one m hDn]
  have hk0 := mul_inv_cancel₀ (a := (m + 1) * (c * d ^ 2 + a * e ^ 2)) (mul_ne_zero h1 h2)
  generalize ((m + 1) * (c * d ^ 2 + a * e ^ 2))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ (a := c * d ^ 2 + a * e ^ 2) (h2)
  generalize (c * d ^ 2 + a * e ^ 2)⁻¹ = k1 at hk1 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  obtain rfl : m = -2 * p - 3 := by linear_combination hm
  clear * - hk0 hk1 hDi hQi 
  grind

theorem rubi1212r104Nondeg_holdsF_real : IntegrationRec47.rubi1212r104Nondeg.HoldsF .real :=
  rubi1212r104Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1212r104Nondeg_holdsF_complex : IntegrationRec47.rubi1212r104Nondeg.HoldsF .complex
  :=
  rubi1212r104Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- The derivative of an integer shift of a given power of an affine function. -/
private theorem hasDerivAt_lin {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    {d e t m m' : 𝕜} (i : ℤ) (hD : P.powDefined (d + e * t) m) (hm : m' = m + i) :
    HasDerivAt (fun v => P.pow (d + e * v) m')
      (P.pow (d + e * t) m * (d + e * t) ^ i * (m' * e / (d + e * t))) t := by
  convert K.hasDerivAt_affine (K.defined_of_eq i hD hm) using 1
  rw [K.pow_eq i (K.ne_zero _ _ hD) hm]
  ring

omit [CharZero 𝕜] in
/-- The derivative of the next power of a function. -/
private theorem hasDerivAt_next {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    {t p q' : 𝕜} {f : 𝕜 → 𝕜} (hQ : P.powDefined (f t) p) (hf : HasDerivAt f q' t) :
    HasDerivAt (fun v => P.pow (f v) (p + 1)) (P.pow (f t) p * ((p + 1) * q')) t := by
  have hn := K.ne_zero _ _ hQ
  convert K.hasDerivAt_comp' (K.defined_add_one hQ) hf using 1
  rw [K.pow_add_one p hn]
  field_simp

omit [CharZero 𝕜] in
private theorem eq_intCast {I : Interp 𝕜} {p : 𝕜} (h : ∃ n, I.toInt? p = some n) :
    ∃ n : ℤ, p = n := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, (I.toInt?_eq _ _).mp hn⟩

omit [CharZero 𝕜] in
/-- An integer power of a product, with one factor absorbed into another power. -/
private theorem pow_split {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    {u v w m p : 𝕜} (hp : ∃ n : ℤ, p = n) (hu : u ≠ 0) (h : w = u * v) :
    P.pow u (m + p) * P.pow v p = P.pow u m * P.pow w p := by
  obtain ⟨n, rfl⟩ := hp
  rw [K.pow_add_int _ _ _ hu, K.pow_int, K.pow_int, h, mul_zpow]
  ring

/-- #4: a linear factor proportional to the derivative of the quadratic. -/
private theorem rubi1212r4Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" IntegrationRec40.rubi1212r4Nondeg.conditions
      IntegrationRec40.rubi1212r4Nondeg.body IntegrationRec40.rubi1212r4Nondeg.result := by
  intro env hcs t hQ
  simp [IntegrationRec40.rubi1212r4Nondeg, CondF, DefinedF, evalF] at hcs hQ ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, -, hb, hp⟩ := hcs
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, ?_⟩
  have h := (hasDerivAt_next K (f := fun v => a + b * v + c * v ^ 2) hQ.self_of_nhds
    (hasDerivAt_trinomial a b c t)).const_mul
    (d * (b * (p + 1))⁻¹)
  convert h using 1
  · funext v; ring
  have hk := mul_inv_cancel₀ (mul_ne_zero hb hp)
  generalize (b * (p + 1))⁻¹ = k at hk ⊢
  generalize P.pow (a + b * t + c * t ^ 2) p = W
  clear * - hk h0
  grind

theorem rubi1212r4Nondeg_holdsF_real : IntegrationRec40.rubi1212r4Nondeg.HoldsF .real :=
  rubi1212r4Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1212r4Nondeg_holdsF_complex : IntegrationRec40.rubi1212r4Nondeg.HoldsF .complex :=
  rubi1212r4Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #14: a linear factor times a power of a binomial quadratic. -/
private theorem linearQuadPowNondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationRec93.linearQuadPowNondeg.conditions
      IntegrationRec93.linearQuadPowNondeg.body IntegrationRec93.linearQuadPowNondeg.result
      IntegrationRec93.linearQuadPowNondeg.integrals := by
  intro env hcs t hQ
  simp [IntegrationRec93.linearQuadPowNondeg, CondF, DefinedF, evalF, recEnv] at hcs hQ ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hc, hp⟩ := hcs
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨hQ, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_next K (f := fun v => a + c * v ^ 2) hQ.self_of_nhds
    (hasDerivAt_binomial a c t)).const_mul
    (e * (2 * c * (p + 1))⁻¹)).add (hΦ.const_mul d)
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  have hk := mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hc) hp)
  generalize (2 * c * (p + 1))⁻¹ = k at hk ⊢
  generalize P.pow (a + c * t ^ 2) p = W
  clear * - hk
  grind

theorem linearQuadPowNondeg_holdsF_real :
    IntegrationRec93.linearQuadPowNondeg.HoldsF .real :=
  linearQuadPowNondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem linearQuadPowNondeg_holdsF_complex :
    IntegrationRec93.linearQuadPowNondeg.HoldsF .complex :=
  linearQuadPowNondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #11: raising the exponent of the quadratic under a linear factor. -/
private theorem linQuadPowReduce_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (hlt : ¬ I.lt (-1) (-1)) :
    AntiderivRecHoldsF I P "x" IntegrationRec10.linQuadPowReduce.conditions
      IntegrationRec10.linQuadPowReduce.body IntegrationRec10.linQuadPowReduce.result
      IntegrationRec10.linQuadPowReduce.integrals := by
  intro env hcs t hQ
  simp [IntegrationRec10.linQuadPowReduce, CondF, DefinedF, evalF, recEnv] at hcs hQ ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hd, h3, -⟩ := hcs
  have hp : p + 1 ≠ 0 := fun h => hlt (by rwa [eq_neg_of_add_eq_zero_left h] at h3)
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨hQ1, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((hasDerivAt_next K (f := fun v => a + b * v + c * v ^ 2) hQ.self_of_nhds
    (hasDerivAt_trinomial a b c t)).mul
    (hasDerivAt_line (b * d + -(2 * a * e)) (2 * c * d + -(b * e)) t)).const_mul
      ((p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹).add
    (hΦ.const_mul ((-3 + -(2 * p)) * (2 * c * d + -(b * e)) *
      ((p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_one p (K.ne_zero _ _ hQ.self_of_nhds)]
  have hk := mul_inv_cancel₀ (mul_ne_zero hp hd)
  generalize ((p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹ = k at hk ⊢
  generalize P.pow (a + b * t + c * t ^ 2) p = W
  clear * - hk
  grind

theorem linQuadPowReduce_holdsF_real : IntegrationRec10.linQuadPowReduce.HoldsF .real :=
  linQuadPowReduce_holdsF Interp.real PowerExt.real PowerCalc.real (by norm_num [Interp.real])

theorem linQuadPowReduce_holdsF_complex :
    IntegrationRec10.linQuadPowReduce.HoldsF .complex :=
  linQuadPowReduce_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    (by norm_num [Interp.complex])

omit [CharZero 𝕜] in
/-- #1 (4.16.1): the quadratic factors as `(d + e x) (a / d + c x / e)`. -/
private theorem rubi1212r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationRec48.rubi1212r1Nondeg.conditions
      IntegrationRec48.rubi1212r1Nondeg.body IntegrationRec48.rubi1212r1Nondeg.result
      IntegrationRec48.rubi1212r1Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationRec48.rubi1212r1Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, hp, hd, he⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  replace hp := eq_intCast hp
  have hfac : ∀ x : 𝕜, a + b * x + c * x ^ 2 = (d + e * x) * (a * d⁻¹ + c * e⁻¹ * x) := by
    intro x
    field_simp
    linear_combination (-x) * h0
  have hDp : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + p) := by
    obtain ⟨n, rfl⟩ := hp
    exact hD.mono fun x hx => K.defined_add_int n hx
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (a * d⁻¹ + c * e⁻¹ * x) p := by
    obtain ⟨n, rfl⟩ := hp
    exact hQ.mono fun x hx =>
      K.int_defined _ n (right_ne_zero_of_mul (hfac x ▸ K.ne_zero _ _ hx))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  rwa [pow_split K hp (K.ne_zero _ _ hD.self_of_nhds) (hfac t)] at hΦ

theorem rubi1212r1Nondeg_holdsF_real : IntegrationRec48.rubi1212r1Nondeg.HoldsF .real :=
  rubi1212r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1212r1Nondeg_holdsF_complex :
    IntegrationRec48.rubi1212r1Nondeg.HoldsF .complex :=
  rubi1212r1Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #20 (4.16.1): the quadratic factors as `(e x) (b + c x) / e`. -/
private theorem rubi1212r20Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationRec47.rubi1212r20Nondeg.conditions
      IntegrationRec47.rubi1212r20Nondeg.body IntegrationRec47.rubi1212r20Nondeg.result
      IntegrationRec47.rubi1212r20Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationRec47.rubi1212r20Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "e" = e, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hp, hep, hep0⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have he := K.ne_zero _ _ hep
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

theorem rubi1212r20Nondeg_holdsF_real : IntegrationRec47.rubi1212r20Nondeg.HoldsF .real :=
  rubi1212r20Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1212r20Nondeg_holdsF_complex :
    IntegrationRec47.rubi1212r20Nondeg.HoldsF .complex :=
  rubi1212r20Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #76: dividing a power of a linear factor by the quadratic. -/
private theorem rubi1212r76Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1212r76Nondeg.conditions
      IntegrationNum1.rubi1212r76Nondeg.body IntegrationNum1.rubi1212r76Nondeg.result
      IntegrationNum1.rubi1212r76Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1212r76Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, -, -, hc, hm⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds
  have hDn := K.ne_zero _ _ hD0
  have hQn := K.ne_of_closed_neg_one hQ.self_of_nhds
  have hDm1 := hD.mono fun v hv => K.defined_add_neg_one hv
  have hDm2 := hD.mono fun v hv => K.defined_add_neg_two hv
  refine ⟨⟨hDm2, hQ⟩, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_lin K (m' := m + -1) (-1) hD0 (by simp)).const_mul
    (e * (c * (m + -1))⁻¹)).add (hΦ.const_mul c⁻¹)
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_neg_two m hDn]
  have hk0 := mul_inv_cancel₀ (mul_ne_zero hc hm)
  generalize (c * (m + -1))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ hc
  generalize c⁻¹ = k1 at hk1 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [shift_neg_one, inv_sq, div_inv]
  generalize P.pow (d + e * t) m = U
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  clear * - hk0 hk1 hDi hQi
  grind

theorem rubi1212r76Nondeg_holdsF_real : IntegrationNum1.rubi1212r76Nondeg.HoldsF .real :=
  rubi1212r76Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1212r76Nondeg_holdsF_complex :
    IntegrationNum1.rubi1212r76Nondeg.HoldsF .complex :=
  rubi1212r76Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #77: the case `b = 0` of #76. -/
private theorem rubi1212r77Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1212r77Nondeg.conditions
      IntegrationNum1.rubi1212r77Nondeg.body IntegrationNum1.rubi1212r77Nondeg.result
      IntegrationNum1.rubi1212r77Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1212r77Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, hc, hm⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds
  have hDn := K.ne_zero _ _ hD0
  have hQn := K.ne_of_closed_neg_one hQ.self_of_nhds
  have hDm1 := hD.mono fun v hv => K.defined_add_neg_one hv
  have hDm2 := hD.mono fun v hv => K.defined_add_neg_two hv
  refine ⟨⟨hDm2, hQ⟩, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_lin K (m' := m + -1) (-1) hD0 (by simp)).const_mul
    (e * (c * (m + -1))⁻¹)).add (hΦ.const_mul c⁻¹)
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_neg_two m hDn]
  have hk0 := mul_inv_cancel₀ (mul_ne_zero hc hm)
  generalize (c * (m + -1))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ hc
  generalize c⁻¹ = k1 at hk1 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [shift_neg_one, inv_sq, div_inv]
  generalize P.pow (d + e * t) m = U
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  clear * - hk0 hk1 hDi hQi
  grind

theorem rubi1212r77Nondeg_holdsF_real : IntegrationNum1.rubi1212r77Nondeg.HoldsF .real :=
  rubi1212r77Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1212r77Nondeg_holdsF_complex :
    IntegrationNum1.rubi1212r77Nondeg.HoldsF .complex :=
  rubi1212r77Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #83: raising the exponent of a linear factor over a binomial quadratic. -/
private theorem linPowOverQuad_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (hlt : ¬ I.lt (-1) (-1)) :
    AntiderivRecHoldsF I P "x" IntegrationRec2.linPowOverQuad.conditions
      IntegrationRec2.linPowOverQuad.body IntegrationRec2.linPowOverQuad.result
      IntegrationRec2.linPowOverQuad.integrals := by
  intro env hcs t hF
  simp [IntegrationRec2.linPowOverQuad, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hr, h3⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hm : m + 1 ≠ 0 := fun h => hlt (by rwa [eq_neg_of_add_eq_zero_left h] at h3)
  have hD0 := hD.self_of_nhds
  have hDn := K.ne_zero _ _ hD0
  have hQn := K.ne_of_closed_neg_one hQ.self_of_nhds
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  refine ⟨⟨hD1, hQ⟩, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_lin K (m' := m + 1) 1 hD0 (by simp)).const_mul
    (e * ((m + 1) * (c * d ^ 2 + a * e ^ 2))⁻¹)).add
    (hΦ.const_mul (c * (c * d ^ 2 + a * e ^ 2)⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_one m hDn]
  have hk0 := mul_inv_cancel₀ (mul_ne_zero hm hr)
  generalize ((m + 1) * (c * d ^ 2 + a * e ^ 2))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ hr
  generalize (c * d ^ 2 + a * e ^ 2)⁻¹ = k1 at hk1 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  clear * - hk0 hk1 hDi hQi
  grind

theorem linPowOverQuad_holdsF_real : IntegrationRec2.linPowOverQuad.HoldsF .real :=
  linPowOverQuad_holdsF Interp.real PowerExt.real PowerCalc.real (by norm_num [Interp.real])

theorem linPowOverQuad_holdsF_complex : IntegrationRec2.linPowOverQuad.HoldsF .complex :=
  linPowOverQuad_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    (by norm_num [Interp.complex])
/-- The splitting used by #2 (4.16.1) at a non-integer exponent `p`. -/
private def SplitsPower (I : Interp 𝕜) (P : PowerExt I) : Prop :=
  ∀ a c d e m p t : 𝕜, c * d ^ 2 + a * e ^ 2 = 0 → I.lt 0 a → I.lt 0 d → e ≠ 0 →
    (¬ ∃ n : ℤ, p = n) → (∃ n : ℤ, m + p = n) → P.powDefined (d + e * t) m →
    P.powDefined (a + c * t ^ 2) p →
    P.powDefined (d + e * t) (m + p) ∧ P.powDefined (a * d⁻¹ + c * e⁻¹ * t) p ∧
      P.pow (d + e * t) (m + p) * P.pow (a * d⁻¹ + c * e⁻¹ * t) p =
        P.pow (d + e * t) m * P.pow (a + c * t ^ 2) p

omit [CharZero 𝕜] in
private theorem not_int_of_add {m p : 𝕜} (hp : ¬ ∃ n : ℤ, p = n) (h : ∃ n : ℤ, m + p = n) :
    ¬ ∃ n : ℤ, m = n := by
  rintro ⟨k, rfl⟩
  obtain ⟨n, hn⟩ := h
  exact hp ⟨n - k, by push_cast; linear_combination hn⟩

omit [CharZero 𝕜] in
private theorem binomial_factor {a c d e : 𝕜} (h0 : c * d ^ 2 + a * e ^ 2 = 0) (hd : d ≠ 0)
    (he : e ≠ 0) (x : 𝕜) : a + c * x ^ 2 = (d + e * x) * (a * d⁻¹ + c * e⁻¹ * x) := by
  field_simp
  linear_combination (-x) * h0

private theorem splitsPower_real : SplitsPower Interp.real PowerExt.real := by
  intro a c d e m p t h0 _ hd he hp hmp hD hQ
  have hm := not_int_of_add hp hmp
  simp only [PowerExt.real, hp, hm, and_false, or_false] at hD hQ ⊢
  replace hd : 0 < d := hd
  have hf := binomial_factor h0 hd.ne' he t
  have hY : 0 < a * d⁻¹ + c * e⁻¹ * t := by
    rw [hf] at hQ
    exact (pos_iff_pos_of_mul_pos hQ).mp hD
  refine ⟨Or.inl hD, hY, ?_⟩
  rw [hf, Real.mul_rpow hD.le hY.le, Real.rpow_add hD]
  ring

private theorem splitsPower_complex : SplitsPower Interp.complex PowerExt.complex := by
  intro a c d e m p t h0 ha hd he hp hmp hD hQ
  have hm := not_int_of_add hp hmp
  simp only [PowerExt.complex, hp, hm, and_false, or_false] at hD hQ ⊢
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

omit [CharZero 𝕜] in
/-- #2 (4.16.1): the binomial factors as `(d + e x) (a / d + c x / e)`.  At a non-integer `p`
the conditions `0 < a` and `0 < d` let the power distribute over the factors. -/
private theorem rubi1212r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (S : SplitsPower I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1212r2Nondeg.conditions
      IntegrationNum1.rubi1212r2Nondeg.body IntegrationNum1.rubi1212r2Nondeg.result
      IntegrationNum1.rubi1212r2Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1212r2Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, h1, h2, h3, hd, he⟩ := hcs
  have key : ∀ x : 𝕜, P.powDefined (d + e * x) m → P.powDefined (a + c * x ^ 2) p →
      P.powDefined (d + e * x) (m + p) ∧ P.powDefined (a * d⁻¹ + c * e⁻¹ * x) p ∧
        P.pow (d + e * x) (m + p) * P.pow (a * d⁻¹ + c * e⁻¹ * x) p =
          P.pow (d + e * x) m * P.pow (a + c * x ^ 2) p := by
    intro x hD hQ
    have hf := binomial_factor h0 hd he x
    by_cases hp : ∃ n : ℤ, p = n
    · have hs := pow_split K (m := m) hp (K.ne_zero _ _ hD) hf
      obtain ⟨n, rfl⟩ := hp
      exact ⟨K.defined_add_int n hD,
        K.int_defined _ n (right_ne_zero_of_mul (hf ▸ K.ne_zero _ _ hQ)), hs⟩
    · have hn : ¬ ∃ n, I.toInt? p = some n := fun h => hp (eq_intCast h)
      exact S a c d e m p x h0 (h1.resolve_left hn) (h2.resolve_left hn) he hp
        (eq_intCast (h3.resolve_left hn)) hD hQ
  have hb := hF.1.and hF.2
  have hDp := hb.mono fun x hx => (key x hx.1 hx.2).1
  have hY := hb.mono fun x hx => (key x hx.1 hx.2).2.1
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  rwa [(key t hF.1.self_of_nhds hF.2.self_of_nhds).2.2] at hΦ

theorem rubi1212r2Nondeg_holdsF_real : IntegrationNum1.rubi1212r2Nondeg.HoldsF .real :=
  rubi1212r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real splitsPower_real

theorem rubi1212r2Nondeg_holdsF_complex : IntegrationNum1.rubi1212r2Nondeg.HoldsF .complex :=
  rubi1212r2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex splitsPower_complex

omit [CharZero 𝕜] in
/-- #1 with `c = 0`: the quadratic is the constant `a`. -/
private theorem oneFactor_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" ConstantFactor.oneFactor.conditions
      ConstantFactor.oneFactor.body ConstantFactor.oneFactor.result
      ConstantFactor.oneFactor.integrals := by
  intro env hcs t hF
  simp [ConstantFactor.oneFactor, ConstantFactor.onePower, ConstantFactor.scalar,
    MixedTransfer.quadratic, LinearParts.affine, CondF, DefinedF, evalF, recEnv]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨h0, -, rfl⟩ := hcs
  obtain rfl : b = 0 := by simpa using h0
  simp only [zero_mul, add_zero] at hF ⊢
  refine ⟨hF.1, fun Φ hΦ => ⟨hF.2.self_of_nhds, ?_⟩⟩
  simpa only [mul_comm] using hΦ.const_mul (P.pow a p)

theorem oneFactor_holdsF_real : ConstantFactor.oneFactor.HoldsF .real :=
  oneFactor_holdsF Interp.real PowerExt.real PowerCalc.real

theorem oneFactor_holdsF_complex : ConstantFactor.oneFactor.HoldsF .complex :=
  oneFactor_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #2 at `c ≠ 0`: a repeated quadratic and the linear factor with the same root. -/
private theorem fixed_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" Lp53RepeatedQuadratic.fixed.conditions
      Lp53RepeatedQuadratic.fixed.body Lp53RepeatedQuadratic.fixed.result := by
  intro env hcs t hF
  simp [Lp53RepeatedQuadratic.fixed, Lp53RepeatedQuadratic.nonzeroC,
    Lp53RepeatedQuadratic.nonresonance, Lp53RepeatedQuadratic.quadratic, CondF,
    DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, h1, hm, hc, hr⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  obtain ⟨n, hn⟩ := eq_intCast hm
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  obtain rfl : m = ((2 * n + 1 : ℤ) : 𝕜) := by
    push_cast
    field_simp at hn
    linear_combination hn
  have hk : (((2 * n + 1 : ℤ) : 𝕜) + 1) * 2⁻¹ = ((n + 1 : ℤ) : 𝕜) := by
    push_cast
    field_simp
    ring
  rw [hk]
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hQ0 := hQ.self_of_nhds
  have hQn := K.ne_zero _ _ hQ0
  have he : e ≠ 0 := by
    rintro rfl
    have : d = 0 := by simpa [hc] using h1
    simp [this] at hD0
  have hcn : P.pow c ((n + 1 : ℤ) : 𝕜) ≠ 0 := by rw [K.pow_int]; exact zpow_ne_zero _ hc
  refine ⟨⟨⟨K.int_defined _ _ he, hQ.mono fun x hx => K.defined_add_int _ hx⟩,
    K.int_defined _ _ hc, Or.inl ⟨hcn, hr⟩⟩, ?_⟩
  have h := ((K.hasDerivAt_comp' (f := fun v => a + b * v + c * v ^ 2)
    (K.defined_add_int (n + 1) hQ0) (hasDerivAt_trinomial a b c t)).const_mul
      (P.pow e ((2 * n + 1 : ℤ) : 𝕜))).mul_const
    (P.pow c ((n + 1 : ℤ) : 𝕜) * (((2 * n + 1 : ℤ) : 𝕜) + 2 * p + 1))⁻¹
  convert h using 1
  obtain ⟨y, hy⟩ : ∃ y, y = b / (2 * c) + t := ⟨_, rfl⟩
  have hDy : d + e * t = e * y := by
    rw [hy]
    field_simp
    linear_combination h1
  have hQy : a + b * t + c * t ^ 2 = c * y ^ 2 := by
    rw [hy]
    field_simp
    linear_combination -h0
  have hqy : b + 2 * c * t = 2 * c * y := by
    rw [hy]
    field_simp
  have hy0 : y ≠ 0 := right_ne_zero_of_mul (hDy ▸ hD0)
  have hys : (y ^ 2) ^ (n + 1) = y ^ (2 * n + 1) * y := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add_one₀ hy0]
    congr 1
    push_cast
    ring
  rw [K.pow_add_int _ _ _ hQn]
  simp only [K.pow_int] at hcn ⊢
  rw [hDy, hqy, hQy, mul_zpow, mul_zpow, hys]
  have hp : p + ((n + 1 : ℤ) : 𝕜) = (((2 * n + 1 : ℤ) : 𝕜) + 2 * p + 1) / 2 := by
    push_cast
    ring
  rw [hp]
  generalize ((2 * n + 1 : ℤ) : 𝕜) + 2 * p + 1 = R at hr ⊢
  generalize P.pow (c * y ^ 2) p = W
  generalize c ^ (n + 1) = C at hcn ⊢
  generalize e ^ (2 * n + 1) = E
  generalize y ^ (2 * n + 1) = Y
  field_simp

theorem fixed_holdsF_real : Lp53RepeatedQuadratic.fixed.HoldsF .real :=
  fixed_holdsF Interp.real PowerExt.real PowerCalc.real

theorem fixed_holdsF_complex : Lp53RepeatedQuadratic.fixed.HoldsF .complex :=
  fixed_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end OSR.Rubi.Section1_2_1_2
