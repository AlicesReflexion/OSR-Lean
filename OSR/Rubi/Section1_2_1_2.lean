module

public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Stated.Section1_2_1_2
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

Proofs under `fractional_powers/1` of rules whose v1 proofs cover integer exponents only, and
of the mechanically stated rules, with counterexamples and variants for those that omit a
condition their result needs.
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
    (¬ ∃ n : ℤ, p = n) → P.powDefined (d + e * t) m →
    P.powDefined (a + c * t ^ 2) p →
    P.powDefined (d + e * t) (m + p) ∧ P.powDefined (a * d⁻¹ + c * e⁻¹ * t) p ∧
      P.pow (d + e * t) (m + p) * P.pow (a * d⁻¹ + c * e⁻¹ * t) p =
        P.pow (d + e * t) m * P.pow (a + c * t ^ 2) p

omit [CharZero 𝕜] in
private theorem binomial_factor {a c d e : 𝕜} (h0 : c * d ^ 2 + a * e ^ 2 = 0) (hd : d ≠ 0)
    (he : e ≠ 0) (x : 𝕜) : a + c * x ^ 2 = (d + e * x) * (a * d⁻¹ + c * e⁻¹ * x) := by
  field_simp
  linear_combination (-x) * h0

private theorem splitsPower_real : SplitsPower Interp.real PowerExt.real := by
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

private theorem splitsPower_complex : SplitsPower Interp.complex PowerExt.complex := by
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
  obtain ⟨h0, h1, h2, -, hd, he⟩ := hcs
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
      exact S a c d e m p x h0 (h1.resolve_left hn) (h2.resolve_left hn) he hp hD hQ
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

/-! ## Rules that hold as stated

Rubi's `ExpandIntegrand` rules are read as their own integral, so they hold by definition. -/

omit [CharZero 𝕜] in
private theorem r1212c11_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" r1212c11.conditions r1212c11.body r1212c11.result r1212c11.integrals := by
  intro env _ t hF
  simp [r1212c11, DefinedF, evalF, recEnv] at hF ⊢
  exact hF

theorem r1212c11_holdsF_real : r1212c11.HoldsF .real :=
  r1212c11_holdsF Interp.real PowerExt.real

theorem r1212c11_holdsF_complex : r1212c11.HoldsF .complex :=
  r1212c11_holdsF Interp.complex PowerExt.complex

omit [CharZero 𝕜] in
private theorem r1212c11_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" r1212c11.conditions r1212c11.body r1212c11.result r1212c11.integrals :=
      by
  intro env _ t hF
  simp [r1212c11, Defined, eval, recEnv] at hF ⊢
  exact hF

theorem r1212c11_real : r1212c11.Holds .real :=
  r1212c11_holds Interp.real

theorem r1212c11_complex : r1212c11.Holds .complex :=
  r1212c11_holds Interp.complex

omit [CharZero 𝕜] in
private theorem r1212c44_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" r1212c44.conditions r1212c44.body r1212c44.result r1212c44.integrals := by
  intro env _ t hF
  simp [r1212c44, DefinedF, evalF, recEnv] at hF ⊢
  exact hF

theorem r1212c44_holdsF_real : r1212c44.HoldsF .real :=
  r1212c44_holdsF Interp.real PowerExt.real

theorem r1212c44_holdsF_complex : r1212c44.HoldsF .complex :=
  r1212c44_holdsF Interp.complex PowerExt.complex

omit [CharZero 𝕜] in
private theorem r1212c44_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" r1212c44.conditions r1212c44.body r1212c44.result r1212c44.integrals :=
      by
  intro env _ t hF
  simp [r1212c44, Defined, eval, recEnv] at hF ⊢
  exact hF

theorem r1212c44_real : r1212c44.Holds .real :=
  r1212c44_holds Interp.real

theorem r1212c44_complex : r1212c44.Holds .complex :=
  r1212c44_holds Interp.complex

omit [CharZero 𝕜] in
private theorem r1212c47_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" r1212c47.conditions r1212c47.body r1212c47.result r1212c47.integrals := by
  intro env _ t hF
  simp [r1212c47, DefinedF, evalF, recEnv] at hF ⊢
  exact hF

theorem r1212c47_holdsF_real : r1212c47.HoldsF .real :=
  r1212c47_holdsF Interp.real PowerExt.real

theorem r1212c47_holdsF_complex : r1212c47.HoldsF .complex :=
  r1212c47_holdsF Interp.complex PowerExt.complex

omit [CharZero 𝕜] in
private theorem r1212c47_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" r1212c47.conditions r1212c47.body r1212c47.result r1212c47.integrals :=
      by
  intro env _ t hF
  simp [r1212c47, Defined, eval, recEnv] at hF ⊢
  exact hF

theorem r1212c47_real : r1212c47.Holds .real :=
  r1212c47_holds Interp.real

theorem r1212c47_complex : r1212c47.Holds .complex :=
  r1212c47_holds Interp.complex

omit [CharZero 𝕜] in
private theorem r1212c58_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" r1212c58.conditions r1212c58.body r1212c58.result r1212c58.integrals := by
  intro env _ t hF
  simp [r1212c58, DefinedF, evalF, recEnv] at hF ⊢
  exact hF

theorem r1212c58_holdsF_real : r1212c58.HoldsF .real :=
  r1212c58_holdsF Interp.real PowerExt.real

theorem r1212c58_holdsF_complex : r1212c58.HoldsF .complex :=
  r1212c58_holdsF Interp.complex PowerExt.complex

omit [CharZero 𝕜] in
private theorem rubi1212r6_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" rubi1212r6.conditions rubi1212r6.body rubi1212r6.result
      rubi1212r6.integrals := by
  intro env _ t hF
  simp [rubi1212r6, DefinedF, evalF, recEnv] at hF ⊢
  exact hF

theorem rubi1212r6_holdsF_real : rubi1212r6.HoldsF .real :=
  rubi1212r6_holdsF Interp.real PowerExt.real

theorem rubi1212r6_holdsF_complex : rubi1212r6.HoldsF .complex :=
  rubi1212r6_holdsF Interp.complex PowerExt.complex

omit [CharZero 𝕜] in
private theorem rubi1212r6_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rubi1212r6.conditions rubi1212r6.body rubi1212r6.result
      rubi1212r6.integrals := by
  intro env _ t hF
  simp [rubi1212r6, Defined, eval, recEnv] at hF ⊢
  exact hF

theorem rubi1212r6_real : rubi1212r6.Holds .real :=
  rubi1212r6_holds Interp.real

theorem rubi1212r6_complex : rubi1212r6.Holds .complex :=
  rubi1212r6_holds Interp.complex

omit [CharZero 𝕜] in
private theorem rubi1212r56_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" rubi1212r56.conditions rubi1212r56.body rubi1212r56.result
      rubi1212r56.integrals := by
  intro env _ t hF
  simp [rubi1212r56, DefinedF, evalF, recEnv] at hF ⊢
  exact hF

theorem rubi1212r56_holdsF_real : rubi1212r56.HoldsF .real :=
  rubi1212r56_holdsF Interp.real PowerExt.real

theorem rubi1212r56_holdsF_complex : rubi1212r56.HoldsF .complex :=
  rubi1212r56_holdsF Interp.complex PowerExt.complex

omit [CharZero 𝕜] in
private theorem rubi1212r56_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rubi1212r56.conditions rubi1212r56.body rubi1212r56.result
      rubi1212r56.integrals := by
  intro env _ t hF
  simp [rubi1212r56, Defined, eval, recEnv] at hF ⊢
  exact hF

theorem rubi1212r56_real : rubi1212r56.Holds .real :=
  rubi1212r56_holds Interp.real

theorem rubi1212r56_complex : rubi1212r56.Holds .complex :=
  rubi1212r56_holds Interp.complex

omit [CharZero 𝕜] in
private theorem rubi1212r70_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" rubi1212r70.conditions rubi1212r70.body rubi1212r70.result
      rubi1212r70.integrals := by
  intro env _ t hF
  simp [rubi1212r70, DefinedF, evalF, recEnv] at hF ⊢
  exact hF

theorem rubi1212r70_holdsF_real : rubi1212r70.HoldsF .real :=
  rubi1212r70_holdsF Interp.real PowerExt.real

theorem rubi1212r70_holdsF_complex : rubi1212r70.HoldsF .complex :=
  rubi1212r70_holdsF Interp.complex PowerExt.complex

omit [CharZero 𝕜] in
private theorem rubi1212r70_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rubi1212r70.conditions rubi1212r70.body rubi1212r70.result
      rubi1212r70.integrals := by
  intro env _ t hF
  simp [rubi1212r70, Defined, eval, recEnv] at hF ⊢
  exact hF

theorem rubi1212r70_real : rubi1212r70.Holds .real :=
  rubi1212r70_holds Interp.real

theorem rubi1212r70_complex : rubi1212r70.Holds .complex :=
  rubi1212r70_holds Interp.complex

omit [CharZero 𝕜] in
private theorem rubi1212r71_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" rubi1212r71.conditions rubi1212r71.body rubi1212r71.result
      rubi1212r71.integrals := by
  intro env _ t hF
  simp [rubi1212r71, DefinedF, evalF, recEnv] at hF ⊢
  exact hF

theorem rubi1212r71_holdsF_real : rubi1212r71.HoldsF .real :=
  rubi1212r71_holdsF Interp.real PowerExt.real

theorem rubi1212r71_holdsF_complex : rubi1212r71.HoldsF .complex :=
  rubi1212r71_holdsF Interp.complex PowerExt.complex

omit [CharZero 𝕜] in
private theorem rubi1212r71_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rubi1212r71.conditions rubi1212r71.body rubi1212r71.result
      rubi1212r71.integrals := by
  intro env _ t hF
  simp [rubi1212r71, Defined, eval, recEnv] at hF ⊢
  exact hF

theorem rubi1212r71_real : rubi1212r71.Holds .real :=
  rubi1212r71_holds Interp.real

theorem rubi1212r71_complex : rubi1212r71.Holds .complex :=
  rubi1212r71_holds Interp.complex

omit [CharZero 𝕜] in
private theorem rubi1212r84_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" rubi1212r84.conditions rubi1212r84.body rubi1212r84.result
      rubi1212r84.integrals := by
  intro env _ t hF
  simp [rubi1212r84, DefinedF, evalF, recEnv] at hF ⊢
  exact hF

theorem rubi1212r84_holdsF_real : rubi1212r84.HoldsF .real :=
  rubi1212r84_holdsF Interp.real PowerExt.real

theorem rubi1212r84_holdsF_complex : rubi1212r84.HoldsF .complex :=
  rubi1212r84_holdsF Interp.complex PowerExt.complex

omit [CharZero 𝕜] in
private theorem rubi1212r85_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" rubi1212r85.conditions rubi1212r85.body rubi1212r85.result
      rubi1212r85.integrals := by
  intro env _ t hF
  simp [rubi1212r85, DefinedF, evalF, recEnv] at hF ⊢
  exact hF

theorem rubi1212r85_holdsF_real : rubi1212r85.HoldsF .real :=
  rubi1212r85_holdsF Interp.real PowerExt.real

theorem rubi1212r85_holdsF_complex : rubi1212r85.HoldsF .complex :=
  rubi1212r85_holdsF Interp.complex PowerExt.complex

omit [CharZero 𝕜] in
private theorem rubi1212r8_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rubi1212r8.conditions rubi1212r8.body rubi1212r8.result
      rubi1212r8.integrals := by
  intro env _ t hF
  simp [rubi1212r8, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  refine ⟨hF, fun Φ h1 h2 => ?_⟩
  convert (h1.const_mul d).add (h2.const_mul e) using 1
  ring

theorem rubi1212r8_holdsF_real : rubi1212r8.HoldsF .real :=
  rubi1212r8_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1212r8_holdsF_complex : rubi1212r8.HoldsF .complex :=
  rubi1212r8_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- `rubi1212r7` with the condition `c ≠ 0`. -/
def rubi1212r7Nondeg : CRule :=
  { rubi1212r7 with
    id := rubi1212r7.id ++ "_nondegenerate"
    conditions := rubi1212r7.conditions ++ [.ne (.var "c") (.int 0)] }

private theorem rubi1212r7Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rubi1212r7Nondeg.conditions rubi1212r7Nondeg.body
      rubi1212r7Nondeg.result
      rubi1212r7Nondeg.integrals := by
  intro env hcs t hF
  simp [rubi1212r7Nondeg, rubi1212r7, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, hc⟩ := hcs
  refine ⟨hF, fun Φ h1 h2 => ⟨Or.inl hc, ?_⟩⟩
  convert (h1.const_mul ((2 * c * d + -(b * e)) * (2 * c)⁻¹)).add
    (h2.const_mul (e * (2 * c)⁻¹)) using 1
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi
  field_simp
  ring

theorem rubi1212r7Nondeg_holdsF_real : rubi1212r7Nondeg.HoldsF .real :=
  rubi1212r7Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1212r7Nondeg_holdsF_complex : rubi1212r7Nondeg.HoldsF .complex :=
  rubi1212r7Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

private theorem rubi1212r82_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (hlt : ¬ I.lt (-1) (-1)) :
    AntiderivRecHoldsF I P "x" rubi1212r82.conditions rubi1212r82.body rubi1212r82.result
      rubi1212r82.integrals := by
  intro env hcs t hF
  simp [rubi1212r82, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hr, -, h3⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hm : m + 1 ≠ 0 := fun h => hlt (by rwa [eq_neg_of_add_eq_zero_left h] at h3)
  have hD0 := hD.self_of_nhds
  have hDn := K.ne_zero _ _ hD0
  have hQn := K.ne_of_closed_neg_one hQ.self_of_nhds
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  refine ⟨⟨hD1, hQ⟩, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_lin K (m' := m + 1) 1 hD0 (by simp)).const_mul
    (e * ((m + 1) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2))⁻¹)).add
    (hΦ.const_mul (c * d ^ 2 + -(b * d * e) + a * e ^ 2)⁻¹)
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_one m hDn]
  have hk0 := mul_inv_cancel₀ (mul_ne_zero hm hr)
  generalize ((m + 1) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ hr
  generalize (c * d ^ 2 + -(b * d * e) + a * e ^ 2)⁻¹ = k1 at hk1 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  clear * - hk0 hk1 hDi hQi
  grind

theorem rubi1212r82_holdsF_real : rubi1212r82.HoldsF .real :=
  rubi1212r82_holdsF Interp.real PowerExt.real PowerCalc.real (by norm_num [Interp.real])

theorem rubi1212r82_holdsF_complex : rubi1212r82.HoldsF .complex :=
  rubi1212r82_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    (by norm_num [Interp.complex])

/-- `rubi1212r25` with the condition `c ≠ 0`. -/
def rubi1212r25Nondeg : CRule :=
  { rubi1212r25 with
    id := rubi1212r25.id ++ "_nondegenerate"
    conditions := rubi1212r25.conditions ++ [.ne (.var "c") (.int 0)] }

private theorem rubi1212r25Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (hlt : ¬ I.lt (-1) (-1)) :
    AntiderivRecHoldsF I P "x" rubi1212r25Nondeg.conditions rubi1212r25Nondeg.body
      rubi1212r25Nondeg.result
      rubi1212r25Nondeg.integrals := by
  intro env hcs t hF
  simp [rubi1212r25Nondeg, rubi1212r25, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, -, h3, hc⟩ := hcs
  have hp : p + 1 ≠ 0 := fun h => hlt (by rwa [eq_neg_of_add_eq_zero_left h] at h3)
  have hQ1 := hF.mono fun v hv => K.defined_add_one hv
  refine ⟨hQ1, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((hasDerivAt_next K (f := fun v => a + b * v + c * v ^ 2) hF.self_of_nhds
    (hasDerivAt_trinomial a b c t)).mul (hasDerivAt_line d e t)).const_mul
      (e * (c * (p + 1))⁻¹)).add
    (hΦ.const_mul (-(e ^ 2 * (p + 2) * (c * (p + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_one p (K.ne_zero _ _ hF.self_of_nhds)]
  have hk := mul_inv_cancel₀ (mul_ne_zero hc hp)
  generalize (c * (p + 1))⁻¹ = k at hk ⊢
  generalize P.pow (a + b * t + c * t ^ 2) p = W
  clear * - hk h0
  grind

theorem rubi1212r25Nondeg_holdsF_real : rubi1212r25Nondeg.HoldsF .real :=
  rubi1212r25Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real (by norm_num [Interp.real])

theorem rubi1212r25Nondeg_holdsF_complex : rubi1212r25Nondeg.HoldsF .complex :=
  rubi1212r25Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    (by norm_num [Interp.complex])

/-- `rubi1212r26` with the condition `c ≠ 0`. -/
def rubi1212r26Nondeg : CRule :=
  { rubi1212r26 with
    id := rubi1212r26.id ++ "_nondegenerate"
    conditions := rubi1212r26.conditions ++ [.ne (.var "c") (.int 0)] }

private theorem rubi1212r26Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (hlt : ¬ I.lt (-1) (-1)) :
    AntiderivRecHoldsF I P "x" rubi1212r26Nondeg.conditions rubi1212r26Nondeg.body
      rubi1212r26Nondeg.result
      rubi1212r26Nondeg.integrals := by
  intro env hcs t hF
  simp [rubi1212r26Nondeg, rubi1212r26, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, -, h3, hc⟩ := hcs
  have hp : p + 1 ≠ 0 := fun h => hlt (by rwa [eq_neg_of_add_eq_zero_left h] at h3)
  have hQ1 := hF.mono fun v hv => K.defined_add_one hv
  refine ⟨hQ1, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((hasDerivAt_next K (f := fun v => a + c * v ^ 2) hF.self_of_nhds
    (hasDerivAt_binomial a c t)).mul (hasDerivAt_line d e t)).const_mul (e * (c * (p + 1))⁻¹)).add
    (hΦ.const_mul (-(e ^ 2 * (p + 2) * (c * (p + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_one p (K.ne_zero _ _ hF.self_of_nhds)]
  have hk := mul_inv_cancel₀ (mul_ne_zero hc hp)
  generalize (c * (p + 1))⁻¹ = k at hk ⊢
  generalize P.pow (a + c * t ^ 2) p = W
  clear * - hk h0
  grind

theorem rubi1212r26Nondeg_holdsF_real : rubi1212r26Nondeg.HoldsF .real :=
  rubi1212r26Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real (by norm_num [Interp.real])

theorem rubi1212r26Nondeg_holdsF_complex : rubi1212r26Nondeg.HoldsF .complex :=
  rubi1212r26Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    (by norm_num [Interp.complex])

/-- Under the extension a power with exponent `3 / 2` is defined only where the principal square
root is differentiable, and the two are related as expected. -/
private def RootPower (I : Interp 𝕜) (P : PowerExt I) : Prop :=
  ∀ u : 𝕜, (∃ n, I.toInt? (3 * 2⁻¹ : 𝕜) = some n ∧ (n < 0 → ¬ u = 0)) ∨ P.powDefined u (3 * 2⁻¹) →
    P.powDefined u 2⁻¹ ∧ I.rootDefined u 2 ∧ P.pow u 2⁻¹ ≠ 0 ∧ ∀ v, I.root v 2 = P.pow v 2⁻¹

private theorem three_halves_not_int (n : ℤ) : (3 * 2⁻¹ : 𝕜) ≠ n := by
  intro h
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have h' : (3 : 𝕜) = 2 * n := by field_simp at h; exact h
  have : (3 : ℤ) = 2 * n := by exact_mod_cast h'
  omega

private theorem rootPower_real : RootPower Interp.real PowerExt.real := by
  intro u h
  have hu : 0 < u := by
    rcases h with ⟨n, hn, -⟩ | h | ⟨-, n, hn⟩
    · exact absurd ((Interp.real.toInt?_eq _ _).1 hn) (three_halves_not_int n)
    · exact h
    · exact absurd hn (three_halves_not_int n)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  refine ⟨Or.inl hu, ⟨h2, hu.le⟩, (Real.rpow_pos_of_pos hu _).ne', fun v => ?_⟩
  change Real.sqrt v = v ^ (2⁻¹ : ℝ)
  rw [Real.sqrt_eq_rpow, one_div]

private theorem rootPower_complex : RootPower Interp.complex PowerExt.complex := by
  intro u h
  have hu : u ∈ Complex.slitPlane := by
    rcases h with ⟨n, hn, -⟩ | h | ⟨-, n, hn⟩
    · exact absurd ((Interp.complex.toInt?_eq _ _).1 hn) (three_halves_not_int n)
    · exact h
    · exact absurd hn (three_halves_not_int n)
  have h2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  refine ⟨Or.inl hu, ⟨h2, Or.inl hu⟩, ?_, fun v => rfl⟩
  change u ^ (2⁻¹ : ℂ) ≠ 0
  simp [Complex.cpow_eq_zero_iff, Complex.slitPlane_ne_zero hu]

/-- The derivative of a linear function over `sqrt f`. -/
private theorem hasDerivAt_over_root {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (R : RootPower I P) {f : 𝕜 → 𝕜} {q' r s k t : 𝕜}
    (hu : (∃ n, I.toInt? (3 * 2⁻¹ : 𝕜) = some n ∧ (n < 0 → ¬ f t = 0)) ∨
      P.powDefined (f t) (3 * 2⁻¹)) (hf : HasDerivAt f q' t) :
    HasDerivAt (fun v => (r + s * v) * (k * I.root (f v) 2)⁻¹)
      ((s * f t - (r + s * t) * (q' / 2)) * k⁻¹ * (P.pow (f t) (3 * 2⁻¹))⁻¹) t := by
  obtain ⟨h1, -, h3, h4⟩ := R _ hu
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hn := K.ne_zero _ _ h1
  simp only [h4]
  have h := ((hasDerivAt_line r s t).mul ((K.hasDerivAt_comp' h1 hf).inv h3)).const_mul k⁻¹
  convert h using 1
  · funext v
    simp only [Pi.mul_apply, Pi.inv_apply, mul_inv]
    ring
  rw [K.pow_eq 1 hn (show (3 * 2⁻¹ : 𝕜) = 2⁻¹ + ((1 : ℤ) : 𝕜) by push_cast; field_simp; norm_num),
    zpow_one]
  simp only [Pi.inv_apply]
  field_simp
  ring

private theorem rubi1212r9_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (R : RootPower I P) :
    AntiderivHoldsUnderF I P "x" rubi1212r9.conditions rubi1212r9.body rubi1212r9.result := by
  intro env hcs t hF
  simp [rubi1212r9, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hd⟩ := hcs
  have hR := hF.1.mono fun v hv => R _ hv
  refine ⟨⟨hR.mono fun v hv => hv.2.1, hR.mono fun v hv =>
    Or.inl ⟨hd, hv.2.2.2 _ ▸ hv.2.2.1⟩⟩, ?_⟩
  have h := (hasDerivAt_over_root K R (f := fun v => a + b * v + c * v ^ 2)
    (r := b * d + -(2 * a * e)) (s := 2 * c * d + -(b * e)) (k := b ^ 2 + -(4 * a * c))
    hF.1.self_of_nhds (hasDerivAt_trinomial a b c t)).const_mul (-2)
  convert h using 1
  · funext v; ring
  generalize (P.pow (a + b * t + c * t ^ 2) (3 * 2⁻¹))⁻¹ = W
  have hk := mul_inv_cancel₀ hd
  generalize (b ^ 2 + -(4 * a * c))⁻¹ = k at hk ⊢
  linear_combination (-((d + e * t) * W)) * hk

theorem rubi1212r9_holdsF_real : rubi1212r9.HoldsF .real :=
  rubi1212r9_holdsF Interp.real PowerExt.real PowerCalc.real rootPower_real

theorem rubi1212r9_holdsF_complex : rubi1212r9.HoldsF .complex :=
  rubi1212r9_holdsF Interp.complex PowerExt.complex PowerCalc.complex rootPower_complex

/-- `r1212c66` with the condition `b^2 - 4 a c ≠ 0`. -/
def r1212c66Nondeg : CRule :=
  { r1212c66 with
    id := r1212c66.id ++ "_nondegenerate"
    conditions := r1212c66.conditions ++ [.ne (.app2 .add (.pow (.var "b") (.int 2))
      (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")))) (.int 0)] }

private theorem r1212c66Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (R : RootPower I P) :
    AntiderivHoldsUnderF I P "x" r1212c66Nondeg.conditions r1212c66Nondeg.body
      r1212c66Nondeg.result := by
  intro env hcs t hF
  simp [r1212c66Nondeg, r1212c66, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hd := hcs
  have hR := hF.1.mono fun v hv => R _ hv
  refine ⟨⟨hR.mono fun v hv => hv.2.1, hR.mono fun v hv =>
    Or.inl ⟨hd, hv.2.2.2 _ ▸ hv.2.2.1⟩⟩, ?_⟩
  have h := (hasDerivAt_over_root K R (f := fun v => a + b * v + c * v ^ 2)
    (r := b * d + -(2 * a * e)) (s := 2 * c * d + -(b * e)) (k := b ^ 2 + -(4 * a * c))
    hF.1.self_of_nhds (hasDerivAt_trinomial a b c t)).const_mul (-2)
  convert h using 1
  · funext v; ring
  generalize (P.pow (a + b * t + c * t ^ 2) (3 * 2⁻¹))⁻¹ = W
  have hk := mul_inv_cancel₀ hd
  generalize (b ^ 2 + -(4 * a * c))⁻¹ = k at hk ⊢
  linear_combination (-((d + e * t) * W)) * hk

theorem r1212c66Nondeg_holdsF_real : r1212c66Nondeg.HoldsF .real :=
  r1212c66Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real rootPower_real

theorem r1212c66Nondeg_holdsF_complex : r1212c66Nondeg.HoldsF .complex :=
  r1212c66Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex rootPower_complex

/-- `rubi1212r10` with the conditions `a ≠ 0` and `c ≠ 0`. -/
def rubi1212r10Nondeg : CRule :=
  { rubi1212r10 with
    id := rubi1212r10.id ++ "_nondegenerate"
    conditions := rubi1212r10.conditions ++ [.ne (.var "a") (.int 0), .ne (.var "c") (.int 0)] }

private theorem rubi1212r10Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (R : RootPower I P) :
    AntiderivHoldsUnderF I P "x" rubi1212r10Nondeg.conditions rubi1212r10Nondeg.body
      rubi1212r10Nondeg.result := by
  intro env hcs t hF
  simp [rubi1212r10Nondeg, rubi1212r10, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨ha, hc⟩ := hcs
  have hR := hF.1.mono fun v hv => R _ hv
  refine ⟨⟨hR.mono fun v hv => hv.2.1, hR.mono fun v hv =>
    Or.inl ⟨⟨ha, hc⟩, hv.2.2.2 _ ▸ hv.2.2.1⟩⟩, ?_⟩
  have h := hasDerivAt_over_root K R (f := fun v => a + c * v ^ 2)
    (r := -(a * e)) (s := c * d) (k := a * c)
    hF.1.self_of_nhds (hasDerivAt_binomial a c t)
  convert h using 1
  generalize (P.pow (a + c * t ^ 2) (3 * 2⁻¹))⁻¹ = W
  have hk := mul_inv_cancel₀ (mul_ne_zero ha hc)
  generalize (a * c)⁻¹ = k at hk ⊢
  linear_combination (-((d + e * t) * W)) * hk

theorem rubi1212r10Nondeg_holdsF_real : rubi1212r10Nondeg.HoldsF .real :=
  rubi1212r10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real rootPower_real

theorem rubi1212r10Nondeg_holdsF_complex : rubi1212r10Nondeg.HoldsF .complex :=
  rubi1212r10Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex rootPower_complex

omit [CharZero 𝕜] in
/-- A repeated quadratic is a multiple of the square of the linear factor with the same root. -/
private theorem square_relation {a b c d e : 𝕜} (h2 : (4 : 𝕜) ≠ 0) (hc : c ≠ 0)
    (h0 : b ^ 2 + -(4 * a * c) = 0) (h1 : 2 * c * d + -(b * e) = 0) (x : 𝕜) :
    c * (d + e * x) ^ 2 = e ^ 2 * (a + b * x + c * x ^ 2) := by
  apply mul_left_cancel₀ (mul_ne_zero h2 hc)
  linear_combination (2 * c * d + b * e + 4 * c * e * x) * h1 + e ^ 2 * h0

/-- `rubi1212r15` with the condition `c ≠ 0`. -/
def rubi1212r15Nondeg : CRule :=
  { rubi1212r15 with
    id := rubi1212r15.id ++ "_nondegenerate"
    conditions := rubi1212r15.conditions ++ [.ne (.var "c") (.int 0)] }

private theorem rubi1212r15Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rubi1212r15Nondeg.conditions rubi1212r15Nondeg.body
      rubi1212r15Nondeg.result
      rubi1212r15Nondeg.integrals := by
  intro env hcs t hF
  simp [rubi1212r15Nondeg, rubi1212r15, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, -, h1, hm, hc⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  obtain ⟨n, hn⟩ := eq_intCast hm
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  obtain rfl : m = ((2 * n : ℤ) : 𝕜) := by
    push_cast
    field_simp at hn
    linear_combination hn
  rw [hn]
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hQn := K.ne_zero _ _ hQ.self_of_nhds
  have he : e ≠ 0 := by
    rintro rfl
    have : d = 0 := by simpa [hc] using h1
    simp [this] at hD0
  have hcn : P.pow c (n : 𝕜) ≠ 0 := by rw [K.pow_int]; exact zpow_ne_zero _ hc
  refine ⟨hQ.mono fun x hx => K.defined_add_int _ hx, fun Φ hΦ =>
    ⟨⟨K.int_defined _ _ he, K.int_defined _ _ hc, Or.inl hcn⟩, ?_⟩⟩
  convert hΦ.const_mul (P.pow e ((2 * n : ℤ) : 𝕜) * (P.pow c (n : 𝕜))⁻¹) using 1
  have hs := congrArg (· ^ n) (square_relation (by norm_num) hc h0 h1 t)
  have hsq : ∀ u : 𝕜, (u ^ 2) ^ n = u ^ (2 * n) := fun u => by
    rw [← zpow_natCast, ← zpow_mul]; norm_cast
  simp only [mul_zpow, hsq] at hs
  rw [K.pow_add_int _ _ _ hQn]
  simp only [K.pow_int] at hcn ⊢
  have hk := mul_inv_cancel₀ hcn
  generalize (c ^ n)⁻¹ = k at hk ⊢
  linear_combination P.pow (a + b * t + c * t ^ 2) p * k * hs -
    P.pow (a + b * t + c * t ^ 2) p * (d + e * t) ^ (2 * n) * hk

theorem rubi1212r15Nondeg_holdsF_real : rubi1212r15Nondeg.HoldsF .real :=
  rubi1212r15Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1212r15Nondeg_holdsF_complex : rubi1212r15Nondeg.HoldsF .complex :=
  rubi1212r15Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- `rubi1212r16` with the condition `c ≠ 0`. -/
def rubi1212r16Nondeg : CRule :=
  { rubi1212r16 with
    id := rubi1212r16.id ++ "_nondegenerate"
    conditions := rubi1212r16.conditions ++ [.ne (.var "c") (.int 0)] }

private theorem rubi1212r16Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rubi1212r16Nondeg.conditions rubi1212r16Nondeg.body
      rubi1212r16Nondeg.result
      rubi1212r16Nondeg.integrals := by
  intro env hcs t hF
  simp [rubi1212r16Nondeg, rubi1212r16, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, -, h1, hm, hc⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  obtain ⟨n, hn⟩ := eq_intCast hm
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  obtain ⟨k, rfl, hk⟩ : ∃ k : 𝕜, m = k + 1 ∧ k = ((2 * n : ℤ) : 𝕜) := by
    refine ⟨m + -1, by ring, ?_⟩
    push_cast
    field_simp at hn
    linear_combination hn
  simp only [add_neg_cancel_right] at hn ⊢
  rw [hn]; subst hk
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hQn := K.ne_zero _ _ hQ.self_of_nhds
  have he : e ≠ 0 := by
    rintro rfl
    have : d = 0 := by simpa [hc] using h1
    simp [this] at hD0
  have hcn : P.pow c (n : 𝕜) ≠ 0 := by rw [K.pow_int]; exact zpow_ne_zero _ hc
  refine ⟨hQ.mono fun x hx => K.defined_add_int _ hx, fun Φ hΦ =>
    ⟨⟨K.int_defined _ _ he, K.int_defined _ _ hc, Or.inl hcn⟩, ?_⟩⟩
  convert hΦ.const_mul (P.pow e ((2 * n : ℤ) : 𝕜) * (P.pow c (n : 𝕜))⁻¹) using 1
  have hs := congrArg (· ^ n) (square_relation (by norm_num) hc h0 h1 t)
  have hsq : ∀ u : 𝕜, (u ^ 2) ^ n = u ^ (2 * n) := fun u => by
    rw [← zpow_natCast, ← zpow_mul]; norm_cast
  simp only [mul_zpow, hsq] at hs
  rw [K.pow_add_int _ _ _ hQn, K.pow_add_one _ hD0]
  simp only [K.pow_int] at hcn ⊢
  have hk := mul_inv_cancel₀ hcn
  generalize (c ^ n)⁻¹ = k at hk ⊢
  linear_combination (d + e * t) * P.pow (a + b * t + c * t ^ 2) p * k * hs -
    (d + e * t) * P.pow (a + b * t + c * t ^ 2) p * (d + e * t) ^ (2 * n) * hk

theorem rubi1212r16Nondeg_holdsF_real : rubi1212r16Nondeg.HoldsF .real :=
  rubi1212r16Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1212r16Nondeg_holdsF_complex : rubi1212r16Nondeg.HoldsF .complex :=
  rubi1212r16Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- A base at which a non-integer exponent is admitted admits every exponent. -/
private def FreeExponent (I : Interp 𝕜) (P : PowerExt I) : Prop :=
  ∀ u m q : 𝕜, (∀ n, ¬ I.toInt? m = some n) → P.powDefined u m →
    P.powDefined u q ∧ P.pow u q ≠ 0 ∧ P.pow u (m + q) = P.pow u m * P.pow u q

private theorem freeExponent_real : FreeExponent Interp.real PowerExt.real := by
  rintro u m q hm (hu | ⟨-, n, hn⟩)
  · exact ⟨Or.inl hu, (Real.rpow_pos_of_pos hu _).ne', Real.rpow_add hu _ _⟩
  · exact absurd ((Interp.real.toInt?_eq _ _).2 hn) (hm n)

private theorem freeExponent_complex : FreeExponent Interp.complex PowerExt.complex := by
  rintro u m q hm (hu | ⟨-, n, hn⟩)
  · have h0 := Complex.slitPlane_ne_zero hu
    exact ⟨Or.inl hu, by simp [PowerExt.complex, Complex.cpow_eq_zero_iff, h0],
      Complex.cpow_add _ _ h0⟩
  · exact absurd ((Interp.complex.toInt?_eq _ _).2 hn) (hm n)

/-- `rubi1212r17` with the condition `c ≠ 0`. -/
def rubi1212r17Nondeg : CRule :=
  { rubi1212r17 with
    id := rubi1212r17.id ++ "_nondegenerate"
    conditions := rubi1212r17.conditions ++ [.ne (.var "c") (.int 0)] }

private theorem rubi1212r17Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (E : FreeExponent I P) :
    AntiderivRecHoldsF I P "x" rubi1212r17Nondeg.conditions rubi1212r17Nondeg.body
      rubi1212r17Nondeg.result
      rubi1212r17Nondeg.integrals := by
  intro env hcs t hF
  simp [rubi1212r17Nondeg, rubi1212r17, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, -, h1, hm, hc⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hE := hD.mono fun v hv => E _ _ (2 * p) hm hv
  have hmp : ∀ᶠ v in 𝓝 t, P.powDefined (d + e * v) (m + 2 * p) :=
    hD.mono fun v hv => (E _ _ (m + 2 * p) hm hv).1
  refine ⟨hmp, fun Φ hΦ => ⟨⟨hQ, hE.mono fun v hv => hv.1, hE.mono fun v hv => Or.inl hv.2.1⟩, ?_⟩⟩
  obtain ⟨hE1, hE2, hE3⟩ := hE.self_of_nhds
  have hDn := K.ne_zero _ _ hD.self_of_nhds
  have hQn := K.ne_zero _ _ hQ.self_of_nhds
  have hrel : (b + 2 * c * t) * (d + e * t) = 2 * e * (a + b * t + c * t ^ 2) := by
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hc)
    linear_combination (b + 2 * c * t) * h1 + e * h0
  have h := ((K.hasDerivAt_comp' (f := fun v => a + b * v + c * v ^ 2) hQ.self_of_nhds
    (hasDerivAt_trinomial a b c t)).mul ((K.hasDerivAt_affine hE1).inv hE2)).mul hΦ
  convert h using 1
  simp only [Pi.mul_apply, Pi.inv_apply]
  rw [hE3]
  generalize P.pow (d + e * t) (2 * p) = V at hE2 ⊢
  generalize P.pow (d + e * t) m = U
  generalize P.pow (a + b * t + c * t ^ 2) p = W
  have hz : p * W * (b + 2 * c * t) / (a + b * t + c * t ^ 2) * V⁻¹ +
      W * (-(2 * p * e * V / (d + e * t)) / V ^ 2) = 0 := by
    have hVi := mul_inv_cancel₀ hE2
    have hDi := mul_inv_cancel₀ hDn
    have hQi := mul_inv_cancel₀ hQn
    simp only [div_eq_mul_inv, sq, mul_inv]
    generalize V⁻¹ = Vi at hVi ⊢
    generalize (d + e * t)⁻¹ = Di at hDi ⊢
    generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
    clear * - hVi hDi hQi hrel
    grind
  rw [hz]
  field_simp
  ring

theorem rubi1212r17Nondeg_holdsF_real : rubi1212r17Nondeg.HoldsF .real :=
  rubi1212r17Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real freeExponent_real

theorem rubi1212r17Nondeg_holdsF_complex : rubi1212r17Nondeg.HoldsF .complex :=
  rubi1212r17Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex freeExponent_complex

/-- `rubi1212r48` with the condition `e ≠ 0`. -/
def rubi1212r48Nondeg : CRule :=
  { rubi1212r48 with
    id := rubi1212r48.id ++ "_nondegenerate"
    conditions := rubi1212r48.conditions ++ [.ne (.var "e") (.int 0)] }

omit [CharZero 𝕜] in
private theorem rubi1212r48Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (S : SplitsPower I P) (hirr : ¬ I.lt 0 0) :
    AntiderivRecHoldsF I P "x" rubi1212r48Nondeg.conditions rubi1212r48Nondeg.body
      rubi1212r48Nondeg.result
      rubi1212r48Nondeg.integrals := by
  intro env hcs t hF
  simp [rubi1212r48Nondeg, rubi1212r48, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, hp, ha, hd, -, he⟩ := hcs
  have hp' : ¬ ∃ n : ℤ, p = n := fun ⟨n, hn⟩ => hp n ((I.toInt?_eq _ _).2 hn)
  have key := (hF.1.and hF.2).mono fun x hx => S a c d e m p x h0 ha hd he hp' hx.1 hx.2
  refine ⟨⟨key.mono fun x h => h.1, ?_, key.mono fun x h => h.2.1⟩, fun Φ hΦ => ?_⟩
  · have : d ≠ 0 := by
      rintro rfl
      exact hirr hd
    tauto
  · rwa [key.self_of_nhds.2.2] at hΦ

theorem rubi1212r48Nondeg_holdsF_real : rubi1212r48Nondeg.HoldsF .real :=
  rubi1212r48Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real splitsPower_real
    (by norm_num [Interp.real])

theorem rubi1212r48Nondeg_holdsF_complex : rubi1212r48Nondeg.HoldsF .complex :=
  rubi1212r48Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex splitsPower_complex
    (by norm_num [Interp.complex])

/-! ## Counterexamples

Each rule below omits a condition that its result needs.  At the listed values the integrand is
defined near the point, but a denominator of the result is zero. -/

omit [CharZero 𝕜] in
/-- With one residual, a result undefined where the integrand is defined refutes the rule. -/
private theorem undefinedResult (I : Interp 𝕜) (F G H : Expr) (cs : List Cond)
    (env : String → 𝕜) (t : 𝕜) (hcs : ∀ c ∈ cs, c.Holds I env)
    (hF : ∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) F)
    (hG : ∀ Φ, ¬ Defined I (recEnv env ["I1"] Φ "x" t) G) :
    ¬ AntiderivRecHolds I "x" cs F G [("I1", H)] := by
  let k := eval I (Function.update env "x" t) H
  apply not_antiderivRecHolds_result (ints := [("I1", H)]) env t hcs hF (fun _ z => k * z) _ (hG _)
  intro i hi
  simp only [List.mem_singleton] at hi
  subst i
  simpa [k] using (hasDerivAt_id' t).const_mul k

omit [CharZero 𝕜] in
/-- The same with two residuals. -/
private theorem undefinedResult₂ (I : Interp 𝕜) (F G H J : Expr) (cs : List Cond)
    (env : String → 𝕜) (t : 𝕜) (hcs : ∀ c ∈ cs, c.Holds I env)
    (hF : ∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) F)
    (hG : ∀ Φ, ¬ Defined I (recEnv env ["I1", "I2"] Φ "x" t) G) :
    ¬ AntiderivRecHolds I "x" cs F G [("I1", H), ("I2", J)] := by
  let k := eval I (Function.update env "x" t) H
  let l := eval I (Function.update env "x" t) J
  apply not_antiderivRecHolds_result (ints := [("I1", H), ("I2", J)]) env t hcs hF
    (fun s z => (if s = "I1" then k else l) * z) _ (hG _)
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · simpa [k] using (hasDerivAt_id' t).const_mul k
  · simpa [l] using (hasDerivAt_id' t).const_mul l

private theorem real_lt (a b : ℝ) : Interp.real.lt a b ↔ a < b := Iff.rfl

private theorem complex_lt (a b : ℂ) :
    Interp.complex.lt a b ↔ a.im = 0 ∧ b.im = 0 ∧ a.re < b.re := Iff.rfl

theorem r1212c12_counterexample_real : ¬ r1212c12.Holds .real := by
  have i0 : Interp.real.toInt? 0 = some 0 := (Interp.real.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.real.toInt? 1 = some 1 := (Interp.real.toInt?_eq _ _).2 (by simp)
  have i2 : Interp.real.toInt? 2 = some 2 := (Interp.real.toInt?_eq _ _).2 (by norm_num)
  have im : Interp.real.toInt? (-1) = some (-1) := (Interp.real.toInt?_eq _ _).2 (by simp)
  apply undefinedResult Interp.real _ _ _ _
    (fun s => if s = "d" then 1 else if s = "a" then 1 else if s = "m" then -2 else if s = "p" then
      1 else 0) 0
  · have hq : ∃ q : ℚ, (0 : ℝ) = q := ⟨0, by simp⟩
    norm_num [r1212c12, Cond.Holds, Defined, eval, i0, i1, i2, im, hq, real_lt]
  · filter_upwards with v
    simp [r1212c12, Defined, eval, i1]
  · intro Φ
    simp [r1212c12, Defined, eval, recEnv, i1, im]

theorem r1212c12_counterexample_complex : ¬ r1212c12.Holds .complex := by
  have i0 : Interp.complex.toInt? 0 = some 0 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.complex.toInt? 1 = some 1 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i2 : Interp.complex.toInt? 2 = some 2 := (Interp.complex.toInt?_eq _ _).2 (by norm_num)
  have im : Interp.complex.toInt? (-1) = some (-1) := (Interp.complex.toInt?_eq _ _).2 (by simp)
  apply undefinedResult Interp.complex _ _ _ _
    (fun s => if s = "d" then 1 else if s = "a" then 1 else if s = "m" then -2 else if s = "p" then
      1 else 0) 0
  · have hq : ∃ q : ℚ, (0 : ℂ) = q := ⟨0, by simp⟩
    norm_num [r1212c12, Cond.Holds, Defined, eval, i0, i1, i2, im, hq, complex_lt]
  · filter_upwards with v
    simp [r1212c12, Defined, eval, i1]
  · intro Φ
    simp [r1212c12, Defined, eval, recEnv, i1, im]

theorem r1212c13_counterexample_real : ¬ r1212c13.Holds .real := by
  have i0 : Interp.real.toInt? 0 = some 0 := (Interp.real.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.real.toInt? 1 = some 1 := (Interp.real.toInt?_eq _ _).2 (by simp)
  have i2 : Interp.real.toInt? 2 = some 2 := (Interp.real.toInt?_eq _ _).2 (by norm_num)
  have im : Interp.real.toInt? (-1) = some (-1) := (Interp.real.toInt?_eq _ _).2 (by simp)
  apply undefinedResult Interp.real _ _ _ _
    (fun s => if s = "d" then 1 else if s = "a" then 1 else if s = "p" then 1 else 0) 0
  · have hq : ∃ q : ℚ, (0 : ℝ) = q := ⟨0, by simp⟩
    norm_num [r1212c13, Cond.Holds, Defined, eval, i0, i1, i2, im, hq, real_lt]
  · filter_upwards with v
    simp [r1212c13, Defined, eval, i0, i1]
  · intro Φ
    simp [r1212c13, Defined, eval, recEnv, i1, im]

theorem r1212c13_counterexample_complex : ¬ r1212c13.Holds .complex := by
  have i0 : Interp.complex.toInt? 0 = some 0 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.complex.toInt? 1 = some 1 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i2 : Interp.complex.toInt? 2 = some 2 := (Interp.complex.toInt?_eq _ _).2 (by norm_num)
  have im : Interp.complex.toInt? (-1) = some (-1) := (Interp.complex.toInt?_eq _ _).2 (by simp)
  apply undefinedResult Interp.complex _ _ _ _
    (fun s => if s = "d" then 1 else if s = "a" then 1 else if s = "p" then 1 else 0) 0
  · have hq : ∃ q : ℚ, (0 : ℂ) = q := ⟨0, by simp⟩
    norm_num [r1212c13, Cond.Holds, Defined, eval, i0, i1, i2, im, hq, complex_lt]
  · filter_upwards with v
    simp [r1212c13, Defined, eval, i0, i1]
  · intro Φ
    simp [r1212c13, Defined, eval, recEnv, i1, im]

theorem r1212c14_counterexample_real : ¬ r1212c14.Holds .real := by
  have i0 : Interp.real.toInt? 0 = some 0 := (Interp.real.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.real.toInt? 1 = some 1 := (Interp.real.toInt?_eq _ _).2 (by simp)
  have i2 : Interp.real.toInt? 2 = some 2 := (Interp.real.toInt?_eq _ _).2 (by norm_num)
  have im : Interp.real.toInt? (-1) = some (-1) := (Interp.real.toInt?_eq _ _).2 (by simp)
  apply undefinedResult Interp.real _ _ _ _
    (fun s => if s = "d" then 1 else if s = "a" then 1 else if s = "m" then 2 else if s = "p" then
      -2 else 0) 0
  · have hq : ∃ q : ℚ, (0 : ℝ) = q := ⟨0, by simp⟩
    norm_num [r1212c14, Cond.Holds, Defined, eval, i0, i1, i2, im, hq, real_lt]
  · filter_upwards with v
    simp [r1212c14, Defined, eval]
  · intro Φ
    simp [r1212c14, Defined, eval, recEnv, im]

theorem r1212c14_counterexample_complex : ¬ r1212c14.Holds .complex := by
  have i0 : Interp.complex.toInt? 0 = some 0 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.complex.toInt? 1 = some 1 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i2 : Interp.complex.toInt? 2 = some 2 := (Interp.complex.toInt?_eq _ _).2 (by norm_num)
  have im : Interp.complex.toInt? (-1) = some (-1) := (Interp.complex.toInt?_eq _ _).2 (by simp)
  apply undefinedResult Interp.complex _ _ _ _
    (fun s => if s = "d" then 1 else if s = "a" then 1 else if s = "m" then 2 else if s = "p" then
      -2 else 0) 0
  · have hq : ∃ q : ℚ, (0 : ℂ) = q := ⟨0, by simp⟩
    norm_num [r1212c14, Cond.Holds, Defined, eval, i0, i1, i2, im, hq, complex_lt]
  · filter_upwards with v
    simp [r1212c14, Defined, eval]
  · intro Φ
    simp [r1212c14, Defined, eval, recEnv, im]

theorem r1212c15_counterexample_real : ¬ r1212c15.Holds .real := by
  have i0 : Interp.real.toInt? 0 = some 0 := (Interp.real.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.real.toInt? 1 = some 1 := (Interp.real.toInt?_eq _ _).2 (by simp)
  have i2 : Interp.real.toInt? 2 = some 2 := (Interp.real.toInt?_eq _ _).2 (by norm_num)
  have im : Interp.real.toInt? (-1) = some (-1) := (Interp.real.toInt?_eq _ _).2 (by simp)
  apply undefinedResult Interp.real _ _ _ _
    (fun s => if s = "d" then 1 else if s = "a" then 1 else if s = "p" then -2 else 0) 0
  · have hq : ∃ q : ℚ, (0 : ℝ) = q := ⟨0, by simp⟩
    norm_num [r1212c15, Cond.Holds, Defined, eval, i0, i1, i2, im, hq, real_lt]
  · filter_upwards with v
    simp [r1212c15, Defined, eval, i0]
  · intro Φ
    simp [r1212c15, Defined, eval, recEnv, i1, im]

theorem r1212c15_counterexample_complex : ¬ r1212c15.Holds .complex := by
  have i0 : Interp.complex.toInt? 0 = some 0 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.complex.toInt? 1 = some 1 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i2 : Interp.complex.toInt? 2 = some 2 := (Interp.complex.toInt?_eq _ _).2 (by norm_num)
  have im : Interp.complex.toInt? (-1) = some (-1) := (Interp.complex.toInt?_eq _ _).2 (by simp)
  apply undefinedResult Interp.complex _ _ _ _
    (fun s => if s = "d" then 1 else if s = "a" then 1 else if s = "p" then -2 else 0) 0
  · have hq : ∃ q : ℚ, (0 : ℂ) = q := ⟨0, by simp⟩
    norm_num [r1212c15, Cond.Holds, Defined, eval, i0, i1, i2, im, hq, complex_lt]
  · filter_upwards with v
    simp [r1212c15, Defined, eval, i0]
  · intro Φ
    simp [r1212c15, Defined, eval, recEnv, i1, im]

theorem r1212c21_counterexample_real : ¬ r1212c21.Holds .real := by
  have i0 : Interp.real.toInt? 0 = some 0 := (Interp.real.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.real.toInt? 1 = some 1 := (Interp.real.toInt?_eq _ _).2 (by simp)
  have i2 : Interp.real.toInt? 2 = some 2 := (Interp.real.toInt?_eq _ _).2 (by norm_num)
  have im : Interp.real.toInt? (-1) = some (-1) := (Interp.real.toInt?_eq _ _).2 (by simp)
  apply undefinedResult Interp.real _ _ _ _
    (fun s => if s = "d" then 1 else if s = "a" then 1 else if s = "m" then -2 else if s = "p" then
      1 else 0) 0
  · have hq : ∃ q : ℚ, (0 : ℝ) = q := ⟨0, by simp⟩
    norm_num [r1212c21, Cond.Holds, Defined, eval, i0, i1, i2, im, hq, real_lt]
  · filter_upwards with v
    simp [r1212c21, Defined, eval, i1]
  · intro Φ
    simp [r1212c21, Defined, eval, recEnv, im]

theorem r1212c21_counterexample_complex : ¬ r1212c21.Holds .complex := by
  have i0 : Interp.complex.toInt? 0 = some 0 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.complex.toInt? 1 = some 1 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i2 : Interp.complex.toInt? 2 = some 2 := (Interp.complex.toInt?_eq _ _).2 (by norm_num)
  have im : Interp.complex.toInt? (-1) = some (-1) := (Interp.complex.toInt?_eq _ _).2 (by simp)
  apply undefinedResult Interp.complex _ _ _ _
    (fun s => if s = "d" then 1 else if s = "a" then 1 else if s = "m" then -2 else if s = "p" then
      1 else 0) 0
  · have hq : ∃ q : ℚ, (0 : ℂ) = q := ⟨0, by simp⟩
    norm_num [r1212c21, Cond.Holds, Defined, eval, i0, i1, i2, im, hq, complex_lt]
  · filter_upwards with v
    simp [r1212c21, Defined, eval, i1]
  · intro Φ
    simp [r1212c21, Defined, eval, recEnv, im]

theorem r1212c32_counterexample_real : ¬ r1212c32.Holds .real := by
  have i0 : Interp.real.toInt? 0 = some 0 := (Interp.real.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.real.toInt? 1 = some 1 := (Interp.real.toInt?_eq _ _).2 (by simp)
  have i2 : Interp.real.toInt? 2 = some 2 := (Interp.real.toInt?_eq _ _).2 (by norm_num)
  have im : Interp.real.toInt? (-1) = some (-1) := (Interp.real.toInt?_eq _ _).2 (by simp)
  apply undefinedResult Interp.real _ _ _ _
    (fun s => if s = "d" then 1 else if s = "a" then 1 else if s = "m" then 1 else 0) 0
  · have hq : ∃ q : ℚ, (0 : ℝ) = q := ⟨0, by simp⟩
    norm_num [r1212c32, Cond.Holds, Defined, eval, i0, i1, i2, im, hq, real_lt]
  · filter_upwards with v
    simp [r1212c32, Defined, eval, i0, i1]
  · intro Φ
    simp [r1212c32, Defined, eval, recEnv, i0, i1, im]

theorem r1212c32_counterexample_complex : ¬ r1212c32.Holds .complex := by
  have i0 : Interp.complex.toInt? 0 = some 0 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.complex.toInt? 1 = some 1 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i2 : Interp.complex.toInt? 2 = some 2 := (Interp.complex.toInt?_eq _ _).2 (by norm_num)
  have im : Interp.complex.toInt? (-1) = some (-1) := (Interp.complex.toInt?_eq _ _).2 (by simp)
  apply undefinedResult Interp.complex _ _ _ _
    (fun s => if s = "d" then 1 else if s = "a" then 1 else if s = "m" then 1 else 0) 0
  · have hq : ∃ q : ℚ, (0 : ℂ) = q := ⟨0, by simp⟩
    norm_num [r1212c32, Cond.Holds, Defined, eval, i0, i1, i2, im, hq, complex_lt]
  · filter_upwards with v
    simp [r1212c32, Defined, eval, i0, i1]
  · intro Φ
    simp [r1212c32, Defined, eval, recEnv, i0, i1, im]

theorem r1212c33_counterexample_real : ¬ r1212c33.Holds .real := by
  have i0 : Interp.real.toInt? 0 = some 0 := (Interp.real.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.real.toInt? 1 = some 1 := (Interp.real.toInt?_eq _ _).2 (by simp)
  have i2 : Interp.real.toInt? 2 = some 2 := (Interp.real.toInt?_eq _ _).2 (by norm_num)
  have im : Interp.real.toInt? (-1) = some (-1) := (Interp.real.toInt?_eq _ _).2 (by simp)
  apply undefinedResult Interp.real _ _ _ _
    (fun s => if s = "d" then 1 else if s = "a" then 1 else if s = "p" then -2 else 0) 0
  · have hq : ∃ q : ℚ, (0 : ℝ) = q := ⟨0, by simp⟩
    norm_num [r1212c33, Cond.Holds, Defined, eval, i0, i1, i2, im, hq, real_lt]
  · filter_upwards with v
    simp [r1212c33, Defined, eval, i0]
  · intro Φ
    simp [r1212c33, Defined, eval, recEnv, i0, im]

theorem r1212c33_counterexample_complex : ¬ r1212c33.Holds .complex := by
  have i0 : Interp.complex.toInt? 0 = some 0 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.complex.toInt? 1 = some 1 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i2 : Interp.complex.toInt? 2 = some 2 := (Interp.complex.toInt?_eq _ _).2 (by norm_num)
  have im : Interp.complex.toInt? (-1) = some (-1) := (Interp.complex.toInt?_eq _ _).2 (by simp)
  apply undefinedResult Interp.complex _ _ _ _
    (fun s => if s = "d" then 1 else if s = "a" then 1 else if s = "p" then -2 else 0) 0
  · have hq : ∃ q : ℚ, (0 : ℂ) = q := ⟨0, by simp⟩
    norm_num [r1212c33, Cond.Holds, Defined, eval, i0, i1, i2, im, hq, complex_lt]
  · filter_upwards with v
    simp [r1212c33, Defined, eval, i0]
  · intro Φ
    simp [r1212c33, Defined, eval, recEnv, i0, im]

theorem r1212c34_counterexample_real : ¬ r1212c34.Holds .real := by
  have i0 : Interp.real.toInt? 0 = some 0 := (Interp.real.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.real.toInt? 1 = some 1 := (Interp.real.toInt?_eq _ _).2 (by simp)
  have i2 : Interp.real.toInt? 2 = some 2 := (Interp.real.toInt?_eq _ _).2 (by norm_num)
  have im : Interp.real.toInt? (-1) = some (-1) := (Interp.real.toInt?_eq _ _).2 (by simp)
  apply undefinedResult Interp.real _ _ _ _
    (fun s => if s = "d" then 1 else if s = "a" then 1 else if s = "m" then -3 else if s = "p" then
      1 else 0) 0
  · have hq : ∃ q : ℚ, (0 : ℝ) = q := ⟨0, by simp⟩
    norm_num [r1212c34, Cond.Holds, Defined, eval, i0, i1, i2, im, hq, real_lt]
  · filter_upwards with v
    simp [r1212c34, Defined, eval, i1]
  · intro Φ
    simp [r1212c34, Defined, eval, recEnv, i1, im]

theorem r1212c34_counterexample_complex : ¬ r1212c34.Holds .complex := by
  have i0 : Interp.complex.toInt? 0 = some 0 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.complex.toInt? 1 = some 1 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i2 : Interp.complex.toInt? 2 = some 2 := (Interp.complex.toInt?_eq _ _).2 (by norm_num)
  have im : Interp.complex.toInt? (-1) = some (-1) := (Interp.complex.toInt?_eq _ _).2 (by simp)
  apply undefinedResult Interp.complex _ _ _ _
    (fun s => if s = "d" then 1 else if s = "a" then 1 else if s = "m" then -3 else if s = "p" then
      1 else 0) 0
  · have hq : ∃ q : ℚ, (0 : ℂ) = q := ⟨0, by simp⟩
    norm_num [r1212c34, Cond.Holds, Defined, eval, i0, i1, i2, im, hq, complex_lt]
  · filter_upwards with v
    simp [r1212c34, Defined, eval, i1]
  · intro Φ
    simp [r1212c34, Defined, eval, recEnv, i1, im]

theorem r1212c37_counterexample_real : ¬ r1212c37.Holds .real := by
  have i0 : Interp.real.toInt? 0 = some 0 := (Interp.real.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.real.toInt? 1 = some 1 := (Interp.real.toInt?_eq _ _).2 (by simp)
  have i2 : Interp.real.toInt? 2 = some 2 := (Interp.real.toInt?_eq _ _).2 (by norm_num)
  have im : Interp.real.toInt? (-1) = some (-1) := (Interp.real.toInt?_eq _ _).2 (by simp)
  apply undefinedResult Interp.real _ _ _ _
    (fun s => if s = "d" then 1 else if s = "a" then 1 else if s = "m" then 2 else if s = "p" then
      -2 else 0) 0
  · have hq : ∃ q : ℚ, (0 : ℝ) = q := ⟨0, by simp⟩
    norm_num [r1212c37, Cond.Holds, Defined, eval, i0, i1, i2, im, hq, real_lt]
  · filter_upwards with v
    simp [r1212c37, Defined, eval]
  · intro Φ
    simp [r1212c37, Defined, eval, recEnv, im]

theorem r1212c37_counterexample_complex : ¬ r1212c37.Holds .complex := by
  have i0 : Interp.complex.toInt? 0 = some 0 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.complex.toInt? 1 = some 1 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i2 : Interp.complex.toInt? 2 = some 2 := (Interp.complex.toInt?_eq _ _).2 (by norm_num)
  have im : Interp.complex.toInt? (-1) = some (-1) := (Interp.complex.toInt?_eq _ _).2 (by simp)
  apply undefinedResult Interp.complex _ _ _ _
    (fun s => if s = "d" then 1 else if s = "a" then 1 else if s = "m" then 2 else if s = "p" then
      -2 else 0) 0
  · have hq : ∃ q : ℚ, (0 : ℂ) = q := ⟨0, by simp⟩
    norm_num [r1212c37, Cond.Holds, Defined, eval, i0, i1, i2, im, hq, complex_lt]
  · filter_upwards with v
    simp [r1212c37, Defined, eval]
  · intro Φ
    simp [r1212c37, Defined, eval, recEnv, im]

theorem r1212c60_counterexample_real : ¬ r1212c60.Holds .real := by
  have i0 : Interp.real.toInt? 0 = some 0 := (Interp.real.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.real.toInt? 1 = some 1 := (Interp.real.toInt?_eq _ _).2 (by simp)
  have i2 : Interp.real.toInt? 2 = some 2 := (Interp.real.toInt?_eq _ _).2 (by norm_num)
  have im : Interp.real.toInt? (-1) = some (-1) := (Interp.real.toInt?_eq _ _).2 (by simp)
  apply undefinedResult Interp.real _ _ _ _
    (fun s => if s = "d" then 1 else if s = "a" then 1 else if s = "m" then -4 else if s = "p" then
      1 else 0) 0
  · have hq : ∃ q : ℚ, (0 : ℝ) = q := ⟨0, by simp⟩
    norm_num [r1212c60, Cond.Holds, Defined, eval, i0, i1, i2, im, hq, real_lt]
  · filter_upwards with v
    simp [r1212c60, Defined, eval, i1]
  · intro Φ
    simp [r1212c60, Defined, eval, recEnv, i1, im]

theorem r1212c60_counterexample_complex : ¬ r1212c60.Holds .complex := by
  have i0 : Interp.complex.toInt? 0 = some 0 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.complex.toInt? 1 = some 1 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i2 : Interp.complex.toInt? 2 = some 2 := (Interp.complex.toInt?_eq _ _).2 (by norm_num)
  have im : Interp.complex.toInt? (-1) = some (-1) := (Interp.complex.toInt?_eq _ _).2 (by simp)
  apply undefinedResult Interp.complex _ _ _ _
    (fun s => if s = "d" then 1 else if s = "a" then 1 else if s = "m" then -4 else if s = "p" then
      1 else 0) 0
  · have hq : ∃ q : ℚ, (0 : ℂ) = q := ⟨0, by simp⟩
    norm_num [r1212c60, Cond.Holds, Defined, eval, i0, i1, i2, im, hq, complex_lt]
  · filter_upwards with v
    simp [r1212c60, Defined, eval, i1]
  · intro Φ
    simp [r1212c60, Defined, eval, recEnv, i1, im]

theorem r1212c65_counterexample_real : ¬ r1212c65.Holds .real := by
  have i0 : Interp.real.toInt? 0 = some 0 := (Interp.real.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.real.toInt? 1 = some 1 := (Interp.real.toInt?_eq _ _).2 (by simp)
  have i2 : Interp.real.toInt? 2 = some 2 := (Interp.real.toInt?_eq _ _).2 (by norm_num)
  have im : Interp.real.toInt? (-1) = some (-1) := (Interp.real.toInt?_eq _ _).2 (by simp)
  apply undefinedResult Interp.real _ _ _ _
    (fun s => if s = "d" then 1 else if s = "a" then 1 else if s = "m" then -3 else 0) 0
  · have hq : ∃ q : ℚ, (0 : ℝ) = q := ⟨0, by simp⟩
    norm_num [r1212c65, Cond.Holds, Defined, eval, i0, i1, i2, im, hq, real_lt]
  · filter_upwards with v
    simp [r1212c65, Defined, eval, i0]
  · intro Φ
    simp [r1212c65, Defined, eval, recEnv, i1, im]

theorem r1212c65_counterexample_complex : ¬ r1212c65.Holds .complex := by
  have i0 : Interp.complex.toInt? 0 = some 0 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.complex.toInt? 1 = some 1 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i2 : Interp.complex.toInt? 2 = some 2 := (Interp.complex.toInt?_eq _ _).2 (by norm_num)
  have im : Interp.complex.toInt? (-1) = some (-1) := (Interp.complex.toInt?_eq _ _).2 (by simp)
  apply undefinedResult Interp.complex _ _ _ _
    (fun s => if s = "d" then 1 else if s = "a" then 1 else if s = "m" then -3 else 0) 0
  · have hq : ∃ q : ℚ, (0 : ℂ) = q := ⟨0, by simp⟩
    norm_num [r1212c65, Cond.Holds, Defined, eval, i0, i1, i2, im, hq, complex_lt]
  · filter_upwards with v
    simp [r1212c65, Defined, eval, i0]
  · intro Φ
    simp [r1212c65, Defined, eval, recEnv, i1, im]

theorem rubi1212r57_counterexample_real : ¬ rubi1212r57.Holds .real := by
  have i0 : Interp.real.toInt? 0 = some 0 := (Interp.real.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.real.toInt? 1 = some 1 := (Interp.real.toInt?_eq _ _).2 (by simp)
  have i2 : Interp.real.toInt? 2 = some 2 := (Interp.real.toInt?_eq _ _).2 (by norm_num)
  have im : Interp.real.toInt? (-1) = some (-1) := (Interp.real.toInt?_eq _ _).2 (by simp)
  apply undefinedResult Interp.real _ _ _ _
    (fun s => if s = "d" then 1 else if s = "a" then 1 else if s = "b" then 1 else if s = "m" then
      -2 else if s = "p" then 1 else 0) 0
  · have hq : ∃ q : ℚ, (0 : ℝ) = q := ⟨0, by simp⟩
    norm_num [rubi1212r57, Cond.Holds, Defined, eval, i0, i1, i2, im, hq, real_lt]
  · filter_upwards with v
    simp [rubi1212r57, Defined, eval, i1]
  · intro Φ
    simp [rubi1212r57, Defined, eval, recEnv, i1, im]

theorem rubi1212r57_counterexample_complex : ¬ rubi1212r57.Holds .complex := by
  have i0 : Interp.complex.toInt? 0 = some 0 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.complex.toInt? 1 = some 1 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i2 : Interp.complex.toInt? 2 = some 2 := (Interp.complex.toInt?_eq _ _).2 (by norm_num)
  have im : Interp.complex.toInt? (-1) = some (-1) := (Interp.complex.toInt?_eq _ _).2 (by simp)
  apply undefinedResult Interp.complex _ _ _ _
    (fun s => if s = "d" then 1 else if s = "a" then 1 else if s = "b" then 1 else if s = "m" then
      -2 else if s = "p" then 1 else 0) 0
  · have hq : ∃ q : ℚ, (0 : ℂ) = q := ⟨0, by simp⟩
    norm_num [rubi1212r57, Cond.Holds, Defined, eval, i0, i1, i2, im, hq, complex_lt]
  · filter_upwards with v
    simp [rubi1212r57, Defined, eval, i1]
  · intro Φ
    simp [rubi1212r57, Defined, eval, recEnv, i1, im]

theorem rubi1212r58_counterexample_real : ¬ rubi1212r58.Holds .real := by
  have i0 : Interp.real.toInt? 0 = some 0 := (Interp.real.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.real.toInt? 1 = some 1 := (Interp.real.toInt?_eq _ _).2 (by simp)
  have i2 : Interp.real.toInt? 2 = some 2 := (Interp.real.toInt?_eq _ _).2 (by norm_num)
  have im : Interp.real.toInt? (-1) = some (-1) := (Interp.real.toInt?_eq _ _).2 (by simp)
  apply undefinedResult Interp.real _ _ _ _
    (fun s => if s = "d" then 1 else if s = "a" then 1 else if s = "b" then 1 else if s = "p" then
      1 else 0) 0
  · have hq : ∃ q : ℚ, (0 : ℝ) = q := ⟨0, by simp⟩
    norm_num [rubi1212r58, Cond.Holds, Defined, eval, i0, i1, i2, im, hq, real_lt]
  · filter_upwards with v
    simp [rubi1212r58, Defined, eval, i0, i1]
  · intro Φ
    simp [rubi1212r58, Defined, eval, recEnv, i1, im]

theorem rubi1212r58_counterexample_complex : ¬ rubi1212r58.Holds .complex := by
  have i0 : Interp.complex.toInt? 0 = some 0 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.complex.toInt? 1 = some 1 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i2 : Interp.complex.toInt? 2 = some 2 := (Interp.complex.toInt?_eq _ _).2 (by norm_num)
  have im : Interp.complex.toInt? (-1) = some (-1) := (Interp.complex.toInt?_eq _ _).2 (by simp)
  apply undefinedResult Interp.complex _ _ _ _
    (fun s => if s = "d" then 1 else if s = "a" then 1 else if s = "b" then 1 else if s = "p" then
      1 else 0) 0
  · have hq : ∃ q : ℚ, (0 : ℂ) = q := ⟨0, by simp⟩
    norm_num [rubi1212r58, Cond.Holds, Defined, eval, i0, i1, i2, im, hq, complex_lt]
  · filter_upwards with v
    simp [rubi1212r58, Defined, eval, i0, i1]
  · intro Φ
    simp [rubi1212r58, Defined, eval, recEnv, i1, im]

theorem rubi1212r60_counterexample_real : ¬ rubi1212r60.Holds .real := by
  have i0 : Interp.real.toInt? 0 = some 0 := (Interp.real.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.real.toInt? 1 = some 1 := (Interp.real.toInt?_eq _ _).2 (by simp)
  have i2 : Interp.real.toInt? 2 = some 2 := (Interp.real.toInt?_eq _ _).2 (by norm_num)
  have im : Interp.real.toInt? (-1) = some (-1) := (Interp.real.toInt?_eq _ _).2 (by simp)
  apply undefinedResult Interp.real _ _ _ _
    (fun s => if s = "d" then 1 else if s = "a" then 1 else if s = "b" then 1 else if s = "p" then
      -2 else 0) 0
  · have hq : ∃ q : ℚ, (0 : ℝ) = q := ⟨0, by simp⟩
    norm_num [rubi1212r60, Cond.Holds, Defined, eval, i0, i1, i2, im, hq, real_lt]
  · filter_upwards [(continuous_id.tendsto 0).eventually_ne (show (0 : ℝ) ≠ -1 by norm_num)]
      with v hv
    have hv' : 1 + v ≠ 0 := fun h => hv (eq_neg_of_add_eq_zero_right h)
    simp [rubi1212r60, Defined, eval, i0, hv']
  · intro Φ
    simp [rubi1212r60, Defined, eval, recEnv, i1, im]

theorem rubi1212r60_counterexample_complex : ¬ rubi1212r60.Holds .complex := by
  have i0 : Interp.complex.toInt? 0 = some 0 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.complex.toInt? 1 = some 1 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i2 : Interp.complex.toInt? 2 = some 2 := (Interp.complex.toInt?_eq _ _).2 (by norm_num)
  have im : Interp.complex.toInt? (-1) = some (-1) := (Interp.complex.toInt?_eq _ _).2 (by simp)
  apply undefinedResult Interp.complex _ _ _ _
    (fun s => if s = "d" then 1 else if s = "a" then 1 else if s = "b" then 1 else if s = "p" then
      -2 else 0) 0
  · have hq : ∃ q : ℚ, (0 : ℂ) = q := ⟨0, by simp⟩
    norm_num [rubi1212r60, Cond.Holds, Defined, eval, i0, i1, i2, im, hq, complex_lt]
  · filter_upwards [(continuous_id.tendsto 0).eventually_ne (show (0 : ℂ) ≠ -1 by norm_num)]
      with v hv
    have hv' : 1 + v ≠ 0 := fun h => hv (eq_neg_of_add_eq_zero_right h)
    simp [rubi1212r60, Defined, eval, i0, hv']
  · intro Φ
    simp [rubi1212r60, Defined, eval, recEnv, i1, im]

theorem rubi1212r37_counterexample_real : ¬ rubi1212r37.Holds .real := by
  have i0 : Interp.real.toInt? 0 = some 0 := (Interp.real.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.real.toInt? 1 = some 1 := (Interp.real.toInt?_eq _ _).2 (by simp)
  have i2 : Interp.real.toInt? 2 = some 2 := (Interp.real.toInt?_eq _ _).2 (by norm_num)
  have im : Interp.real.toInt? (-1) = some (-1) := (Interp.real.toInt?_eq _ _).2 (by simp)
  apply undefinedResult Interp.real _ _ _ _
    (fun s => if s = "d" then 1 else if s = "a" then 1 else if s = "b" then 1 else if s = "p" then
      1 else 0) 0
  · have hq : ∃ q : ℚ, (0 : ℝ) = q := ⟨0, by simp⟩
    norm_num [rubi1212r37, Cond.Holds, Defined, eval, i0, i1, i2, im, hq, real_lt]
  · filter_upwards with v
    simp [rubi1212r37, Defined, eval, i0, i1]
  · intro Φ
    simp [rubi1212r37, Defined, eval, recEnv, i1, im]

theorem rubi1212r37_counterexample_complex : ¬ rubi1212r37.Holds .complex := by
  have i0 : Interp.complex.toInt? 0 = some 0 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.complex.toInt? 1 = some 1 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i2 : Interp.complex.toInt? 2 = some 2 := (Interp.complex.toInt?_eq _ _).2 (by norm_num)
  have im : Interp.complex.toInt? (-1) = some (-1) := (Interp.complex.toInt?_eq _ _).2 (by simp)
  apply undefinedResult Interp.complex _ _ _ _
    (fun s => if s = "d" then 1 else if s = "a" then 1 else if s = "b" then 1 else if s = "p" then
      1 else 0) 0
  · have hq : ∃ q : ℚ, (0 : ℂ) = q := ⟨0, by simp⟩
    norm_num [rubi1212r37, Cond.Holds, Defined, eval, i0, i1, i2, im, hq, complex_lt]
  · filter_upwards with v
    simp [rubi1212r37, Defined, eval, i0, i1]
  · intro Φ
    simp [rubi1212r37, Defined, eval, recEnv, i1, im]

theorem rubi1212r66_counterexample_real : ¬ rubi1212r66.Holds .real := by
  have i0 : Interp.real.toInt? 0 = some 0 := (Interp.real.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.real.toInt? 1 = some 1 := (Interp.real.toInt?_eq _ _).2 (by simp)
  have i2 : Interp.real.toInt? 2 = some 2 := (Interp.real.toInt?_eq _ _).2 (by norm_num)
  have im : Interp.real.toInt? (-1) = some (-1) := (Interp.real.toInt?_eq _ _).2 (by simp)
  apply undefinedResult Interp.real _ _ _ _
    (fun s => if s = "e" then 1 else if s = "a" then 1 else if s = "c" then 1 else if s = "m" then
      -2 else if s = "p" then 1 else 0) 1
  · have hq : ∃ q : ℚ, (0 : ℝ) = q := ⟨0, by simp⟩
    norm_num [rubi1212r66, Cond.Holds, Defined, eval, i0, i1, i2, im, hq, real_lt]
  · filter_upwards [(continuous_id.tendsto 1).eventually_ne (show (1 : ℝ) ≠ 0 by norm_num)]
      with v hv
    have hv' : v ≠ 0 := hv
    simp [rubi1212r66, Defined, eval, i1, hv']
  · intro Φ
    simp [rubi1212r66, Defined, eval, recEnv, im]

theorem rubi1212r66_counterexample_complex : ¬ rubi1212r66.Holds .complex := by
  have i0 : Interp.complex.toInt? 0 = some 0 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.complex.toInt? 1 = some 1 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i2 : Interp.complex.toInt? 2 = some 2 := (Interp.complex.toInt?_eq _ _).2 (by norm_num)
  have im : Interp.complex.toInt? (-1) = some (-1) := (Interp.complex.toInt?_eq _ _).2 (by simp)
  apply undefinedResult Interp.complex _ _ _ _
    (fun s => if s = "e" then 1 else if s = "a" then 1 else if s = "c" then 1 else if s = "m" then
      -2 else if s = "p" then 1 else 0) 1
  · have hq : ∃ q : ℚ, (0 : ℂ) = q := ⟨0, by simp⟩
    norm_num [rubi1212r66, Cond.Holds, Defined, eval, i0, i1, i2, im, hq, complex_lt]
  · filter_upwards [(continuous_id.tendsto 1).eventually_ne (show (1 : ℂ) ≠ 0 by norm_num)]
      with v hv
    have hv' : v ≠ 0 := hv
    simp [rubi1212r66, Defined, eval, i1, hv']
  · intro Φ
    simp [rubi1212r66, Defined, eval, recEnv, im]

theorem rubi1212r7_counterexample_real : ¬ rubi1212r7.Holds .real := by
  have i0 : Interp.real.toInt? 0 = some 0 := (Interp.real.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.real.toInt? 1 = some 1 := (Interp.real.toInt?_eq _ _).2 (by simp)
  have i2 : Interp.real.toInt? 2 = some 2 := (Interp.real.toInt?_eq _ _).2 (by norm_num)
  have im : Interp.real.toInt? (-1) = some (-1) := (Interp.real.toInt?_eq _ _).2 (by simp)
  apply undefinedResult₂ Interp.real _ _ _ _ _
    (fun s => if s = "d" then 1 else if s = "e" then 1 else if s = "a" then 1 else if s = "b" then
      1 else 0) 0
  · have hq : ∃ q : ℚ, (0 : ℝ) = q := ⟨0, by simp⟩
    norm_num [rubi1212r7, Cond.Holds, Defined, eval, i0, i1, i2, im, hq, real_lt]
  · filter_upwards [(continuous_id.tendsto 0).eventually_ne (show (0 : ℝ) ≠ -1 by norm_num)]
      with v hv
    have hv' : 1 + v ≠ 0 := fun h => hv (eq_neg_of_add_eq_zero_right h)
    simp [rubi1212r7, Defined, eval, im, hv']
  · intro Φ
    simp [rubi1212r7, Defined, eval, recEnv, im]

theorem rubi1212r7_counterexample_complex : ¬ rubi1212r7.Holds .complex := by
  have i0 : Interp.complex.toInt? 0 = some 0 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.complex.toInt? 1 = some 1 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i2 : Interp.complex.toInt? 2 = some 2 := (Interp.complex.toInt?_eq _ _).2 (by norm_num)
  have im : Interp.complex.toInt? (-1) = some (-1) := (Interp.complex.toInt?_eq _ _).2 (by simp)
  apply undefinedResult₂ Interp.complex _ _ _ _ _
    (fun s => if s = "d" then 1 else if s = "e" then 1 else if s = "a" then 1 else if s = "b" then
      1 else 0) 0
  · have hq : ∃ q : ℚ, (0 : ℂ) = q := ⟨0, by simp⟩
    norm_num [rubi1212r7, Cond.Holds, Defined, eval, i0, i1, i2, im, hq, complex_lt]
  · filter_upwards [(continuous_id.tendsto 0).eventually_ne (show (0 : ℂ) ≠ -1 by norm_num)]
      with v hv
    have hv' : 1 + v ≠ 0 := fun h => hv (eq_neg_of_add_eq_zero_right h)
    simp [rubi1212r7, Defined, eval, im, hv']
  · intro Φ
    simp [rubi1212r7, Defined, eval, recEnv, im]

/-! ## Variants with the missing conditions -/

private theorem order_real : ∀ m p : ℝ, Interp.real.lt 0 p → Interp.real.lt (-1) m ∨ m = -1 →
    m + 2 * p + 1 ≠ 0 := by
  intro m p hp hm h
  replace hp : 0 < p := hp
  rcases hm with hm | rfl
  · replace hm : -1 < m := hm
    linarith
  · linarith

private theorem order_complex : ∀ m p : ℂ, Interp.complex.lt 0 p →
    Interp.complex.lt (-1) m ∨ m = -1 → m + 2 * p + 1 ≠ 0 := by
  intro m p hp hm h
  have hp' : 0 < p.re := by simpa using hp.2.2
  have h' := congrArg Complex.re h
  simp at h'
  rcases hm with hm | rfl
  · have hm' : -1 < m.re := by simpa using hm.2.2
    linarith
  · simp at h'
    linarith

/-- `r1212c12` with the conditions `d ≠ 0` and `e ≠ 0`. -/
def r1212c12Nondeg : CRule :=
  { r1212c12 with
    id := r1212c12.id ++ "_nondegenerate"
    conditions := r1212c12.conditions ++ [.ne (.var "d") (.int 0), .ne (.var "e") (.int 0)] }

/-- Lowering the exponent of the quadratic. -/
private theorem r1212c12Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
  (hlt : ¬ I.lt (-1) (-1)) :
    AntiderivRecHoldsF I P "x" r1212c12Nondeg.conditions r1212c12Nondeg.body
      r1212c12Nondeg.result r1212c12Nondeg.integrals := by
  intro env hcs t hF
  simp [r1212c12Nondeg, r1212c12, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, -, -, h3, -, -, hd, he⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hm1 : m + 1 ≠ 0 := fun h => hlt (by rwa [eq_neg_of_add_eq_zero_left h] at h3)
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  have hD2 := hD.mono fun v hv => K.defined_add_two hv
  have hQm1 := hQ.mono fun v hv => K.defined_add_neg_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m + 1) (p' := p) (1) (0) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul ((e * (m + 1))⁻¹)).add
    (hΦ.const_mul (-(b * p * (d * e * (m + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_two m hDn, K.pow_add_neg_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := e * (m + 1)) (mul_ne_zero (he) (hm1))
  generalize (e * (m + 1))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ (a := d * e * (m + 1)) (mul_ne_zero (mul_ne_zero (hd) (he)) (hm1))
  generalize (d * e * (m + 1))⁻¹ = k1 at hk1 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_zero, mul_one, zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  have hk : k0 = d * k1 := by linear_combination (d * k1) * hk0 - k0 * hk1
  clear * - hk0 hk1 hDi hQi h0 hk
  grind

theorem r1212c12Nondeg_holdsF_real : r1212c12Nondeg.HoldsF .real :=
  r1212c12Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real (by norm_num [Interp.real])

theorem r1212c12Nondeg_holdsF_complex : r1212c12Nondeg.HoldsF .complex :=
  r1212c12Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    (by norm_num [Interp.complex])

/-- `rubi1212r57` with the conditions `d ≠ 0` and `e ≠ 0`. -/
def rubi1212r57Nondeg : CRule :=
  { rubi1212r57 with
    id := rubi1212r57.id ++ "_nondegenerate"
    conditions := rubi1212r57.conditions ++ [.ne (.var "d") (.int 0), .ne (.var "e") (.int 0)] }

/-- Lowering the exponent of the quadratic. -/
private theorem rubi1212r57Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
  (hlt : ¬ I.lt (-1) (-1)) :
    AntiderivRecHoldsF I P "x" rubi1212r57Nondeg.conditions rubi1212r57Nondeg.body
      rubi1212r57Nondeg.result rubi1212r57Nondeg.integrals := by
  intro env hcs t hF
  simp [rubi1212r57Nondeg, rubi1212r57, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, -, -, h3, -, -, hd, he⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hm1 : m + 1 ≠ 0 := fun h => hlt (by rwa [eq_neg_of_add_eq_zero_left h] at h3)
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  have hD2 := hD.mono fun v hv => K.defined_add_two hv
  have hQm1 := hQ.mono fun v hv => K.defined_add_neg_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m + 1) (p' := p) (1) (0) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul ((e * (m + 1))⁻¹)).add
    (hΦ.const_mul (-(b * p * (d * e * (m + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_two m hDn, K.pow_add_neg_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := e * (m + 1)) (mul_ne_zero (he) (hm1))
  generalize (e * (m + 1))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ (a := d * e * (m + 1)) (mul_ne_zero (mul_ne_zero (hd) (he)) (hm1))
  generalize (d * e * (m + 1))⁻¹ = k1 at hk1 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_zero, mul_one, zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  have hk : k0 = d * k1 := by linear_combination (d * k1) * hk0 - k0 * hk1
  clear * - hk0 hk1 hDi hQi h0 hk
  grind

theorem rubi1212r57Nondeg_holdsF_real : rubi1212r57Nondeg.HoldsF .real :=
  rubi1212r57Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real (by norm_num [Interp.real])

theorem rubi1212r57Nondeg_holdsF_complex : rubi1212r57Nondeg.HoldsF .complex :=
  rubi1212r57Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    (by norm_num [Interp.complex])

/-- `r1212c13` with the conditions `b ≠ 0` and `e ≠ 0`. -/
def r1212c13Nondeg : CRule :=
  { r1212c13 with
    id := r1212c13.id ++ "_nondegenerate"
    conditions := r1212c13.conditions ++ [.ne (.var "b") (.int 0), .ne (.var "e") (.int 0)] }

/-- Lowering the exponent of the quadratic, keeping the linear factor. -/
private theorem r1212c13Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
  (hge : ∀ m p : 𝕜, I.lt 0 p → I.lt (-1) m ∨ m = -1 → m + 2 * p + 1 ≠ 0) :
    AntiderivRecHoldsF I P "x" r1212c13Nondeg.conditions r1212c13Nondeg.body
      r1212c13Nondeg.result r1212c13Nondeg.integrals := by
  intro env hcs t hF
  simp [r1212c13Nondeg, r1212c13, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, -, h3, h4, -, -, -, -, hb, he⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have h1 := hge m p h3 h4
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  have hQm1 := hQ.mono fun v hv => K.defined_add_neg_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m + 1) (p' := p) (1) (0) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul ((e * (m + 2 * p + 1))⁻¹)).add
    (hΦ.const_mul (-(d * p * (b ^ 2 + -(4 * a * c)) * (b * e * (m + 2 * p + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_neg_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := e * (m + 2 * p + 1)) (mul_ne_zero (he) (h1))
  generalize (e * (m + 2 * p + 1))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ (a := b * e * (m + 2 * p + 1))
    (mul_ne_zero (mul_ne_zero (hb) (he)) (h1))
  generalize (b * e * (m + 2 * p + 1))⁻¹ = k1 at hk1 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_zero, mul_one, zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  have hk : k0 = b * k1 := by linear_combination (b * k1) * hk0 - k0 * hk1
  have hb' := mul_inv_cancel₀ hb
  clear * - hk0 hk1 hDi hQi h0 hk hb'
  grind

theorem r1212c13Nondeg_holdsF_real : r1212c13Nondeg.HoldsF .real :=
  r1212c13Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real order_real

theorem r1212c13Nondeg_holdsF_complex : r1212c13Nondeg.HoldsF .complex :=
  r1212c13Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex order_complex

/-- `rubi1212r58` with the conditions `b ≠ 0` and `e ≠ 0`. -/
def rubi1212r58Nondeg : CRule :=
  { rubi1212r58 with
    id := rubi1212r58.id ++ "_nondegenerate"
    conditions := rubi1212r58.conditions ++ [.ne (.var "b") (.int 0), .ne (.var "e") (.int 0)] }

/-- Lowering the exponent of the quadratic, keeping the linear factor. -/
private theorem rubi1212r58Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
  (hge : ∀ m p : 𝕜, I.lt 0 p → I.lt (-1) m ∨ m = -1 → m + 2 * p + 1 ≠ 0) :
    AntiderivRecHoldsF I P "x" rubi1212r58Nondeg.conditions rubi1212r58Nondeg.body
      rubi1212r58Nondeg.result rubi1212r58Nondeg.integrals := by
  intro env hcs t hF
  simp [rubi1212r58Nondeg, rubi1212r58, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, -, h3, h4, -, -, -, -, hb, he⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have h1 := hge m p h3 h4
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  have hQm1 := hQ.mono fun v hv => K.defined_add_neg_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m + 1) (p' := p) (1) (0) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul ((e * (m + 2 * p + 1))⁻¹)).add
    (hΦ.const_mul (-(d * p * (b ^ 2 + -(4 * a * c)) * (b * e * (m + 2 * p + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_neg_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := e * (m + 2 * p + 1)) (mul_ne_zero (he) (h1))
  generalize (e * (m + 2 * p + 1))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ (a := b * e * (m + 2 * p + 1))
    (mul_ne_zero (mul_ne_zero (hb) (he)) (h1))
  generalize (b * e * (m + 2 * p + 1))⁻¹ = k1 at hk1 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_zero, mul_one, zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  have hk : k0 = b * k1 := by linear_combination (b * k1) * hk0 - k0 * hk1
  have hb' := mul_inv_cancel₀ hb
  clear * - hk0 hk1 hDi hQi h0 hk hb'
  grind

theorem rubi1212r58Nondeg_holdsF_real : rubi1212r58Nondeg.HoldsF .real :=
  rubi1212r58Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real order_real

theorem rubi1212r58Nondeg_holdsF_complex : rubi1212r58Nondeg.HoldsF .complex :=
  rubi1212r58Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex order_complex

/-- `r1212c14` with the condition `b ≠ 0`. -/
def r1212c14Nondeg : CRule :=
  { r1212c14 with
    id := r1212c14.id ++ "_nondegenerate"
    conditions := r1212c14.conditions ++ [.ne (.var "b") (.int 0)] }

/-- Lowering the exponent of a linear factor proportional to the derivative. -/
private theorem r1212c14Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
  (hlt : ¬ I.lt (-1) (-1)) :
    AntiderivRecHoldsF I P "x" r1212c14Nondeg.conditions r1212c14Nondeg.body
      r1212c14Nondeg.result r1212c14Nondeg.integrals := by
  intro env hcs t hF
  simp [r1212c14Nondeg, r1212c14, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, -, h3, -, -, hb⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hp : p + 1 ≠ 0 := fun h => hlt (by rwa [eq_neg_of_add_eq_zero_left h] at h3)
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
  have hk0 := mul_inv_cancel₀ (a := b * (p + 1)) (mul_ne_zero (hb) (hp))
  generalize (b * (p + 1))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, shift_neg_one, inv_sq, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  clear * - hk0 hDi hQi h0
  grind

theorem r1212c14Nondeg_holdsF_real : r1212c14Nondeg.HoldsF .real :=
  r1212c14Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real (by norm_num [Interp.real])

theorem r1212c14Nondeg_holdsF_complex : r1212c14Nondeg.HoldsF .complex :=
  r1212c14Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    (by norm_num [Interp.complex])

/-- `r1212c15` with the conditions `e ≠ 0` and `b^2 - 4 a c ≠ 0`. -/
def r1212c15Nondeg : CRule :=
  { r1212c15 with
    id := r1212c15.id ++ "_nondegenerate"
    conditions := r1212c15.conditions ++ [.ne (.var "e") (.int 0), .ne
      (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1))
      (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")))) (.int 0)] }

/-- Raising the exponent of the quadratic, keeping the linear factor. -/
private theorem r1212c15Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
  (hlt : ¬ I.lt (-1) (-1)) :
    AntiderivRecHoldsF I P "x" r1212c15Nondeg.conditions r1212c15Nondeg.body
      r1212c15Nondeg.result r1212c15Nondeg.integrals := by
  intro env hcs t hF
  simp [r1212c15Nondeg, r1212c15, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, -, h3, -, -, -, he, hd⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hp : p + 1 ≠ 0 := fun h => hlt (by rwa [eq_neg_of_add_eq_zero_left h] at h3)
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m + 1) (p' := p + 1) (1) (1) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul
      (2 * c * (e * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹)).add
    (hΦ.const_mul (-(2 * c * e * (m + 2 * p + 3) * (e * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := e * (p + 1) * (b ^ 2 + -(4 * a * c)))
    (mul_ne_zero (mul_ne_zero (he) (hp)) (hd))
  generalize (e * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  clear * - hk0 hDi hQi h0
  grind

theorem r1212c15Nondeg_holdsF_real : r1212c15Nondeg.HoldsF .real :=
  r1212c15Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real (by norm_num [Interp.real])

theorem r1212c15Nondeg_holdsF_complex : r1212c15Nondeg.HoldsF .complex :=
  r1212c15Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    (by norm_num [Interp.complex])

/-- `rubi1212r60` with the condition `e ≠ 0`. -/
def rubi1212r60Nondeg : CRule :=
  { rubi1212r60 with
    id := rubi1212r60.id ++ "_nondegenerate"
    conditions := rubi1212r60.conditions ++ [.ne (.var "e") (.int 0)] }

/-- Raising the exponent of the quadratic, keeping the linear factor. -/
private theorem rubi1212r60Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
  (hlt : ¬ I.lt (-1) (-1)) :
    AntiderivRecHoldsF I P "x" rubi1212r60Nondeg.conditions rubi1212r60Nondeg.body
      rubi1212r60Nondeg.result rubi1212r60Nondeg.integrals := by
  intro env hcs t hF
  simp [rubi1212r60Nondeg, rubi1212r60, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hd, h0, -, h3, -, -, -, he⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hp : p + 1 ≠ 0 := fun h => hlt (by rwa [eq_neg_of_add_eq_zero_left h] at h3)
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m + 1) (p' := p + 1) (1) (1) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul
      (2 * c * (e * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹)).add
    (hΦ.const_mul (-(2 * c * e * (m + 2 * p + 3) * (e * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := e * (p + 1) * (b ^ 2 + -(4 * a * c)))
    (mul_ne_zero (mul_ne_zero (he) (hp)) (hd))
  generalize (e * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  clear * - hk0 hDi hQi h0
  grind

theorem rubi1212r60Nondeg_holdsF_real : rubi1212r60Nondeg.HoldsF .real :=
  rubi1212r60Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real (by norm_num [Interp.real])

theorem rubi1212r60Nondeg_holdsF_complex : rubi1212r60Nondeg.HoldsF .complex :=
  rubi1212r60Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    (by norm_num [Interp.complex])

/-- `r1212c21` with the conditions `d ≠ 0` and `b^2 - 4 a c ≠ 0`. -/
def r1212c21Nondeg : CRule :=
  { r1212c21 with
    id := r1212c21.id ++ "_nondegenerate"
    conditions := r1212c21.conditions ++ [.ne (.var "d") (.int 0), .ne
      (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1))
      (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")))) (.int 0)] }

/-- Raising the exponent of the linear factor by two. -/
private theorem r1212c21Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
  (hlt : ¬ I.lt (-1) (-1)) :
    AntiderivRecHoldsF I P "x" r1212c21Nondeg.conditions r1212c21Nondeg.body
      r1212c21Nondeg.result r1212c21Nondeg.integrals := by
  intro env hcs t hF
  simp [r1212c21Nondeg, r1212c21, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, -, h3, -, -, hd0, hd⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hm1 : m + 1 ≠ 0 := fun h => hlt (by rwa [eq_neg_of_add_eq_zero_left h] at h3)
  have hd2 := pow_ne_zero 2 hd0
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  have hD2 := hD.mono fun v hv => K.defined_add_two hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m + 1) (p' := p + 1) (1) (1) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul
      (-(2 * b * d * (d ^ 2 * (m + 1) * (b ^ 2 + -(4 * a * c)))⁻¹))).add
    (hΦ.const_mul (b ^ 2 * (m + 2 * p + 3) * (d ^ 2 * (m + 1) * (b ^ 2 + -(4 * a * c)))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_two m hDn]
  have hk0 := mul_inv_cancel₀ (a := d ^ 2 * (m + 1) * (b ^ 2 + -(4 * a * c)))
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hd0) (hm1)) (hd))
  generalize (d ^ 2 * (m + 1) * (b ^ 2 + -(4 * a * c)))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  clear * - hk0 hDi hQi h0
  grind

theorem r1212c21Nondeg_holdsF_real : r1212c21Nondeg.HoldsF .real :=
  r1212c21Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real (by norm_num [Interp.real])

theorem r1212c21Nondeg_holdsF_complex : r1212c21Nondeg.HoldsF .complex :=
  r1212c21Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    (by norm_num [Interp.complex])

/-- `rubi1212r66` with the condition `d ≠ 0`. -/
def rubi1212r66Nondeg : CRule :=
  { rubi1212r66 with
    id := rubi1212r66.id ++ "_nondegenerate"
    conditions := rubi1212r66.conditions ++ [.ne (.var "d") (.int 0)] }

/-- Raising the exponent of the linear factor by two. -/
private theorem rubi1212r66Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
  (hlt : ¬ I.lt (-1) (-1)) :
    AntiderivRecHoldsF I P "x" rubi1212r66Nondeg.conditions rubi1212r66Nondeg.body
      rubi1212r66Nondeg.result rubi1212r66Nondeg.integrals := by
  intro env hcs t hF
  simp [rubi1212r66Nondeg, rubi1212r66, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hd, h0, -, h3, -, -, hd0⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hm1 : m + 1 ≠ 0 := fun h => hlt (by rwa [eq_neg_of_add_eq_zero_left h] at h3)
  have hd2 := pow_ne_zero 2 hd0
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  have hD2 := hD.mono fun v hv => K.defined_add_two hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m + 1) (p' := p + 1) (1) (1) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul
      (-(2 * b * d * (d ^ 2 * (m + 1) * (b ^ 2 + -(4 * a * c)))⁻¹))).add
    (hΦ.const_mul (b ^ 2 * (m + 2 * p + 3) * (d ^ 2 * (m + 1) * (b ^ 2 + -(4 * a * c)))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_two m hDn]
  have hk0 := mul_inv_cancel₀ (a := d ^ 2 * (m + 1) * (b ^ 2 + -(4 * a * c)))
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hd0) (hm1)) (hd))
  generalize (d ^ 2 * (m + 1) * (b ^ 2 + -(4 * a * c)))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  clear * - hk0 hDi hQi h0
  grind

theorem rubi1212r66Nondeg_holdsF_real : rubi1212r66Nondeg.HoldsF .real :=
  rubi1212r66Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real (by norm_num [Interp.real])

theorem rubi1212r66Nondeg_holdsF_complex : rubi1212r66Nondeg.HoldsF .complex :=
  rubi1212r66Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    (by norm_num [Interp.complex])

/-- `r1212c32` with the conditions `c ≠ 0` and `m + 2 p + 1 ≠ 0`. -/
def r1212c32Nondeg : CRule :=
  { r1212c32 with
    id := r1212c32.id ++ "_nondegenerate"
    conditions := r1212c32.conditions ++ [.ne (.var "c") (.int 0), .ne
      (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)] }

/-- Lowering the exponent of the linear factor. -/
private theorem r1212c32Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" r1212c32Nondeg.conditions r1212c32Nondeg.body
      r1212c32Nondeg.result r1212c32Nondeg.integrals := by
  intro env hcs t hF
  simp [r1212c32Nondeg, r1212c32, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, -, -, hc, h1⟩ := hcs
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
  have hk0 := mul_inv_cancel₀ (a := c * (m + 2 * p + 1)) (mul_ne_zero (hc) (h1))
  generalize (c * (m + 2 * p + 1))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, shift_neg_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  clear * - hk0 hDi hQi h0
  grind

theorem r1212c32Nondeg_holdsF_real : r1212c32Nondeg.HoldsF .real :=
  r1212c32Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1212c32Nondeg_holdsF_complex : r1212c32Nondeg.HoldsF .complex :=
  r1212c32Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- `rubi1212r29` with the condition `c ≠ 0`. -/
def rubi1212r29Nondeg : CRule :=
  { rubi1212r29 with
    id := rubi1212r29.id ++ "_nondegenerate"
    conditions := rubi1212r29.conditions ++ [.ne (.var "c") (.int 0)] }

/-- Lowering the exponent of the linear factor. -/
private theorem rubi1212r29Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rubi1212r29Nondeg.conditions rubi1212r29Nondeg.body
      rubi1212r29Nondeg.result rubi1212r29Nondeg.integrals := by
  intro env hcs t hF
  simp [rubi1212r29Nondeg, rubi1212r29, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, hni, hmp, -, hc⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have h1 : m + 2 * p + 1 ≠ 0 := fun h => by
    obtain ⟨n, hn⟩ := hmp
    exact hni (-n - 1) ((I.toInt?_eq _ _).2 (by
      push_cast; linear_combination h - (I.toInt?_eq _ _).1 hn))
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
  have hk0 := mul_inv_cancel₀ (a := c * (m + 2 * p + 1)) (mul_ne_zero (hc) (h1))
  generalize (c * (m + 2 * p + 1))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, shift_neg_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  clear * - hk0 hDi hQi h0
  grind

theorem rubi1212r29Nondeg_holdsF_real : rubi1212r29Nondeg.HoldsF .real :=
  rubi1212r29Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1212r29Nondeg_holdsF_complex : rubi1212r29Nondeg.HoldsF .complex :=
  rubi1212r29Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- `rubi1212r30` with the condition `c ≠ 0`. -/
def rubi1212r30Nondeg : CRule :=
  { rubi1212r30 with
    id := rubi1212r30.id ++ "_nondegenerate"
    conditions := rubi1212r30.conditions ++ [.ne (.var "c") (.int 0)] }

/-- Lowering the exponent of the linear factor. -/
private theorem rubi1212r30Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rubi1212r30Nondeg.conditions rubi1212r30Nondeg.body
      rubi1212r30Nondeg.result rubi1212r30Nondeg.integrals := by
  intro env hcs t hF
  simp [rubi1212r30Nondeg, rubi1212r30, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, hni, hmp, -, hc⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have h1 : m + 2 * p + 1 ≠ 0 := fun h => by
    obtain ⟨n, hn⟩ := hmp
    exact hni (-n - 1) ((I.toInt?_eq _ _).2 (by
      push_cast; linear_combination h - (I.toInt?_eq _ _).1 hn))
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
  have hk0 := mul_inv_cancel₀ (a := c * (m + 2 * p + 1)) (mul_ne_zero (hc) (h1))
  generalize (c * (m + 2 * p + 1))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, shift_neg_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  clear * - hk0 hDi hQi h0
  grind

theorem rubi1212r30Nondeg_holdsF_real : rubi1212r30Nondeg.HoldsF .real :=
  rubi1212r30Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1212r30Nondeg_holdsF_complex : rubi1212r30Nondeg.HoldsF .complex :=
  rubi1212r30Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- `r1212c33` with the conditions `m + p + 1 ≠ 0` and `2 c d - b e ≠ 0`. -/
def r1212c33Nondeg : CRule :=
  { r1212c33 with
    id := r1212c33.id ++ "_nondegenerate"
    conditions := r1212c33.conditions ++ [.ne (.app2 .add (.app2 .add (.var "m") (.var "p"))
      (.int 1)) (.int 0), .ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d"))
      (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "e")))) (.int 0)] }

/-- Raising the exponent of the linear factor. -/
private theorem r1212c33Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" r1212c33Nondeg.conditions r1212c33Nondeg.body
      r1212c33Nondeg.result r1212c33Nondeg.integrals := by
  intro env hcs t hF
  simp [r1212c33Nondeg, r1212c33, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, -, -, h1, h2⟩ := hcs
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
  have hk0 := mul_inv_cancel₀ (a := (m + p + 1) * (2 * c * d + -(b * e))) (mul_ne_zero (h1) (h2))
  generalize ((m + p + 1) * (2 * c * d + -(b * e)))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_zero, mul_one, zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  clear * - hk0 hDi hQi h0
  grind

theorem r1212c33Nondeg_holdsF_real : r1212c33Nondeg.HoldsF .real :=
  r1212c33Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1212c33Nondeg_holdsF_complex : r1212c33Nondeg.HoldsF .complex :=
  r1212c33Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- `rubi1212r31` with the condition `2 c d - b e ≠ 0`. -/
def rubi1212r31Nondeg : CRule :=
  { rubi1212r31 with
    id := rubi1212r31.id ++ "_nondegenerate"
    conditions := rubi1212r31.conditions ++ [.ne (.app2 .add
      (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d"))
      (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "e")))) (.int 0)] }

/-- Raising the exponent of the linear factor. -/
private theorem rubi1212r31Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rubi1212r31Nondeg.conditions rubi1212r31Nondeg.body
      rubi1212r31Nondeg.result rubi1212r31Nondeg.integrals := by
  intro env hcs t hF
  simp [rubi1212r31Nondeg, rubi1212r31, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, hni, hmp, -, h2⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have h1 : m + p + 1 ≠ 0 := fun h => by
    obtain ⟨n, hn⟩ := hmp
    exact hni (n - 1) ((I.toInt?_eq _ _).2 (by
      push_cast; linear_combination (I.toInt?_eq _ _).1 hn - h))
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
  have hk0 := mul_inv_cancel₀ (a := (m + p + 1) * (2 * c * d + -(b * e))) (mul_ne_zero (h1) (h2))
  generalize ((m + p + 1) * (2 * c * d + -(b * e)))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_zero, mul_one, zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  clear * - hk0 hDi hQi h0
  grind

theorem rubi1212r31Nondeg_holdsF_real : rubi1212r31Nondeg.HoldsF .real :=
  rubi1212r31Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1212r31Nondeg_holdsF_complex : rubi1212r31Nondeg.HoldsF .complex :=
  rubi1212r31Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- `rubi1212r32` with the conditions `c ≠ 0` and `d ≠ 0`. -/
def rubi1212r32Nondeg : CRule :=
  { rubi1212r32 with
    id := rubi1212r32.id ++ "_nondegenerate"
    conditions := rubi1212r32.conditions ++ [.ne (.var "c") (.int 0), .ne (.var "d") (.int 0)] }

/-- Raising the exponent of the linear factor, `b = 0`. -/
private theorem rubi1212r32Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rubi1212r32Nondeg.conditions rubi1212r32Nondeg.body
      rubi1212r32Nondeg.result rubi1212r32Nondeg.integrals := by
  intro env hcs t hF
  simp [rubi1212r32Nondeg, rubi1212r32, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, hni, hmp, -, hc, hd⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have h1 : m + p + 1 ≠ 0 := fun h => by
    obtain ⟨n, hn⟩ := hmp
    exact hni (n - 1) ((I.toInt?_eq _ _).2 (by
      push_cast; linear_combination (I.toInt?_eq _ _).1 hn - h))
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m) (p' := p + 1) (0) (1) hD0 hQ0
    (hasDerivAt_binomial a c t) (by simp) (by simp)).const_mul
      (-(e * (2 * c * d * (m + p + 1))⁻¹))).add
    (hΦ.const_mul ((m + 2 * p + 2) * (2 * d * (m + p + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_one m hDn]
  have hk0 := mul_inv_cancel₀ (a := 2 * c * d * (m + p + 1))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (two_ne_zero) (hc)) (hd)) (h1))
  generalize (2 * c * d * (m + p + 1))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ (a := 2 * d * (m + p + 1))
    (mul_ne_zero (mul_ne_zero (two_ne_zero) (hd)) (h1))
  generalize (2 * d * (m + p + 1))⁻¹ = k1 at hk1 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_zero, mul_one, zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  have hk : k1 = c * k0 := by linear_combination (c * k0) * hk1 - k1 * hk0
  clear * - hk0 hk1 hDi hQi h0 hk
  grind

theorem rubi1212r32Nondeg_holdsF_real : rubi1212r32Nondeg.HoldsF .real :=
  rubi1212r32Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1212r32Nondeg_holdsF_complex : rubi1212r32Nondeg.HoldsF .complex :=
  rubi1212r32Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- `r1212c34` with the condition `e ≠ 0`. -/
def r1212c34Nondeg : CRule :=
  { r1212c34 with
    id := r1212c34.id ++ "_nondegenerate"
    conditions := r1212c34.conditions ++ [.ne (.var "e") (.int 0)] }

omit [CharZero 𝕜] in
/-- Lowering the exponent of the quadratic. -/
private theorem r1212c34Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" r1212c34Nondeg.conditions r1212c34Nondeg.body
      r1212c34Nondeg.result r1212c34Nondeg.integrals := by
  intro env hcs t hF
  simp [r1212c34Nondeg, r1212c34, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, -, -, h1, -, he⟩ := hcs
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
  have hk0 := mul_inv_cancel₀ (a := e * (m + p + 1)) (mul_ne_zero (he) (h1))
  generalize (e * (m + p + 1))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ (a := e ^ 2 * (m + p + 1)) (mul_ne_zero (pow_ne_zero 2 he) (h1))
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

theorem r1212c34Nondeg_holdsF_real : r1212c34Nondeg.HoldsF .real :=
  r1212c34Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1212c34Nondeg_holdsF_complex : r1212c34Nondeg.HoldsF .complex :=
  r1212c34Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- `r1212c36` with the conditions `e ≠ 0` and `b^2 - 4 a c ≠ 0`. -/
def r1212c36Nondeg : CRule :=
  { r1212c36 with
    id := r1212c36.id ++ "_nondegenerate"
    conditions := r1212c36.conditions ++ [.ne (.var "e") (.int 0), .ne
      (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1))
      (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")))) (.int 0)] }

omit [CharZero 𝕜] in
/-- Trading a power of the linear factor for one of the quadratic. -/
private theorem r1212c36Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
  (hlt : ¬ I.lt (-1) (-1)) :
    AntiderivRecHoldsF I P "x" r1212c36Nondeg.conditions r1212c36Nondeg.body
      r1212c36Nondeg.result r1212c36Nondeg.integrals := by
  intro env hcs t hF
  simp [r1212c36Nondeg, r1212c36, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, h3, -, -, -, he, hd⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hp : p + 1 ≠ 0 := fun h => hlt (by rwa [eq_neg_of_add_eq_zero_left h] at h3)
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  have hDm1 := hD.mono fun v hv => K.defined_add_neg_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m) (p' := p + 1) (0) (1) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul
      ((2 * c * d + -(b * e)) * (e * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹)).add
    (hΦ.const_mul (-((2 * c * d + -(b * e)) * (m + 2 * p + 2) *
      ((p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_neg_one m hDn, K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := e * (p + 1) * (b ^ 2 + -(4 * a * c)))
    (mul_ne_zero (mul_ne_zero (he) (hp)) (hd))
  generalize (e * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ (a := (p + 1) * (b ^ 2 + -(4 * a * c))) (mul_ne_zero (hp) (hd))
  generalize ((p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹ = k1 at hk1 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_zero, mul_one, zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  obtain rfl : k1 = e * k0 := by linear_combination (e * k0) * hk1 - k1 * hk0
  have hX : (2 * c * d + -(b * e)) * ((b + 2 * c * t) * (d + e * t) -
      2 * e * (a + b * t + c * t ^ 2)) = e * (b ^ 2 + -(4 * a * c)) * (d + e * t) := by
    apply mul_left_cancel₀ he
    linear_combination (-2 * (2 * c * d + -(b * e)) + 4 * c * (d + e * t)) * h0
  clear * - hk0 hk1 hDi hQi h0 he hX
  linear_combination (-(U * W)) * hk0 -
    (2 * c * d + -(b * e)) * (b + 2 * c * t) * k0 * (p + 1) * U * W * hQi -
    k0 * (p + 1) * Di * U * W * hX + ((2 * c * d + -(b * e)) * (b + 2 * c * t) -
    e * (b ^ 2 + -(4 * a * c))) * k0 * (p + 1) * U * W * hDi

theorem r1212c36Nondeg_holdsF_real : r1212c36Nondeg.HoldsF .real :=
  r1212c36Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real (by norm_num [Interp.real])

theorem r1212c36Nondeg_holdsF_complex : r1212c36Nondeg.HoldsF .complex :=
  r1212c36Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    (by norm_num [Interp.complex])

/-- `rubi1212r39` with the condition `e ≠ 0`. -/
def rubi1212r39Nondeg : CRule :=
  { rubi1212r39 with
    id := rubi1212r39.id ++ "_nondegenerate"
    conditions := rubi1212r39.conditions ++ [.ne (.var "e") (.int 0)] }

omit [CharZero 𝕜] in
/-- Trading a power of the linear factor for one of the quadratic. -/
private theorem rubi1212r39Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
  (hlt : ¬ I.lt (-1) (-1)) :
    AntiderivRecHoldsF I P "x" rubi1212r39Nondeg.conditions rubi1212r39Nondeg.body
      rubi1212r39Nondeg.result rubi1212r39Nondeg.integrals := by
  intro env hcs t hF
  simp [rubi1212r39Nondeg, rubi1212r39, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hd, h0, h3, -, -, -, he⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hp : p + 1 ≠ 0 := fun h => hlt (by rwa [eq_neg_of_add_eq_zero_left h] at h3)
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  have hDm1 := hD.mono fun v hv => K.defined_add_neg_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m) (p' := p + 1) (0) (1) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul
      ((2 * c * d + -(b * e)) * (e * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹)).add
    (hΦ.const_mul (-((2 * c * d + -(b * e)) * (m + 2 * p + 2) *
      ((p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_neg_one m hDn, K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := e * (p + 1) * (b ^ 2 + -(4 * a * c)))
    (mul_ne_zero (mul_ne_zero (he) (hp)) (hd))
  generalize (e * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ (a := (p + 1) * (b ^ 2 + -(4 * a * c))) (mul_ne_zero (hp) (hd))
  generalize ((p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹ = k1 at hk1 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_zero, mul_one, zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  obtain rfl : k1 = e * k0 := by linear_combination (e * k0) * hk1 - k1 * hk0
  have hX : (2 * c * d + -(b * e)) * ((b + 2 * c * t) * (d + e * t) -
      2 * e * (a + b * t + c * t ^ 2)) = e * (b ^ 2 + -(4 * a * c)) * (d + e * t) := by
    apply mul_left_cancel₀ he
    linear_combination (-2 * (2 * c * d + -(b * e)) + 4 * c * (d + e * t)) * h0
  clear * - hk0 hk1 hDi hQi h0 he hX
  linear_combination (-(U * W)) * hk0 -
    (2 * c * d + -(b * e)) * (b + 2 * c * t) * k0 * (p + 1) * U * W * hQi -
    k0 * (p + 1) * Di * U * W * hX + ((2 * c * d + -(b * e)) * (b + 2 * c * t) -
    e * (b ^ 2 + -(4 * a * c))) * k0 * (p + 1) * U * W * hDi

theorem rubi1212r39Nondeg_holdsF_real : rubi1212r39Nondeg.HoldsF .real :=
  rubi1212r39Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real (by norm_num [Interp.real])

theorem rubi1212r39Nondeg_holdsF_complex : rubi1212r39Nondeg.HoldsF .complex :=
  rubi1212r39Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    (by norm_num [Interp.complex])

/-- `rubi1212r37` with the condition `e ≠ 0`. -/
def rubi1212r37Nondeg : CRule :=
  { rubi1212r37 with
    id := rubi1212r37.id ++ "_nondegenerate"
    conditions := rubi1212r37.conditions ++ [.ne (.var "e") (.int 0)] }

omit [CharZero 𝕜] in
/-- Lowering the exponent of the quadratic by one step. -/
private theorem rubi1212r37Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rubi1212r37Nondeg.conditions rubi1212r37Nondeg.body
      rubi1212r37Nondeg.result rubi1212r37Nondeg.integrals := by
  intro env hcs t hF
  simp [rubi1212r37Nondeg, rubi1212r37, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, -, -, -, h1, -, he⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have he2 := pow_ne_zero 2 he
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  have hQm1 := hQ.mono fun v hv => K.defined_add_neg_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m + 1) (p' := p) (1) (0) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul ((e * (m + 2 * p + 1))⁻¹)).add
    (hΦ.const_mul (-(p * (2 * c * d + -(b * e)) * (e ^ 2 * (m + 2 * p + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_one m hDn, K.pow_add_neg_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := e * (m + 2 * p + 1)) (mul_ne_zero (he) (h1))
  generalize (e * (m + 2 * p + 1))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ (a := e ^ 2 * (m + 2 * p + 1)) (mul_ne_zero (pow_ne_zero 2 he) (h1))
  generalize (e ^ 2 * (m + 2 * p + 1))⁻¹ = k1 at hk1 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_zero, mul_one, zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  obtain rfl : k0 = e * k1 := by linear_combination (e * k1) * hk0 - k0 * hk1
  clear * - hk0 hk1 hDi hQi h0
  linear_combination (-(U * W)) * hk1 - e ^ 2 * k1 * (m + 1) * U * W * hDi -
    2 * p * k1 * U * W * e ^ 2 * hQi + 2 * p * k1 * U * W * Qi * h0

theorem rubi1212r37Nondeg_holdsF_real : rubi1212r37Nondeg.HoldsF .real :=
  rubi1212r37Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1212r37Nondeg_holdsF_complex : rubi1212r37Nondeg.HoldsF .complex :=
  rubi1212r37Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- `r1212c37` with the condition `c ≠ 0`. -/
def r1212c37Nondeg : CRule :=
  { r1212c37 with
    id := r1212c37.id ++ "_nondegenerate"
    conditions := r1212c37.conditions ++ [.ne (.var "c") (.int 0)] }

/-- Lowering the exponent of the linear factor by two. -/
private theorem r1212c37Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
  (hlt : ¬ I.lt (-1) (-1)) :
    AntiderivRecHoldsF I P "x" r1212c37Nondeg.conditions r1212c37Nondeg.body
      r1212c37Nondeg.result r1212c37Nondeg.integrals := by
  intro env hcs t hF
  simp [r1212c37Nondeg, r1212c37, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, h3, -, -, hc⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hp : p + 1 ≠ 0 := fun h => hlt (by rwa [eq_neg_of_add_eq_zero_left h] at h3)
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
  have hk0 := mul_inv_cancel₀ (a := c * (p + 1)) (mul_ne_zero (hc) (hp))
  generalize (c * (p + 1))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, shift_neg_one, inv_sq, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  clear * - hk0 hDi hQi h0
  grind

theorem r1212c37Nondeg_holdsF_real : r1212c37Nondeg.HoldsF .real :=
  r1212c37Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real (by norm_num [Interp.real])

theorem r1212c37Nondeg_holdsF_complex : r1212c37Nondeg.HoldsF .complex :=
  r1212c37Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    (by norm_num [Interp.complex])

/-- `r1212c60` with the condition `c d^2 - b d e + a e^2 ≠ 0`. -/
def r1212c60Nondeg : CRule :=
  { r1212c60 with
    id := r1212c60.id ++ "_nondegenerate"
    conditions := r1212c60.conditions ++ [.ne (.app2 .add
      (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
      (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "e"))))
      (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)] }

/-- Lowering the exponent of the quadratic when `m + 2 p + 2 = 0`. -/
private theorem r1212c60Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
  (hlt : ¬ I.lt 0 (-1 / 2)) :
    AntiderivRecHoldsF I P "x" r1212c60Nondeg.conditions r1212c60Nondeg.body
      r1212c60Nondeg.result r1212c60Nondeg.integrals := by
  intro env hcs t hF
  simp [r1212c60Nondeg, r1212c60, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hm, h3, h2⟩ := hcs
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
    (mul_ne_zero (mul_ne_zero (two_ne_zero) (h1)) (h2))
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

theorem r1212c60Nondeg_holdsF_real : r1212c60Nondeg.HoldsF .real :=
  r1212c60Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real (by norm_num [Interp.real])

theorem r1212c60Nondeg_holdsF_complex : r1212c60Nondeg.HoldsF .complex :=
  r1212c60Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    (by norm_num [Interp.complex])

/-- `r1212c65` with the conditions `m + 1 ≠ 0` and `c d^2 - b d e + a e^2 ≠ 0`. -/
def r1212c65Nondeg : CRule :=
  { r1212c65 with
    id := r1212c65.id ++ "_nondegenerate"
    conditions := r1212c65.conditions ++ [.ne (.app2 .add (.var "m") (.int 1)) (.int 0), .ne
      (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
      (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "e"))))
      (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)] }

/-- Raising the exponent of the linear factor when `m + 2 p + 3 = 0`. -/
private theorem r1212c65Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" r1212c65Nondeg.conditions r1212c65Nondeg.body
      r1212c65Nondeg.result r1212c65Nondeg.integrals := by
  intro env hcs t hF
  simp [r1212c65Nondeg, r1212c65, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hm, h1, h2⟩ := hcs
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
    (mul_ne_zero (h1) (h2))
  generalize ((m + 1) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ (a := 2 * (c * d ^ 2 + -(b * d * e) + a * e ^ 2))
    (mul_ne_zero (two_ne_zero) (h2))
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

theorem r1212c65Nondeg_holdsF_real : r1212c65Nondeg.HoldsF .real :=
  r1212c65Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1212c65Nondeg_holdsF_complex : r1212c65Nondeg.HoldsF .complex :=
  r1212c65Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- `rubi1212r21` with the condition `c ≠ 0`. -/
def rubi1212r21Nondeg : CRule :=
  { rubi1212r21 with
    id := rubi1212r21.id ++ "_nondegenerate"
    conditions := rubi1212r21.conditions ++ [.ne (.var "c") (.int 0)] }

/-- The closed form at `m + p = 0`. -/
private theorem rubi1212r21Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" rubi1212r21Nondeg.conditions rubi1212r21Nondeg.body
      rubi1212r21Nondeg.result := by
  intro env hcs t hF
  simp [rubi1212r21Nondeg, rubi1212r21, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, hni, hm, hc⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hp : p + 1 ≠ 0 := fun h => hni (-1) ((I.toInt?_eq _ _).2
    (by push_cast; linear_combination h))
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hDm1 := hD.mono fun v hv => K.defined_add_neg_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, ?_⟩
  have h := (hasDerivAt_pair K (m' := m + -1) (p' := p + 1) (-1) (1) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul (e * (c * (p + 1))⁻¹)
  convert h using 1
  · funext v; ring
  have hk0 := mul_inv_cancel₀ (a := c * (p + 1)) (mul_ne_zero (hc) (hp))
  generalize (c * (p + 1))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, shift_neg_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  clear * - hk0 hDi hQi h0 hm
  grind

theorem rubi1212r21Nondeg_holdsF_real : rubi1212r21Nondeg.HoldsF .real :=
  rubi1212r21Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1212r21Nondeg_holdsF_complex : rubi1212r21Nondeg.HoldsF .complex :=
  rubi1212r21Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- `rubi1212r22` with the condition `c ≠ 0`. -/
def rubi1212r22Nondeg : CRule :=
  { rubi1212r22 with
    id := rubi1212r22.id ++ "_nondegenerate"
    conditions := rubi1212r22.conditions ++ [.ne (.var "c") (.int 0)] }

/-- The closed form at `m + p = 0`, `b = 0`. -/
private theorem rubi1212r22Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" rubi1212r22Nondeg.conditions rubi1212r22Nondeg.body
      rubi1212r22Nondeg.result := by
  intro env hcs t hF
  simp [rubi1212r22Nondeg, rubi1212r22, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, hni, hm, hc⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hp : p + 1 ≠ 0 := fun h => hni (-1) ((I.toInt?_eq _ _).2
    (by push_cast; linear_combination h))
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hDm1 := hD.mono fun v hv => K.defined_add_neg_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, ?_⟩
  have h := (hasDerivAt_pair K (m' := m + -1) (p' := p + 1) (-1) (1) hD0 hQ0
    (hasDerivAt_binomial a c t) (by simp) (by simp)).const_mul (e * (c * (p + 1))⁻¹)
  convert h using 1
  · funext v; ring
  have hk0 := mul_inv_cancel₀ (a := c * (p + 1)) (mul_ne_zero (hc) (hp))
  generalize (c * (p + 1))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, shift_neg_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  clear * - hk0 hDi hQi h0 hm
  grind

theorem rubi1212r22Nondeg_holdsF_real : rubi1212r22Nondeg.HoldsF .real :=
  rubi1212r22Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1212r22Nondeg_holdsF_complex : rubi1212r22Nondeg.HoldsF .complex :=
  rubi1212r22Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- `rubi1212r23` with the condition `2 c d - b e ≠ 0`. -/
def rubi1212r23Nondeg : CRule :=
  { rubi1212r23 with
    id := rubi1212r23.id ++ "_nondegenerate"
    conditions := rubi1212r23.conditions ++ [.ne (.app2 .add
      (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d"))
      (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "e")))) (.int 0)] }

/-- The closed form at `m + 2 p + 2 = 0`. -/
private theorem rubi1212r23Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" rubi1212r23Nondeg.conditions rubi1212r23Nondeg.body
      rubi1212r23Nondeg.result := by
  intro env hcs t hF
  simp [rubi1212r23Nondeg, rubi1212r23, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, hni, hm, h2⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hp : p + 1 ≠ 0 := fun h => hni (-1) ((I.toInt?_eq _ _).2
    (by push_cast; linear_combination h))
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, ?_⟩
  have h := (hasDerivAt_pair K (m' := m) (p' := p + 1) (0) (1) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul
      (e * ((p + 1) * (2 * c * d + -(b * e)))⁻¹)
  convert h using 1
  · funext v; ring
  have hk0 := mul_inv_cancel₀ (a := (p + 1) * (2 * c * d + -(b * e))) (mul_ne_zero (hp) (h2))
  generalize ((p + 1) * (2 * c * d + -(b * e)))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_zero, mul_one, zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  obtain rfl : m = -2 * p - 2 := by linear_combination hm
  clear * - hk0 hDi hQi h0
  grind

theorem rubi1212r23Nondeg_holdsF_real : rubi1212r23Nondeg.HoldsF .real :=
  rubi1212r23Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1212r23Nondeg_holdsF_complex : rubi1212r23Nondeg.HoldsF .complex :=
  rubi1212r23Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- `rubi1212r24` with the conditions `c ≠ 0` and `d ≠ 0`. -/
def rubi1212r24Nondeg : CRule :=
  { rubi1212r24 with
    id := rubi1212r24.id ++ "_nondegenerate"
    conditions := rubi1212r24.conditions ++ [.ne (.var "c") (.int 0), .ne (.var "d") (.int 0)] }

/-- The closed form at `m + 2 p + 2 = 0`, `b = 0`. -/
private theorem rubi1212r24Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" rubi1212r24Nondeg.conditions rubi1212r24Nondeg.body
      rubi1212r24Nondeg.result := by
  intro env hcs t hF
  simp [rubi1212r24Nondeg, rubi1212r24, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, hni, hm, hc, hd⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hp : p + 1 ≠ 0 := fun h => hni (-1) ((I.toInt?_eq _ _).2
    (by push_cast; linear_combination h))
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, ?_⟩
  have h := (hasDerivAt_pair K (m' := m) (p' := p + 1) (0) (1) hD0 hQ0
    (hasDerivAt_binomial a c t) (by simp) (by simp)).const_mul (e * (2 * c * d * (p + 1))⁻¹)
  convert h using 1
  · funext v; ring
  have hk0 := mul_inv_cancel₀ (a := 2 * c * d * (p + 1))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (two_ne_zero) (hc)) (hd)) (hp))
  generalize (2 * c * d * (p + 1))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_zero, mul_one, zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  obtain rfl : m = -2 * p - 2 := by linear_combination hm
  clear * - hk0 hDi hQi h0
  grind

theorem rubi1212r24Nondeg_holdsF_real : rubi1212r24Nondeg.HoldsF .real :=
  rubi1212r24Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1212r24Nondeg_holdsF_complex : rubi1212r24Nondeg.HoldsF .complex :=
  rubi1212r24Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- Catalogue entries of the variants. -/
def entries : List CEntry := [
  { rule := rubi1212r7Nondeg, ruleDecl := ``rubi1212r7Nondeg, proofs := [], unproved := [.real, .complex],
    findings := ["strengthened: the condition c ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_2_r7 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1212r25Nondeg, ruleDecl := ``rubi1212r25Nondeg, proofs := [], unproved := [.real, .complex],
    findings := ["strengthened: the condition c ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_2_r25 remains in the catalogue unchanged; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1212r26Nondeg, ruleDecl := ``rubi1212r26Nondeg, proofs := [], unproved := [.real, .complex],
    findings := ["strengthened: the condition c ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_2_r26 remains in the catalogue unchanged; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1212c66Nondeg, ruleDecl := ``r1212c66Nondeg, proofs := [], unproved := [.real, .complex],
    findings := ["strengthened: the condition b^2 - 4 a c ≠ 0 is appended to the converted v0.1 conditions. integration.release4173_1_2_1_2_r66 remains in the catalogue unchanged; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1212r10Nondeg, ruleDecl := ``rubi1212r10Nondeg, proofs := [], unproved := [.real, .complex],
    findings := ["strengthened: the conditions a ≠ 0 and c ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_2_1_2_r10 remains in the catalogue unchanged; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1212r15Nondeg, ruleDecl := ``rubi1212r15Nondeg, proofs := [], unproved := [.real, .complex],
    findings := ["strengthened: the condition c ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_2_r15 remains in the catalogue unchanged; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1212r16Nondeg, ruleDecl := ``rubi1212r16Nondeg, proofs := [], unproved := [.real, .complex],
    findings := ["strengthened: the condition c ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_2_r16 remains in the catalogue unchanged; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1212r17Nondeg, ruleDecl := ``rubi1212r17Nondeg, proofs := [], unproved := [.real, .complex],
    findings := ["strengthened: the condition c ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_2_r17 remains in the catalogue unchanged; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1212r48Nondeg, ruleDecl := ``rubi1212r48Nondeg, proofs := [], unproved := [.real, .complex],
    findings := ["strengthened: the condition e ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_2_r48 remains in the catalogue unchanged; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1212c12Nondeg, ruleDecl := ``r1212c12Nondeg, proofs := [], unproved := [.real, .complex],
    findings := ["strengthened: the conditions d ≠ 0 and e ≠ 0 are appended to the converted v0.1 conditions. integration.release4173_1_2_1_2_r12 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1212r57Nondeg, ruleDecl := ``rubi1212r57Nondeg, proofs := [], unproved := [.real, .complex],
    findings := ["strengthened: the conditions d ≠ 0 and e ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_2_1_2_r57 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1212c13Nondeg, ruleDecl := ``r1212c13Nondeg, proofs := [], unproved := [.real, .complex],
    findings := ["strengthened: the conditions b ≠ 0 and e ≠ 0 are appended to the converted v0.1 conditions. integration.release4173_1_2_1_2_r13 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1212r58Nondeg, ruleDecl := ``rubi1212r58Nondeg, proofs := [], unproved := [.real, .complex],
    findings := ["strengthened: the conditions b ≠ 0 and e ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_2_1_2_r58 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1212c14Nondeg, ruleDecl := ``r1212c14Nondeg, proofs := [], unproved := [.real, .complex],
    findings := ["strengthened: the condition b ≠ 0 is appended to the converted v0.1 conditions. integration.release4173_1_2_1_2_r14 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1212c15Nondeg, ruleDecl := ``r1212c15Nondeg, proofs := [], unproved := [.real, .complex],
    findings := ["strengthened: the conditions e ≠ 0 and b^2 - 4 a c ≠ 0 are appended to the converted v0.1 conditions. integration.release4173_1_2_1_2_r15 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1212r60Nondeg, ruleDecl := ``rubi1212r60Nondeg, proofs := [], unproved := [.real, .complex],
    findings := ["strengthened: the condition e ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_2_r60 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1212c21Nondeg, ruleDecl := ``r1212c21Nondeg, proofs := [], unproved := [.real, .complex],
    findings := ["strengthened: the conditions d ≠ 0 and b^2 - 4 a c ≠ 0 are appended to the converted v0.1 conditions. integration.release4173_1_2_1_2_r21 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1212r66Nondeg, ruleDecl := ``rubi1212r66Nondeg, proofs := [], unproved := [.real, .complex],
    findings := ["strengthened: the condition d ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_2_r66 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1212c32Nondeg, ruleDecl := ``r1212c32Nondeg, proofs := [], unproved := [.real, .complex],
    findings := ["strengthened: the conditions c ≠ 0 and m + 2 p + 1 ≠ 0 are appended to the converted v0.1 conditions. integration.release4173_1_2_1_2_r32 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1212r29Nondeg, ruleDecl := ``rubi1212r29Nondeg, proofs := [], unproved := [.real, .complex],
    findings := ["strengthened: the condition c ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_2_r29 remains in the catalogue unchanged; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1212r30Nondeg, ruleDecl := ``rubi1212r30Nondeg, proofs := [], unproved := [.real, .complex],
    findings := ["strengthened: the condition c ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_2_r30 remains in the catalogue unchanged; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1212c33Nondeg, ruleDecl := ``r1212c33Nondeg, proofs := [], unproved := [.real, .complex],
    findings := ["strengthened: the conditions m + p + 1 ≠ 0 and 2 c d - b e ≠ 0 are appended to the converted v0.1 conditions. integration.release4173_1_2_1_2_r33 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1212r31Nondeg, ruleDecl := ``rubi1212r31Nondeg, proofs := [], unproved := [.real, .complex],
    findings := ["strengthened: the condition 2 c d - b e ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_2_r31 remains in the catalogue unchanged; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1212r32Nondeg, ruleDecl := ``rubi1212r32Nondeg, proofs := [], unproved := [.real, .complex],
    findings := ["strengthened: the conditions c ≠ 0 and d ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_2_1_2_r32 remains in the catalogue unchanged; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1212c34Nondeg, ruleDecl := ``r1212c34Nondeg, proofs := [], unproved := [.real, .complex],
    findings := ["strengthened: the condition e ≠ 0 is appended to the converted v0.1 conditions. integration.release4173_1_2_1_2_r34 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1212c36Nondeg, ruleDecl := ``r1212c36Nondeg, proofs := [], unproved := [.real, .complex],
    findings := ["strengthened: the conditions e ≠ 0 and b^2 - 4 a c ≠ 0 are appended to the converted v0.1 conditions. integration.release4173_1_2_1_2_r36 remains in the catalogue unchanged; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1212r39Nondeg, ruleDecl := ``rubi1212r39Nondeg, proofs := [], unproved := [.real, .complex],
    findings := ["strengthened: the condition e ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_2_r39 remains in the catalogue unchanged; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1212r37Nondeg, ruleDecl := ``rubi1212r37Nondeg, proofs := [], unproved := [.real, .complex],
    findings := ["strengthened: the condition e ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_2_r37 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1212c37Nondeg, ruleDecl := ``r1212c37Nondeg, proofs := [], unproved := [.real, .complex],
    findings := ["strengthened: the condition c ≠ 0 is appended to the converted v0.1 conditions. integration.release4173_1_2_1_2_r37 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1212c60Nondeg, ruleDecl := ``r1212c60Nondeg, proofs := [], unproved := [.real, .complex],
    findings := ["strengthened: the condition c d^2 - b d e + a e^2 ≠ 0 is appended to the converted v0.1 conditions. integration.release4173_1_2_1_2_r60 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1212c65Nondeg, ruleDecl := ``r1212c65Nondeg, proofs := [], unproved := [.real, .complex],
    findings := ["strengthened: the conditions m + 1 ≠ 0 and c d^2 - b d e + a e^2 ≠ 0 are appended to the converted v0.1 conditions. integration.release4173_1_2_1_2_r65 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1212r21Nondeg, ruleDecl := ``rubi1212r21Nondeg, proofs := [], unproved := [.real, .complex],
    findings := ["strengthened: the condition c ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_2_r21 remains in the catalogue unchanged; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1212r22Nondeg, ruleDecl := ``rubi1212r22Nondeg, proofs := [], unproved := [.real, .complex],
    findings := ["strengthened: the condition c ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_2_r22 remains in the catalogue unchanged; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1212r23Nondeg, ruleDecl := ``rubi1212r23Nondeg, proofs := [], unproved := [.real, .complex],
    findings := ["strengthened: the condition 2 c d - b e ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_2_r23 remains in the catalogue unchanged; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1212r24Nondeg, ruleDecl := ``rubi1212r24Nondeg, proofs := [], unproved := [.real, .complex],
    findings := ["strengthened: the conditions c ≠ 0 and d ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_2_1_2_r24 remains in the catalogue unchanged; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] }]

theorem entries_wellFormed : ∀ e ∈ entries,
    (if e.rule.shape == .antiderivRec || e.rule.shape == .antiderivSubst then e.rule.recOk else e.rule.wellFormed) = true := by
  intro e he
  simp only [entries, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end OSR.Rubi.Section1_2_1_2
