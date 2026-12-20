module

public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationNum1.TrinomialProducts
public import OSR.IntegrationRec113
public import OSR.Handoff.Lp42Algebra

@[expose] public section

/-! # RUBI 4.17.3.0 §1.2.2.4: `(f x)^m (d + e x^2)^q (a + b x^2 + c x^4)^p`

Proofs under `fractional_powers/1` of rules whose v1 proofs cover integer exponents only. -/

namespace OSR.Rubi.Section1_2_2_4

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

private theorem pow_four {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P) (u : 𝕜) :
    P.pow u 4 = u ^ 4 := by
  exact_mod_cast K.pow_int u 4

private theorem hasDerivAt_quartic (a b c t : 𝕜) :
    HasDerivAt (fun v => a + b * v ^ 2 + c * v ^ 4) (2 * b * t + 4 * c * t ^ 3) t := by
  convert (((hasDerivAt_pow 2 t).const_mul b).const_add a).add
    ((hasDerivAt_pow 4 t).const_mul c) using 1
  simp; ring

private theorem hasDerivAt_biquadratic (a c t : 𝕜) :
    HasDerivAt (fun v => a + c * v ^ 4) (4 * c * t ^ 3) t := by
  simpa using hasDerivAt_quartic a 0 c t

variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #11: the quartic factors as `(d + e x^2) (a / d + c x^2 / e)`. -/
private theorem rubi1224r11Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1224r11Nondeg.conditions
      IntegrationNum1.rubi1224r11Nondeg.body
      IntegrationNum1.rubi1224r11Nondeg.result IntegrationNum1.rubi1224r11Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1224r11Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m"
    = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, pow_four K, K.pow_neg_one] at *
  obtain ⟨-, h0, hp, hd, he⟩ := hcs
  obtain ⟨⟨hX, hD⟩, hQ⟩ := hF
  obtain ⟨n, hp⟩ := hp
  obtain rfl := (I.toInt?_eq _ _).1 hp
  have hfac : ∀ x : 𝕜, a + b * x ^ 2 + c * x ^ 4 = (d + e * x ^ 2) * (a * d⁻¹ + c * e⁻¹ * x ^ 2) :=
    by
    intro x
    field_simp
    linear_combination (-x ^ 2) * h0
  have hDp := hD.mono fun x hx => K.defined_add_int n hx
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (a * d⁻¹ + c * e⁻¹ * x ^ 2) n := hQ.mono fun x hx =>
    K.int_defined _ n (right_ne_zero_of_mul (hfac x ▸ K.ne_zero _ _ hx))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  rw [K.pow_add_int _ _ _ (K.ne_zero _ _ hD.self_of_nhds), K.pow_int, K.pow_int, hfac t, mul_zpow]
  ring

theorem rubi1224r11Nondeg_holdsF_real : IntegrationNum1.rubi1224r11Nondeg.HoldsF .real :=
  rubi1224r11Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1224r11Nondeg_holdsF_complex : IntegrationNum1.rubi1224r11Nondeg.HoldsF .complex :=
  rubi1224r11Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #12: the quartic factors as `(d + e x^2) (a / d + c x^2 / e)`. -/
private theorem rubi1224r12Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1224r12Nondeg.conditions
      IntegrationNum1.rubi1224r12Nondeg.body
      IntegrationNum1.rubi1224r12Nondeg.result IntegrationNum1.rubi1224r12Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1224r12Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "p"
    = p, env "q" = q at *
  simp only [K.pow_two, pow_four K, K.pow_neg_one] at *
  obtain ⟨h0, hp, hd, he⟩ := hcs
  obtain ⟨⟨hX, hD⟩, hQ⟩ := hF
  obtain ⟨n, hp⟩ := hp
  obtain rfl := (I.toInt?_eq _ _).1 hp
  have hfac : ∀ x : 𝕜, a + c * x ^ 4 = (d + e * x ^ 2) * (a * d⁻¹ + c * e⁻¹ * x ^ 2) := by
    intro x
    field_simp
    linear_combination (-x ^ 2) * h0
  have hDp := hD.mono fun x hx => K.defined_add_int n hx
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (a * d⁻¹ + c * e⁻¹ * x ^ 2) n := hQ.mono fun x hx =>
    K.int_defined _ n (right_ne_zero_of_mul (hfac x ▸ K.ne_zero _ _ hx))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  rw [K.pow_add_int _ _ _ (K.ne_zero _ _ hD.self_of_nhds), K.pow_int, K.pow_int, hfac t, mul_zpow]
  ring

theorem rubi1224r12Nondeg_holdsF_real : IntegrationNum1.rubi1224r12Nondeg.HoldsF .real :=
  rubi1224r12Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1224r12Nondeg_holdsF_complex : IntegrationNum1.rubi1224r12Nondeg.HoldsF .complex :=
  rubi1224r12Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #55: one division step by `d + e x^2`. -/
private theorem rubi1224r55Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1224r55Nondeg.conditions
      IntegrationNum1.rubi1224r55Nondeg.body
      IntegrationNum1.rubi1224r55Nondeg.result IntegrationNum1.rubi1224r55Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1224r55Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, pow_four K, K.pow_neg_one] at *
  obtain ⟨-, -, -, hd2, hf4⟩ := hcs
  obtain ⟨⟨hX, hQ⟩, hE⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hEn := K.ne_of_closed_neg_one hE.self_of_nhds
  have hXk := hX.mono fun x hx => K.defined_add_int (4) hx
  have hQk := hQ.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hXk hQk
  have hd : d ≠ 0 := fun h => hd2 (by simp [h])
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by simp_all, ?_⟩⟩
  convert (h1.const_mul ((d ^ 2)⁻¹)).add (h2.const_mul ((c * d ^ 2 + -(b * d * e) + a * e ^ 2) *
    (d ^ 2 * f ^ 4)⁻¹)) using 1
  rw [K.pow_eq (4) hX0 (show m + 4 = m + ((4 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (-1) hQ0 (show p + -1 = p + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (f * t) m = U, P.pow (a + b * t ^ 2 + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + b * t ^ 2 + c * t ^ 4 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi1224r55Nondeg_holdsF_real : IntegrationNum1.rubi1224r55Nondeg.HoldsF .real :=
  rubi1224r55Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1224r55Nondeg_holdsF_complex : IntegrationNum1.rubi1224r55Nondeg.HoldsF .complex :=
  rubi1224r55Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #56: one division step by `d + e x^2`, `b = 0`. -/
private theorem rubi1224r56Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1224r56Nondeg.conditions
      IntegrationNum1.rubi1224r56Nondeg.body
      IntegrationNum1.rubi1224r56Nondeg.result IntegrationNum1.rubi1224r56Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1224r56Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, pow_four K, K.pow_neg_one] at *
  obtain ⟨-, -, hd2, hf4⟩ := hcs
  obtain ⟨⟨hX, hQ⟩, hE⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hEn := K.ne_of_closed_neg_one hE.self_of_nhds
  have hXk := hX.mono fun x hx => K.defined_add_int (4) hx
  have hQk := hQ.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hXk hQk
  have hd : d ≠ 0 := fun h => hd2 (by simp [h])
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by simp_all, ?_⟩⟩
  convert (h1.const_mul (a * (d ^ 2)⁻¹)).add (h2.const_mul
    ((c * d ^ 2 + a * e ^ 2) * (d ^ 2 * f ^ 4)⁻¹)) using 1
  rw [K.pow_eq (4) hX0 (show m + 4 = m + ((4 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (-1) hQ0 (show p + -1 = p + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + c * t ^ 4 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi1224r56Nondeg_holdsF_real : IntegrationNum1.rubi1224r56Nondeg.HoldsF .real :=
  rubi1224r56Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1224r56Nondeg_holdsF_complex : IntegrationNum1.rubi1224r56Nondeg.HoldsF .complex :=
  rubi1224r56Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #57: one division step by `d + e x^2`. -/
private theorem rubi1224r57Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1224r57Nondeg.conditions
      IntegrationNum1.rubi1224r57Nondeg.body
      IntegrationNum1.rubi1224r57Nondeg.result IntegrationNum1.rubi1224r57Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1224r57Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, pow_four K, K.pow_neg_one] at *
  obtain ⟨-, -, -, ⟨hd, he⟩, hf2⟩ := hcs
  obtain ⟨⟨hX, hQ⟩, hE⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hEn := K.ne_of_closed_neg_one hE.self_of_nhds
  have hXk := hX.mono fun x hx => K.defined_add_int (2) hx
  have hQk := hQ.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hXk hQk
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by simp_all, ?_⟩⟩
  convert (h1.const_mul ((d * e)⁻¹)).add (h2.const_mul (-((c * d ^ 2 + -(b * d * e) + a * e ^ 2) *
    (d * e * f ^ 2)⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq (2) hX0 (show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (-1) hQ0 (show p + -1 = p + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (f * t) m = U, P.pow (a + b * t ^ 2 + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + b * t ^ 2 + c * t ^ 4 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi1224r57Nondeg_holdsF_real : IntegrationNum1.rubi1224r57Nondeg.HoldsF .real :=
  rubi1224r57Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1224r57Nondeg_holdsF_complex : IntegrationNum1.rubi1224r57Nondeg.HoldsF .complex :=
  rubi1224r57Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #58: one division step by `d + e x^2`, `b = 0`. -/
private theorem rubi1224r58Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1224r58Nondeg.conditions
      IntegrationNum1.rubi1224r58Nondeg.body
      IntegrationNum1.rubi1224r58Nondeg.result IntegrationNum1.rubi1224r58Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1224r58Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, pow_four K, K.pow_neg_one] at *
  obtain ⟨-, -, ⟨hd, he⟩, hf2⟩ := hcs
  obtain ⟨⟨hX, hQ⟩, hE⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hEn := K.ne_of_closed_neg_one hE.self_of_nhds
  have hXk := hX.mono fun x hx => K.defined_add_int (2) hx
  have hQk := hQ.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hXk hQk
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by simp_all, ?_⟩⟩
  convert (h1.const_mul ((d * e)⁻¹)).add (h2.const_mul (-((c * d ^ 2 + a * e ^ 2) *
    (d * e * f ^ 2)⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq (2) hX0 (show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (-1) hQ0 (show p + -1 = p + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + c * t ^ 4 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi1224r58Nondeg_holdsF_real : IntegrationNum1.rubi1224r58Nondeg.HoldsF .real :=
  rubi1224r58Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1224r58Nondeg_holdsF_complex : IntegrationNum1.rubi1224r58Nondeg.HoldsF .complex :=
  rubi1224r58Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #59: one division step by `d + e x^2`. -/
private theorem rubi1224r59Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationRec113.rubi1224r59Nondeg.conditions
      IntegrationRec113.rubi1224r59Nondeg.body
      IntegrationRec113.rubi1224r59Nondeg.result IntegrationRec113.rubi1224r59Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationRec113.rubi1224r59Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, pow_four K, K.pow_neg_one] at *
  obtain ⟨-, -, -, hr, -⟩ := hcs
  obtain ⟨⟨hX, hQ⟩, hE⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hEn := K.ne_of_closed_neg_one hE.self_of_nhds
  have hXk := hX.mono fun x hx => K.defined_add_int (-4) hx
  have hQk := hQ.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXk hQk
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by simp_all, ?_⟩⟩
  convert (h1.const_mul (-(f ^ 4 * (c * d ^ 2 + -(b * d * e) + a * e ^ 2)⁻¹))).add
    (h2.const_mul (d ^ 2 * f ^ 4 * (c * d ^ 2 + -(b * d * e) + a * e ^ 2)⁻¹)) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq (-4) hX0 (show m + -4 = m + ((-4 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (1) hQ0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (f * t) m = U, P.pow (a + b * t ^ 2 + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + b * t ^ 2 + c * t ^ 4 = q at hQ0 ⊢
  generalize hs : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = s at hr ⊢
  field_simp
  rw [← hq, ← hs]
  ring

theorem rubi1224r59Nondeg_holdsF_real : IntegrationRec113.rubi1224r59Nondeg.HoldsF .real :=
  rubi1224r59Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1224r59Nondeg_holdsF_complex : IntegrationRec113.rubi1224r59Nondeg.HoldsF .complex :=
  rubi1224r59Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #60: one division step by `d + e x^2`, `b = 0`. -/
private theorem rubi1224r60Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationRec113.rubi1224r60Nondeg.conditions
      IntegrationRec113.rubi1224r60Nondeg.body
      IntegrationRec113.rubi1224r60Nondeg.result IntegrationRec113.rubi1224r60Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationRec113.rubi1224r60Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, pow_four K, K.pow_neg_one] at *
  obtain ⟨-, -, hr, -⟩ := hcs
  obtain ⟨⟨hX, hQ⟩, hE⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hEn := K.ne_of_closed_neg_one hE.self_of_nhds
  have hXk := hX.mono fun x hx => K.defined_add_int (-4) hx
  have hQk := hQ.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXk hQk
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by simp_all, ?_⟩⟩
  convert (h1.const_mul (-(a * f ^ 4 * (c * d ^ 2 + a * e ^ 2)⁻¹))).add
    (h2.const_mul (d ^ 2 * f ^ 4 * (c * d ^ 2 + a * e ^ 2)⁻¹)) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq (-4) hX0 (show m + -4 = m + ((-4 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (1) hQ0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + c * t ^ 4 = q at hQ0 ⊢
  generalize hs : c * d ^ 2 + a * e ^ 2 = s at hr ⊢
  field_simp
  rw [← hq, ← hs]
  ring

theorem rubi1224r60Nondeg_holdsF_real : IntegrationRec113.rubi1224r60Nondeg.HoldsF .real :=
  rubi1224r60Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1224r60Nondeg_holdsF_complex : IntegrationRec113.rubi1224r60Nondeg.HoldsF .complex :=
  rubi1224r60Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #61: one division step by `d + e x^2`. -/
private theorem rubi1224r61Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationRec113.rubi1224r61Nondeg.conditions
      IntegrationRec113.rubi1224r61Nondeg.body
      IntegrationRec113.rubi1224r61Nondeg.result IntegrationRec113.rubi1224r61Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationRec113.rubi1224r61Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, pow_four K, K.pow_neg_one] at *
  obtain ⟨-, -, -, hr, -⟩ := hcs
  obtain ⟨⟨hX, hQ⟩, hE⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hEn := K.ne_of_closed_neg_one hE.self_of_nhds
  have hXk := hX.mono fun x hx => K.defined_add_int (-2) hx
  have hQk := hQ.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXk hQk
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by simp_all, ?_⟩⟩
  convert (h1.const_mul (f ^ 2 * (c * d ^ 2 + -(b * d * e) + a * e ^ 2)⁻¹)).add
    (h2.const_mul (-(d * e * f ^ 2 * (c * d ^ 2 + -(b * d * e) + a * e ^ 2)⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq (-2) hX0 (show m + -2 = m + ((-2 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (1) hQ0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (f * t) m = U, P.pow (a + b * t ^ 2 + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + b * t ^ 2 + c * t ^ 4 = q at hQ0 ⊢
  generalize hs : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = s at hr ⊢
  field_simp
  rw [← hq, ← hs]
  ring

theorem rubi1224r61Nondeg_holdsF_real : IntegrationRec113.rubi1224r61Nondeg.HoldsF .real :=
  rubi1224r61Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1224r61Nondeg_holdsF_complex : IntegrationRec113.rubi1224r61Nondeg.HoldsF .complex :=
  rubi1224r61Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #62: one division step by `d + e x^2`, `b = 0`. -/
private theorem rubi1224r62Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationRec113.rubi1224r62Nondeg.conditions
      IntegrationRec113.rubi1224r62Nondeg.body
      IntegrationRec113.rubi1224r62Nondeg.result IntegrationRec113.rubi1224r62Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationRec113.rubi1224r62Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, pow_four K, K.pow_neg_one] at *
  obtain ⟨-, -, hr, -⟩ := hcs
  obtain ⟨⟨hX, hQ⟩, hE⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hEn := K.ne_of_closed_neg_one hE.self_of_nhds
  have hXk := hX.mono fun x hx => K.defined_add_int (-2) hx
  have hQk := hQ.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXk hQk
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by simp_all, ?_⟩⟩
  convert (h1.const_mul (f ^ 2 * (c * d ^ 2 + a * e ^ 2)⁻¹)).add
    (h2.const_mul (-(d * e * f ^ 2 * (c * d ^ 2 + a * e ^ 2)⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq (-2) hX0 (show m + -2 = m + ((-2 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (1) hQ0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + c * t ^ 4 = q at hQ0 ⊢
  generalize hs : c * d ^ 2 + a * e ^ 2 = s at hr ⊢
  field_simp
  rw [← hq, ← hs]
  ring

theorem rubi1224r62Nondeg_holdsF_real : IntegrationRec113.rubi1224r62Nondeg.HoldsF .real :=
  rubi1224r62Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1224r62Nondeg_holdsF_complex : IntegrationRec113.rubi1224r62Nondeg.HoldsF .complex :=
  rubi1224r62Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #31: lowering the exponent of `f x` by two. -/
private theorem rubi1224r31Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1224r31Nondeg.conditions
      IntegrationNum1.rubi1224r31Nondeg.body
      IntegrationNum1.rubi1224r31Nondeg.result IntegrationNum1.rubi1224r31Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1224r31Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, pow_four K, K.pow_neg_one] at *
  obtain ⟨-, -, -, -, -, hc, hn⟩ := hcs
  obtain ⟨hX, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hXi := hX.mono fun x hx => K.defined_add_int (-1) hx
  have hXr := hX.mono fun x hx => K.defined_add_int (-2) hx
  have hQi := hQ.mono fun x hx => K.defined_add_one hx
  push_cast at hXi hXr
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  have h := (((K.hasDerivAt_scale hXi.self_of_nhds).mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2 + c * v ^ 4)
    hQi.self_of_nhds (hasDerivAt_quartic a b c t))).const_mul
      (e * f * (c * (m + 4 * p + 3))⁻¹)).add (hΦ.const_mul (-(f ^ 2 * (c * (m + 4 * p + 3))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_eq (-1) hX0 (show m + -1 = m + ((-1 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (-2) hX0 (show m + -2 = m + ((-2 : ℤ) : 𝕜) by push_cast; ring), K.pow_add_one p hQ0]
  generalize P.pow (f * t) m = U, P.pow (a + b * t ^ 2 + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + b * t ^ 2 + c * t ^ 4 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi1224r31Nondeg_holdsF_real : IntegrationNum1.rubi1224r31Nondeg.HoldsF .real :=
  rubi1224r31Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1224r31Nondeg_holdsF_complex : IntegrationNum1.rubi1224r31Nondeg.HoldsF .complex :=
  rubi1224r31Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #32: lowering the exponent of `f x` by two, `b = 0`. -/
private theorem rubi1224r32Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1224r32Nondeg.conditions
      IntegrationNum1.rubi1224r32Nondeg.body
      IntegrationNum1.rubi1224r32Nondeg.result IntegrationNum1.rubi1224r32Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1224r32Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, pow_four K, K.pow_neg_one] at *
  obtain ⟨-, -, -, -, hc, hn⟩ := hcs
  obtain ⟨hX, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hXi := hX.mono fun x hx => K.defined_add_int (-1) hx
  have hXr := hX.mono fun x hx => K.defined_add_int (-2) hx
  have hQi := hQ.mono fun x hx => K.defined_add_one hx
  push_cast at hXi hXr
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  have h := (((K.hasDerivAt_scale hXi.self_of_nhds).mul
    (K.hasDerivAt_comp' (f := fun v => a + c * v ^ 4)
    hQi.self_of_nhds (hasDerivAt_biquadratic a c t))).const_mul
      (e * f * (c * (m + 4 * p + 3))⁻¹)).add (hΦ.const_mul (-(f ^ 2 * (c * (m + 4 * p + 3))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_eq (-1) hX0 (show m + -1 = m + ((-1 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (-2) hX0 (show m + -2 = m + ((-2 : ℤ) : 𝕜) by push_cast; ring), K.pow_add_one p hQ0]
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + c * t ^ 4 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi1224r32Nondeg_holdsF_real : IntegrationNum1.rubi1224r32Nondeg.HoldsF .real :=
  rubi1224r32Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1224r32Nondeg_holdsF_complex : IntegrationNum1.rubi1224r32Nondeg.HoldsF .complex :=
  rubi1224r32Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #33: raising the exponent of `f x` by two. -/
private theorem rubi1224r33Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1224r33Nondeg.conditions
      IntegrationNum1.rubi1224r33Nondeg.body
      IntegrationNum1.rubi1224r33Nondeg.result IntegrationNum1.rubi1224r33Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1224r33Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, pow_four K, K.pow_neg_one] at *
  obtain ⟨-, -, -, -, ⟨ha, -⟩, hm⟩ := hcs
  obtain ⟨hX, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hXi := hX.mono fun x hx => K.defined_add_int (1) hx
  have hXr := hX.mono fun x hx => K.defined_add_int (2) hx
  have hQi := hQ.mono fun x hx => K.defined_add_one hx
  push_cast at hXi hXr
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  have h := (((K.hasDerivAt_scale hXi.self_of_nhds).mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2 + c * v ^ 4)
    hQi.self_of_nhds (hasDerivAt_quartic a b c t))).const_mul (d * (a * f * (m + 1))⁻¹)).add
      (hΦ.const_mul ((a * f ^ 2 * (m + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_eq (1) hX0 (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (2) hX0 (show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; ring), K.pow_add_one p hQ0]
  generalize P.pow (f * t) m = U, P.pow (a + b * t ^ 2 + c * t ^ 4) p = W
  simp only [zpow_ofNat, pow_one]
  generalize hq : a + b * t ^ 2 + c * t ^ 4 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi1224r33Nondeg_holdsF_real : IntegrationNum1.rubi1224r33Nondeg.HoldsF .real :=
  rubi1224r33Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1224r33Nondeg_holdsF_complex : IntegrationNum1.rubi1224r33Nondeg.HoldsF .complex :=
  rubi1224r33Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #34: raising the exponent of `f x` by two, `b = 0`. -/
private theorem rubi1224r34Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1224r34Nondeg.conditions
      IntegrationNum1.rubi1224r34Nondeg.body
      IntegrationNum1.rubi1224r34Nondeg.result IntegrationNum1.rubi1224r34Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1224r34Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, pow_four K, K.pow_neg_one] at *
  obtain ⟨-, -, -, ⟨ha, -⟩, hm⟩ := hcs
  obtain ⟨hX, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hXi := hX.mono fun x hx => K.defined_add_int (1) hx
  have hXr := hX.mono fun x hx => K.defined_add_int (2) hx
  have hQi := hQ.mono fun x hx => K.defined_add_one hx
  push_cast at hXi hXr
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  have h := (((K.hasDerivAt_scale hXi.self_of_nhds).mul
    (K.hasDerivAt_comp' (f := fun v => a + c * v ^ 4)
    hQi.self_of_nhds (hasDerivAt_biquadratic a c t))).const_mul (d * (a * f * (m + 1))⁻¹)).add
      (hΦ.const_mul ((a * f ^ 2 * (m + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_eq (1) hX0 (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (2) hX0 (show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; ring), K.pow_add_one p hQ0]
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ 4) p = W
  simp only [zpow_ofNat, pow_one]
  generalize hq : a + c * t ^ 4 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi1224r34Nondeg_holdsF_real : IntegrationNum1.rubi1224r34Nondeg.HoldsF .real :=
  rubi1224r34Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1224r34Nondeg_holdsF_complex : IntegrationNum1.rubi1224r34Nondeg.HoldsF .complex :=
  rubi1224r34Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- Release #7: the substitution `u = x^2`. -/
private theorem r1224c7_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" Lp42Algebra.r1224c7.conditions Lp42Algebra.r1224c7.body
      Lp42Algebra.r1224c7.result Lp42Algebra.r1224c7.integrals
      Lp42Algebra.r1224c7.substs := by
  intro env _ t hF
  simp [Lp42Algebra.r1224c7, DefinedF, evalF, substEnvF, substAtF] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q"
    = q at *
  simp only [K.pow_two, pow_four K, K.pow_neg_one] at *
  obtain ⟨hD, hQ⟩ := hF
  have hq : a + b * t ^ 2 + c * (t ^ 2) ^ 2 = a + b * t ^ 2 + c * t ^ 4 := by ring
  have hD2 : ∀ᶠ x in 𝓝 (t ^ 2), P.powDefined (d + e * x) q :=
    K.defined_affine_nhds hD.self_of_nhds
  have hQ2 : ∀ᶠ x in 𝓝 (t ^ 2), P.powDefined (a + b * x + c * x ^ 2) p := by
    have hc : ContinuousAt (fun x : 𝕜 => a + b * x + c * x ^ 2) (t ^ 2) := by fun_prop
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [hq] using hQ.self_of_nhds))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  have hsq : HasDerivAt (fun v : 𝕜 => v ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  convert ((hΦ.comp t hsq).const_mul (2 : 𝕜)⁻¹) using 1
  · rfl
  rw [hq]
  field_simp

theorem r1224c7_holdsF_real : Lp42Algebra.r1224c7.HoldsF .real :=
  r1224c7_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1224c7_holdsF_complex : Lp42Algebra.r1224c7.HoldsF .complex :=
  r1224c7_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- Release #8: the substitution `u = x^2`. -/
private theorem r1224c8_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" Lp42Algebra.r1224c8.conditions Lp42Algebra.r1224c8.body
      Lp42Algebra.r1224c8.result Lp42Algebra.r1224c8.integrals
      Lp42Algebra.r1224c8.substs := by
  intro env _ t hF
  simp [Lp42Algebra.r1224c8, DefinedF, evalF, substEnvF, substAtF] at hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" = q at *
  simp only [K.pow_two, pow_four K, K.pow_neg_one] at *
  obtain ⟨hD, hQ⟩ := hF
  have hq : a + c * (t ^ 2) ^ 2 = a + c * t ^ 4 := by ring
  have hD2 : ∀ᶠ x in 𝓝 (t ^ 2), P.powDefined (d + e * x) q :=
    K.defined_affine_nhds hD.self_of_nhds
  have hQ2 : ∀ᶠ x in 𝓝 (t ^ 2), P.powDefined (a + c * x ^ 2) p := by
    have hc : ContinuousAt (fun x : 𝕜 => a + c * x ^ 2) (t ^ 2) := by fun_prop
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [hq] using hQ.self_of_nhds))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  have hsq : HasDerivAt (fun v : 𝕜 => v ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  convert ((hΦ.comp t hsq).const_mul (2 : 𝕜)⁻¹) using 1
  · rfl
  rw [hq]
  field_simp

theorem r1224c8_holdsF_real : Lp42Algebra.r1224c8.HoldsF .real :=
  r1224c8_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1224c8_holdsF_complex : Lp42Algebra.r1224c8.HoldsF .complex :=
  r1224c8_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- Release #9: the substitution `u = x^2`. -/
private theorem r1224c9_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" Lp42Algebra.r1224c9.conditions Lp42Algebra.r1224c9.body
      Lp42Algebra.r1224c9.result Lp42Algebra.r1224c9.integrals
      Lp42Algebra.r1224c9.substs := by
  intro env hcs t hF
  simp [Lp42Algebra.r1224c9, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p"
    = p, env "q" = q at *
  simp only [K.pow_two, pow_four K, K.pow_neg_one] at *
  obtain ⟨k, hk⟩ := hcs
  obtain ⟨⟨hX, hD⟩, hQ⟩ := hF
  have hq : a + b * t ^ 2 + c * (t ^ 2) ^ 2 = a + b * t ^ 2 + c * t ^ 4 := by ring
  have hD2 : ∀ᶠ x in 𝓝 (t ^ 2), P.powDefined (d + e * x) q :=
    K.defined_affine_nhds hD.self_of_nhds
  have hQ2 : ∀ᶠ x in 𝓝 (t ^ 2), P.powDefined (a + b * x + c * x ^ 2) p := by
    have hc : ContinuousAt (fun x : 𝕜 => a + b * x + c * x ^ 2) (t ^ 2) := by fun_prop
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [hq] using hQ.self_of_nhds))
  have ht := K.ne_zero _ _ hX.self_of_nhds
  have hk' := (I.toInt?_eq _ _).1 hk
  have hX2 : ∀ᶠ x in 𝓝 (t ^ 2), P.powDefined x ((m + -1) * 2⁻¹) := by
    rw [hk']; exact K.int_defined_nhds (pow_ne_zero 2 ht) k
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  have hsq : HasDerivAt (fun v : 𝕜 => v ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  convert ((hΦ.comp t hsq).const_mul (2 : 𝕜)⁻¹) using 1
  · rfl
  have hm : m = ((2 * k + 1 : ℤ) : 𝕜) := by
    push_cast at hk' ⊢
    field_simp at hk'
    linear_combination hk'
  rw [hk', hm, K.pow_int, K.pow_int, zpow_add₀ ht, zpow_mul, hq]
  simp only [zpow_ofNat]
  field_simp

theorem r1224c9_holdsF_real : Lp42Algebra.r1224c9.HoldsF .real :=
  r1224c9_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1224c9_holdsF_complex : Lp42Algebra.r1224c9.HoldsF .complex :=
  r1224c9_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- Release #10: the substitution `u = x^2`. -/
private theorem r1224c10_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" Lp42Algebra.r1224c10.conditions Lp42Algebra.r1224c10.body
      Lp42Algebra.r1224c10.result Lp42Algebra.r1224c10.integrals
      Lp42Algebra.r1224c10.substs := by
  intro env hcs t hF
  simp [Lp42Algebra.r1224c10, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p, env "q"
    = q at *
  simp only [K.pow_two, pow_four K, K.pow_neg_one] at *
  obtain ⟨k, hk⟩ := hcs
  obtain ⟨⟨hX, hD⟩, hQ⟩ := hF
  have hq : a + c * (t ^ 2) ^ 2 = a + c * t ^ 4 := by ring
  have hD2 : ∀ᶠ x in 𝓝 (t ^ 2), P.powDefined (d + e * x) q :=
    K.defined_affine_nhds hD.self_of_nhds
  have hQ2 : ∀ᶠ x in 𝓝 (t ^ 2), P.powDefined (a + c * x ^ 2) p := by
    have hc : ContinuousAt (fun x : 𝕜 => a + c * x ^ 2) (t ^ 2) := by fun_prop
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [hq] using hQ.self_of_nhds))
  have ht := K.ne_zero _ _ hX.self_of_nhds
  have hk' : (m + -1) * 2⁻¹ = ((k - 1 : ℤ) : 𝕜) := by
    have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
    push_cast
    linear_combination (I.toInt?_eq _ _).1 hk - mul_inv_cancel₀ h2
  have hX2 : ∀ᶠ x in 𝓝 (t ^ 2), P.powDefined x ((m + -1) * 2⁻¹) := by
    rw [hk']; exact K.int_defined_nhds (pow_ne_zero 2 ht) (k - 1)
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  have hsq : HasDerivAt (fun v : 𝕜 => v ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  convert ((hΦ.comp t hsq).const_mul (2 : 𝕜)⁻¹) using 1
  · rfl
  have hm : m = ((2 * (k - 1) + 1 : ℤ) : 𝕜) := by
    push_cast at hk' ⊢
    field_simp at hk'
    linear_combination hk'
  rw [hk', hm, K.pow_int, K.pow_int, zpow_add₀ ht, zpow_mul, hq]
  simp only [zpow_ofNat]
  field_simp

theorem r1224c10_holdsF_real : Lp42Algebra.r1224c10.HoldsF .real :=
  r1224c10_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1224c10_holdsF_complex : Lp42Algebra.r1224c10.HoldsF .complex :=
  r1224c10_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end OSR.Rubi.Section1_2_2_4
