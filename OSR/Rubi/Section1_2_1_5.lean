module

public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.Lp50Algebra
public import OSR.IntegrationNum1.TrinomialProducts

@[expose] public section

/-! # RUBI 4.17.3.0 §1.2.1.5: `(g + h x)^m (a + b x + c x^2)^p (d + e x + f x^2)^q`

Proofs under `fractional_powers/1` of rules whose v1 proofs cover integer exponents only, and
counterexamples to release #3 and #4. The proofs are for records numbered as in Rubi 4.16.1, where
this section is 1.2.1.6. -/

namespace OSR.Rubi.Section1_2_1_5

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- For an integer `k`, `l m = n q` moves the factor `l^k m^k` over to `q`. -/
private theorem transfer {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P) {l m n q p : 𝕜}
    {k : ℤ} (h : l * m = n * q) (hl : P.powDefined l k) (hm : P.powDefined m k)
    (hq : P.powDefined q p) : P.powDefined n k ∧ P.powDefined q (k + p) ∧
      P.pow n k * P.pow q (k + p) = P.pow l k * P.pow m k * P.pow q p := by
  have hq0 := K.ne_zero _ _ hq
  have hn0 : n ≠ 0 := left_ne_zero_of_mul (h ▸ mul_ne_zero (K.ne_zero _ _ hl) (K.ne_zero _ _ hm))
  refine ⟨K.int_defined n k hn0, K.defined_of_eq k hq (add_comm _ _), ?_⟩
  rw [K.pow_eq k hq0 (add_comm _ _), K.pow_int, K.pow_int, K.pow_int, ← mul_zpow, h, mul_zpow]
  ring

private theorem cubic {a b c d e f g h : 𝕜} (ha : a ≠ 0) (hc : c ≠ 0)
    (h1 : c * g ^ 2 + -(b * g * h) + a * h ^ 2 = 0)
    (h2 : c ^ 2 * d * g ^ 2 + -(a * c * e * g * h) + a ^ 2 * f * h ^ 2 = 0) {x : 𝕜}
    (h0 : g + h * x ≠ 0) : (g + h * x) * (d + e * x + f * x ^ 2) =
      (d * g * a⁻¹ + f * h * x * c⁻¹) * (a + b * x + c * x ^ 2) := by
  have hg : g ≠ 0 := by
    rintro rfl
    simp [ha] at h1
    simp [h1] at h0
  have hh : h ≠ 0 := by
    rintro rfl
    simp [hc] at h1
    exact hg h1
  have key : a * c * ((g + h * x) * (d + e * x + f * x ^ 2)) =
      (d * g * c + f * h * x * a) * (a + b * x + c * x ^ 2) := by
    apply mul_left_cancel₀ (mul_ne_zero hg hh)
    linear_combination (x * d * c * g + x ^ 2 * a * f * h) * h1 - (x * g + x ^ 2 * h) * h2
  field_simp
  linear_combination key

private theorem hasDerivAt_quadratic {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    {a b c t p : 𝕜} (h : P.powDefined (a + b * t + c * t ^ 2) p) :
    HasDerivAt (fun v => P.pow (a + b * v + c * v ^ 2) p)
      (p * P.pow (a + b * t + c * t ^ 2) p * (b + c * (2 * t)) / (a + b * t + c * t ^ 2)) t := by
  refine K.hasDerivAt_comp' (f := fun v => a + b * v + c * v ^ 2) h ?_
  exact ((((hasDerivAt_id' t).const_mul b).const_add a).add
    ((hasDerivAt_pow 2 t).const_mul c)).congr_deriv (by simp)

private theorem hasDerivAt_even {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    {a c t p : 𝕜} (h : P.powDefined (a + c * t ^ 2) p) :
    HasDerivAt (fun v => P.pow (a + c * v ^ 2) p)
      (p * P.pow (a + c * t ^ 2) p * (c * (2 * t)) / (a + c * t ^ 2)) t := by
  refine K.hasDerivAt_comp' (f := fun v => a + c * v ^ 2) h ?_
  simpa using ((hasDerivAt_pow 2 t).const_mul c).const_add a

variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #5: for an integer `m`, the factor `(g + h x)^m` joins the two quadratic powers. -/
private theorem rubi1216r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1216r5Nondeg.conditions
      IntegrationNum1.rubi1216r5Nondeg.body
      IntegrationNum1.rubi1216r5Nondeg.result IntegrationNum1.rubi1216r5Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1216r5Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h1, h2, ⟨k, hk⟩, ha, hc⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hL, hA⟩, hD⟩ := hF
  have hs (x : 𝕜) (h₁ : P.powDefined (g + h * x) k) (h₂ : P.powDefined (d + e * x + f * x ^ 2) k)
      (h₃ : P.powDefined (a + b * x + c * x ^ 2) p) :=
    transfer K (n := d * g * a⁻¹ + f * h * x * c⁻¹) (by
      linear_combination cubic (a := a) (b := b) (c := c) (d := d) (e := e) (f := f) ha hc
        (by linear_combination h1) (by linear_combination h2) (K.ne_zero _ _ h₁)) h₁ h₂ h₃
  have hS := (hL.and (hD.and hA)).mono fun x h => hs x h.1 h.2.1 h.2.2
  refine ⟨⟨⟨⟨Or.inl ha, Or.inl hc⟩, hS.mono fun x h => h.1⟩, hS.mono fun x h => h.2.1⟩,
    fun Φ h₁ => ?_⟩
  convert h₁ using 1
  rw [hS.self_of_nhds.2.2]
  ring

theorem rubi1216r5Nondeg_holdsF_real : IntegrationNum1.rubi1216r5Nondeg.HoldsF .real :=
  rubi1216r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1216r5Nondeg_holdsF_complex : IntegrationNum1.rubi1216r5Nondeg.HoldsF .complex :=
  rubi1216r5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #6: for an integer `m`, the factor `(g + h x)^m` joins the two quadratic powers. -/
private theorem rubi1216r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1216r6Nondeg.conditions
      IntegrationNum1.rubi1216r6Nondeg.body
      IntegrationNum1.rubi1216r6Nondeg.result IntegrationNum1.rubi1216r6Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1216r6Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h1, h2, ⟨k, hk⟩, ha, hc⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hL, hA⟩, hD⟩ := hF
  have hs (x : 𝕜) (h₁ : P.powDefined (g + h * x) k) (h₂ : P.powDefined (d + e * x + f * x ^ 2) k)
      (h₃ : P.powDefined (a + c * x ^ 2) p) :=
    transfer K (n := d * g * a⁻¹ + f * h * x * c⁻¹) (by
      linear_combination cubic (a := a) (b := 0) (c := c) (d := d) (e := e) (f := f) ha hc
        (by linear_combination h1) (by linear_combination h2) (K.ne_zero _ _ h₁)) h₁ h₂ h₃
  have hS := (hL.and (hD.and hA)).mono fun x h => hs x h.1 h.2.1 h.2.2
  refine ⟨⟨⟨⟨Or.inl ha, Or.inl hc⟩, hS.mono fun x h => h.1⟩, hS.mono fun x h => h.2.1⟩,
    fun Φ h₁ => ?_⟩
  convert h₁ using 1
  rw [hS.self_of_nhds.2.2]
  ring

theorem rubi1216r6Nondeg_holdsF_real : IntegrationNum1.rubi1216r6Nondeg.HoldsF .real :=
  rubi1216r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1216r6Nondeg_holdsF_complex : IntegrationNum1.rubi1216r6Nondeg.HoldsF .complex :=
  rubi1216r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #7: for an integer `m`, the factor `(g + h x)^m` joins the two quadratic powers. -/
private theorem rubi1216r7Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1216r7Nondeg.conditions
      IntegrationNum1.rubi1216r7Nondeg.body
      IntegrationNum1.rubi1216r7Nondeg.result IntegrationNum1.rubi1216r7Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1216r7Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h1, h2, ⟨k, hk⟩, ha, hc⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hL, hA⟩, hD⟩ := hF
  have hs (x : 𝕜) (h₁ : P.powDefined (g + h * x) k) (h₂ : P.powDefined (d + f * x ^ 2) k)
      (h₃ : P.powDefined (a + b * x + c * x ^ 2) p) :=
    transfer K (n := d * g * a⁻¹ + f * h * x * c⁻¹) (by
      linear_combination cubic (a := a) (b := b) (c := c) (d := d) (e := 0) (f := f) ha hc
        (by linear_combination h1) (by linear_combination h2) (K.ne_zero _ _ h₁)) h₁ h₂ h₃
  have hS := (hL.and (hD.and hA)).mono fun x h => hs x h.1 h.2.1 h.2.2
  refine ⟨⟨⟨⟨Or.inl ha, Or.inl hc⟩, hS.mono fun x h => h.1⟩, hS.mono fun x h => h.2.1⟩,
    fun Φ h₁ => ?_⟩
  convert h₁ using 1
  rw [hS.self_of_nhds.2.2]
  ring

theorem rubi1216r7Nondeg_holdsF_real : IntegrationNum1.rubi1216r7Nondeg.HoldsF .real :=
  rubi1216r7Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1216r7Nondeg_holdsF_complex : IntegrationNum1.rubi1216r7Nondeg.HoldsF .complex :=
  rubi1216r7Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #8: for an integer `m`, the factor `(g + h x)^m` joins the two quadratic powers. -/
private theorem rubi1216r8Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1216r8Nondeg.conditions
      IntegrationNum1.rubi1216r8Nondeg.body
      IntegrationNum1.rubi1216r8Nondeg.result IntegrationNum1.rubi1216r8Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1216r8Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h1, h2, ⟨k, hk⟩, ha, hc⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hL, hA⟩, hD⟩ := hF
  have hs (x : 𝕜) (h₁ : P.powDefined (g + h * x) k) (h₂ : P.powDefined (d + f * x ^ 2) k)
      (h₃ : P.powDefined (a + c * x ^ 2) p) :=
    transfer K (n := d * g * a⁻¹ + f * h * x * c⁻¹) (by
      linear_combination cubic (a := a) (b := 0) (c := c) (d := d) (e := 0) (f := f) ha hc
        (by linear_combination h1) (by linear_combination h2) (K.ne_zero _ _ h₁)) h₁ h₂ h₃
  have hS := (hL.and (hD.and hA)).mono fun x h => hs x h.1 h.2.1 h.2.2
  refine ⟨⟨⟨⟨Or.inl ha, Or.inl hc⟩, hS.mono fun x h => h.1⟩, hS.mono fun x h => h.2.1⟩,
    fun Φ h₁ => ?_⟩
  convert h₁ using 1
  rw [hS.self_of_nhds.2.2]
  ring

theorem rubi1216r8Nondeg_holdsF_real : IntegrationNum1.rubi1216r8Nondeg.HoldsF .real :=
  rubi1216r8Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1216r8Nondeg_holdsF_complex : IntegrationNum1.rubi1216r8Nondeg.HoldsF .complex :=
  rubi1216r8Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #10: for an integer `p`, the factor `x^p` joins the two quadratic powers. -/
private theorem rubi1216r10Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1216r10Nondeg.conditions
      IntegrationNum1.rubi1216r10Nondeg.body
      IntegrationNum1.rubi1216r10Nondeg.result IntegrationNum1.rubi1216r10Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1216r10Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h1, ⟨k, hk⟩, he, hf⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hL, hA⟩, hD⟩ := hF
  have hs (x : 𝕜) (h₁ : P.powDefined x k) (h₂ : P.powDefined (a + c * x ^ 2) k)
      (h₃ : P.powDefined (e * x + f * x ^ 2) q) :=
    transfer K (n := a * e⁻¹ + c * f⁻¹ * x) (by
      field_simp
      linear_combination -x ^ 2 * h1) h₁ h₂ h₃
  have hS := (hL.and (hA.and hD)).mono fun x h => hs x h.1 h.2.1 h.2.2
  refine ⟨⟨⟨⟨Or.inl he, Or.inl hf⟩, hS.mono fun x h => h.1⟩, hS.mono fun x h => h.2.1⟩,
    fun Φ h₁ => ?_⟩
  convert h₁ using 1
  rw [hS.self_of_nhds.2.2]

theorem rubi1216r10Nondeg_holdsF_real : IntegrationNum1.rubi1216r10Nondeg.HoldsF .real :=
  rubi1216r10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1216r10Nondeg_holdsF_complex : IntegrationNum1.rubi1216r10Nondeg.HoldsF .complex :=
  rubi1216r10Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #9: for an integer `p`, the factor `x^p` joins the two quadratic powers. -/
private theorem rubi1216r9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1216r9Nondeg.conditions
      IntegrationNum1.rubi1216r9Nondeg.body
      IntegrationNum1.rubi1216r9Nondeg.result IntegrationNum1.rubi1216r9Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1216r9Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h1, ⟨k, hk⟩, he, hf⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hL, hA⟩, hD⟩ := hF
  have hs (x : 𝕜) (h₁ : P.powDefined x k) (h₂ : P.powDefined (a + b * x + c * x ^ 2) k)
      (h₃ : P.powDefined (e * x + f * x ^ 2) q) :=
    transfer K (n := a * e⁻¹ + c * f⁻¹ * x) (by
      field_simp
      linear_combination -x ^ 2 * h1) h₁ h₂ h₃
  have hS := (hL.and (hA.and hD)).mono fun x h => hs x h.1 h.2.1 h.2.2
  refine ⟨⟨⟨⟨Or.inl he, Or.inl hf⟩, hS.mono fun x h => h.1⟩, hS.mono fun x h => h.2.1⟩,
    fun Φ h₁ => ?_⟩
  convert h₁ using 1
  rw [hS.self_of_nhds.2.2]

theorem rubi1216r9Nondeg_holdsF_real : IntegrationNum1.rubi1216r9Nondeg.HoldsF .real :=
  rubi1216r9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1216r9Nondeg_holdsF_complex : IntegrationNum1.rubi1216r9Nondeg.HoldsF .complex :=
  rubi1216r9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #17: raising the exponent of `a + c x^2` and lowering that of `d + e x + f x^2`. -/
private theorem rubi1216r17Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1216r17Nondeg.conditions
      IntegrationNum1.rubi1216r17Nondeg.body
      IntegrationNum1.rubi1216r17Nondeg.result IntegrationNum1.rubi1216r17Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1216r17Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, -, ⟨ha, hc⟩, hp⟩ := hcs
  obtain ⟨hA, hD⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_one hx
  have hDi := hD.mono fun x hx => K.defined_add_neg_one hx
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have dl : HasDerivAt (fun v => a * h + -(g * c * v)) (-(g * c)) t := by
    simpa using ((hasDerivAt_id' t).const_mul (g * c)).neg.const_add (a * h)
  convert (((dl.mul (hasDerivAt_even K hAi.self_of_nhds)).mul
    (hasDerivAt_quadratic K hD.self_of_nhds)).const_mul (2 * a * c * (p + 1))⁻¹).add
    (h1.const_mul (2 * (4 * a * c * (p + 1))⁻¹)) using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hA0, K.pow_add_neg_one q hD0]
  generalize P.pow (a + c * t ^ 2) p = U, P.pow (d + e * t + f * t ^ 2) q = W
  generalize hzA : a + c * t ^ 2 = Az at hA0 ⊢
  generalize hzD : d + e * t + f * t ^ 2 = Dz at hD0 ⊢
  field_simp
  rw [← hzA, ← hzD]
  ring

theorem rubi1216r17Nondeg_holdsF_real : IntegrationNum1.rubi1216r17Nondeg.HoldsF .real :=
  rubi1216r17Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1216r17Nondeg_holdsF_complex : IntegrationNum1.rubi1216r17Nondeg.HoldsF .complex :=
  rubi1216r17Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #22: lowering the exponent of `a + b x + c x^2` and raising that of `d + e x + f x^2`. -/
private theorem rubi1216r22Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1216r22Nondeg.conditions
      IntegrationNum1.rubi1216r22Nondeg.body
      IntegrationNum1.rubi1216r22Nondeg.result IntegrationNum1.rubi1216r22Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1216r22Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, -, -, hf, hpq⟩ := hcs
  obtain ⟨hA, hD⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_neg_one hx
  have hDi := hD.mono fun x hx => K.defined_add_one hx
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  convert (((hasDerivAt_quadratic K hA.self_of_nhds).mul
    (hasDerivAt_quadratic K hDi.self_of_nhds)).const_mul (h * (2 * f * (p + q + 1))⁻¹)).add
    (h1.const_mul (-(2 * f * (p + q + 1))⁻¹)) using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_add_neg_one p hA0, K.pow_add_one q hD0]
  generalize P.pow (a + b * t + c * t ^ 2) p = U, P.pow (d + e * t + f * t ^ 2) q = W
  generalize hzA : a + b * t + c * t ^ 2 = Az at hA0 ⊢
  generalize hzD : d + e * t + f * t ^ 2 = Dz at hD0 ⊢
  field_simp
  rw [← hzA, ← hzD]
  ring

theorem rubi1216r22Nondeg_holdsF_real : IntegrationNum1.rubi1216r22Nondeg.HoldsF .real :=
  rubi1216r22Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1216r22Nondeg_holdsF_complex : IntegrationNum1.rubi1216r22Nondeg.HoldsF .complex :=
  rubi1216r22Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #23: lowering the exponent of `a + c x^2` and raising that of `d + e x + f x^2`. -/
private theorem rubi1216r23Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1216r23Nondeg.conditions
      IntegrationNum1.rubi1216r23Nondeg.body
      IntegrationNum1.rubi1216r23Nondeg.result IntegrationNum1.rubi1216r23Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1216r23Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, -, hf, hpq⟩ := hcs
  obtain ⟨hA, hD⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_neg_one hx
  have hDi := hD.mono fun x hx => K.defined_add_one hx
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  convert (((hasDerivAt_even K hA.self_of_nhds).mul
    (hasDerivAt_quadratic K hDi.self_of_nhds)).const_mul (h * (2 * f * (p + q + 1))⁻¹)).add
    (h1.const_mul ((2 * f * (p + q + 1))⁻¹)) using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_add_neg_one p hA0, K.pow_add_one q hD0]
  generalize P.pow (a + c * t ^ 2) p = U, P.pow (d + e * t + f * t ^ 2) q = W
  generalize hzA : a + c * t ^ 2 = Az at hA0 ⊢
  generalize hzD : d + e * t + f * t ^ 2 = Dz at hD0 ⊢
  field_simp
  rw [← hzA, ← hzD]
  ring

theorem rubi1216r23Nondeg_holdsF_real : IntegrationNum1.rubi1216r23Nondeg.HoldsF .real :=
  rubi1216r23Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1216r23Nondeg_holdsF_complex : IntegrationNum1.rubi1216r23Nondeg.HoldsF .complex :=
  rubi1216r23Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #24: lowering the exponent of `a + b x + c x^2` and raising that of `d + f x^2`. -/
private theorem rubi1216r24Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1216r24Nondeg.conditions
      IntegrationNum1.rubi1216r24Nondeg.body
      IntegrationNum1.rubi1216r24Nondeg.result IntegrationNum1.rubi1216r24Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1216r24Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, -, hf, hpq⟩ := hcs
  obtain ⟨hA, hD⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_neg_one hx
  have hDi := hD.mono fun x hx => K.defined_add_one hx
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  convert (((hasDerivAt_quadratic K hA.self_of_nhds).mul
    (hasDerivAt_even K hDi.self_of_nhds)).const_mul (h * (2 * f * (p + q + 1))⁻¹)).add
    (h1.const_mul (-(2 * f * (p + q + 1))⁻¹)) using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_add_neg_one p hA0, K.pow_add_one q hD0]
  generalize P.pow (a + b * t + c * t ^ 2) p = U, P.pow (d + f * t ^ 2) q = W
  generalize hzA : a + b * t + c * t ^ 2 = Az at hA0 ⊢
  generalize hzD : d + f * t ^ 2 = Dz at hD0 ⊢
  field_simp
  rw [← hzA, ← hzD]
  ring

theorem rubi1216r24Nondeg_holdsF_real : IntegrationNum1.rubi1216r24Nondeg.HoldsF .real :=
  rubi1216r24Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1216r24Nondeg_holdsF_complex : IntegrationNum1.rubi1216r24Nondeg.HoldsF .complex :=
  rubi1216r24Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #26: `g + h x` is split along `e + 2 f x`. -/
private theorem rubi1216r26Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1216r26Nondeg.conditions
      IntegrationNum1.rubi1216r26Nondeg.body
      IntegrationNum1.rubi1216r26Nondeg.result IntegrationNum1.rubi1216r26Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1216r26Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, -, -, hf⟩ := hcs
  refine ⟨by tauto, fun Φ h1 h2 => ⟨Or.inl hf, ?_⟩⟩
  convert (h1.const_mul ((2 * g * f + -(h * e)) * (2 * f)⁻¹)).add (h2.const_mul (h * (2 * f)⁻¹))
    using 1
  field_simp
  ring

theorem rubi1216r26Nondeg_holdsF_real : IntegrationNum1.rubi1216r26Nondeg.HoldsF .real :=
  rubi1216r26Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1216r26Nondeg_holdsF_complex : IntegrationNum1.rubi1216r26Nondeg.HoldsF .complex :=
  rubi1216r26Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #29: `g + h x` is split along `2 d + e x`. -/
private theorem rubi1216r29Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1216r29Nondeg.conditions
      IntegrationNum1.rubi1216r29Nondeg.body
      IntegrationNum1.rubi1216r29Nondeg.result IntegrationNum1.rubi1216r29Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1216r29Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, -, -, he⟩ := hcs
  refine ⟨by tauto, fun Φ h1 h2 => ⟨Or.inl he, ?_⟩⟩
  convert (h1.const_mul ((g * e + -(2 * h * d)) * e⁻¹)).add (h2.const_mul (h * e⁻¹)) using 1
  field_simp
  ring

theorem rubi1216r29Nondeg_holdsF_real : IntegrationNum1.rubi1216r29Nondeg.HoldsF .real :=
  rubi1216r29Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1216r29Nondeg_holdsF_complex : IntegrationNum1.rubi1216r29Nondeg.HoldsF .complex :=
  rubi1216r29Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-! ## A zero base

#3 and #4 keep the case `c = 0`, `p = 0`, where the extension leaves the powers
  `(b / 2 + c x)^(2 p)`
and `c^p` in the result undefined. -/

private theorem int_two {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] :
    intValue? (2 : 𝕜) = some 2 := (intValue?_eq _ _).2 (by norm_num)

/-- Release #3 with its nondegeneracy condition: at `a = d = g = 1`, all other constants `0`, the
integrand is `1`, but the integral contains a power of `0`. -/
theorem r1215c3Nondeg_counterexample_holdsF_real :
    ¬Lp50Algebra.r1215c3Nondeg.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "a" ∨ s = "d" ∨ s = "g" then 1 else 0
  have hcs : ∀ c ∈ Lp50Algebra.r1215c3Nondeg.conditions,
      CondF Interp.real PowerExt.real env c := by
    simp [Lp50Algebra.r1215c3Nondeg, Lp50Algebra.r1215c3, CondF, DefinedF, evalF,
      PowerExt.real, Interp.real, env]
    exact ⟨⟨2, int_two, by norm_num⟩, 0, (intValue?_eq _ _).2 (by simp)⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedF Interp.real PowerExt.real
      (Function.update env "x" v) Lp50Algebra.r1215c3Nondeg.body := by
    simp [Lp50Algebra.r1215c3Nondeg, Lp50Algebra.r1215c3, DefinedF, evalF,
      PowerExt.real, Interp.real, Function.update, env]
    filter_upwards with v using Or.inl ⟨2, int_two, by norm_num⟩
  have hI := ((h env hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [Lp50Algebra.r1215c3Nondeg, Lp50Algebra.r1215c3, DefinedF, evalF,
      PowerExt.real, Interp.real, Function.update, env] at hI

/-- The same constants over `ℂ`. -/
theorem r1215c3Nondeg_counterexample_holdsF_complex :
    ¬Lp50Algebra.r1215c3Nondeg.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" ∨ s = "d" ∨ s = "g" then 1 else 0
  have hcs : ∀ c ∈ Lp50Algebra.r1215c3Nondeg.conditions,
      CondF Interp.complex PowerExt.complex env c := by
    simp [Lp50Algebra.r1215c3Nondeg, Lp50Algebra.r1215c3, CondF, DefinedF, evalF,
      PowerExt.complex, Interp.complex, env]
    exact ⟨⟨2, int_two, by norm_num⟩, 0, (intValue?_eq _ _).2 (by simp)⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) Lp50Algebra.r1215c3Nondeg.body := by
    simp [Lp50Algebra.r1215c3Nondeg, Lp50Algebra.r1215c3, DefinedF, evalF,
      PowerExt.complex, Interp.complex, Function.update, env]
    filter_upwards with v using Or.inl ⟨2, int_two, by norm_num⟩
  have hI := ((h env hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [Lp50Algebra.r1215c3Nondeg, Lp50Algebra.r1215c3, DefinedF, evalF,
      PowerExt.complex, Interp.complex, Function.update, env] at hI

/-- Release #4 with its nondegeneracy condition: at `a = d = g = 1`, all other constants `0`, the
integrand is `1`, but the integral contains a power of `0`. -/
theorem r1215c4Nondeg_counterexample_holdsF_real :
    ¬Lp50Algebra.r1215c4Nondeg.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "a" ∨ s = "d" ∨ s = "g" then 1 else 0
  have hcs : ∀ c ∈ Lp50Algebra.r1215c4Nondeg.conditions,
      CondF Interp.real PowerExt.real env c := by
    simp [Lp50Algebra.r1215c4Nondeg, Lp50Algebra.r1215c4, CondF, DefinedF, evalF,
      PowerExt.real, Interp.real, env]
    exact ⟨⟨2, int_two, by norm_num⟩, 0, (intValue?_eq _ _).2 (by simp)⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedF Interp.real PowerExt.real
      (Function.update env "x" v) Lp50Algebra.r1215c4Nondeg.body := by
    simp [Lp50Algebra.r1215c4Nondeg, Lp50Algebra.r1215c4, DefinedF, evalF,
      PowerExt.real, Interp.real, Function.update, env]
    filter_upwards with v using Or.inl ⟨2, int_two, by norm_num⟩
  have hI := ((h env hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [Lp50Algebra.r1215c4Nondeg, Lp50Algebra.r1215c4, DefinedF, evalF,
      PowerExt.real, Interp.real, Function.update, env] at hI

/-- The same constants over `ℂ`. -/
theorem r1215c4Nondeg_counterexample_holdsF_complex :
    ¬Lp50Algebra.r1215c4Nondeg.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" ∨ s = "d" ∨ s = "g" then 1 else 0
  have hcs : ∀ c ∈ Lp50Algebra.r1215c4Nondeg.conditions,
      CondF Interp.complex PowerExt.complex env c := by
    simp [Lp50Algebra.r1215c4Nondeg, Lp50Algebra.r1215c4, CondF, DefinedF, evalF,
      PowerExt.complex, Interp.complex, env]
    exact ⟨⟨2, int_two, by norm_num⟩, 0, (intValue?_eq _ _).2 (by simp)⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) Lp50Algebra.r1215c4Nondeg.body := by
    simp [Lp50Algebra.r1215c4Nondeg, Lp50Algebra.r1215c4, DefinedF, evalF,
      PowerExt.complex, Interp.complex, Function.update, env]
    filter_upwards with v using Or.inl ⟨2, int_two, by norm_num⟩
  have hI := ((h env hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [Lp50Algebra.r1215c4Nondeg, Lp50Algebra.r1215c4, DefinedF, evalF,
      PowerExt.complex, Interp.complex, Function.update, env] at hI

end OSR.Rubi.Section1_2_1_5
