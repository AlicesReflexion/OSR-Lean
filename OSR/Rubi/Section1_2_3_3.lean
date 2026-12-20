module

public import OSR.Rubi.Section1_2_3_4
public import OSR.IntegrationRec99
public import OSR.IntegrationRec102

@[expose] public section

/-! # RUBI 4.17.3.0 §1.2.3.3: `(d + e x^n)^q (a + b x^n + c x^(2 n))^p`

Proofs under `fractional_powers/1` of rules whose v1 proofs cover integer exponents only. -/

namespace OSR.Rubi.Section1_2_3_3

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #11: the trinomial factors as `(d + e x^n) (a / d + c x^n / e)`. -/
private theorem rubi1233r11Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1233r11Nondeg.conditions
      IntegrationNum1.rubi1233r11Nondeg.body
      IntegrationNum1.rubi1233r11Nondeg.result IntegrationNum1.rubi1233r11Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1233r11Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, -, h0, ⟨k, hk⟩, he, hd⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hN, hD⟩, hN2, hQ⟩ := hF
  have factor (x : 𝕜) (h : P.powDefined x n) : a + b * P.pow x n + c * P.pow x (2 * n) =
      (d + e * P.pow x n) * (a * d⁻¹ + c * e⁻¹ * P.pow x n) := by
    rw [(powers K combine h).2.2.1]
    field_simp
    linear_combination -P.pow x n * h0
  have hDk := hD.mono fun x hx => K.defined_add_int k hx
  simp only [add_comm q] at hDk
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (a * d⁻¹ + c * e⁻¹ * P.pow x n) k := by
    filter_upwards [hN, hQ] with x h₁ h₂
    exact K.int_defined _ k (right_ne_zero_of_mul (factor x h₁ ▸ K.ne_zero _ _ h₂))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  rw [add_comm (k : 𝕜), K.pow_add_int _ _ _ (K.ne_zero _ _ hD.self_of_nhds), K.pow_int, K.pow_int,
    factor t hN.self_of_nhds, mul_zpow]
  ring

theorem rubi1233r11Nondeg_holdsF_real : IntegrationNum1.rubi1233r11Nondeg.HoldsF .real :=
  rubi1233r11Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rubi1233r11Nondeg_holdsF_complex : IntegrationNum1.rubi1233r11Nondeg.HoldsF .complex :=
  rubi1233r11Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

omit [CharZero 𝕜] in
/-- #12: the trinomial factors as `(d + e x^n) (a / d + c x^n / e)`, `b = 0`. -/
private theorem rubi1233r12Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1233r12Nondeg.conditions
      IntegrationNum1.rubi1233r12Nondeg.body
      IntegrationNum1.rubi1233r12Nondeg.result IntegrationNum1.rubi1233r12Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1233r12Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" = q, env
    "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, h0, ⟨k, hk⟩, hd, he⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hN, hD⟩, hN2, hQ⟩ := hF
  have factor (x : 𝕜) (h : P.powDefined x n) : a + c * P.pow x (2 * n) =
      (d + e * P.pow x n) * (a * d⁻¹ + c * e⁻¹ * P.pow x n) := by
    rw [(powers K combine h).2.2.1]
    field_simp
    linear_combination -P.pow x n * h0
  have hDk := hD.mono fun x hx => K.defined_add_int k hx
  simp only [add_comm q] at hDk
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (a * d⁻¹ + c * e⁻¹ * P.pow x n) k := by
    filter_upwards [hN, hQ] with x h₁ h₂
    exact K.int_defined _ k (right_ne_zero_of_mul (factor x h₁ ▸ K.ne_zero _ _ h₂))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  rw [add_comm (k : 𝕜), K.pow_add_int _ _ _ (K.ne_zero _ _ hD.self_of_nhds), K.pow_int, K.pow_int,
    factor t hN.self_of_nhds, mul_zpow]
  ring

theorem rubi1233r12Nondeg_holdsF_real : IntegrationNum1.rubi1233r12Nondeg.HoldsF .real :=
  rubi1233r12Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rubi1233r12Nondeg_holdsF_complex : IntegrationNum1.rubi1233r12Nondeg.HoldsF .complex :=
  rubi1233r12Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

omit [CharZero 𝕜] in
/-- #50: the trinomial factors as `(d + e x^n) (a / d + c x^n / e)`, with a third factor. -/
private theorem rubi1233r50Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" IntegrationRec99.rubi1233r50Nondeg.conditions
      IntegrationRec99.rubi1233r50Nondeg.body
      IntegrationRec99.rubi1233r50Nondeg.result IntegrationRec99.rubi1233r50Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationRec99.rubi1233r50Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "p" = p, env "q" = q, env "r" = r, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, -, h0, ⟨k, hk⟩, hd, he⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hN, hD⟩, -, hG⟩, hN2, hQ⟩ := hF
  have factor (x : 𝕜) (h : P.powDefined x n) : a + b * P.pow x n + c * P.pow x (2 * n) =
      (d + e * P.pow x n) * (a * d⁻¹ + c * e⁻¹ * P.pow x n) := by
    rw [(powers K combine h).2.2.1]
    field_simp
    linear_combination -P.pow x n * h0
  have hDk := hD.mono fun x hx => K.defined_add_int k hx
  simp only [add_comm q] at hDk
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (a * d⁻¹ + c * e⁻¹ * P.pow x n) k := by
    filter_upwards [hN, hQ] with x h₁ h₂
    exact K.int_defined _ k (right_ne_zero_of_mul (factor x h₁ ▸ K.ne_zero _ _ h₂))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  rw [add_comm (k : 𝕜), K.pow_add_int _ _ _ (K.ne_zero _ _ hD.self_of_nhds), K.pow_int, K.pow_int,
    factor t hN.self_of_nhds, mul_zpow]
  ring

theorem rubi1233r50Nondeg_holdsF_real : IntegrationRec99.rubi1233r50Nondeg.HoldsF .real :=
  rubi1233r50Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rubi1233r50Nondeg_holdsF_complex : IntegrationRec99.rubi1233r50Nondeg.HoldsF .complex :=
  rubi1233r50Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

omit [CharZero 𝕜] in
/-- #51: the trinomial factors as `(d + e x^n) (a / d + c x^n / e)`, `b = 0`, with a third factor.
  -/
private theorem rubi1233r51Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1233r51Nondeg.conditions
      IntegrationNum1.rubi1233r51Nondeg.body
      IntegrationNum1.rubi1233r51Nondeg.result IntegrationNum1.rubi1233r51Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1233r51Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "p" = p, env "q" = q, env "r" = r, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, h0, ⟨k, hk⟩, hd, he⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hN, hD⟩, -, hG⟩, hN2, hQ⟩ := hF
  have factor (x : 𝕜) (h : P.powDefined x n) : a + c * P.pow x (2 * n) =
      (d + e * P.pow x n) * (a * d⁻¹ + c * e⁻¹ * P.pow x n) := by
    rw [(powers K combine h).2.2.1]
    field_simp
    linear_combination -P.pow x n * h0
  have hDk := hD.mono fun x hx => K.defined_add_int k hx
  simp only [add_comm q] at hDk
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (a * d⁻¹ + c * e⁻¹ * P.pow x n) k := by
    filter_upwards [hN, hQ] with x h₁ h₂
    exact K.int_defined _ k (right_ne_zero_of_mul (factor x h₁ ▸ K.ne_zero _ _ h₂))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  rw [add_comm (k : 𝕜), K.pow_add_int _ _ _ (K.ne_zero _ _ hD.self_of_nhds), K.pow_int, K.pow_int,
    factor t hN.self_of_nhds, mul_zpow]
  ring

theorem rubi1233r51Nondeg_holdsF_real : IntegrationNum1.rubi1233r51Nondeg.HoldsF .real :=
  rubi1233r51Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rubi1233r51Nondeg_holdsF_complex : IntegrationNum1.rubi1233r51Nondeg.HoldsF .complex :=
  rubi1233r51Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

omit [CharZero 𝕜] in
/-- #19: the term in `x^(2 n)` is integrated by parts. -/
private theorem rubi1233r19Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1233r19Nondeg.conditions
      IntegrationNum1.rubi1233r19Nondeg.body
      IntegrationNum1.rubi1233r19Nondeg.result IntegrationNum1.rubi1233r19Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1233r19Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q, env
    "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, -, -, he, hs⟩ := hcs
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hN, hD⟩, -, hN2⟩ := hF
  have hn1 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hn1
  have hy : HasDerivAt (fun v => P.pow v n) (n * P.pow t n / t) t := K.hasDerivAt_var hn1
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hDi := hD.mono fun x hx => K.defined_add_one hx
  have hNi := hN.mono fun x hx => K.defined_add_one hx
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((K.hasDerivAt_var hNi.self_of_nhds).mul (K.hasDerivAt_comp'
    (f := fun v => d + e * P.pow v n) hDi.self_of_nhds
    ((hy.const_mul e).const_add d))).const_mul
    (c * (e * (n * (q + 2) + 1))⁻¹)).add (hΦ.const_mul ((e * (n * (q + 2) + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [(powers K combine hn1).2.2.1, K.pow_add_one q hD0, K.pow_add_one n ht]
  generalize P.pow (d + e * P.pow t n) q = W
  generalize P.pow t n = y at *
  generalize hz : d + e * y = z at hD0 ⊢
  field_simp
  rw [← hz]
  ring

theorem rubi1233r19Nondeg_holdsF_real : IntegrationNum1.rubi1233r19Nondeg.HoldsF .real :=
  rubi1233r19Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rubi1233r19Nondeg_holdsF_complex : IntegrationNum1.rubi1233r19Nondeg.HoldsF .complex :=
  rubi1233r19Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

omit [CharZero 𝕜] in
/-- #20: the term in `x^(2 n)` is integrated by parts, `b = 0`. -/
private theorem rubi1233r20Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1233r20Nondeg.conditions
      IntegrationNum1.rubi1233r20Nondeg.body
      IntegrationNum1.rubi1233r20Nondeg.result IntegrationNum1.rubi1233r20Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1233r20Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "q" = q, env "n" = n, env
    "n2" = n2 at *
  obtain ⟨rfl, -, he, hs⟩ := hcs
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hN, hD⟩, hN2⟩ := hF
  have hn1 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hn1
  have hy : HasDerivAt (fun v => P.pow v n) (n * P.pow t n / t) t := K.hasDerivAt_var hn1
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hDi := hD.mono fun x hx => K.defined_add_one hx
  have hNi := hN.mono fun x hx => K.defined_add_one hx
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((K.hasDerivAt_var hNi.self_of_nhds).mul (K.hasDerivAt_comp'
    (f := fun v => d + e * P.pow v n) hDi.self_of_nhds
    ((hy.const_mul e).const_add d))).const_mul
    (c * (e * (n * (q + 2) + 1))⁻¹)).add (hΦ.const_mul ((e * (n * (q + 2) + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [(powers K combine hn1).2.2.1, K.pow_add_one q hD0, K.pow_add_one n ht]
  generalize P.pow (d + e * P.pow t n) q = W
  generalize P.pow t n = y at *
  generalize hz : d + e * y = z at hD0 ⊢
  field_simp
  rw [← hz]
  ring

theorem rubi1233r20Nondeg_holdsF_real : IntegrationNum1.rubi1233r20Nondeg.HoldsF .real :=
  rubi1233r20Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rubi1233r20Nondeg_holdsF_complex : IntegrationNum1.rubi1233r20Nondeg.HoldsF .complex :=
  rubi1233r20Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

omit [CharZero 𝕜] in
/-- #17: raising the exponent of `d + e x^n`. -/
private theorem rubi1233r17Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1233r17Nondeg.conditions
      IntegrationNum1.rubi1233r17Nondeg.body
      IntegrationNum1.rubi1233r17Nondeg.result IntegrationNum1.rubi1233r17Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1233r17Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q, env
    "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, -, -, -, ⟨⟨hd, he2⟩, hn0⟩, hq⟩ := hcs
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hN, hD⟩, -, hN2⟩ := hF
  have hn1 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hn1
  have hy : HasDerivAt (fun v => P.pow v n) (n * P.pow t n / t) t := K.hasDerivAt_var hn1
  have he : e ≠ 0 := fun h => he2 (by simp [h])
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hDi := hD.mono fun x hx => K.defined_add_one hx
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((hasDerivAt_id' t).mul (K.hasDerivAt_comp' (f := fun v => d + e * P.pow v n)
    hDi.self_of_nhds
    ((hy.const_mul e).const_add d))).const_mul
    (-((c * d ^ 2 + -(b * d * e) + a * e ^ 2) * (d * e ^ 2 * n * (q + 1))⁻¹))).add
      (hΦ.const_mul ((n * (q + 1) * d * e ^ 2)⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [(powers K combine hn1).2.2.1, K.pow_add_one q hD0]
  generalize P.pow (d + e * P.pow t n) q = W
  generalize P.pow t n = y at *
  generalize hz : d + e * y = z at hD0 ⊢
  field_simp
  rw [← hz]
  ring

theorem rubi1233r17Nondeg_holdsF_real : IntegrationNum1.rubi1233r17Nondeg.HoldsF .real :=
  rubi1233r17Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rubi1233r17Nondeg_holdsF_complex : IntegrationNum1.rubi1233r17Nondeg.HoldsF .complex :=
  rubi1233r17Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

omit [CharZero 𝕜] in
/-- #18: raising the exponent of `d + e x^n`, `b = 0`. -/
private theorem rubi1233r18Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1233r18Nondeg.conditions
      IntegrationNum1.rubi1233r18Nondeg.body
      IntegrationNum1.rubi1233r18Nondeg.result IntegrationNum1.rubi1233r18Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1233r18Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "q" = q, env "n" = n, env
    "n2" = n2 at *
  obtain ⟨rfl, -, -, ⟨⟨hd, he2⟩, hn0⟩, hq⟩ := hcs
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hN, hD⟩, hN2⟩ := hF
  have hn1 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hn1
  have hy : HasDerivAt (fun v => P.pow v n) (n * P.pow t n / t) t := K.hasDerivAt_var hn1
  have he : e ≠ 0 := fun h => he2 (by simp [h])
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hDi := hD.mono fun x hx => K.defined_add_one hx
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((hasDerivAt_id' t).mul (K.hasDerivAt_comp' (f := fun v => d + e * P.pow v n)
    hDi.self_of_nhds
    ((hy.const_mul e).const_add d))).const_mul
    (-((c * d ^ 2 + a * e ^ 2) * (d * e ^ 2 * n * (q + 1))⁻¹))).add
      (hΦ.const_mul ((n * (q + 1) * d * e ^ 2)⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [(powers K combine hn1).2.2.1, K.pow_add_one q hD0]
  generalize P.pow (d + e * P.pow t n) q = W
  generalize P.pow t n = y at *
  generalize hz : d + e * y = z at hD0 ⊢
  field_simp
  rw [← hz]
  ring

theorem rubi1233r18Nondeg_holdsF_real : IntegrationNum1.rubi1233r18Nondeg.HoldsF .real :=
  rubi1233r18Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rubi1233r18Nondeg_holdsF_complex : IntegrationNum1.rubi1233r18Nondeg.HoldsF .complex :=
  rubi1233r18Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

omit [CharZero 𝕜] in
/-- #26: raising the exponent of the trinomial. -/
private theorem rubi1233r26Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1233r26Nondeg.conditions
      IntegrationNum1.rubi1233r26Nondeg.body
      IntegrationNum1.rubi1233r26Nondeg.result IntegrationNum1.rubi1233r26Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1233r26Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, -, -, -, ⟨⟨ha, hn0⟩, hp⟩, hr⟩ := hcs
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hN, ⟨-, hN2⟩, hQ⟩ := hF
  have hn1 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hn1
  have hy : HasDerivAt (fun v => P.pow v n) (n * P.pow t n / t) t := K.hasDerivAt_var hn1
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hQi := hQ.mono fun x hx => K.defined_add_one hx
  have hy2 : HasDerivAt (fun v => P.pow v (2 * n)) (2 * n * P.pow t (2 * n) / t) t :=
    K.hasDerivAt_var hN2.self_of_nhds
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((((hasDerivAt_id' t).mul ((hy.const_mul ((b * d + -(2 * a * e)) * c)).const_add
    (d * b ^ 2 + -(a * b * e) + -(2 * a * c * d)))).mul
    (K.hasDerivAt_comp' (f := fun v => a + b * P.pow v n + c * P.pow v (2 * n)) hQi.self_of_nhds
      (((hy.const_mul b).const_add a).add (hy2.const_mul c)))).const_mul
        (-(a * n * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹)).add
    (hΦ.const_mul ((a * n * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hQ0]
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = W
  rw [(powers K combine hn1).2.2.1] at hQ0 ⊢
  generalize P.pow t n = y at *
  generalize hz : a + b * y + c * y ^ 2 = z at hQ0 ⊢
  generalize hs : b ^ 2 + -(4 * a * c) = s at hr ⊢
  field_simp
  rw [← hz, ← hs]
  ring

theorem rubi1233r26Nondeg_holdsF_real : IntegrationNum1.rubi1233r26Nondeg.HoldsF .real :=
  rubi1233r26Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rubi1233r26Nondeg_holdsF_complex : IntegrationNum1.rubi1233r26Nondeg.HoldsF .complex :=
  rubi1233r26Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

/-- #27: raising the exponent of the trinomial, `b = 0`. -/
private theorem rubi1233r27Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" IntegrationRec102.rubi1233r27Nondeg.conditions
      IntegrationRec102.rubi1233r27Nondeg.body
      IntegrationRec102.rubi1233r27Nondeg.result IntegrationRec102.rubi1233r27Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationRec102.rubi1233r27Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "n" = n, env
    "n2" = n2 at *
  obtain ⟨rfl, -, -, ⟨ha, hn0⟩, hp⟩ := hcs
  simp only [K.pow_neg_one] at *
  obtain ⟨hN, hN2, hQ⟩ := hF
  have hn1 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hn1
  have hy : HasDerivAt (fun v => P.pow v n) (n * P.pow t n / t) t := K.hasDerivAt_var hn1
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hQi := hQ.mono fun x hx => K.defined_add_one hx
  have hy2 : HasDerivAt (fun v => P.pow v (2 * n)) (2 * n * P.pow t (2 * n) / t) t :=
    K.hasDerivAt_var hN2.self_of_nhds
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((((hasDerivAt_id' t).mul ((hy.const_mul (e)).const_add (d))).mul
    (K.hasDerivAt_comp' (f := fun v => a + c * P.pow v (2 * n)) hQi.self_of_nhds
      ((hy2.const_mul c).const_add a))).const_mul (-(2 * a * n * (p + 1))⁻¹)).add
    (hΦ.const_mul ((2 * a * n * (p + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hQ0]
  generalize P.pow (a + c * P.pow t (2 * n)) p = W
  rw [(powers K combine hn1).2.2.1] at hQ0 ⊢
  generalize P.pow t n = y at *
  generalize hz : a + c * y ^ 2 = z at hQ0 ⊢
  field_simp
  rw [← hz]
  ring

theorem rubi1233r27Nondeg_holdsF_real : IntegrationRec102.rubi1233r27Nondeg.HoldsF .real :=
  rubi1233r27Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rubi1233r27Nondeg_holdsF_complex : IntegrationRec102.rubi1233r27Nondeg.HoldsF .complex :=
  rubi1233r27Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

omit [CharZero 𝕜] in
/-- #41: `a + b x^(-n) + c x^(-2 n) = x^(-2 n) (c + b x^n + a x^(2 n))`. -/
private theorem rubi1233r41_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" IntegrationRec118.rubi1233r41.conditions
      IntegrationRec118.rubi1233r41.body
      IntegrationRec118.rubi1233r41.result IntegrationRec118.rubi1233r41.integrals := by
  intro env hcs t hF
  simp [IntegrationRec118.rubi1233r41, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q, env "n" = n, env "mn" = mn, env "mn2" = mn2 at *
  obtain ⟨rfl, rfl, k, hk⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hN, hD⟩, hM, hQ⟩ := hF
  have factor (x : 𝕜) (h : P.powDefined x n) : a + b * P.pow x (-n) + c * P.pow x (2 * -n) =
      P.pow x n ^ (-2 : ℤ) * (c + b * P.pow x n + a * P.pow x (2 * n)) := by
    obtain ⟨y0, -, h2, h1, h3⟩ := powers K combine h
    simp only [mul_neg, h1, h2, h3, zpow_neg, zpow_ofNat]
    field_simp
    ring
  have hexp : -(2 * n * k) = ((0 : ℤ) : 𝕜) + n * ((-2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hzero (x : 𝕜) (h : P.powDefined x n) := K.int_defined x 0 (K.ne_zero _ _ h)
  have hXk : ∀ᶠ x in 𝓝 t, P.powDefined x (-(2 * n * k)) := by
    rw [hexp]
    filter_upwards [hN] with x h using (combine x _ n _ (hzero x h) h).1
  have hN2 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) := hN.mono fun x h => (powers K combine h).2.1
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (c + b * P.pow x n + a * P.pow x (2 * n)) k := by
    filter_upwards [hN, hQ] with x h₁ h₂
    exact K.int_defined _ k (right_ne_zero_of_mul (factor x h₁ ▸ K.ne_zero _ _ h₂))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  have hn := hN.self_of_nhds
  rw [hexp, (combine t _ n _ (hzero t hn) hn).2, K.pow_int, K.pow_int, K.pow_int, factor t hn,
    mul_zpow, ← zpow_mul, zpow_zero]
  ring

theorem rubi1233r41_holdsF_real : IntegrationRec118.rubi1233r41.HoldsF .real :=
  rubi1233r41_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rubi1233r41_holdsF_complex : IntegrationRec118.rubi1233r41.HoldsF .complex :=
  rubi1233r41_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

omit [CharZero 𝕜] in
/-- #42: `a + c x^(-2 n) = x^(-2 n) (c + a x^(2 n))`. -/
private theorem rubi1233r42_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" IntegrationRec118.rubi1233r42.conditions
      IntegrationRec118.rubi1233r42.body
      IntegrationRec118.rubi1233r42.result IntegrationRec118.rubi1233r42.integrals := by
  intro env hcs t hF
  simp [IntegrationRec118.rubi1233r42, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" = q, env
    "n" = n, env "mn2" = mn2 at *
  obtain ⟨rfl, k, hk⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hN, hD⟩, hM, hQ⟩ := hF
  have factor (x : 𝕜) (h : P.powDefined x n) : a + c * P.pow x (-(2 * n)) =
      P.pow x n ^ (-2 : ℤ) * (c + a * P.pow x (2 * n)) := by
    obtain ⟨y0, -, h2, h1, h3⟩ := powers K combine h
    simp only [h2, h3, zpow_neg, zpow_ofNat]
    field_simp
    ring
  have hexp : -(2 * n * k) = ((0 : ℤ) : 𝕜) + n * ((-2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hzero (x : 𝕜) (h : P.powDefined x n) := K.int_defined x 0 (K.ne_zero _ _ h)
  have hXk : ∀ᶠ x in 𝓝 t, P.powDefined x (-(2 * n * k)) := by
    rw [hexp]
    filter_upwards [hN] with x h using (combine x _ n _ (hzero x h) h).1
  have hN2 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) := hN.mono fun x h => (powers K combine h).2.1
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (c + a * P.pow x (2 * n)) k := by
    filter_upwards [hN, hQ] with x h₁ h₂
    exact K.int_defined _ k (right_ne_zero_of_mul (factor x h₁ ▸ K.ne_zero _ _ h₂))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  have hn := hN.self_of_nhds
  rw [hexp, (combine t _ n _ (hzero t hn) hn).2, K.pow_int, K.pow_int, K.pow_int, factor t hn,
    mul_zpow, ← zpow_mul, zpow_zero]
  ring

theorem rubi1233r42_holdsF_real : IntegrationRec118.rubi1233r42.HoldsF .real :=
  rubi1233r42_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rubi1233r42_holdsF_complex : IntegrationRec118.rubi1233r42.HoldsF .complex :=
  rubi1233r42_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

omit [CharZero 𝕜] in
/-- #47: `a + b x^(-n) + c x^n = x^(-n) (b + a x^n + c x^(2 n))`. -/
private theorem rubi1233r47_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" IntegrationRec118.rubi1233r47.conditions
      IntegrationRec118.rubi1233r47.body
      IntegrationRec118.rubi1233r47.result IntegrationRec118.rubi1233r47.integrals := by
  intro env hcs t hF
  simp [IntegrationRec118.rubi1233r47, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q, env "n" = n, env "mn" = mn at *
  obtain ⟨rfl, k, hk⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hN, hD⟩, hM, hQ⟩ := hF
  have factor (x : 𝕜) (h : P.powDefined x n) : a + b * P.pow x (-n) + c * P.pow x n =
      P.pow x n ^ (-1 : ℤ) * (b + a * P.pow x n + c * P.pow x (2 * n)) := by
    obtain ⟨y0, -, h2, h1, h3⟩ := powers K combine h
    simp only [h1, h2, zpow_neg, zpow_ofNat]
    field_simp
    ring
  have hexp : -(n * k) = ((0 : ℤ) : 𝕜) + n * ((-1 * k : ℤ) : 𝕜) := by push_cast; ring
  have hzero (x : 𝕜) (h : P.powDefined x n) := K.int_defined x 0 (K.ne_zero _ _ h)
  have hXk : ∀ᶠ x in 𝓝 t, P.powDefined x (-(n * k)) := by
    rw [hexp]
    filter_upwards [hN] with x h using (combine x _ n _ (hzero x h) h).1
  have hN2 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) := hN.mono fun x h => (powers K combine h).2.1
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (b + a * P.pow x n + c * P.pow x (2 * n)) k := by
    filter_upwards [hN, hQ] with x h₁ h₂
    exact K.int_defined _ k (right_ne_zero_of_mul (factor x h₁ ▸ K.ne_zero _ _ h₂))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  have hn := hN.self_of_nhds
  rw [hexp, (combine t _ n _ (hzero t hn) hn).2, K.pow_int, K.pow_int, K.pow_int, factor t hn,
    mul_zpow, ← zpow_mul, zpow_zero]
  ring

theorem rubi1233r47_holdsF_real : IntegrationRec118.rubi1233r47.HoldsF .real :=
  rubi1233r47_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rubi1233r47_holdsF_complex : IntegrationRec118.rubi1233r47.HoldsF .complex :=
  rubi1233r47_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

omit [CharZero 𝕜] in
/-- Release #3: the substitution `u = 1 / x`. -/
private theorem r1233c3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" Lp41Algebra.r1233c3.conditions Lp41Algebra.r1233c3.body
      Lp41Algebra.r1233c3.result Lp41Algebra.r1233c3.integrals
      Lp41Algebra.r1233c3.substs := by
  intro env hcs t hF
  simp [Lp41Algebra.r1233c3, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, ⟨N, hn⟩, -⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e1 (x : 𝕜) : P.pow x (-(N : 𝕜)) = x ^ (-N) := by exact_mod_cast K.pow_int x (-N)
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  have e3 (x : 𝕜) : P.pow x (-(2 * (N : 𝕜))) = x ^ (-(2 * N)) := by
    exact_mod_cast K.pow_int x (-(2 * N))
  simp only [e1, e2, e3, K.pow_int, K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hN, hD⟩, hN2, hQ⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hi : t⁻¹ ≠ 0 := inv_ne_zero ht
  have back (k : ℤ) : t⁻¹ ^ (-k) = t ^ k := by rw [inv_zpow, zpow_neg, inv_inv]
  have hD' : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined (d + e * x ^ (-N)) q := by
    have hc : ContinuousAt (fun x : 𝕜 => d + e * x ^ (-N)) t⁻¹ :=
      ((continuousAt_zpow₀ _ _ (Or.inl hi)).const_mul e).const_add d
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [back] using hD.self_of_nhds))
  have hQ' : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined (a + b * x ^ (-N) + c * x ^ (-(2 * N))) p := by
    have hc : ContinuousAt (fun x : 𝕜 => a + b * x ^ (-N) + c * x ^ (-(2 * N))) t⁻¹ :=
      (((continuousAt_zpow₀ _ _ (Or.inl hi)).const_mul b).const_add a).add
        ((continuousAt_zpow₀ _ _ (Or.inl hi)).const_mul c)
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [back] using hQ.self_of_nhds))
  have i1 := K.int_defined_nhds hi (-N)
  have i2 := K.int_defined_nhds hi (-(2 * N))
  push_cast at i1 i2
  have h0 : ∀ᶠ x in 𝓝 t, x ≠ 0 := eventually_ne_nhds ht
  have h1 : ∀ᶠ x in 𝓝 t⁻¹, ¬x ^ 2 = 0 :=
    (eventually_ne_nhds hi).mono fun x hx => pow_ne_zero 2 hx
  refine ⟨⟨h0.mono fun x hx => Or.inl hx, by tauto, h1.mono fun x hx => Or.inl hx⟩,
    fun Φ hΦ => ?_⟩
  simp only [back] at hΦ
  convert (hΦ.comp t (hasDerivAt_inv ht)).neg using 1
  · rfl
  field_simp

theorem r1233c3_holdsF_real : Lp41Algebra.r1233c3.HoldsF .real :=
  r1233c3_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1233c3_holdsF_complex : Lp41Algebra.r1233c3.HoldsF .complex :=
  r1233c3_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- Release #4: the substitution `u = 1 / x`. -/
private theorem r1233c4_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" Lp41Algebra.r1233c4.conditions Lp41Algebra.r1233c4.body
      Lp41Algebra.r1233c4.result Lp41Algebra.r1233c4.integrals
      Lp41Algebra.r1233c4.substs := by
  intro env hcs t hF
  simp [Lp41Algebra.r1233c4, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" = q, env
    "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, ⟨N, hn⟩, -⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e1 (x : 𝕜) : P.pow x (-(N : 𝕜)) = x ^ (-N) := by exact_mod_cast K.pow_int x (-N)
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  have e3 (x : 𝕜) : P.pow x (-(2 * (N : 𝕜))) = x ^ (-(2 * N)) := by
    exact_mod_cast K.pow_int x (-(2 * N))
  simp only [e1, e2, e3, K.pow_int, K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hN, hD⟩, hN2, hQ⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hi : t⁻¹ ≠ 0 := inv_ne_zero ht
  have back (k : ℤ) : t⁻¹ ^ (-k) = t ^ k := by rw [inv_zpow, zpow_neg, inv_inv]
  have hD' : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined (d + e * x ^ (-N)) q := by
    have hc : ContinuousAt (fun x : 𝕜 => d + e * x ^ (-N)) t⁻¹ :=
      ((continuousAt_zpow₀ _ _ (Or.inl hi)).const_mul e).const_add d
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [back] using hD.self_of_nhds))
  have hQ' : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined (a + c * x ^ (-(2 * N))) p := by
    have hc : ContinuousAt (fun x : 𝕜 => a + c * x ^ (-(2 * N))) t⁻¹ :=
      ((continuousAt_zpow₀ _ _ (Or.inl hi)).const_mul c).const_add a
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [back] using hQ.self_of_nhds))
  have i1 := K.int_defined_nhds hi (-N)
  have i2 := K.int_defined_nhds hi (-(2 * N))
  push_cast at i1 i2
  have h0 : ∀ᶠ x in 𝓝 t, x ≠ 0 := eventually_ne_nhds ht
  have h1 : ∀ᶠ x in 𝓝 t⁻¹, ¬x ^ 2 = 0 :=
    (eventually_ne_nhds hi).mono fun x hx => pow_ne_zero 2 hx
  refine ⟨⟨h0.mono fun x hx => Or.inl hx, by tauto, h1.mono fun x hx => Or.inl hx⟩,
    fun Φ hΦ => ?_⟩
  simp only [back] at hΦ
  convert (hΦ.comp t (hasDerivAt_inv ht)).neg using 1
  · rfl
  field_simp

theorem r1233c4_holdsF_real : Lp41Algebra.r1233c4.HoldsF .real :=
  r1233c4_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1233c4_holdsF_complex : Lp41Algebra.r1233c4.HoldsF .complex :=
  r1233c4_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- Release #64: `(d1 + e1 x^(n/2)) (d2 + e2 x^(n/2)) = d1 d2 + e1 e2 x^n`. -/
private theorem r1233c64_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (conjugate : ∀ d e f g m z : 𝕜, I.lt 0 d → I.lt 0 f → e * f + d * g = 0 →
      (¬∃ j : ℤ, m = j) → P.powDefined (d + e * z) m → P.powDefined (f + g * z) m →
      P.powDefined ((d + e * z) * (f + g * z)) m ∧
      P.pow ((d + e * z) * (f + g * z)) m = P.pow (d + e * z) m * P.pow (f + g * z) m) :
    AntiderivRecHoldsF I P "x" Lp50Algebra.r1233c64.conditions Lp50Algebra.r1233c64.body
      Lp50Algebra.r1233c64.result Lp50Algebra.r1233c64.integrals := by
  intro env hcs t hF
  simp [Lp50Algebra.r1233c64, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "e1" = e1, env "d2" = d2,
    env "e2" = e2, env "p" = p, env "q" = q, env "n" = n, env "n2" = n2, env "non2" = non2 at *
  obtain ⟨rfl, rfl, h0, hd1, hd2⟩ := hcs
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hY, hU⟩, -, hV⟩, ⟨hN, hN2⟩, hQ⟩ := hF
  have step (x : 𝕜) (hy : P.powDefined x (n * 2⁻¹)) (hu : P.powDefined
    (d1 + e1 * P.pow x (n * 2⁻¹)) q)
      (hv : P.powDefined (d2 + e2 * P.pow x (n * 2⁻¹)) q) :
      P.powDefined (d1 * d2 + e1 * e2 * P.pow x n) q ∧ P.pow (d1 * d2 + e1 * e2 * P.pow x n) q =
        P.pow (d1 + e1 * P.pow x (n * 2⁻¹)) q * P.pow (d2 + e2 * P.pow x (n * 2⁻¹)) q := by
    have h := (powers K combine hy).2.2.1
    rw [show 2 * (n * 2⁻¹) = n by field_simp] at h
    rw [h, show d1 * d2 + e1 * e2 * P.pow x (n * 2⁻¹) ^ 2 =
      (d1 + e1 * P.pow x (n * 2⁻¹)) * (d2 + e2 * P.pow x (n * 2⁻¹)) by
        linear_combination -P.pow x (n * 2⁻¹) * h0]
    by_cases hi : ∃ j : ℤ, q = j
    · obtain ⟨j, rfl⟩ := hi
      exact ⟨K.int_defined _ j (mul_ne_zero (K.ne_zero _ _ hu) (K.ne_zero _ _ hv)),
        by simp only [K.pow_int, mul_zpow]⟩
    · have hi' : ¬∃ j, I.toInt? q = some j := fun ⟨j, hj⟩ => hi ⟨j, (I.toInt?_eq _ _).1 hj⟩
      exact conjugate d1 e1 d2 e2 q _ (hd1.resolve_left hi') (hd2.resolve_left hi')
        (by linear_combination h0) hi hu hv
  have hW : ∀ᶠ x in 𝓝 t, P.powDefined (d1 * d2 + e1 * e2 * P.pow x n) q := by
    filter_upwards [hY, hU, hV] with x h₁ h₂ h₃ using (step x h₁ h₂ h₃).1
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  rw [(step t hY.self_of_nhds hU.self_of_nhds hV.self_of_nhds).2]

theorem r1233c64_holdsF_real : Lp50Algebra.r1233c64.HoldsF .real :=
  r1233c64_holdsF Interp.real PowerExt.real PowerCalc.real real_combine
    Section1_2_1_3.real_conjugate

theorem r1233c64_holdsF_complex : Lp50Algebra.r1233c64.HoldsF .complex :=
  r1233c64_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine
    Section1_2_1_3.complex_conjugate

end OSR.Rubi.Section1_2_3_3
