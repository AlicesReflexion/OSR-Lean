module

public import OSR.Rubi.Section1_2_1_3
public import OSR.IntegrationRec103
public import OSR.IntegrationRec105
public import OSR.IntegrationRec118

@[expose] public section

/-! # RUBI 4.17.3.0 §1.2.3.4: `(f x)^m (d + e x^n)^q (a + b x^n + c x^(2 n))^p`

Proofs under `fractional_powers/1` of rules whose v1 proofs cover integer exponents only. -/

namespace OSR.Rubi.Section1_2_3_4

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

private theorem hasDerivAt_trinomial (a b c : 𝕜) (N : ℤ) {t : 𝕜} (ht : t ≠ 0) :
    HasDerivAt (fun v => a + b * v ^ N + c * v ^ (2 * N))
      (b * (N * t ^ N / t) + c * (2 * N * (t ^ N) ^ 2 / t)) t := by
  convert (((hasDerivAt_zpow N t (Or.inl ht)).const_mul b).const_add a).add
    ((hasDerivAt_zpow (2 * N) t (Or.inl ht)).const_mul c) using 1
  rw [zpow_sub_one₀ ht, zpow_sub_one₀ ht, mul_comm 2 N, zpow_mul]
  push_cast
  simp only [zpow_ofNat, div_eq_mul_inv]
  ring

private theorem hasDerivAt_affineZpow (a b : 𝕜) (N : ℤ) {t : 𝕜} (ht : t ≠ 0) :
    HasDerivAt (fun v => a + b * v ^ N) (b * (N * t ^ N / t)) t := by
  simpa using hasDerivAt_trinomial a b 0 N ht

private theorem hasDerivAt_evenPower (a c : 𝕜) (N : ℤ) {t : 𝕜} (ht : t ≠ 0) :
    HasDerivAt (fun v => a + c * v ^ (2 * N)) (c * (2 * N * (t ^ N) ^ 2 / t)) t := by
  simpa using hasDerivAt_trinomial a 0 c N ht

/-- The powers of `x^n` that occur in the rules, from one defined power. -/
private theorem powers {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    {x n : 𝕜} (h : P.powDefined x n) :
    P.pow x n ≠ 0 ∧ P.powDefined x (2 * n) ∧ P.pow x (2 * n) = P.pow x n ^ 2 ∧
      P.pow x (-n) = (P.pow x n)⁻¹ ∧ P.pow x (-(2 * n)) = (P.pow x n ^ 2)⁻¹ := by
  have zero : P.pow x 0 = 1 := by simpa using K.pow_int x 0
  have h1 := (combine x n n (-1) h h).2
  have h2 := combine x n n 1 h h
  have h3 := (combine x n n (-2) h h).2
  have h4 := (combine x n n (-3) h h).2
  push_cast at h1 h2 h3 h4
  rw [show n + n * -1 = 0 by ring, zero] at h1
  rw [show n + n * 1 = 2 * n by ring] at h2
  rw [show n + n * -2 = -n by ring] at h3
  rw [show n + n * -3 = -(2 * n) by ring] at h4
  have h0 : P.pow x n ≠ 0 := left_ne_zero_of_mul (h1 ▸ one_ne_zero)
  refine ⟨h0, h2.1, by rw [h2.2, zpow_one, sq], ?_, ?_⟩
  · rw [h3, zpow_neg, zpow_ofNat]; field_simp
  · rw [h4, zpow_neg, zpow_ofNat]; field_simp

private theorem real_combine (u m n : ℝ) (k : ℤ) (hm : PowerExt.real.powDefined u m)
    (hn : PowerExt.real.powDefined u n) : PowerExt.real.powDefined u (m + n * k) ∧
    PowerExt.real.pow u (m + n * k) = PowerExt.real.pow u m * PowerExt.real.pow u n ^ k := by
  by_cases hu : 0 < u
  · exact ⟨Or.inl hu, (Real.rpow_add hu _ _).trans (by rw [Real.rpow_mul_intCast hu.le]; rfl)⟩
  obtain ⟨h0, i, rfl⟩ := hm.resolve_left hu
  obtain ⟨-, j, rfl⟩ := hn.resolve_left hu
  refine ⟨Or.inr ⟨h0, i + j * k, by push_cast; rfl⟩, ?_⟩
  rw [← Int.cast_mul, ← Int.cast_add]
  simp only [PowerCalc.real.pow_int]
  rw [zpow_add₀ h0, zpow_mul]

private theorem complex_combine (u m n : ℂ) (k : ℤ) (hm : PowerExt.complex.powDefined u m)
    (hn : PowerExt.complex.powDefined u n) : PowerExt.complex.powDefined u (m + n * k) ∧
    PowerExt.complex.pow u (m + n * k) =
      PowerExt.complex.pow u m * PowerExt.complex.pow u n ^ k := by
  refine ⟨?_, (Complex.cpow_add _ _ (PowerCalc.complex.ne_zero _ _ hm)).trans
    (by rw [mul_comm n, Complex.cpow_int_mul]; rfl)⟩
  by_cases hu : u ∈ Complex.slitPlane
  · exact Or.inl hu
  obtain ⟨h0, i, rfl⟩ := hm.resolve_left hu
  obtain ⟨-, j, rfl⟩ := hn.resolve_left hu
  exact Or.inr ⟨h0, i + j * k, by push_cast; rfl⟩

variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #39: raising the exponent of `f x` by `n`. -/
private theorem rubi1234r39Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1234r39Nondeg.conditions
      IntegrationNum1.rubi1234r39Nondeg.body
      IntegrationNum1.rubi1234r39Nondeg.result IntegrationNum1.rubi1234r39Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1234r39Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, -, hn, -, -, -, ⟨ha, -⟩, hm⟩ := hcs
  obtain ⟨N, hn⟩ := hn
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  simp only [e2, K.pow_int, K.pow_neg_one] at *
  obtain ⟨⟨hX, hN⟩, ⟨-, hN2⟩, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hfN := K.int_defined f N hf
  have hT0 : t ^ N ≠ 0 := zpow_ne_zero N ht
  have hF0 : f ^ N ≠ 0 := zpow_ne_zero N hf
  have hXr := hX.mono fun x hx => K.defined_add_int (1) hx
  have hXi := hX.mono fun x hx => K.defined_add_int (N) hx
  have hQi := hQ.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXr hXi hQi
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  have h := (((K.hasDerivAt_scale hXr.self_of_nhds).mul (K.hasDerivAt_comp'
    (f := fun v => a + b * v ^ N + c * v ^ (2 * N)) hQi.self_of_nhds
      (hasDerivAt_trinomial a b c N ht))).const_mul (d * (a * f * (m + 1))⁻¹)).add
    (hΦ.const_mul ((a * f ^ N * (m + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_eq (1) hX0 (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring), K.pow_eq N hX0
    (show m + (N : 𝕜) = m + (N : 𝕜) from rfl),
    K.pow_eq (1) hQ0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  have hTT : t ^ (2 * N) = (t ^ N) ^ 2 := by rw [mul_comm, zpow_mul]; exact zpow_ofNat _ 2
  generalize P.pow (f * t) m = U, P.pow (a + b * t ^ N + c * t ^ (2 * N)) p = W
  simp only [zpow_one, mul_zpow, hTT] at hQ0 ⊢
  generalize t ^ N = T, f ^ N = F at *
  generalize hq : a + b * T + c * T ^ 2 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi1234r39Nondeg_holdsF_real : IntegrationNum1.rubi1234r39Nondeg.HoldsF .real :=
  rubi1234r39Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1234r39Nondeg_holdsF_complex : IntegrationNum1.rubi1234r39Nondeg.HoldsF .complex :=
  rubi1234r39Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #40: raising the exponent of `f x` by `n`, `b = 0`. -/
private theorem rubi1234r40Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationRec103.rubi1234r40Nondeg.conditions
      IntegrationRec103.rubi1234r40Nondeg.body
      IntegrationRec103.rubi1234r40Nondeg.result IntegrationRec103.rubi1234r40Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationRec103.rubi1234r40Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, hn, -, -, -, ⟨⟨ha, -⟩, hm⟩, -, -, -⟩ := hcs
  obtain ⟨N, hn⟩ := hn
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  simp only [e2, K.pow_int, K.pow_neg_one] at *
  obtain ⟨⟨hX, hN⟩, hN2, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hfN := K.int_defined f N hf
  have hT0 : t ^ N ≠ 0 := zpow_ne_zero N ht
  have hF0 : f ^ N ≠ 0 := zpow_ne_zero N hf
  have hXr := hX.mono fun x hx => K.defined_add_int (1) hx
  have hXi := hX.mono fun x hx => K.defined_add_int (N) hx
  have hQi := hQ.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXr hXi hQi
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  have h := (((K.hasDerivAt_scale hXr.self_of_nhds).mul (K.hasDerivAt_comp'
    (f := fun v => a + c * v ^ (2 * N)) hQi.self_of_nhds
      (hasDerivAt_evenPower a c N ht))).const_mul (d * (a * f * (m + 1))⁻¹)).add
    (hΦ.const_mul ((a * f ^ N * (m + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_eq (1) hX0 (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring), K.pow_eq N hX0
    (show m + (N : 𝕜) = m + (N : 𝕜) from rfl),
    K.pow_eq (1) hQ0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  have hTT : t ^ (2 * N) = (t ^ N) ^ 2 := by rw [mul_comm, zpow_mul]; exact zpow_ofNat _ 2
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ (2 * N)) p = W
  simp only [zpow_one, mul_zpow, hTT] at hQ0 ⊢
  generalize t ^ N = T, f ^ N = F at *
  generalize hq : a + c * T ^ 2 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi1234r40Nondeg_holdsF_real : IntegrationRec103.rubi1234r40Nondeg.HoldsF .real :=
  rubi1234r40Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1234r40Nondeg_holdsF_complex : IntegrationRec103.rubi1234r40Nondeg.HoldsF .complex :=
  rubi1234r40Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #37: lowering the exponent of `f x` by `n`. -/
private theorem rubi1234r37Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1234r37Nondeg.conditions
      IntegrationNum1.rubi1234r37Nondeg.body
      IntegrationNum1.rubi1234r37Nondeg.result IntegrationNum1.rubi1234r37Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1234r37Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, -, hn, -, -, -, -, hc, hs⟩ := hcs
  obtain ⟨N, hn⟩ := hn
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  simp only [e2, K.pow_int, K.pow_neg_one] at *
  obtain ⟨⟨hX, hN⟩, ⟨-, hN2⟩, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hfN := K.int_defined f N hf
  have hT0 : t ^ N ≠ 0 := zpow_ne_zero N ht
  have hF0 : f ^ N ≠ 0 := zpow_ne_zero N hf
  have hXr := hX.mono fun x hx => K.defined_add_int (-N + 1) hx
  have hXi := hX.mono fun x hx => K.defined_add_int (-N) hx
  have hQi := hQ.mono fun x hx => K.defined_add_int (1) hx
  have hfM := K.int_defined f (N + -1) hf
  have hfp : P.pow f ((N : 𝕜) + -1) = f ^ N * f⁻¹ := by
    rw [← zpow_neg_one, ← zpow_add₀ hf]; exact_mod_cast K.pow_int f (N + -1)
  push_cast at hXr hXi hQi hfM
  simp only [← add_assoc] at hXr
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  simp only [hfp]
  have h := (((K.hasDerivAt_scale hXr.self_of_nhds).mul (K.hasDerivAt_comp'
    (f := fun v => a + b * v ^ N + c * v ^ (2 * N)) hQi.self_of_nhds
      (hasDerivAt_trinomial a b c N ht))).const_mul (e * (f ^ N * f⁻¹) *
      (c * (m + (N : 𝕜) * (2 * p + 1) + 1))⁻¹)).add
    (hΦ.const_mul (-(f ^ N * (c * (m + (N : 𝕜) * (2 * p + 1) + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_eq (-N + 1) hX0 (show m + -(N : 𝕜) + 1 = m + ((-N + 1 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (-N) hX0 (show m + -(N : 𝕜) = m + ((-N : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (1) hQ0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  have hTT : t ^ (2 * N) = (t ^ N) ^ 2 := by rw [mul_comm, zpow_mul]; exact zpow_ofNat _ 2
  generalize P.pow (f * t) m = U, P.pow (a + b * t ^ N + c * t ^ (2 * N)) p = W
  simp only [zpow_add₀ hX0, zpow_neg, zpow_one, mul_zpow, hTT] at hQ0 ⊢
  generalize t ^ N = T, f ^ N = F at *
  generalize hq : a + b * T + c * T ^ 2 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi1234r37Nondeg_holdsF_real : IntegrationNum1.rubi1234r37Nondeg.HoldsF .real :=
  rubi1234r37Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1234r37Nondeg_holdsF_complex : IntegrationNum1.rubi1234r37Nondeg.HoldsF .complex :=
  rubi1234r37Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #38: lowering the exponent of `f x` by `n`, `b = 0`. -/
private theorem rubi1234r38Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationRec103.rubi1234r38Nondeg.conditions
      IntegrationRec103.rubi1234r38Nondeg.body
      IntegrationRec103.rubi1234r38Nondeg.result IntegrationRec103.rubi1234r38Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationRec103.rubi1234r38Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, hn, -, -, -, -, hc, hs⟩ := hcs
  obtain ⟨N, hn⟩ := hn
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  simp only [e2, K.pow_int, K.pow_neg_one] at *
  obtain ⟨⟨hX, hN⟩, hN2, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hfN := K.int_defined f N hf
  have hT0 : t ^ N ≠ 0 := zpow_ne_zero N ht
  have hF0 : f ^ N ≠ 0 := zpow_ne_zero N hf
  have hXr := hX.mono fun x hx => K.defined_add_int (-N + 1) hx
  have hXi := hX.mono fun x hx => K.defined_add_int (-N) hx
  have hQi := hQ.mono fun x hx => K.defined_add_int (1) hx
  have hfM := K.int_defined f (N + -1) hf
  have hfp : P.pow f ((N : 𝕜) + -1) = f ^ N * f⁻¹ := by
    rw [← zpow_neg_one, ← zpow_add₀ hf]; exact_mod_cast K.pow_int f (N + -1)
  push_cast at hXr hXi hQi hfM
  simp only [← add_assoc] at hXr
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  simp only [hfp]
  have h := (((K.hasDerivAt_scale hXr.self_of_nhds).mul (K.hasDerivAt_comp'
    (f := fun v => a + c * v ^ (2 * N)) hQi.self_of_nhds
      (hasDerivAt_evenPower a c N ht))).const_mul (e * (f ^ N * f⁻¹) *
      (c * (m + (N : 𝕜) * (2 * p + 1) + 1))⁻¹)).add
    (hΦ.const_mul (-(f ^ N * (c * (m + (N : 𝕜) * (2 * p + 1) + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_eq (-N + 1) hX0 (show m + -(N : 𝕜) + 1 = m + ((-N + 1 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (-N) hX0 (show m + -(N : 𝕜) = m + ((-N : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (1) hQ0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  have hTT : t ^ (2 * N) = (t ^ N) ^ 2 := by rw [mul_comm, zpow_mul]; exact zpow_ofNat _ 2
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ (2 * N)) p = W
  simp only [zpow_add₀ hX0, zpow_neg, zpow_one, mul_zpow, hTT] at hQ0 ⊢
  generalize t ^ N = T, f ^ N = F at *
  generalize hq : a + c * T ^ 2 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi1234r38Nondeg_holdsF_real : IntegrationRec103.rubi1234r38Nondeg.HoldsF .real :=
  rubi1234r38Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1234r38Nondeg_holdsF_complex : IntegrationRec103.rubi1234r38Nondeg.HoldsF .complex :=
  rubi1234r38Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #34: raising the exponent of the trinomial and lowering that of `f x`, `b = 0`. -/
private theorem rubi1234r34Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationRec103.rubi1234r34Nondeg.conditions
      IntegrationRec103.rubi1234r34Nondeg.body
      IntegrationRec103.rubi1234r34Nondeg.result IntegrationRec103.rubi1234r34Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationRec103.rubi1234r34Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, hn, -, -, -, -, ⟨⟨ha, hc⟩, hN0⟩, hp⟩ := hcs
  obtain ⟨N, hn⟩ := hn
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  simp only [e2, K.pow_int, K.pow_neg_one] at *
  obtain ⟨⟨hX, hN⟩, hN2, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hfN := K.int_defined f N hf
  have hT0 : t ^ N ≠ 0 := zpow_ne_zero N ht
  have hF0 : f ^ N ≠ 0 := zpow_ne_zero N hf
  have hXr := hX.mono fun x hx => K.defined_add_int (-N + 1) hx
  have hXi := hX.mono fun x hx => K.defined_add_int (-N) hx
  have hQi := hQ.mono fun x hx => K.defined_add_int (1) hx
  have hfM := K.int_defined f (N + -1) hf
  have hfp : P.pow f ((N : 𝕜) + -1) = f ^ N * f⁻¹ := by
    rw [← zpow_neg_one, ← zpow_add₀ hf]; exact_mod_cast K.pow_int f (N + -1)
  push_cast at hXr hXi hQi hfM
  simp only [← add_assoc] at hXr
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  simp only [hfp]
  have h := ((((K.hasDerivAt_scale hXr.self_of_nhds).mul (K.hasDerivAt_comp'
    (f := fun v => a + c * v ^ (2 * N)) hQi.self_of_nhds (hasDerivAt_evenPower a c N ht))).mul
    (hasDerivAt_affineZpow (a * e) (-(c * d)) N ht)).const_mul
      ((f ^ N * f⁻¹) * (2 * a * c * N * (p + 1))⁻¹)).add
    (hΦ.const_mul (f ^ N * (2 * a * c * N * (p + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_eq (-N + 1) hX0 (show m + -(N : 𝕜) + 1 = m + ((-N + 1 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (-N) hX0 (show m + -(N : 𝕜) = m + ((-N : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (1) hQ0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  have hTT : t ^ (2 * N) = (t ^ N) ^ 2 := by rw [mul_comm, zpow_mul]; exact zpow_ofNat _ 2
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ (2 * N)) p = W
  simp only [zpow_add₀ hX0, zpow_neg, zpow_one, mul_zpow, hTT] at hQ0 ⊢
  generalize t ^ N = T, f ^ N = F at *
  generalize hq : a + c * T ^ 2 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi1234r34Nondeg_holdsF_real : IntegrationRec103.rubi1234r34Nondeg.HoldsF .real :=
  rubi1234r34Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1234r34Nondeg_holdsF_complex : IntegrationRec103.rubi1234r34Nondeg.HoldsF .complex :=
  rubi1234r34Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #31: lowering the exponent of the trinomial. -/
private theorem rubi1234r31Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1234r31Nondeg.conditions
      IntegrationNum1.rubi1234r31Nondeg.body
      IntegrationNum1.rubi1234r31Nondeg.result IntegrationNum1.rubi1234r31Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1234r31Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, -, hn, -, -, -, -, -, ⟨⟨hc, -⟩, hr⟩, hs⟩ := hcs
  obtain ⟨N, hn⟩ := hn
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  simp only [e2, K.pow_int, K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hX, hN⟩, ⟨-, hN2⟩, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hfN := K.int_defined f N hf
  have hT0 : t ^ N ≠ 0 := zpow_ne_zero N ht
  have hF0 : f ^ N ≠ 0 := zpow_ne_zero N hf
  have hXr := hX.mono fun x hx => K.defined_add_int (1) hx
  have hQi := hQ.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hXr hQi
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  have h := ((((K.hasDerivAt_scale hXr.self_of_nhds).mul (K.hasDerivAt_comp'
    (f := fun v => a + b * v ^ N + c * v ^ (2 * N)) hQ1 (hasDerivAt_trinomial a b c N ht))).mul
    (hasDerivAt_affineZpow (b * e * N * p + c * d * (m + (N : 𝕜) * (2 * p + 1) + 1))
      (c * e * (2 * (N : 𝕜) * p + m + 1)) N ht)).const_mul
      ((c * f * (2 * (N : 𝕜) * p + m + 1) * (m + (N : 𝕜) * (2 * p + 1) + 1))⁻¹)).add
    (hΦ.const_mul (N * p * (c * (2 * (N : 𝕜) * p + m + 1) * (m + (N : 𝕜) * (2 * p + 1) + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_eq (1) hX0 (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (-1) hQ0 (show p + -1 = p + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  have hTT : t ^ (2 * N) = (t ^ N) ^ 2 := by rw [mul_comm, zpow_mul]; exact zpow_ofNat _ 2
  generalize P.pow (f * t) m = U, P.pow (a + b * t ^ N + c * t ^ (2 * N)) p = W
  simp only [zpow_neg, zpow_one, hTT] at hQ0 ⊢
  generalize t ^ N = T, f ^ N = F at *
  generalize hq : a + b * T + c * T ^ 2 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi1234r31Nondeg_holdsF_real : IntegrationNum1.rubi1234r31Nondeg.HoldsF .real :=
  rubi1234r31Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1234r31Nondeg_holdsF_complex : IntegrationNum1.rubi1234r31Nondeg.HoldsF .complex :=
  rubi1234r31Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #32: lowering the exponent of the trinomial, `b = 0`. -/
private theorem rubi1234r32Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1234r32Nondeg.conditions
      IntegrationNum1.rubi1234r32Nondeg.body
      IntegrationNum1.rubi1234r32Nondeg.result IntegrationNum1.rubi1234r32Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1234r32Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, hn, -, -, -, -, -, ⟨⟨hc, -⟩, hr⟩, hs⟩ := hcs
  obtain ⟨N, hn⟩ := hn
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  simp only [e2, K.pow_int, K.pow_neg_one] at *
  obtain ⟨⟨hX, hN⟩, hN2, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hfN := K.int_defined f N hf
  have hT0 : t ^ N ≠ 0 := zpow_ne_zero N ht
  have hF0 : f ^ N ≠ 0 := zpow_ne_zero N hf
  have hXr := hX.mono fun x hx => K.defined_add_int (1) hx
  have hQi := hQ.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hXr hQi
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  have h := ((((K.hasDerivAt_scale hXr.self_of_nhds).mul (K.hasDerivAt_comp'
    (f := fun v => a + c * v ^ (2 * N)) hQ1 (hasDerivAt_evenPower a c N ht))).mul
    (hasDerivAt_affineZpow (c * d * (m + (N : 𝕜) * (2 * p + 1) + 1))
      (c * e * (2 * (N : 𝕜) * p + m + 1)) N ht)).const_mul
      ((c * f * (2 * (N : 𝕜) * p + m + 1) * (m + (N : 𝕜) * (2 * p + 1) + 1))⁻¹)).add
    (hΦ.const_mul (2 * a * N * p * ((2 * (N : 𝕜) * p + m + 1) * (m + (N : 𝕜) * (2 * p + 1) + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_eq (1) hX0 (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (-1) hQ0 (show p + -1 = p + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  have hTT : t ^ (2 * N) = (t ^ N) ^ 2 := by rw [mul_comm, zpow_mul]; exact zpow_ofNat _ 2
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ (2 * N)) p = W
  simp only [zpow_neg, zpow_one, hTT] at hQ0 ⊢
  generalize t ^ N = T, f ^ N = F at *
  generalize hq : a + c * T ^ 2 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi1234r32Nondeg_holdsF_real : IntegrationNum1.rubi1234r32Nondeg.HoldsF .real :=
  rubi1234r32Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1234r32Nondeg_holdsF_complex : IntegrationNum1.rubi1234r32Nondeg.HoldsF .complex :=
  rubi1234r32Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #35: raising the exponent of the trinomial. -/
private theorem rubi1234r35Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1234r35Nondeg.conditions
      IntegrationNum1.rubi1234r35Nondeg.body
      IntegrationNum1.rubi1234r35Nondeg.result IntegrationNum1.rubi1234r35Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1234r35Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, -, hn, -, -, -, ⟨⟨⟨ha, -⟩, hN0⟩, hp⟩, hr⟩ := hcs
  obtain ⟨N, hn⟩ := hn
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  simp only [e2, K.pow_int, K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hX, hN⟩, ⟨-, hN2⟩, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hfN := K.int_defined f N hf
  have hT0 : t ^ N ≠ 0 := zpow_ne_zero N ht
  have hF0 : f ^ N ≠ 0 := zpow_ne_zero N hf
  have hXr := hX.mono fun x hx => K.defined_add_int (1) hx
  have hQi := hQ.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXr hQi
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  have h := ((((K.hasDerivAt_scale hXr.self_of_nhds).mul (K.hasDerivAt_comp'
    (f := fun v => a + b * v ^ N + c * v ^ (2 * N)) hQi.self_of_nhds
      (hasDerivAt_trinomial a b c N ht))).mul
    (hasDerivAt_affineZpow (d * (b ^ 2 + -(2 * a * c)) + -(a * b * e)) ((b * d + -(2 * a * e)) * c)
      N ht)).const_mul (-(a * f * N * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹)).add
    (hΦ.const_mul ((a * N * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_eq (1) hX0 (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (1) hQ0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  have hTT : t ^ (2 * N) = (t ^ N) ^ 2 := by rw [mul_comm, zpow_mul]; exact zpow_ofNat _ 2
  generalize P.pow (f * t) m = U, P.pow (a + b * t ^ N + c * t ^ (2 * N)) p = W
  simp only [zpow_one, hTT] at hQ0 ⊢
  generalize t ^ N = T, f ^ N = F at *
  generalize hq : a + b * T + c * T ^ 2 = q at hQ0 ⊢
  generalize hs : b ^ 2 + -(4 * a * c) = s at hr ⊢
  field_simp
  rw [← hq, ← hs]
  ring

theorem rubi1234r35Nondeg_holdsF_real : IntegrationNum1.rubi1234r35Nondeg.HoldsF .real :=
  rubi1234r35Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1234r35Nondeg_holdsF_complex : IntegrationNum1.rubi1234r35Nondeg.HoldsF .complex :=
  rubi1234r35Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #36: raising the exponent of the trinomial, `b = 0`. -/
private theorem rubi1234r36Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1234r36Nondeg.conditions
      IntegrationNum1.rubi1234r36Nondeg.body
      IntegrationNum1.rubi1234r36Nondeg.result IntegrationNum1.rubi1234r36Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1234r36Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, hn, -, -, -, ⟨⟨ha, -⟩, hN0⟩, hp⟩ := hcs
  obtain ⟨N, hn⟩ := hn
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  simp only [e2, K.pow_int, K.pow_neg_one] at *
  obtain ⟨⟨hX, hN⟩, hN2, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hfN := K.int_defined f N hf
  have hT0 : t ^ N ≠ 0 := zpow_ne_zero N ht
  have hF0 : f ^ N ≠ 0 := zpow_ne_zero N hf
  have hXr := hX.mono fun x hx => K.defined_add_int (1) hx
  have hQi := hQ.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXr hQi
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  have h := ((((K.hasDerivAt_scale hXr.self_of_nhds).mul (K.hasDerivAt_comp'
    (f := fun v => a + c * v ^ (2 * N)) hQi.self_of_nhds (hasDerivAt_evenPower a c N ht))).mul
    (hasDerivAt_affineZpow (d) (e) N ht)).const_mul (-(2 * a * f * N * (p + 1))⁻¹)).add
    (hΦ.const_mul ((2 * a * N * (p + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_eq (1) hX0 (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (1) hQ0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  have hTT : t ^ (2 * N) = (t ^ N) ^ 2 := by rw [mul_comm, zpow_mul]; exact zpow_ofNat _ 2
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ (2 * N)) p = W
  simp only [zpow_one, hTT] at hQ0 ⊢
  generalize t ^ N = T, f ^ N = F at *
  generalize hq : a + c * T ^ 2 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi1234r36Nondeg_holdsF_real : IntegrationNum1.rubi1234r36Nondeg.HoldsF .real :=
  rubi1234r36Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1234r36Nondeg_holdsF_complex : IntegrationNum1.rubi1234r36Nondeg.HoldsF .complex :=
  rubi1234r36Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #61: one division step by `d + e x^n`. -/
private theorem rubi1234r61Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationRec105.rubi1234r61Nondeg.conditions
      IntegrationRec105.rubi1234r61Nondeg.body
      IntegrationRec105.rubi1234r61Nondeg.result IntegrationRec105.rubi1234r61Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationRec105.rubi1234r61Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, -, hn, -, -, -, hd2, -⟩ := hcs
  obtain ⟨N, hn⟩ := hn
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  simp only [e2, K.pow_int, K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hX, ⟨-, hN2⟩, hQ⟩, hN, hE⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hfN := K.int_defined f N hf
  have hT0 : t ^ N ≠ 0 := zpow_ne_zero N ht
  have hF0 : f ^ N ≠ 0 := zpow_ne_zero N hf
  have hEn := K.ne_of_closed_neg_one hE.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_int (2 * N) hx
  have hQi := hQ.mono fun x hx => K.defined_add_int (-1) hx
  have hfM := K.int_defined f (2 * N) hf
  have hG0 : f ^ (2 * N) ≠ 0 := zpow_ne_zero _ hf
  have hd : d ≠ 0 := fun h => hd2 (by simp [h])
  push_cast at hXi hQi hfM
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by simp_all, ?_⟩⟩
  convert (h1.const_mul ((d ^ 2)⁻¹)).add
    (h2.const_mul ((c * d ^ 2 + -(b * d * e) + a * e ^ 2) * (d ^ 2 * f ^ (2 * N))⁻¹)) using 1
  rw [K.pow_eq (2 * N) hX0 (show m + 2 * (N : 𝕜) = m + ((2 * N : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (-1) hQ0 (show p + -1 = p + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  have hTT : t ^ (2 * N) = (t ^ N) ^ 2 := by rw [mul_comm, zpow_mul]; exact zpow_ofNat _ 2
  have hFF : f ^ (2 * N) = (f ^ N) ^ 2 := by rw [mul_comm, zpow_mul]; exact zpow_ofNat _ 2
  generalize P.pow (f * t) m = U, P.pow (a + b * t ^ N + c * t ^ (2 * N)) p = W
  simp only [zpow_neg, zpow_one, mul_zpow, hTT, hFF] at hQ0 ⊢
  generalize t ^ N = T, f ^ N = F at *
  generalize hq : a + b * T + c * T ^ 2 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi1234r61Nondeg_holdsF_real : IntegrationRec105.rubi1234r61Nondeg.HoldsF .real :=
  rubi1234r61Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1234r61Nondeg_holdsF_complex : IntegrationRec105.rubi1234r61Nondeg.HoldsF .complex :=
  rubi1234r61Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #64: one division step by `d + e x^n`, `b = 0`. -/
private theorem rubi1234r64Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationRec105.rubi1234r64Nondeg.conditions
      IntegrationRec105.rubi1234r64Nondeg.body
      IntegrationRec105.rubi1234r64Nondeg.result IntegrationRec105.rubi1234r64Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationRec105.rubi1234r64Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, hn, -, -, -, ⟨hd, he⟩, -, -⟩ := hcs
  obtain ⟨N, hn⟩ := hn
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  simp only [e2, K.pow_int, K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hX, hN2, hQ⟩, hN, hE⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hfN := K.int_defined f N hf
  have hT0 : t ^ N ≠ 0 := zpow_ne_zero N ht
  have hF0 : f ^ N ≠ 0 := zpow_ne_zero N hf
  have hEn := K.ne_of_closed_neg_one hE.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_int (N) hx
  have hQi := hQ.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hXi hQi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by simp_all, ?_⟩⟩
  convert (h1.const_mul ((d * e)⁻¹)).add
    (h2.const_mul ((-(a * e ^ 2) + -(c * d ^ 2)) * (d * e * f ^ N)⁻¹)) using 1
  rw [K.pow_eq N hX0 (show m + (N : 𝕜) = m + (N : 𝕜) from rfl),
    K.pow_eq (-1) hQ0 (show p + -1 = p + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  have hTT : t ^ (2 * N) = (t ^ N) ^ 2 := by rw [mul_comm, zpow_mul]; exact zpow_ofNat _ 2
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ (2 * N)) p = W
  simp only [zpow_neg, zpow_one, mul_zpow, hTT] at hQ0 ⊢
  generalize t ^ N = T, f ^ N = F at *
  generalize hq : a + c * T ^ 2 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi1234r64Nondeg_holdsF_real : IntegrationRec105.rubi1234r64Nondeg.HoldsF .real :=
  rubi1234r64Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1234r64Nondeg_holdsF_complex : IntegrationRec105.rubi1234r64Nondeg.HoldsF .complex :=
  rubi1234r64Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #18: the trinomial factors as `(d + e x^n) (a / d + c x^n / e)`. -/
private theorem rubi1234r18Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1234r18Nondeg.conditions
      IntegrationNum1.rubi1234r18Nondeg.body
      IntegrationNum1.rubi1234r18Nondeg.result IntegrationNum1.rubi1234r18Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1234r18Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p, env "q" = q, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, h0, ⟨k, hk⟩, hd, he⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hX, hN, hD⟩, hN2, hQ⟩ := hF
  have factor (x : 𝕜) (h : P.powDefined x n) : a + c * P.pow x (2 * n) =
      (d + e * P.pow x n) * (a * d⁻¹ + c * e⁻¹ * P.pow x n) := by
    rw [(powers K combine h).2.2.1]
    field_simp
    linear_combination -P.pow x n * h0
  have hDk := hD.mono fun x hx => K.defined_add_int k hx
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (a * d⁻¹ + c * e⁻¹ * P.pow x n) k := by
    filter_upwards [hN, hQ] with x h₁ h₂
    exact K.int_defined _ k (right_ne_zero_of_mul (factor x h₁ ▸ K.ne_zero _ _ h₂))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  rw [K.pow_add_int _ _ _ (K.ne_zero _ _ hD.self_of_nhds), K.pow_int, K.pow_int,
    factor t hN.self_of_nhds, mul_zpow]
  ring

theorem rubi1234r18Nondeg_holdsF_real : IntegrationNum1.rubi1234r18Nondeg.HoldsF .real :=
  rubi1234r18Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rubi1234r18Nondeg_holdsF_complex : IntegrationNum1.rubi1234r18Nondeg.HoldsF .complex :=
  rubi1234r18Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

omit [CharZero 𝕜] in
/-- #92: `a + b x^(-n) + c x^(-2 n) = x^(-2 n) (c + b x^n + a x^(2 n))`. -/
private theorem rubi1234r92_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" IntegrationRec118.rubi1234r92.conditions
      IntegrationRec118.rubi1234r92.body
      IntegrationRec118.rubi1234r92.result IntegrationRec118.rubi1234r92.integrals := by
  intro env hcs t hF
  simp [IntegrationRec118.rubi1234r92, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q, env "n" = n, env "mn" = mn, env "mn2" = mn2 at *
  obtain ⟨rfl, rfl, k, hk⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hX, hN, hD⟩, hM, hQ⟩ := hF
  have factor (x : 𝕜) (h : P.powDefined x n) : a + b * P.pow x (-n) + c * P.pow x (2 * -n) =
      P.pow x n ^ (-2 : ℤ) * (c + b * P.pow x n + a * P.pow x (2 * n)) := by
    obtain ⟨y0, -, h2, h1, h3⟩ := powers K combine h
    simp only [mul_neg, h1, h2, h3, zpow_neg, zpow_ofNat]
    field_simp
    ring
  have hexp : m + -(2 * n * k) = m + n * ((-2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hXk : ∀ᶠ x in 𝓝 t, P.powDefined x (m + -(2 * n * k)) := by
    rw [hexp]
    filter_upwards [hX, hN] with x h₁ h₂ using (combine x m n _ h₁ h₂).1
  have hN2 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) := hN.mono fun x h => (powers K combine h).2.1
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (c + b * P.pow x n + a * P.pow x (2 * n)) k := by
    filter_upwards [hN, hQ] with x h₁ h₂
    exact K.int_defined _ k (right_ne_zero_of_mul (factor x h₁ ▸ K.ne_zero _ _ h₂))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  have hn := hN.self_of_nhds
  rw [hexp, (combine t m n _ hX.self_of_nhds hn).2, K.pow_int, K.pow_int, factor t hn, mul_zpow,
    ← zpow_mul]
  ring

theorem rubi1234r92_holdsF_real : IntegrationRec118.rubi1234r92.HoldsF .real :=
  rubi1234r92_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rubi1234r92_holdsF_complex : IntegrationRec118.rubi1234r92.HoldsF .complex :=
  rubi1234r92_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

omit [CharZero 𝕜] in
/-- #93: `a + c x^(-2 n) = x^(-2 n) (c + a x^(2 n))`. -/
private theorem rubi1234r93_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" IntegrationRec118.rubi1234r93.conditions
      IntegrationRec118.rubi1234r93.body
      IntegrationRec118.rubi1234r93.result IntegrationRec118.rubi1234r93.integrals := by
  intro env hcs t hF
  simp [IntegrationRec118.rubi1234r93, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p, env
    "q" = q, env "n" = n, env "mn2" = mn2 at *
  obtain ⟨rfl, k, hk⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hX, hN, hD⟩, hM, hQ⟩ := hF
  have factor (x : 𝕜) (h : P.powDefined x n) : a + c * P.pow x (-(2 * n)) =
      P.pow x n ^ (-2 : ℤ) * (c + a * P.pow x (2 * n)) := by
    obtain ⟨y0, -, h2, h1, h3⟩ := powers K combine h
    simp only [h2, h3, zpow_neg, zpow_ofNat]
    field_simp
    ring
  have hexp : m + -(2 * n * k) = m + n * ((-2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hXk : ∀ᶠ x in 𝓝 t, P.powDefined x (m + -(2 * n * k)) := by
    rw [hexp]
    filter_upwards [hX, hN] with x h₁ h₂ using (combine x m n _ h₁ h₂).1
  have hN2 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) := hN.mono fun x h => (powers K combine h).2.1
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (c + a * P.pow x (2 * n)) k := by
    filter_upwards [hN, hQ] with x h₁ h₂
    exact K.int_defined _ k (right_ne_zero_of_mul (factor x h₁ ▸ K.ne_zero _ _ h₂))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  have hn := hN.self_of_nhds
  rw [hexp, (combine t m n _ hX.self_of_nhds hn).2, K.pow_int, K.pow_int, factor t hn, mul_zpow,
    ← zpow_mul]
  ring

theorem rubi1234r93_holdsF_real : IntegrationRec118.rubi1234r93.HoldsF .real :=
  rubi1234r93_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rubi1234r93_holdsF_complex : IntegrationRec118.rubi1234r93.HoldsF .complex :=
  rubi1234r93_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

omit [CharZero 𝕜] in
/-- #100: `a + b x^(-n) + c x^n = x^(-n) (b + a x^n + c x^(2 n))`. -/
private theorem rubi1234r100_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" IntegrationRec118.rubi1234r100.conditions
      IntegrationRec118.rubi1234r100.body
      IntegrationRec118.rubi1234r100.result IntegrationRec118.rubi1234r100.integrals := by
  intro env hcs t hF
  simp [IntegrationRec118.rubi1234r100, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q, env "n" = n, env "mn" = mn at *
  obtain ⟨rfl, k, hk⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hX, hN, hD⟩, hM, hQ⟩ := hF
  have factor (x : 𝕜) (h : P.powDefined x n) : a + b * P.pow x (-n) + c * P.pow x n =
      P.pow x n ^ (-1 : ℤ) * (b + a * P.pow x n + c * P.pow x (2 * n)) := by
    obtain ⟨y0, -, h2, h1, h3⟩ := powers K combine h
    simp only [h1, h2, zpow_neg, zpow_ofNat]
    field_simp
    ring
  have hexp : m + -(n * k) = m + n * ((-1 * k : ℤ) : 𝕜) := by push_cast; ring
  have hXk : ∀ᶠ x in 𝓝 t, P.powDefined x (m + -(n * k)) := by
    rw [hexp]
    filter_upwards [hX, hN] with x h₁ h₂ using (combine x m n _ h₁ h₂).1
  have hN2 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) := hN.mono fun x h => (powers K combine h).2.1
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (b + a * P.pow x n + c * P.pow x (2 * n)) k := by
    filter_upwards [hN, hQ] with x h₁ h₂
    exact K.int_defined _ k (right_ne_zero_of_mul (factor x h₁ ▸ K.ne_zero _ _ h₂))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  have hn := hN.self_of_nhds
  rw [hexp, (combine t m n _ hX.self_of_nhds hn).2, K.pow_int, K.pow_int, factor t hn, mul_zpow,
    ← zpow_mul]
  ring

theorem rubi1234r100_holdsF_real : IntegrationRec118.rubi1234r100.HoldsF .real :=
  rubi1234r100_holdsF Interp.real PowerExt.real PowerCalc.real real_combine

theorem rubi1234r100_holdsF_complex : IntegrationRec118.rubi1234r100.HoldsF .complex :=
  rubi1234r100_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine

omit [CharZero 𝕜] in
/-- Release #75: the substitution `u = 1 / x`. -/
private theorem r1234c75_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" Lp41Algebra.r1234c75.conditions Lp41Algebra.r1234c75.body
      Lp41Algebra.r1234c75.result Lp41Algebra.r1234c75.integrals
      Lp41Algebra.r1234c75.substs := by
  intro env hcs t hF
  simp [Lp41Algebra.r1234c75, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, -, ⟨N, hn⟩, -, ⟨M, hm⟩⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hn
  obtain rfl := (I.toInt?_eq _ _).1 hm
  have e1 (x : 𝕜) : P.pow x (-(N : 𝕜)) = x ^ (-N) := by exact_mod_cast K.pow_int x (-N)
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  have e3 (x : 𝕜) : P.pow x (-(2 * (N : 𝕜))) = x ^ (-(2 * N)) := by
    exact_mod_cast K.pow_int x (-(2 * N))
  have e4 (x : 𝕜) : P.pow x ((M : 𝕜) + 2) = x ^ (M + 2) := by exact_mod_cast K.pow_int x (M + 2)
  simp only [e1, e2, e3, e4, K.pow_int, K.pow_neg_one] at *
  obtain ⟨⟨hX, hN, hD⟩, hN2, hQ⟩ := hF
  have ht := K.ne_zero _ _ hX.self_of_nhds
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
  have i3 := K.int_defined_nhds hi (M + 2)
  push_cast at i1 i2 i3
  have h0 : ∀ᶠ x in 𝓝 t, x ≠ 0 := eventually_ne_nhds ht
  have h1 : ∀ᶠ x in 𝓝 t⁻¹, ¬x ^ (M + 2) = 0 :=
    (eventually_ne_nhds hi).mono fun x hx => zpow_ne_zero _ hx
  refine ⟨⟨h0.mono fun x hx => Or.inl hx, by tauto, i3, h1.mono fun x hx => Or.inl hx⟩,
    fun Φ hΦ => ?_⟩
  simp only [back] at hΦ
  convert (hΦ.comp t (hasDerivAt_inv ht)).neg using 1
  · rfl
  rw [inv_zpow, inv_inv, zpow_add₀ ht, zpow_ofNat]
  field_simp

theorem r1234c75_holdsF_real : Lp41Algebra.r1234c75.HoldsF .real :=
  r1234c75_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1234c75_holdsF_complex : Lp41Algebra.r1234c75.HoldsF .complex :=
  r1234c75_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- Release #76: the substitution `u = 1 / x`. -/
private theorem r1234c76_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" Lp41Algebra.r1234c76.conditions Lp41Algebra.r1234c76.body
      Lp41Algebra.r1234c76.result Lp41Algebra.r1234c76.integrals
      Lp41Algebra.r1234c76.substs := by
  intro env hcs t hF
  simp [Lp41Algebra.r1234c76, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p, env
    "q" = q, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, ⟨N, hn⟩, -, ⟨M, hm⟩⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hn
  obtain rfl := (I.toInt?_eq _ _).1 hm
  have e1 (x : 𝕜) : P.pow x (-(N : 𝕜)) = x ^ (-N) := by exact_mod_cast K.pow_int x (-N)
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  have e3 (x : 𝕜) : P.pow x (-(2 * (N : 𝕜))) = x ^ (-(2 * N)) := by
    exact_mod_cast K.pow_int x (-(2 * N))
  have e4 (x : 𝕜) : P.pow x ((M : 𝕜) + 2) = x ^ (M + 2) := by exact_mod_cast K.pow_int x (M + 2)
  simp only [e1, e2, e3, e4, K.pow_int, K.pow_neg_one] at *
  obtain ⟨⟨hX, hN, hD⟩, hN2, hQ⟩ := hF
  have ht := K.ne_zero _ _ hX.self_of_nhds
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
  have i3 := K.int_defined_nhds hi (M + 2)
  push_cast at i1 i2 i3
  have h0 : ∀ᶠ x in 𝓝 t, x ≠ 0 := eventually_ne_nhds ht
  have h1 : ∀ᶠ x in 𝓝 t⁻¹, ¬x ^ (M + 2) = 0 :=
    (eventually_ne_nhds hi).mono fun x hx => zpow_ne_zero _ hx
  refine ⟨⟨h0.mono fun x hx => Or.inl hx, by tauto, i3, h1.mono fun x hx => Or.inl hx⟩,
    fun Φ hΦ => ?_⟩
  simp only [back] at hΦ
  convert (hΦ.comp t (hasDerivAt_inv ht)).neg using 1
  · rfl
  rw [inv_zpow, inv_inv, zpow_add₀ ht, zpow_ofNat]
  field_simp

theorem r1234c76_holdsF_real : Lp41Algebra.r1234c76.HoldsF .real :=
  r1234c76_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1234c76_holdsF_complex : Lp41Algebra.r1234c76.HoldsF .complex :=
  r1234c76_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- Release #115: `(d1 + e1 x^(n/2)) (d2 + e2 x^(n/2)) = d1 d2 + e1 e2 x^n`. -/
private theorem r1234c115_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (conjugate : ∀ d e f g m z : 𝕜, I.lt 0 d → I.lt 0 f → e * f + d * g = 0 →
      (¬∃ j : ℤ, m = j) → P.powDefined (d + e * z) m → P.powDefined (f + g * z) m →
      P.powDefined ((d + e * z) * (f + g * z)) m ∧
      P.pow ((d + e * z) * (f + g * z)) m = P.pow (d + e * z) m * P.pow (f + g * z) m) :
    AntiderivRecHoldsF I P "x" Lp50Algebra.r1234c115.conditions Lp50Algebra.r1234c115.body
      Lp50Algebra.r1234c115.result Lp50Algebra.r1234c115.integrals := by
  intro env hcs t hF
  simp [Lp50Algebra.r1234c115, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "e1" = e1, env "d2" = d2,
    env "e2" = e2, env "f" = f, env "m" = m, env "p" = p, env "q" = q, env "n" = n, env "n2" = n2,
    env "non2" = non2 at *
  obtain ⟨rfl, rfl, h0, hd1, hd2⟩ := hcs
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hX, hY, hU⟩, -, hV⟩, ⟨hN, hN2⟩, hQ⟩ := hF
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
  ring

theorem r1234c115_holdsF_real : Lp50Algebra.r1234c115.HoldsF .real :=
  r1234c115_holdsF Interp.real PowerExt.real PowerCalc.real real_combine
    Section1_2_1_3.real_conjugate

theorem r1234c115_holdsF_complex : Lp50Algebra.r1234c115.HoldsF .complex :=
  r1234c115_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_combine
    Section1_2_1_3.complex_conjugate

end OSR.Rubi.Section1_2_3_4
