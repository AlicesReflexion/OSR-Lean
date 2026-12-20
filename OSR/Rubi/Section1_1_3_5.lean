module

public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.BinomialMerge
public import OSR.Handoff.BinomialTransfer
public import OSR.Handoff.Lp40Algebra
public import OSR.IntegrationNum1.BinomialProducts

@[expose] public section

/-! # RUBI 4.17.3.0 §1.1.3.5: `(a + b x^n)^p (c + d x^n)^q (e + f x^n)^r`

Proofs under `fractional_powers/1` of rules whose v1 proofs cover integer exponents only, and a
counterexample to #31 with proportional factors. -/

namespace OSR.Rubi.Section1_1_3_5

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

attribute [local simp] AffineTransfer.ratio AffineTransfer.offset AffineTransfer.combine
  AffineTransfer.increment BinomialSplit.monomial BinomialSplit.factor BinomialSplit.triple
  BinomialSplit.rest BinomialTransfer.pair BinomialTransfer.body BinomialTransfer.parts
  BinomialMerge.multiplier BinomialMerge.merged BinomialMerge.remaining BinomialMerge.scalar

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

private theorem real_root (u : ℝ) (hu : Interp.real.rootDefined u 2)
    (h0 : Interp.real.root u 2 ≠ 0) : Interp.real.root u 2 ^ 2 = u ∧
    HasDerivAt (fun w => Interp.real.root w 2) (1 / (2 * Interp.real.root u 2)) u := by
  simp only [Interp.real] at hu h0 ⊢
  exact ⟨Real.sq_sqrt hu.2, Real.hasDerivAt_sqrt fun h => h0 (by simp [h])⟩

private theorem complex_root (u : ℂ) (hu : Interp.complex.rootDefined u 2)
    (h0 : Interp.complex.root u 2 ≠ 0) : Interp.complex.root u 2 ^ 2 = u ∧
    HasDerivAt (fun w => Interp.complex.root w 2) (1 / (2 * Interp.complex.root u 2)) u := by
  simp only [Interp.complex] at hu h0 ⊢
  have hs : u ∈ Complex.slitPlane := hu.2.resolve_right fun h => h0 (by simp [h, FnC.sqrt])
  exact ⟨Complex.cpow_ofNat_inv_pow _ 2,
    (SymDeriv.FnC.hasStrictDerivAt_sqrt_comp (hasStrictDerivAt_id u) hs).hasDerivAt⟩

omit [CharZero 𝕜] in
/-- #24: one division step in both `c + d x^2` and `e + f x^2`. -/
private theorem rubi1135r24Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1135r24Nondeg.conditions
      IntegrationNum1.rubi1135r24Nondeg.body
      IntegrationNum1.rubi1135r24Nondeg.result IntegrationNum1.rubi1135r24Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1135r24Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "q" = q, env "r" = r at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, hD⟩ := hcs
  have hr : b * c + -(a * d) ≠ 0 := fun h => hD (by simp [h])
  obtain ⟨⟨hC, hE⟩, hA⟩ := hF
  have hA0 := K.ne_of_closed_neg_one hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hCi := hC.mono fun x hx => K.defined_add_int (2) hx
  push_cast at hCi
  have hEi := hE.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hEi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (b * (b * e + -(a * f)) * ((b * c + -(a * d)) ^ 2)⁻¹)).add
    (h2.const_mul (-((b * c + -(a * d)) ^ 2)⁻¹)) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq (2) hC0 (show q + 2 = q + ((2 : ℤ) : 𝕜) by push_cast; ring), K.pow_eq (-1) hE0
    (show r + -1 = r + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (c + d * t ^ 2) q = U, P.pow (e + f * t ^ 2) r = V
  simp only [zpow_neg, zpow_ofNat]
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  generalize hzC : c + d * t ^ 2 = Cz at hC0 ⊢
  generalize hzE : e + f * t ^ 2 = Ez at hE0 ⊢
  generalize hs : b * c + -(a * d) = s at hr ⊢
  field_simp
  rw [← hzA, ← hzC, ← hzE]
  rw [← hs]
  ring

theorem rubi1135r24Nondeg_holdsF_real : IntegrationNum1.rubi1135r24Nondeg.HoldsF .real :=
  rubi1135r24Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1135r24Nondeg_holdsF_complex : IntegrationNum1.rubi1135r24Nondeg.HoldsF .complex :=
  rubi1135r24Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #25: one division step, lowering the exponent of `c + d x^2`. -/
private theorem rubi1135r25Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1135r25Nondeg.conditions
      IntegrationNum1.rubi1135r25Nondeg.body
      IntegrationNum1.rubi1135r25Nondeg.result IntegrationNum1.rubi1135r25Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1135r25Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "q" = q, env "r" = r at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hb⟩ := hcs
  obtain ⟨⟨hC, hE⟩, hA⟩ := hF
  have hA0 := K.ne_of_closed_neg_one hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hCi := hC.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (d * b⁻¹)).add (h2.const_mul ((b * c + -(a * d)) * b⁻¹)) using 1
  rw [K.pow_eq (-1) hC0 (show q + -1 = q + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (c + d * t ^ 2) q = U, P.pow (e + f * t ^ 2) r = V
  simp only [zpow_neg, zpow_ofNat]
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  generalize hzC : c + d * t ^ 2 = Cz at hC0 ⊢
  field_simp
  rw [← hzA, ← hzC]
  ring

theorem rubi1135r25Nondeg_holdsF_real : IntegrationNum1.rubi1135r25Nondeg.HoldsF .real :=
  rubi1135r25Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1135r25Nondeg_holdsF_complex : IntegrationNum1.rubi1135r25Nondeg.HoldsF .complex :=
  rubi1135r25Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #26: two division steps, raising the exponent of `c + d x^2`. -/
private theorem rubi1135r26Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1135r26Nondeg.conditions
      IntegrationNum1.rubi1135r26Nondeg.body
      IntegrationNum1.rubi1135r26Nondeg.result IntegrationNum1.rubi1135r26Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1135r26Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "q" = q, env "r" = r at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hD⟩ := hcs
  have hr : b * c + -(a * d) ≠ 0 := fun h => hD (by simp [h])
  obtain ⟨⟨hC, hE⟩, hA⟩ := hF
  have hA0 := K.ne_of_closed_neg_one hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hCi := hC.mono fun x hx => K.defined_add_int (2) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (b ^ 2 * ((b * c + -(a * d)) ^ 2)⁻¹)).add
    (h2.const_mul (-(d * ((b * c + -(a * d)) ^ 2)⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq (2) hC0 (show q + 2 = q + ((2 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (c + d * t ^ 2) q = U, P.pow (e + f * t ^ 2) r = V
  simp only [zpow_ofNat]
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  generalize hzC : c + d * t ^ 2 = Cz at hC0 ⊢
  generalize hs : b * c + -(a * d) = s at hr ⊢
  field_simp
  rw [← hzA, ← hzC]
  rw [← hs]
  ring

theorem rubi1135r26Nondeg_holdsF_real : IntegrationNum1.rubi1135r26Nondeg.HoldsF .real :=
  rubi1135r26Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1135r26Nondeg_holdsF_complex : IntegrationNum1.rubi1135r26Nondeg.HoldsF .complex :=
  rubi1135r26Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #27: one division step, raising the exponent of `c + d x^2`. -/
private theorem rubi1135r27Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1135r27Nondeg.conditions
      IntegrationNum1.rubi1135r27Nondeg.body
      IntegrationNum1.rubi1135r27Nondeg.result IntegrationNum1.rubi1135r27Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1135r27Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "q" = q, env "r" = r at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hr⟩ := hcs
  obtain ⟨⟨hC, hE⟩, hA⟩ := hF
  have hA0 := K.ne_of_closed_neg_one hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (-(d * (b * c + -(a * d))⁻¹))).add
    (h2.const_mul (b * (b * c + -(a * d))⁻¹)) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq (1) hC0 (show q + 1 = q + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (c + d * t ^ 2) q = U, P.pow (e + f * t ^ 2) r = V
  simp only [zpow_ofNat]
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  generalize hzC : c + d * t ^ 2 = Cz at hC0 ⊢
  generalize hs : b * c + -(a * d) = s at hr ⊢
  field_simp
  rw [← hzA, ← hzC]
  rw [← hs]
  ring

theorem rubi1135r27Nondeg_holdsF_real : IntegrationNum1.rubi1135r27Nondeg.HoldsF .real :=
  rubi1135r27Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1135r27Nondeg_holdsF_complex : IntegrationNum1.rubi1135r27Nondeg.HoldsF .complex :=
  rubi1135r27Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #12: partial fractions in `x^2`. -/
private theorem rubi1135r12Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1135r12Nondeg.conditions
      IntegrationNum1.rubi1135r12Nondeg.body
      IntegrationNum1.rubi1135r12Nondeg.result IntegrationNum1.rubi1135r12Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1135r12Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hR, hD⟩ := hF
  have hz : ∀ᶠ x in 𝓝 t, (a + b * x ^ 2 ≠ 0 ∧ c + d * x ^ 2 ≠ 0) ∧ I.root (e + f * x ^ 2) 2 ≠ 0 :=
    hD.mono fun x h => h.elim id fun h => by simpa using K.ne_zero _ _ h
  obtain ⟨⟨hA0, hC0⟩, hR0⟩ := hz.self_of_nhds
  refine ⟨⟨⟨hR, hz.mono fun x h => Or.inl (And.intro h.1.1 h.2)⟩, hR, hz.mono fun x h => Or.inl
    (And.intro h.1.2 h.2)⟩,
    fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (b * (b * c + -(a * d))⁻¹)).add
    (h2.const_mul (-(d * (b * c + -(a * d))⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  generalize I.root (e + f * t ^ 2) 2 = R at hR0 ⊢
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  generalize hzC : c + d * t ^ 2 = Cz at hC0 ⊢
  generalize hs : b * c + -(a * d) = s at hcs ⊢
  field_simp
  rw [← hzA, ← hzC]
  rw [← hs]
  ring

theorem rubi1135r12Nondeg_holdsF_real : IntegrationNum1.rubi1135r12Nondeg.HoldsF .real :=
  rubi1135r12Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1135r12Nondeg_holdsF_complex : IntegrationNum1.rubi1135r12Nondeg.HoldsF .complex :=
  rubi1135r12Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #13: partial fractions in `x^2`, `a = 0`. -/
private theorem rubi1135r13Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1135r13Nondeg.conditions
      IntegrationNum1.rubi1135r13Nondeg.body
      IntegrationNum1.rubi1135r13Nondeg.result IntegrationNum1.rubi1135r13Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1135r13Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hc⟩ := hcs
  obtain ⟨hR, hD⟩ := hF
  have hz : ∀ᶠ x in 𝓝 t, (x ^ 2 ≠ 0 ∧ c + d * x ^ 2 ≠ 0) ∧ I.root (e + f * x ^ 2) 2 ≠ 0 :=
    hD.mono fun x h => h.elim id fun h =>
      let h' := mul_ne_zero_iff.1 (K.ne_zero _ _ h)
      ⟨mul_ne_zero_iff.1 h'.1, h'.2⟩
  obtain ⟨⟨hA0, hC0⟩, hR0⟩ := hz.self_of_nhds
  refine ⟨⟨⟨hR, hz.mono fun x h => Or.inl (And.intro h.1.1 h.2)⟩, hR, hz.mono fun x h => Or.inl
    (And.intro h.1.2 h.2)⟩,
    fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (c⁻¹)).add (h2.const_mul (-(d * c⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  generalize I.root (e + f * t ^ 2) 2 = R at hR0 ⊢
  generalize t ^ 2 = T at *
  generalize hzC : c + d * T = Cz at hC0 ⊢
  field_simp
  rw [← hzC]
  ring

theorem rubi1135r13Nondeg_holdsF_real : IntegrationNum1.rubi1135r13Nondeg.HoldsF .real :=
  rubi1135r13Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1135r13Nondeg_holdsF_complex : IntegrationNum1.rubi1135r13Nondeg.HoldsF .complex :=
  rubi1135r13Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #3: `e + f x^n = f / b (a + b x^n) + (e - a f / b)`. -/
private theorem rubi1135r3Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1135r3Nondeg.conditions
      IntegrationNum1.rubi1135r3Nondeg.body
      IntegrationNum1.rubi1135r3Nondeg.result IntegrationNum1.rubi1135r3Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1135r3Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hN, ⟨-, hR⟩, hD⟩ := hF
  have hz : ∀ᶠ x in 𝓝 t, a + b * P.pow x n ≠ 0 ∧ I.root (c + d * P.pow x n) 2 ≠ 0 :=
    hD.mono fun x h => h.elim id fun h => by simpa using K.ne_zero _ _ h
  obtain ⟨hA0, hR0⟩ := hz.self_of_nhds
  refine ⟨⟨⟨⟨hN, hR⟩, hz.mono fun x h => Or.inl h.2⟩, ⟨hN, hR⟩, hD⟩, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (f * b⁻¹)).add (h2.const_mul ((b * e + -(a * f)) * b⁻¹)) using 1
  generalize I.root (c + d * P.pow t n) 2 = R at hR0 ⊢
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  field_simp
  rw [← hzA]
  ring

theorem rubi1135r3Nondeg_holdsF_real : IntegrationNum1.rubi1135r3Nondeg.HoldsF .real :=
  rubi1135r3Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1135r3Nondeg_holdsF_complex : IntegrationNum1.rubi1135r3Nondeg.HoldsF .complex :=
  rubi1135r3Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #6: raising the exponent of `a + b x^n`. -/
private theorem rubi1135r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1135r6Nondeg.conditions
      IntegrationNum1.rubi1135r6Nondeg.body
      IntegrationNum1.rubi1135r6Nondeg.result IntegrationNum1.rubi1135r6Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1135r6Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, -, ⟨⟨ha, hb⟩, hn0⟩, hp⟩ := hcs
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := ((((hasDerivAt_id' t).mul (K.hasDerivAt_binomial hN.self_of_nhds hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hC.self_of_nhds)).const_mul
    ((a * f + -(b * e)) * (a * b * n * (p + 1))⁻¹)).add (h1.const_mul ((a * b * n * (p + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_eq (1) hA0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring), K.pow_eq (-1) hC0
    (show q + -1 = q + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (a + b * P.pow t n) p = U, P.pow (c + d * P.pow t n) q = V
  generalize P.pow t n = y at *
  simp only [zpow_neg, zpow_ofNat]
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  field_simp
  rw [← hzA, ← hzC]
  ring

theorem rubi1135r6Nondeg_holdsF_real : IntegrationNum1.rubi1135r6Nondeg.HoldsF .real :=
  rubi1135r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1135r6Nondeg_holdsF_complex : IntegrationNum1.rubi1135r6Nondeg.HoldsF .complex :=
  rubi1135r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #30: one factor `c + d x^n` is distributed. -/
private theorem rubi1135r30Split_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" BinomialSplit.rubi1135r30Split.conditions
      BinomialSplit.rubi1135r30Split.body
      BinomialSplit.rubi1135r30Split.result BinomialSplit.rubi1135r30Split.integrals := by
  intro env _ t hF
  simp [BinomialSplit.rubi1135r30Split, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -, hE⟩ := hF
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hCi := hC.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  convert (h1.const_mul (c)).add (h2.const_mul (d)) using 1
  rw [K.pow_eq (-1) hC0 (show q + -1 = q + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (c + d * P.pow t n) q = U
  generalize P.pow t n = y at *
  simp only [zpow_neg, zpow_ofNat]
  generalize hzC : c + d * y = Cz at hC0 ⊢
  field_simp
  rw [← hzC]
  ring

theorem rubi1135r30Split_holdsF_real : BinomialSplit.rubi1135r30Split.HoldsF .real :=
  rubi1135r30Split_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1135r30Split_holdsF_complex : BinomialSplit.rubi1135r30Split.HoldsF .complex :=
  rubi1135r30Split_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #6: `e + f x^n = (e - a f / b) + (f / b) (a + b x^n)`. -/
private theorem rubi1135r6Transfer_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" BinomialTransfer.rubi1135r6Transfer.conditions
      BinomialTransfer.rubi1135r6Transfer.body
      BinomialTransfer.rubi1135r6Transfer.result BinomialTransfer.rubi1135r6Transfer.integrals := by
  intro env hcs t hF
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [BinomialTransfer.rubi1135r6Transfer])
  simp [CondF, DefinedF, evalF] at hb
  simp [BinomialTransfer.rubi1135r6Transfer, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (e - a * (f * b⁻¹))).add (h2.const_mul (f * b⁻¹)) using 1
  rw [K.pow_eq (1) hA0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  simp only [zpow_one]
  field_simp
  ring

theorem rubi1135r6Transfer_holdsF_real : BinomialTransfer.rubi1135r6Transfer.HoldsF .real :=
  rubi1135r6Transfer_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1135r6Transfer_holdsF_complex : BinomialTransfer.rubi1135r6Transfer.HoldsF .complex :=
  rubi1135r6Transfer_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #7: `e + f x^n = (e - a f / b) + (f / b) (a + b x^n)`. -/
private theorem rubi1135r7Transfer_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" BinomialTransfer.rubi1135r7Transfer.conditions
      BinomialTransfer.rubi1135r7Transfer.body
      BinomialTransfer.rubi1135r7Transfer.result BinomialTransfer.rubi1135r7Transfer.integrals := by
  intro env hcs t hF
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [BinomialTransfer.rubi1135r7Transfer])
  simp [CondF, DefinedF, evalF] at hb
  simp [BinomialTransfer.rubi1135r7Transfer, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (e - a * (f * b⁻¹))).add (h2.const_mul (f * b⁻¹)) using 1
  rw [K.pow_eq (1) hA0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  simp only [zpow_one]
  field_simp
  ring

theorem rubi1135r7Transfer_holdsF_real : BinomialTransfer.rubi1135r7Transfer.HoldsF .real :=
  rubi1135r7Transfer_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1135r7Transfer_holdsF_complex : BinomialTransfer.rubi1135r7Transfer.HoldsF .complex :=
  rubi1135r7Transfer_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #8: `e + f x^n = (e - a f / b) + (f / b) (a + b x^n)`. -/
private theorem rubi1135r8Transfer_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" BinomialTransfer.rubi1135r8Transfer.conditions
      BinomialTransfer.rubi1135r8Transfer.body
      BinomialTransfer.rubi1135r8Transfer.result BinomialTransfer.rubi1135r8Transfer.integrals := by
  intro env hcs t hF
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [BinomialTransfer.rubi1135r8Transfer])
  simp [CondF, DefinedF, evalF] at hb
  simp [BinomialTransfer.rubi1135r8Transfer, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (e - a * (f * b⁻¹))).add (h2.const_mul (f * b⁻¹)) using 1
  rw [K.pow_eq (1) hA0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  simp only [zpow_one]
  field_simp
  ring

theorem rubi1135r8Transfer_holdsF_real : BinomialTransfer.rubi1135r8Transfer.HoldsF .real :=
  rubi1135r8Transfer_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1135r8Transfer_holdsF_complex : BinomialTransfer.rubi1135r8Transfer.HoldsF .complex :=
  rubi1135r8Transfer_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #31 with `b = 0`: the constant factor `a^p`. -/
private theorem constantFirst_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" BinomialMerge.constantFirst.conditions
      BinomialMerge.constantFirst.body
      BinomialMerge.constantFirst.result BinomialMerge.constantFirst.integrals := by
  intro env hcs t hF
  simp [BinomialMerge.constantFirst, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  obtain ⟨-, -, -, rfl⟩ := hcs
  simp only [zero_mul, add_zero] at *
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -, hE⟩ := hF
  refine ⟨by tauto, fun Φ h1 => ⟨hA.self_of_nhds, ?_⟩⟩
  convert h1.const_mul (P.pow a p) using 1
  ring

theorem constantFirst_holdsF_real : BinomialMerge.constantFirst.HoldsF .real :=
  constantFirst_holdsF Interp.real PowerExt.real

theorem constantFirst_holdsF_complex : BinomialMerge.constantFirst.HoldsF .complex :=
  constantFirst_holdsF Interp.complex PowerExt.complex

omit [CharZero 𝕜] in
/-- Release #14: the substitution `u = 1 / x`. -/
private theorem r1135c14_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" Lp40Algebra.r1135c14.conditions Lp40Algebra.r1135c14.body
      Lp40Algebra.r1135c14.result Lp40Algebra.r1135c14.integrals Lp40Algebra.r1135c14.substs := by
  intro env hcs t hF
  simp [Lp40Algebra.r1135c14, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p, env "q" = q, env "r" = r, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨N, hn⟩, -⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e1 (x : 𝕜) : P.pow x (-(N : 𝕜)) = x ^ (-N) := by exact_mod_cast K.pow_int x (-N)
  simp only [e1, K.pow_int] at *
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -, hE⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hi : t⁻¹ ≠ 0 := inv_ne_zero ht
  have back (k : ℤ) : t⁻¹ ^ (-k) = t ^ k := by rw [inv_zpow, zpow_neg, inv_inv]
  have near {a b p : 𝕜} (h : P.powDefined (a + b * t ^ N) p) :
      ∀ᶠ x in 𝓝 t⁻¹, P.powDefined (a + b * x ^ (-N)) p := by
    have hc : ContinuousAt (fun x : 𝕜 => a + b * x ^ (-N)) t⁻¹ :=
      ((continuousAt_zpow₀ _ _ (Or.inl hi)).const_mul b).const_add a
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [back] using h))
  have hA' := near hA.self_of_nhds
  have hC' := near hC.self_of_nhds
  have hE' := near hE.self_of_nhds
  have i1 := K.int_defined_nhds hi (-N)
  push_cast at i1
  have h0 : ∀ᶠ x in 𝓝 t, x ≠ 0 := eventually_ne_nhds ht
  have h1 : ∀ᶠ x in 𝓝 t⁻¹, ¬x ^ 2 = 0 :=
    (eventually_ne_nhds hi).mono fun x hx => pow_ne_zero 2 hx
  refine ⟨⟨h0.mono fun x hx => Or.inl hx, by tauto, h1.mono fun x hx => Or.inl hx⟩,
    fun Φ hΦ => ?_⟩
  simp only [back] at hΦ
  convert (hΦ.comp t (hasDerivAt_inv ht)).neg using 1
  · rfl
  field_simp

theorem r1135c14_holdsF_real : Lp40Algebra.r1135c14.HoldsF .real :=
  r1135c14_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1135c14_holdsF_complex : Lp40Algebra.r1135c14.HoldsF .complex :=
  r1135c14_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #29: raising the exponent of `a + b x^2` next to two square roots. -/
private theorem rubi1135r29Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 →
      I.root u 2 ^ 2 = u ∧ HasDerivAt (fun w => I.root w 2) (1 / (2 * I.root u 2)) u) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi1135r29Nondeg.conditions
      IntegrationNum1.rubi1135r29Nondeg.body
      IntegrationNum1.rubi1135r29Nondeg.result IntegrationNum1.rubi1135r29Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi1135r29Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨ha, hr⟩, hs⟩ := hcs
  obtain ⟨⟨hR, hQ⟩, hD⟩ := hF
  have hz : ∀ᶠ x in 𝓝 t, a + b * x ^ 2 ≠ 0 ∧ I.root (c + d * x ^ 2) 2 ≠ 0 ∧
      I.root (e + f * x ^ 2) 2 ≠ 0 := by
    filter_upwards [hD] with x h
    have h' : ((a + b * x ^ 2) ^ 2 ≠ 0 ∧ _) ∧ _ := h.elim id fun h =>
      let h' := mul_ne_zero_iff.1 (K.ne_zero _ _ h)
      ⟨mul_ne_zero_iff.1 h'.1, h'.2⟩
    exact ⟨fun h0 => h'.1.1 (by simp [h0]), h'.1.2, h'.2⟩
  obtain ⟨hA0, hR0, hQ0⟩ := hz.self_of_nhds
  refine ⟨⟨⟨⟨hR, hQ⟩, hz.mono fun x h => Or.inl h.2⟩, ⟨hR, hQ⟩, hz.mono fun x h => Or.inl
    (And.intro (And.intro h.1 h.2.1) h.2.2)⟩,
    fun Φ h1 h2 => ⟨⟨⟨⟨hR, hQ⟩, hz.mono fun x h => Or.inl
      (And.intro (And.intro (And.intro ha hr) hs) h.1)⟩, Or.inl ⟨⟨ha, hr⟩, hs⟩⟩, ?_⟩⟩
  have poly (a b : 𝕜) : HasDerivAt (fun v => a + b * v ^ 2) (b * (2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul b).const_add a
  obtain ⟨hR2, dR⟩ := root _ hR.self_of_nhds hR0
  obtain ⟨hQ2, dQ⟩ := root _ hQ.self_of_nhds hQ0
  have dR := dR.comp t (poly c d)
  have dQ := dQ.comp t (poly e f)
  have hRQ : I.root (c + d * t ^ 2) 2 * I.root (e + f * t ^ 2) 2 = (c + d * t ^ 2) *
      (e + f * t ^ 2) * (I.root (c + d * t ^ 2) 2 * I.root (e + f * t ^ 2) 2)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ (mul_ne_zero hR0 hQ0)]
    linear_combination I.root (e + f * t ^ 2) 2 ^ 2 * hR2 + (c + d * t ^ 2) * hQ2
  have dRQ : HasDerivAt (fun v => I.root (c + d * v ^ 2) 2 * I.root (e + f * v ^ 2) 2)
      ((d * t * (e + f * t ^ 2) + f * t * (c + d * t ^ 2)) *
        (I.root (c + d * t ^ 2) 2 * I.root (e + f * t ^ 2) 2)⁻¹) t := by
    convert dR.mul dQ using 1
    · rfl
    simp only [Function.comp_apply]
    generalize I.root (c + d * t ^ 2) 2 = R at *
    generalize I.root (e + f * t ^ 2) 2 = Q at *
    rw [← hR2, ← hQ2]
    field_simp
  have h := ((((hasDerivAt_id' t).mul dRQ).mul ((poly a b).inv hA0)).const_mul
    (b ^ 2 * (2 * a * (b * c + -(a * d)) * (b * e + -(a * f)))⁻¹)).add
    ((h1.const_mul (-(d * f * (2 * a * (b * c + -(a * d)) * (b * e + -(a * f)))⁻¹))).add
    (h2.const_mul ((b ^ 2 * c * e + 3 * a ^ 2 * d * f + -(2 * a * b * (d * e + c * f))) *
      (2 * a * (b * c + -(a * d)) * (b * e + -(a * f)))⁻¹)))
  convert h using 1
  · funext v
    simp only [Pi.add_apply, Pi.mul_apply, Pi.inv_apply, mul_inv]
    ring
  simp only [Pi.mul_apply, Pi.inv_apply]
  simp only [mul_inv] at hRQ ⊢
  rw [hRQ]
  generalize (I.root (c + d * t ^ 2) 2)⁻¹ = R
  generalize (I.root (e + f * t ^ 2) 2)⁻¹ = Q
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  generalize hr' : b * c + -(a * d) = r at hr ⊢
  generalize hs' : b * e + -(a * f) = s at hs ⊢
  field_simp
  rw [← hzA, ← hr', ← hs']
  ring

theorem rubi1135r29Nondeg_holdsF_real : IntegrationNum1.rubi1135r29Nondeg.HoldsF .real :=
  rubi1135r29Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_root

theorem rubi1135r29Nondeg_holdsF_complex : IntegrationNum1.rubi1135r29Nondeg.HoldsF .complex :=
  rubi1135r29Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_root

private theorem not_int {x : 𝕜} (q d : ℤ) (hx : (d : 𝕜) * x = q) (hd : ¬d ∣ q) :
    ¬∃ k : ℤ, x = k := by
  rintro ⟨k, rfl⟩
  exact hd ⟨k, by exact_mod_cast hx.symm⟩

/-- #31 with proportional factors: at `a = b = -1`, `c = d = e = 1`, `f = 0`, `n = 1`, `r = 1`,
`p = -1`, `q = -3/2` and `x = 1` the integrand is defined, but the integral contains
`(-1 - x)^(-5/2)`. -/
theorem proportional_counterexample_holdsF_real : ¬BinomialMerge.proportional.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "a" then -1 else if s = "b" then -1 else
    if s = "p" then -1 else if s = "q" then -3/2 else if s = "f" then 0 else 1
  have hcs : ∀ c ∈ BinomialMerge.proportional.conditions, CondF Interp.real PowerExt.real env c :=
    by
    simp [BinomialMerge.proportional, CondF, DefinedF, evalF, env, PowerExt.real, Interp.real]
    exact ⟨⟨-1, (intValue?_eq _ _).2 (by norm_num)⟩, Or.inl (by norm_num)⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedF Interp.real PowerExt.real (Function.update env "x" v)
      BinomialMerge.proportional.body := by
    simp [BinomialMerge.proportional, DefinedF, evalF, env, PowerExt.real, Interp.real,
      Function.update]
    have hp : ∀ᶠ x in 𝓝 (1 : ℝ), 0 < x := lt_mem_nhds (by norm_num)
    exact ⟨⟨⟨hp.mono fun x h => Or.inl h, hp.mono fun x h => Or.inr ⟨by linarith, -1, by norm_num⟩⟩,
      hp.mono fun x h => Or.inl h, hp.mono fun x h => Or.inl (by linarith)⟩,
      hp.mono fun x h => Or.inl h⟩
  have hI := ((h env hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [BinomialMerge.proportional, DefinedF, evalF, env, PowerExt.real, Interp.real,
    Function.update] at hI
  exact hI.elim (by norm_num) (not_int (-5) 2 (by norm_num) (by norm_num))

/-- The same constants over `ℂ`, where the powers are principal. -/
theorem proportional_counterexample_holdsF_complex : ¬BinomialMerge.proportional.HoldsF .complex :=
  by
  intro h
  let env : String → ℂ := fun s => if s = "a" then -1 else if s = "b" then -1 else
    if s = "p" then -1 else if s = "q" then -3/2 else if s = "f" then 0 else 1
  have hcs : ∀ c ∈ BinomialMerge.proportional.conditions, CondF Interp.complex PowerExt.complex env
    c := by
    simp [BinomialMerge.proportional, CondF, DefinedF, evalF, env, PowerExt.complex, Interp.complex]
    exact ⟨⟨-1, (intValue?_eq _ _).2 (by norm_num)⟩, Or.inl (by norm_num)⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedF Interp.complex PowerExt.complex (Function.update env "x" v)
      BinomialMerge.proportional.body := by
    simp [BinomialMerge.proportional, DefinedF, evalF, env, PowerExt.complex, Interp.complex,
      Function.update]
    have h1 : ∀ᶠ x in 𝓝 (1 : ℂ), x ∈ Complex.slitPlane :=
      Complex.isOpen_slitPlane.mem_nhds (by simp)
    have h2 : ∀ᶠ x in 𝓝 (1 : ℂ), 1 + x ∈ Complex.slitPlane :=
      (continuous_const.add continuous_id).continuousAt.eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    exact ⟨⟨⟨h1.mono fun x h => Or.inl h, h2.mono fun x h => Or.inr
      ⟨fun h0 => Complex.slitPlane_ne_zero h (by linear_combination -h0), -1, by norm_num⟩⟩,
      h1.mono fun x h => Or.inl h, h2.mono fun x h => Or.inl h⟩, h1.mono fun x h => Or.inl h⟩
  have hI := ((h env hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [BinomialMerge.proportional, DefinedF, evalF, env, PowerExt.complex, Interp.complex,
    Function.update] at hI
  exact hI.elim (by norm_num [Complex.mem_slitPlane_iff])
    (not_int (-5) 2 (by norm_num) (by norm_num))

end OSR.Rubi.Section1_1_3_5
