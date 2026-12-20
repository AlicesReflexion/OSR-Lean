module

public import OSR.FractionalPower.Functions
public import OSR.Handoff.LogRaise
public import OSR.Handoff.LogWeight
public import OSR.Handoff.Lp38Algebra
public import OSR.Handoff.Lp38Branch71
public import OSR.Handoff.Lp38Branch73
public import OSR.Handoff.Lp38MiscLog
public import OSR.IntegrationNum1.Logarithmic
public import OSR.IntegrationRec106
public import OSR.IntegrationRec107
public import OSR.IntegrationRec111
public import OSR.IntegrationRec14
public import OSR.IntegrationRec161
public import OSR.IntegrationRec194
public import OSR.IntegrationRec195
public import OSR.IntegrationRec196
public import OSR.IntegrationRec3
public import OSR.IntegrationRec5
public import OSR.IntegrationRec6
public import OSR.IntegrationRec97

@[expose] public section

/-! # RUBI chapter 3: logarithms

Proofs under `fractional_powers/1` of rules whose v1 proofs cover integer exponents only. -/

namespace OSR.Rubi.Section3

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

private theorem real_ord : (∀ a, Interp.real.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
    ∀ a, Interp.real.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0 := by
  refine ⟨fun a (h : 1 < a) => ⟨?_, ?_, ?_⟩, fun a (h : a < -1) => ⟨?_, ?_, ?_⟩⟩ <;> intro h0 <;>
    linarith

variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.1.4 #17: splitting into two integrals. -/
private theorem rubi314r17Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi314r17Nondeg.conditions
      IntegrationNum1.rubi314r17Nondeg.body IntegrationNum1.rubi314r17Nondeg.result
      IntegrationNum1.rubi314r17Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi314r17Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hi1, ho1, hl1, hi2, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (q + 1) = P.pow (d + e * t) q * (d + e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbe hd1 h1 h2 hp1
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W1 at *
  generalize P.pow (d + e * t) (q + 1) = W2 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (d + e * t) q = W3 at *
  generalize P.pow t n = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz4 : a + b * ln1 = z4 at *
  field_simp
  subst hz1 hz4
  grind

theorem rubi314r17Nondeg_holdsF_real : IntegrationNum1.rubi314r17Nondeg.HoldsF .real :=
  rubi314r17Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real OrdCalc.real
    real_ord

omit [CharZero 𝕜] in
/-- 3.1.4 #9: splitting into two integrals. -/
private theorem rubi314r9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (al : PowerAlg I P) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi314r9Nondeg.conditions
      IntegrationNum1.rubi314r9Nondeg.body IntegrationNum1.rubi314r9Nondeg.result
      IntegrationNum1.rubi314r9Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi314r9Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, hbe, hbf⟩ := hF
  obtain ⟨hi1, ho1, hi2, ho2, hi3, hl1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_of_closed_neg_one hbf.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + r) :=
    (hba.and hbe).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (1) (0) (m + r) h h2
      (by push_cast; ring)).1
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hbew := al.ne_zero _ _ hbe.self_of_nhds
  have hp1 : P.pow t (m + r) = P.pow t m * P.pow t r := by
    have h := (PowerAlg.combo K al (1) (1) (0) (m + r) hba.self_of_nhds hbe.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbf hd1 h1 h2 hp1
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t (m + r) = W2 at *
  generalize P.pow t m = W3 at *
  generalize P.pow t r = W4 at *
  generalize P.pow t n = W5 at *
  generalize hz4 : a + b * ln1 = z4 at *
  generalize hz6 : d + e * W4 = z6 at *
  field_simp
  subst hz4 hz6
  grind

theorem rubi314r9Nondeg_holdsF_real : IntegrationNum1.rubi314r9Nondeg.HoldsF .real :=
  rubi314r9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real PowerAlg.real
    OrdCalc.real real_ord

omit [CharZero 𝕜] in
/-- 3.1.4 #18: splitting into two integrals. -/
private theorem rubi314r18Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi314r18Nondeg.conditions
      IntegrationNum1.rubi314r18Nondeg.body IntegrationNum1.rubi314r18Nondeg.result
      IntegrationNum1.rubi314r18Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi314r18Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩, hbf⟩ := hF
  obtain ⟨hi1, ho1, hi2, hl1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_of_closed_neg_one hbf.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * P.pow x r) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (r + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * P.pow t r) (q + 1) = P.pow (d + e * P.pow t r) q * (d + e * P.pow t r)
    ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (r + (-1)) = P.pow t r / t ^ 1 := by
    rw [K.pow_shift hba0 r (r + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hbf hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W1 at *
  generalize P.pow (d + e * P.pow t r) (q + 1) = W2 at *
  generalize P.pow (d + e * P.pow t r) q = W3 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t (r + (-1)) = W4 at *
  generalize P.pow t r = W5 at *
  generalize P.pow t n = W6 at *
  generalize hz2 : d + e * W5 = z2 at *
  generalize hz5 : a + b * ln1 = z5 at *
  field_simp
  subst hz2 hz5
  grind

theorem rubi314r18Nondeg_holdsF_real : IntegrationNum1.rubi314r18Nondeg.HoldsF .real :=
  rubi314r18Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real OrdCalc.real
    real_ord

/-- 3.1.4 #12: lowering `m` by 1 and raising `q` by 1. -/
private theorem rubi314r12Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi314r12Nondeg.conditions
      IntegrationNum1.rubi314r12Nondeg.body IntegrationNum1.rubi314r12Nondeg.result
      IntegrationNum1.rubi314r12Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi314r12Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hi1, hl1, ho1, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => f * v) hba.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => d + e * v)
    hd2.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (((chain (f := fun v => c * P.pow v n) (lc.ln _ hbd.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hbc.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _)).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (q + 1) = P.pow (d + e * t) q * (d + e * t) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 hp1 hp2
  generalize P.pow (d + e * t) (q + 1) = W1 at *
  generalize P.pow (f * t) (m + (-1)) = W2 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (d + e * t) q = W3 at *
  generalize P.pow (f * t) m = W4 at *
  generalize P.pow t n = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t = z2 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi314r12Nondeg_holdsF_real : IntegrationNum1.rubi314r12Nondeg.HoldsF .real :=
  rubi314r12Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real OrdCalc.real
    real_ord

/-- 3.1.4 #2: raising `q` by 1. -/
private theorem rubi314r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi314r2Nondeg.conditions
      IntegrationNum1.rubi314r2Nondeg.body IntegrationNum1.rubi314r2Nondeg.result
      IntegrationNum1.rubi314r2Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi314r2Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5, hn6⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := lc.ln_ne _ hbe.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * P.pow x r) (q + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => f * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => d + e * P.pow v r)
    hd1.self_of_nhds (((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).fun_mul
    (((chain (f := fun v => c * P.pow v n) (lc.ln _ hbe.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hbd.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _)).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * P.pow t r) (q + 1) = P.pow (d + e * P.pow t r) q * (d + e * P.pow t r)
    ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hd1 hd2 h1 hp1 hp2
  generalize P.pow (d + e * P.pow t r) (q + 1) = W1 at *
  generalize P.pow (d + e * P.pow t r) q = W2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (f * t) m = W4 at *
  generalize P.pow t r = W5 at *
  generalize P.pow t n = W6 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W5 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi314r2Nondeg_holdsF_real : IntegrationNum1.rubi314r2Nondeg.HoldsF .real :=
  rubi314r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real

/-- 3.1.4 #13: raising `q` by 1. -/
private theorem rubi314r13Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi314r13Nondeg.conditions
      IntegrationNum1.rubi314r13Nondeg.body IntegrationNum1.rubi314r13Nondeg.result
      IntegrationNum1.rubi314r13Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi314r13Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hi1, hl1, hi2, ho1, ⟨⟨hn1, hn2⟩, hn3⟩, hn4, hn5⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => f * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => d + e * v ^ 2)
    hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((chain (f := fun v => c * P.pow v n) (lc.ln _ hbd.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hbc.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _)).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + 1) = P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (f * t) m = W4 at *
  generalize P.pow t n = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi314r13Nondeg_holdsF_real : IntegrationNum1.rubi314r13Nondeg.HoldsF .real :=
  rubi314r13Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real OrdCalc.real
    real_ord

/-- 3.1.4 #10: raising `q` by 1 and lowering `p` by 1. -/
private theorem rubi314r10Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationRec106.rubi314r10Nondeg.conditions
      IntegrationRec106.rubi314r10Nondeg.body IntegrationRec106.rubi314r10Nondeg.result
      IntegrationRec106.rubi314r10Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationRec106.rubi314r10Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨he1, hi1, ho1, hl1, ⟨⟨hn1, hn2⟩, hn3⟩, hn4, hn5⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow x n)) (p + (-1)) :=
    hbe.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => f * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => d + e * v)
    hd1.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.ln (c * P.pow v n)) hbe.self_of_nhds
    (((chain (f := fun v => c * P.pow v n) (lc.ln _ hbd.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hbc.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow t n)) (p + (-1)) = P.pow (a + b * I.ln (c * P.pow t n))
    p / (a + b * I.ln (c * P.pow t n)) ^ 1 := by
    rw [K.pow_shift hbe0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbe0)).symm
  have hp2 : P.pow (d + e * t) (q + 1) = P.pow (d + e * t) q * (d + e * t) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.ln (c * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W2 at *
  generalize P.pow (d + e * t) (q + 1) = W3 at *
  generalize P.pow (f * t) (m + 1) = W4 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (d + e * t) q = W5 at *
  generalize P.pow (f * t) m = W6 at *
  generalize P.pow t n = W7 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t = z2 at *
  generalize hz5 : a + b * ln1 = z5 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz5
  grind

theorem rubi314r10Nondeg_holdsF_real : IntegrationRec106.rubi314r10Nondeg.HoldsF .real :=
  rubi314r10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real OrdCalc.real
    real_ord

/-- 3.1.4 #22: raising `m` by 1 and `q` by 1 and lowering `p` by 1. -/
private theorem rubi314r22Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationRec106.rubi314r22Nondeg.conditions
      IntegrationRec106.rubi314r22Nondeg.body IntegrationRec106.rubi314r22Nondeg.result
      IntegrationRec106.rubi314r22Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationRec106.rubi314r22Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨hn1, he1, hi1, ho1, hl1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f + g * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow x n)) (p + (-1)) :=
    hbe.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∨ P.powDefined x (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe] with x hba hbb hbc hbd hbe
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := K.ne_zero _ _ hbc
    have hbe0 := K.ne_zero _ _ hbe
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => f + g * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => d + e * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.ln (c * P.pow v n)) hbe.self_of_nhds
    (((chain (f := fun v => c * P.pow v n) (lc.ln _ hbd.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hbc.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow t n)) (p + (-1)) = P.pow (a + b * I.ln (c * P.pow t n))
    p / (a + b * I.ln (c * P.pow t n)) ^ 1 := by
    rw [K.pow_shift hbe0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbe0)).symm
  have hp2 : P.pow (f + g * t) (m + 1) = P.pow (f + g * t) m * (f + g * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (d + e * t) (q + 1) = P.pow (d + e * t) q * (d + e * t) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.ln (c * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W2 at *
  generalize P.pow (f + g * t) (m + 1) = W3 at *
  generalize P.pow (d + e * t) (q + 1) = W4 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (f + g * t) m = W5 at *
  generalize P.pow (d + e * t) q = W6 at *
  generalize P.pow t n = W7 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz2 : d + e * t = z2 at *
  generalize hz5 : a + b * ln1 = z5 at *
  generalize hw1 : e * f + -(d * g) = w1 at *
  generalize hw2 : q + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2 hz5
  grind

theorem rubi314r22Nondeg_holdsF_real : IntegrationRec106.rubi314r22Nondeg.HoldsF .real :=
  rubi314r22Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real OrdCalc.real
    real_ord

omit [CharZero 𝕜] in
/-- 3.1.4 #3: rewriting as another integral. -/
private theorem rubi314r3Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi314r3Nondeg.conditions
      IntegrationNum1.rubi314r3Nondeg.body IntegrationNum1.rubi314r3Nondeg.result
      IntegrationNum1.rubi314r3Nondeg.integrals IntegrationNum1.rubi314r3Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi314r3Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  obtain ⟨he1, hi1, ho1, hio1, he2, hn1⟩ := hcs
  subst he1
  subst he2
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := lc.ln_ne _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (r + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hmi : (∃ k : ℤ, r + (-1) = k) ∨ I.lt 0 f :=
    hio1.imp (fun ⟨k, hk⟩ => ⟨k + (0), by
      have hk := (I.toInt?_eq _ _).1 hk
      push_cast
      linear_combination hk⟩) id
  obtain ⟨hme, hmp⟩ := al.mul_base f t (r + (-1)) hmi hba.self_of_nhds hd1.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hg1 : ¬r = 0 := by grind
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t r), P.powDefined (d + e * x) q :=
    (((hasDerivAt_id' (P.pow t r)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t r), I.lnDefined (c * x) :=
    ((hasDerivAt_id' (P.pow t r)).const_mul _).continuousAt.eventually
      (lc.nhds _ hbe.self_of_nhds)
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t r), P.powDefined (a + b * I.ln (c * x)) p :=
    (((chain (f := fun x => c * x) (lc.ln _ hbe.self_of_nhds)
      ((hasDerivAt_id' (P.pow t r)).const_mul _)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbf.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => P.pow v r) h1 (K.hasDerivAt_comp' (f := fun v => v)
    hbb.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  simp only [hmp]
  have hp1 : P.pow t (r + (-1)) = P.pow t r / t ^ 1 := by
    rw [K.pow_shift hbb0 r (r + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hu1 hu2 hu3 hba hbb hbc hbd hbe hbf hd1 h1 hp1
  generalize P.pow (a + b * I.ln (c * P.pow t r)) p = W1 at *
  generalize P.pow (d + e * P.pow t r) q = W2 at *
  generalize I.ln (c * P.pow t r) = ln1 at *
  generalize P.pow f (r + (-1)) = W3 at *
  generalize P.pow t (r + (-1)) = W4 at *
  generalize P.pow t r = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W5 = z3 at *
  generalize hz6 : a + b * ln1 = z6 at *
  field_simp

theorem rubi314r3Nondeg_holdsF_real : IntegrationNum1.rubi314r3Nondeg.HoldsF .real :=
  rubi314r3Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real PowerAlg.real
    OrdCalc.real

/-- 3.1.4 #2: raising `q` by 1. -/
private theorem rubi314r2NondegBranch_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" Lp38Branch71.rubi314r2NondegBranch.conditions
      Lp38Branch71.rubi314r2NondegBranch.body Lp38Branch71.rubi314r2NondegBranch.result
      Lp38Branch71.rubi314r2NondegBranch.integrals := by
  intro env hcs t hF
  simp [Lp38Branch71.rubi314r2NondegBranch, IntegrationNum1.rubi314r2Nondeg, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "CondF" = CondF, env "Lp37LogConstant" = Lp37LogConstant, env "a" = a, env
    "b" = b, env "c" = c, env "d" = d, env "e" = e, env "env" = env, env "f" = f, env "m" = m, env
    "n" = n, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, ⟨hn5, hn6⟩, -⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := lc.ln_ne _ hbe.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * P.pow x r) (q + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => f * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => d + e * P.pow v r)
    hd1.self_of_nhds (((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).fun_mul
    (((chain (f := fun v => c * P.pow v n) (lc.ln _ hbe.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hbd.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _)).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * P.pow t r) (q + 1) = P.pow (d + e * P.pow t r) q * (d + e * P.pow t r)
    ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hd1 hd2 h1 hp1 hp2
  generalize P.pow (d + e * P.pow t r) (q + 1) = W1 at *
  generalize P.pow (d + e * P.pow t r) q = W2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (f * t) m = W4 at *
  generalize P.pow t r = W5 at *
  generalize P.pow t n = W6 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W5 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi314r2NondegBranch_holdsF_real : Lp38Branch71.rubi314r2NondegBranch.HoldsF .real :=
  rubi314r2NondegBranch_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real

omit [CharZero 𝕜] in
/-- 3.1.5 #16: splitting into two integrals. -/
private theorem rubi315r16Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi315r16Nondeg.conditions
      IntegrationNum1.rubi315r16Nondeg.body IntegrationNum1.rubi315r16Nondeg.result
      IntegrationNum1.rubi315r16Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi315r16Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hi1, ho1, hl1, hi2, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (q + 1) = P.pow (d + e * t) q * (d + e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbe hd1 h1 h2 hp1
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W1 at *
  generalize P.pow (d + e * t) (q + 1) = W2 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (d + e * t) q = W3 at *
  generalize P.pow t n = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz4 : a + b * ln1 = z4 at *
  field_simp
  subst hz1 hz4
  grind

theorem rubi315r16Nondeg_holdsF_real : IntegrationNum1.rubi315r16Nondeg.HoldsF .real :=
  rubi315r16Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real OrdCalc.real
    real_ord

omit [CharZero 𝕜] in
/-- 3.1.5 #13: splitting into two integrals. -/
private theorem rubi315r13Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi315r13Nondeg.conditions
      IntegrationNum1.rubi315r13Nondeg.body IntegrationNum1.rubi315r13Nondeg.result
      IntegrationNum1.rubi315r13Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi315r13Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  obtain ⟨hbda0, hbdb0⟩ := hbd.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∨ P.powDefined x (-1) := by
    filter_upwards [hba, hbb, hbc, hbd] with x hba hbb hbc hbd
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := hbd.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬d + e * x = 0 ∨ P.powDefined (d + e * x) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd] with x hba hbb hbc hbd
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := hbd.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hba hbb hbc hbd h1 h2
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W2 at *
  generalize hz3 : a + b * ln1 = z3 at *
  generalize hz6 : d + e * t = z6 at *
  field_simp
  subst hz3 hz6
  grind

theorem rubi315r13Nondeg_holdsF_real : IntegrationNum1.rubi315r13Nondeg.HoldsF .real :=
  rubi315r13Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real OrdCalc.real

omit [CharZero 𝕜] in
/-- 3.1.5 #17: splitting into two integrals. -/
private theorem rubi315r17Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi315r17Nondeg.conditions
      IntegrationNum1.rubi315r17Nondeg.body IntegrationNum1.rubi315r17Nondeg.result
      IntegrationNum1.rubi315r17Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi315r17Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩, hbf⟩ := hF
  obtain ⟨hi1, ho1, hi2, hl1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_of_closed_neg_one hbf.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * P.pow x r) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (r + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * P.pow t r) (q + 1) = P.pow (d + e * P.pow t r) q * (d + e * P.pow t r)
    ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (r + (-1)) = P.pow t r / t ^ 1 := by
    rw [K.pow_shift hba0 r (r + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hbf hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W1 at *
  generalize P.pow (d + e * P.pow t r) (q + 1) = W2 at *
  generalize P.pow (d + e * P.pow t r) q = W3 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t (r + (-1)) = W4 at *
  generalize P.pow t r = W5 at *
  generalize P.pow t n = W6 at *
  generalize hz2 : d + e * W5 = z2 at *
  generalize hz5 : a + b * ln1 = z5 at *
  field_simp
  subst hz2 hz5
  grind

theorem rubi315r17Nondeg_holdsF_real : IntegrationNum1.rubi315r17Nondeg.HoldsF .real :=
  rubi315r17Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real OrdCalc.real
    real_ord

/-- 3.1.5 #8: lowering `m` by 1 and raising `q` by 1. -/
private theorem rubi315r8Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi315r8Nondeg.conditions
      IntegrationNum1.rubi315r8Nondeg.body IntegrationNum1.rubi315r8Nondeg.result
      IntegrationNum1.rubi315r8Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi315r8Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hi1, hl1, ho1, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => f * v) hba.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => d + e * v)
    hd2.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (((chain (f := fun v => c * P.pow v n) (lc.ln _ hbd.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hbc.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _)).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (q + 1) = P.pow (d + e * t) q * (d + e * t) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 hp1 hp2
  generalize P.pow (d + e * t) (q + 1) = W1 at *
  generalize P.pow (f * t) (m + (-1)) = W2 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (d + e * t) q = W3 at *
  generalize P.pow (f * t) m = W4 at *
  generalize P.pow t n = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t = z2 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi315r8Nondeg_holdsF_real : IntegrationNum1.rubi315r8Nondeg.HoldsF .real :=
  rubi315r8Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real OrdCalc.real real_ord

/-- 3.1.5 #3: raising `q` by 1. -/
private theorem rubi315r3Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi315r3Nondeg.conditions
      IntegrationNum1.rubi315r3Nondeg.body IntegrationNum1.rubi315r3Nondeg.result
      IntegrationNum1.rubi315r3Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi315r3Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5, hn6⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := lc.ln_ne _ hbe.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * P.pow x r) (q + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => f * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => d + e * P.pow v r)
    hd1.self_of_nhds (((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).fun_mul
    (((chain (f := fun v => c * P.pow v n) (lc.ln _ hbe.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hbd.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _)).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * P.pow t r) (q + 1) = P.pow (d + e * P.pow t r) q * (d + e * P.pow t r)
    ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hd1 hd2 h1 hp1 hp2
  generalize P.pow (d + e * P.pow t r) (q + 1) = W1 at *
  generalize P.pow (d + e * P.pow t r) q = W2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (f * t) m = W4 at *
  generalize P.pow t r = W5 at *
  generalize P.pow t n = W6 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W5 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi315r3Nondeg_holdsF_real : IntegrationNum1.rubi315r3Nondeg.HoldsF .real :=
  rubi315r3Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real

/-- 3.1.5 #9: raising `q` by 1. -/
private theorem rubi315r9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi315r9Nondeg.conditions
      IntegrationNum1.rubi315r9Nondeg.body IntegrationNum1.rubi315r9Nondeg.result
      IntegrationNum1.rubi315r9Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi315r9Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hi1, hl1, hi2, ho1, ⟨⟨hn1, hn2⟩, hn3⟩, hn4, hn5⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => f * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => d + e * v ^ 2)
    hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((chain (f := fun v => c * P.pow v n) (lc.ln _ hbd.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hbc.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _)).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + 1) = P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (f * t) m = W4 at *
  generalize P.pow t n = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi315r9Nondeg_holdsF_real : IntegrationNum1.rubi315r9Nondeg.HoldsF .real :=
  rubi315r9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real OrdCalc.real real_ord

/-- 3.1.5 #28: splitting into two integrals. -/
private theorem rubi315r28Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi315r28Nondeg.conditions
      IntegrationNum1.rubi315r28Nondeg.body IntegrationNum1.rubi315r28Nondeg.result
      IntegrationNum1.rubi315r28Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi315r28Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, ⟨hbe, hbf⟩, hbg⟩ := hF
  obtain ⟨hi1, ho1, hi2, ho2, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := lc.ln_ne _ hbf.self_of_nhds
  have hbg0 := K.ne_zero _ _ hbg.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * I.ln (f * P.pow x r)) (q + (-1)) :=
    hbg.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow x n)) (p + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (g * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => g * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.ln (c * P.pow v n)) hbd.self_of_nhds
    (((chain (f := fun v => c * P.pow v n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp'
    (f := fun v => d + e * I.ln (f * P.pow v r)) hbg.self_of_nhds
    (((chain (f := fun v => f * P.pow v r) (lc.ln _ hbf.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hbe.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).fun_add
    ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * I.ln (f * P.pow t r)) (q + (-1)) = P.pow (d + e * I.ln (f * P.pow t r))
    q / (d + e * I.ln (f * P.pow t r)) ^ 1 := by
    rw [K.pow_shift hbg0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbg0)).symm
  have hp2 : P.pow (a + b * I.ln (c * P.pow t n)) (p + (-1)) = P.pow (a + b * I.ln (c * P.pow t n))
    p / (a + b * I.ln (c * P.pow t n)) ^ 1 := by
    rw [K.pow_shift hbd0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp3 : P.pow (g * t) (m + 1) = P.pow (g * t) m * (g * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hbf hbg hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (d + e * I.ln (f * P.pow t r)) (q + (-1)) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow t n)) (p + (-1)) = W2 at *
  generalize P.pow (d + e * I.ln (f * P.pow t r)) q = W3 at *
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W4 at *
  generalize P.pow (g * t) (m + 1) = W5 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize I.ln (f * P.pow t r) = ln2 at *
  generalize P.pow (g * t) m = W6 at *
  generalize P.pow t n = W7 at *
  generalize P.pow t r = W8 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz4 : a + b * ln1 = z4 at *
  generalize hz7 : d + e * ln2 = z7 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz4 hz7
  grind

theorem rubi315r28Nondeg_holdsF_real : IntegrationNum1.rubi315r28Nondeg.HoldsF .real :=
  rubi315r28Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real OrdCalc.real

/-- 3.1.5 #33: raising `p` by 1. -/
private theorem rubi315r33Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec111.rubi315r33Nondeg.conditions
      IntegrationRec111.rubi315r33Nondeg.body IntegrationRec111.rubi315r33Nondeg.result
      IntegrationRec111.rubi315r33Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationRec111.rubi315r33Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, ⟨hbd, hbe⟩, hbf⟩, hbg⟩ := hF
  obtain ⟨hi1, ho1, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := lc.ln_ne _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  have hbg0 := K.ne_of_closed_neg_one hbg.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow x n)) (p + 1) :=
    hbf.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬e + f * P.pow x (m) = 0 ∨ P.powDefined (e + f * P.pow x m) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf, hbg] with x hba hbb hbc hbd hbe hbf hbg
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_zero _ _ hbd
    have hbf0 := K.ne_zero _ _ hbf
    have hbg0 := K.ne_of_closed_neg_one hbg
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((chain (f := fun v => d * P.pow (e + f * P.pow v m) r) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => e + f * P.pow v m) hbb.self_of_nhds
    (((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)).const_mul _)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.ln (c * P.pow v n)) hd2.self_of_nhds
    (((chain (f := fun v => c * P.pow v n) (lc.ln _ hbe.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hbd.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow t n)) (p + 1) = P.pow (a + b * I.ln (c * P.pow t n)) p
    * (a + b * I.ln (c * P.pow t n)) ^ 1 :=
    K.pow_shift hbf0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + (-1)) = P.pow t m / t ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hbf hbg hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.ln (c * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W2 at *
  generalize I.ln (d * P.pow (e + f * P.pow t m) r) = ln1 at *
  generalize P.pow (e + f * P.pow t m) r = W3 at *
  generalize I.ln (c * P.pow t n) = ln2 at *
  generalize P.pow t (m + (-1)) = W4 at *
  generalize P.pow t m = W5 at *
  generalize P.pow t n = W6 at *
  generalize hz2 : e + f * W5 = z2 at *
  generalize hz6 : a + b * ln2 = z6 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz6
  grind

theorem rubi315r33Nondeg_holdsF_real : IntegrationRec111.rubi315r33Nondeg.HoldsF .real :=
  rubi315r33Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real OrdCalc.real

/-- 3.1.5 #27: rewriting as another integral. -/
private theorem rubi315r27Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi315r27Nondeg.conditions
      IntegrationNum1.rubi315r27Nondeg.body IntegrationNum1.rubi315r27Nondeg.result
      IntegrationNum1.rubi315r27Nondeg.integrals IntegrationNum1.rubi315r27Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi315r27Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, ⟨hbd, hbe⟩, hbf⟩, hbg⟩ := hF
  have hn1 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := lc.ln_ne _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  have hbg0 := K.ne_of_closed_neg_one hbg.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (I.ln (c * P.pow t n)), P.powDefined (a + b * x) p :=
    (((hasDerivAt_id' (I.ln (c * P.pow t n))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  have hu2 : ∀ᶠ x in 𝓝 (I.ln (c * P.pow t n)), P.powDefined (d + e * x) q :=
    (((hasDerivAt_id' (I.ln (c * P.pow t n))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbf.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => I.ln (c * P.pow v n)) h1
    (chain (f := fun v => c * P.pow v n) (lc.ln _ hbb.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _))).const_mul _).congr_deriv ?_
  clear hu1 hu2 hba hbb hbc hbd hbe hbf hbg h1
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W1 at *
  generalize P.pow (d + e * I.ln (c * P.pow t n)) q = W2 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W3 at *
  generalize hz3 : a + b * ln1 = z3 at *
  generalize hz6 : d + e * ln1 = z6 at *
  field_simp
  subst hz3 hz6
  grind

theorem rubi315r27Nondeg_holdsF_real : IntegrationNum1.rubi315r27Nondeg.HoldsF .real :=
  rubi315r27Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real

omit [CharZero 𝕜] in
/-- 3.1.5 #4: rewriting as another integral. -/
private theorem rubi315r4Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi315r4Nondeg.conditions
      IntegrationNum1.rubi315r4Nondeg.body IntegrationNum1.rubi315r4Nondeg.result
      IntegrationNum1.rubi315r4Nondeg.integrals IntegrationNum1.rubi315r4Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi315r4Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  obtain ⟨he1, hi1, ho1, hio1, he2, hn1⟩ := hcs
  subst he1
  subst he2
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := lc.ln_ne _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (r + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hmi : (∃ k : ℤ, r + (-1) = k) ∨ I.lt 0 f :=
    hio1.imp (fun ⟨k, hk⟩ => ⟨k + (0), by
      have hk := (I.toInt?_eq _ _).1 hk
      push_cast
      linear_combination hk⟩) id
  obtain ⟨hme, hmp⟩ := al.mul_base f t (r + (-1)) hmi hba.self_of_nhds hd1.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hg1 : ¬r = 0 := by grind
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t r), P.powDefined (d + e * x) q :=
    (((hasDerivAt_id' (P.pow t r)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t r), I.lnDefined (c * x) :=
    ((hasDerivAt_id' (P.pow t r)).const_mul _).continuousAt.eventually
      (lc.nhds _ hbe.self_of_nhds)
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t r), P.powDefined (a + b * I.ln (c * x)) p :=
    (((chain (f := fun x => c * x) (lc.ln _ hbe.self_of_nhds)
      ((hasDerivAt_id' (P.pow t r)).const_mul _)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbf.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => P.pow v r) h1 (K.hasDerivAt_comp' (f := fun v => v)
    hbb.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  simp only [hmp]
  have hp1 : P.pow t (r + (-1)) = P.pow t r / t ^ 1 := by
    rw [K.pow_shift hbb0 r (r + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hu1 hu2 hu3 hba hbb hbc hbd hbe hbf hd1 h1 hp1
  generalize P.pow (a + b * I.ln (c * P.pow t r)) p = W1 at *
  generalize P.pow (d + e * P.pow t r) q = W2 at *
  generalize I.ln (c * P.pow t r) = ln1 at *
  generalize P.pow f (r + (-1)) = W3 at *
  generalize P.pow t (r + (-1)) = W4 at *
  generalize P.pow t r = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W5 = z3 at *
  generalize hz6 : a + b * ln1 = z6 at *
  field_simp

theorem rubi315r4Nondeg_holdsF_real : IntegrationNum1.rubi315r4Nondeg.HoldsF .real :=
  rubi315r4Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real PowerAlg.real
    OrdCalc.real

/-- 3.1.5 #3: raising `q` by 1. -/
private theorem rubi315r3NondegBranch_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" Lp38Branch71.rubi315r3NondegBranch.conditions
      Lp38Branch71.rubi315r3NondegBranch.body Lp38Branch71.rubi315r3NondegBranch.result
      Lp38Branch71.rubi315r3NondegBranch.integrals := by
  intro env hcs t hF
  simp [Lp38Branch71.rubi315r3NondegBranch, IntegrationNum1.rubi315r3Nondeg, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "CondF" = CondF, env "Lp37LogConstant" = Lp37LogConstant, env "a" = a, env
    "b" = b, env "c" = c, env "d" = d, env "e" = e, env "env" = env, env "f" = f, env "m" = m, env
    "n" = n, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, ⟨hn5, hn6⟩, -⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := lc.ln_ne _ hbe.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * P.pow x r) (q + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => f * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => d + e * P.pow v r)
    hd1.self_of_nhds (((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).fun_mul
    (((chain (f := fun v => c * P.pow v n) (lc.ln _ hbe.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hbd.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _)).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * P.pow t r) (q + 1) = P.pow (d + e * P.pow t r) q * (d + e * P.pow t r)
    ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hd1 hd2 h1 hp1 hp2
  generalize P.pow (d + e * P.pow t r) (q + 1) = W1 at *
  generalize P.pow (d + e * P.pow t r) q = W2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (f * t) m = W4 at *
  generalize P.pow t r = W5 at *
  generalize P.pow t n = W6 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W5 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi315r3NondegBranch_holdsF_real : Lp38Branch71.rubi315r3NondegBranch.HoldsF .real :=
  rubi315r3NondegBranch_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real

/-- 3.1.1 #3: raising `p` by 1. -/
private theorem rubi311r3Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi311r3Nondeg.conditions
      IntegrationNum1.rubi311r3Nondeg.body IntegrationNum1.rubi311r3Nondeg.result
      IntegrationNum1.rubi311r3Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi311r3Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hl1, hi1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow x n)) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.ln (c * P.pow v n)) hd1.self_of_nhds
    (((chain (f := fun v => c * P.pow v n) (lc.ln _ hbb.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow t n)) (p + 1) = P.pow (a + b * I.ln (c * P.pow t n)) p
    * (a + b * I.ln (c * P.pow t n)) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hd1 h1 hp1
  generalize P.pow (a + b * I.ln (c * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W2 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W3 at *
  generalize hz3 : a + b * ln1 = z3 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi311r3Nondeg_holdsF_real : IntegrationNum1.rubi311r3Nondeg.HoldsF .real :=
  rubi311r3Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real real_ord

/-- 3.1.2 #5: lowering `p` by 1. -/
private theorem rubi312r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi312r5Nondeg.conditions
      IntegrationNum1.rubi312r5Nondeg.body IntegrationNum1.rubi312r5Nondeg.result
      IntegrationNum1.rubi312r5Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi312r5Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hn1, ho1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow x n)) (p + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.ln (c * P.pow v n)) hbd.self_of_nhds
    (((chain (f := fun v => c * P.pow v n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow t n)) (p + (-1)) = P.pow (a + b * I.ln (c * P.pow t n))
    p / (a + b * I.ln (c * P.pow t n)) ^ 1 := by
    rw [K.pow_shift hbd0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.ln (c * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W2 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (d * t) m = W4 at *
  generalize P.pow t n = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz4 : a + b * ln1 = z4 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz4
  grind

theorem rubi312r5Nondeg_holdsF_real : IntegrationNum1.rubi312r5Nondeg.HoldsF .real :=
  rubi312r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real OrdCalc.real

/-- 3.1.2 #6: raising `p` by 1. -/
private theorem rubi312r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi312r6Nondeg.conditions
      IntegrationNum1.rubi312r6Nondeg.body IntegrationNum1.rubi312r6Nondeg.result
      IntegrationNum1.rubi312r6Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi312r6Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hn1, hl1, ⟨⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩, ⟨hn6, hn7⟩, hn8⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow x n)) (p + 1) :=
    hbd.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.ln (c * P.pow v n)) hd1.self_of_nhds
    (((chain (f := fun v => c * P.pow v n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow t n)) (p + 1) = P.pow (a + b * I.ln (c * P.pow t n)) p
    * (a + b * I.ln (c * P.pow t n)) ^ 1 :=
    K.pow_shift hbd0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.ln (c * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W2 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (d * t) m = W4 at *
  generalize P.pow t n = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz4 : a + b * ln1 = z4 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz4
  grind

theorem rubi312r6Nondeg_holdsF_real : IntegrationNum1.rubi312r6Nondeg.HoldsF .real :=
  rubi312r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real real_ord

/-- 3.1.2 #3: closed form. -/
private theorem rubi312r3Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi312r3Nondeg.conditions
      IntegrationNum1.rubi312r3Nondeg.body IntegrationNum1.rubi312r3Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi312r3Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hn1, he1, hn2, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => c * P.pow v n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _))).mul_const _).congr_deriv ?_
  have hp1 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hd1 hp1
  generalize P.pow (d * t) (m + 1) = W1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (d * t) m = W2 at *
  generalize P.pow t n = W3 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi312r3Nondeg_holdsF_real : IntegrationNum1.rubi312r3Nondeg.HoldsF .real :=
  rubi312r3Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real

/-- 3.1.2 #2: rewriting as another integral. -/
private theorem rubi312r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi312r2Nondeg.conditions
      IntegrationNum1.rubi312r2Nondeg.body IntegrationNum1.rubi312r2Nondeg.result
      IntegrationNum1.rubi312r2Nondeg.integrals IntegrationNum1.rubi312r2Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi312r2Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (a + b * I.ln (c * P.pow t n)), P.powDefined x p :=
    K.defined_nhds _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => a + b * I.ln (c * P.pow v n)) h1
    (((chain (f := fun v => c * P.pow v n) (lc.ln _ hbb.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _)).const_mul _).congr_deriv ?_
  clear hu1 hba hbb hbc hbd h1
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W2 at *
  generalize hz3 : a + b * ln1 = z3 at *
  field_simp
  subst hz3
  grind

theorem rubi312r2Nondeg_holdsF_real : IntegrationNum1.rubi312r2Nondeg.HoldsF .real :=
  rubi312r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real

omit [CharZero 𝕜] in
/-- 3.1.2 #7: rewriting as another integral. -/
private theorem rubi312r7Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi312r7Nondeg.conditions
      IntegrationNum1.rubi312r7Nondeg.body IntegrationNum1.rubi312r7Nondeg.result
      IntegrationNum1.rubi312r7Nondeg.integrals IntegrationNum1.rubi312r7Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi312r7Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "c" = c, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  subst he1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), I.lnDefined (c * x) :=
    ((hasDerivAt_id' (P.pow t n)).const_mul _).continuousAt.eventually
      (lc.nhds _ hbc.self_of_nhds)
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), ¬I.ln (c * x) = 0 ∨ P.powDefined (I.ln (c * x)) (-1) :=
    Filter.Eventually.mono ((chain (f := fun x => c * x) (lc.ln _ hbc.self_of_nhds)
      ((hasDerivAt_id' (P.pow t n)).const_mul _)).continuousAt.eventually_ne hbd0) fun _ hw =>
      Or.inl hw
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp' (f := fun v => v)
    hbb.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  have hp1 : P.pow t (n + (-1)) = P.pow t n / t ^ 1 := by
    rw [K.pow_shift hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hu1 hu2 hba hbb hbc hbd h1 hp1
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t (n + (-1)) = W1 at *
  generalize P.pow t n = W2 at *
  field_simp

theorem rubi312r7Nondeg_holdsF_real : IntegrationNum1.rubi312r7Nondeg.HoldsF .real :=
  rubi312r7Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real

/-- 3.1.2 #10: raising `p` by 1. -/
private theorem raiseLog_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" LogRaise.raiseLog.conditions
      LogRaise.raiseLog.body LogRaise.raiseLog.result
      LogRaise.raiseLog.integrals := by
  intro env hcs t hF
  simp [LogRaise.raiseLog, LogRaise.coeff, LogRaise.first, LogRaise.lifted, LogRaise.denom,
    LogRaise.term, LogWeight.logTerm, AffineTransfer.increment, CondF, DefinedF, evalF, recEnv]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨⟨hn1, hn2⟩, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow x n)) (p + 1) :=
    hbd.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_id' t).fun_mul ((K.hasDerivAt_comp' (f := fun v => d * v) hba.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.ln (c * P.pow v n)) hd1.self_of_nhds
    (((chain (f := fun v => c * P.pow v n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _)))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow t n)) (p + 1) = P.pow (a + b * I.ln (c * P.pow t n)) p
    * (a + b * I.ln (c * P.pow t n)) ^ 1 :=
    K.pow_shift hbd0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 hp1
  generalize P.pow (a + b * I.ln (c * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W2 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (d * t) m = W3 at *
  generalize P.pow t n = W4 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz4 : a + b * ln1 = z4 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz4
  grind

theorem raiseLog_holdsF_real : LogRaise.raiseLog.HoldsF .real :=
  raiseLog_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real

/-- 3.1.3 #1: raising `q` by 1. -/
private theorem rubi313r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi313r1Nondeg.conditions
      IntegrationNum1.rubi313r1Nondeg.body IntegrationNum1.rubi313r1Nondeg.result
      IntegrationNum1.rubi313r1Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi313r1Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * P.pow x r) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp' (f := fun v => d + e * P.pow v r)
    hd1.self_of_nhds (((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).fun_mul
    (((chain (f := fun v => c * P.pow v n) (lc.ln _ hbd.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hbc.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _)).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * P.pow t r) (q + 1) = P.pow (d + e * P.pow t r) q * (d + e * P.pow t r)
    ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 hp1
  generalize P.pow (d + e * P.pow t r) (q + 1) = W1 at *
  generalize P.pow (d + e * P.pow t r) q = W2 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t r = W3 at *
  generalize P.pow t n = W4 at *
  generalize hz2 : d + e * W3 = z2 at *
  field_simp
  subst hz2
  grind

theorem rubi313r1Nondeg_holdsF_real : IntegrationNum1.rubi313r1Nondeg.HoldsF .real :=
  rubi313r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real

/-- 3.1.3 #10: splitting into two integrals. -/
private theorem rubi313r10Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi313r10Nondeg.conditions
      IntegrationNum1.rubi313r10Nondeg.body IntegrationNum1.rubi313r10Nondeg.result
      IntegrationNum1.rubi313r10Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi313r10Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp' (f := fun v => d + e * v ^ 2)
    hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((chain (f := fun v => c * P.pow v n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _)).mul_const _).fun_neg).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + 1) = P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hd1 h1 h2 hp1
  generalize P.pow (d + e * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W3 at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi313r10Nondeg_holdsF_real : IntegrationNum1.rubi313r10Nondeg.HoldsF .real :=
  rubi313r10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real real_ord

/-- 3.1.3 #7: splitting into two integrals. -/
private theorem rubi313r7Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi313r7Nondeg.conditions
      IntegrationNum1.rubi313r7Nondeg.body IntegrationNum1.rubi313r7Nondeg.result
      IntegrationNum1.rubi313r7Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi313r7Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hl1, ho1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (q + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow x n)) (p + 1) :=
    hbd.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp' (f := fun v => d + e * v)
    hba.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.ln (c * P.pow v n)) hd2.self_of_nhds
    (((chain (f := fun v => c * P.pow v n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _))).mul_const _).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow t n)) (p + 1) = P.pow (a + b * I.ln (c * P.pow t n)) p
    * (a + b * I.ln (c * P.pow t n)) ^ 1 :=
    K.pow_shift hbd0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (q + (-1)) = P.pow (d + e * t) q / (d + e * t) ^ 1 := by
    rw [K.pow_shift hba0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * I.ln (c * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W2 at *
  generalize P.pow (d + e * t) (q + (-1)) = W3 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (d + e * t) q = W4 at *
  generalize P.pow t n = W5 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz4 : a + b * ln1 = z4 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz4
  grind

theorem rubi313r7Nondeg_holdsF_real : IntegrationNum1.rubi313r7Nondeg.HoldsF .real :=
  rubi313r7Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real OrdCalc.real real_ord

/-- 3.1.3 #1: raising `q` by 1. -/
private theorem rubi313r1NondegBranch_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" Lp38Branch73.rubi313r1NondegBranch.conditions
      Lp38Branch73.rubi313r1NondegBranch.body Lp38Branch73.rubi313r1NondegBranch.result
      Lp38Branch73.rubi313r1NondegBranch.integrals := by
  intro env hcs t hF
  simp [Lp38Branch73.rubi313r1NondegBranch, IntegrationNum1.rubi313r1Nondeg, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "CondF" = CondF, env "Lp37LogConstant" = Lp37LogConstant, env "a" = a, env
    "b" = b, env "c" = c, env "d" = d, env "e" = e, env "env" = env, env "n" = n, env "q" = q, env
    "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hn1, -⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * P.pow x r) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp' (f := fun v => d + e * P.pow v r)
    hd1.self_of_nhds (((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).fun_mul
    (((chain (f := fun v => c * P.pow v n) (lc.ln _ hbd.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hbc.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _)).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * P.pow t r) (q + 1) = P.pow (d + e * P.pow t r) q * (d + e * P.pow t r)
    ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 hp1
  generalize P.pow (d + e * P.pow t r) (q + 1) = W1 at *
  generalize P.pow (d + e * P.pow t r) q = W2 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t r = W3 at *
  generalize P.pow t n = W4 at *
  generalize hz2 : d + e * W3 = z2 at *
  field_simp
  subst hz2
  grind

theorem rubi313r1NondegBranch_holdsF_real : Lp38Branch73.rubi313r1NondegBranch.HoldsF .real :=
  rubi313r1NondegBranch_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real

/-- 3.5 #16: rewriting as another integral. -/
private theorem rubi35r16Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi35r16Nondeg.conditions
      IntegrationNum1.rubi35r16Nondeg.body IntegrationNum1.rubi35r16Nondeg.result
      IntegrationNum1.rubi35r16Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi35r16Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p, env
    "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, ⟨hbd, ⟨hbe, hbf⟩, hbg⟩, hbh⟩, hbj⟩ := hF
  obtain ⟨he1, hn1, ⟨⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩, ⟨hn6, hn7⟩, hn8⟩ := hcs
  subst he1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := lc.ln_ne _ hbf.self_of_nhds
  have hbg0 := K.ne_zero _ _ hbg.self_of_nhds
  have hbh0 := K.ne_zero _ _ hbh.self_of_nhds
  have hbj0 := K.ne_of_closed_neg_one hbj.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a * P.pow x m + b * P.pow (I.ln (c * P.pow x n)) q) (p + 1)
    :=
    hbh.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((K.hasDerivAt_comp' (f := fun v => a * P.pow v m + b * P.pow (I.ln (c * P.pow v n)) q)
    hd2.self_of_nhds (((K.hasDerivAt_comp' (f := fun v => v) hbd.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).fun_add ((K.hasDerivAt_comp'
    (f := fun v => I.ln (c * P.pow v n)) hbg.self_of_nhds
    (chain (f := fun v => c * P.pow v n) (lc.ln _ hbb.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _))).const_mul _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) (p + 1) = P.pow
    (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) p *
    (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) ^ 1 :=
    K.pow_shift hbh0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.ln (c * P.pow t n)) (q + (-1)) = P.pow (I.ln (c * P.pow t n)) q /
    (I.ln (c * P.pow t n)) ^ 1 := by
    rw [K.pow_shift hbg0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbg0)).symm
  have hp3 : P.pow t (m + (-1)) = P.pow t m / t ^ 1 := by
    rw [K.pow_shift hbd0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hbf hbg hbh hbj hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) (p + 1) = W1 at *
  generalize P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) p = W2 at *
  generalize P.pow (I.ln (c * P.pow t n)) (q + (-1)) = W3 at *
  generalize P.pow (I.ln (c * P.pow t n)) q = W4 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t (m + (-1)) = W5 at *
  generalize P.pow t m = W6 at *
  generalize P.pow t n = W7 at *
  generalize hz8 : a * W6 + b * W4 = z8 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz8
  grind

theorem rubi35r16Nondeg_holdsF_real : IntegrationNum1.rubi35r16Nondeg.HoldsF .real :=
  rubi35r16Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real

/-- 3.5 #21: rewriting as another integral. -/
private theorem rubi35r21Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi35r21Nondeg.conditions
      IntegrationNum1.rubi35r21Nondeg.body IntegrationNum1.rubi35r21Nondeg.result
      IntegrationNum1.rubi35r21Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi35r21Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, ⟨hbe, ⟨hbf, hbg⟩, hbh⟩, hbj⟩, hbk⟩ := hF
  obtain ⟨he1, hn1, hn2, ⟨⟨⟨hn3, hn4⟩, hn5⟩, hn6⟩, ⟨hn7, hn8⟩, hn9⟩ := hcs
  subst he1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  have hbg0 := lc.ln_ne _ hbg.self_of_nhds
  have hbh0 := K.ne_zero _ _ hbh.self_of_nhds
  have hbj0 := K.ne_zero _ _ hbj.self_of_nhds
  have hbk0 := K.ne_of_closed_neg_one hbk.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a * P.pow x m + b * P.pow (I.ln (c * P.pow x n)) q) (p + 1)
    :=
    hbj.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => a * P.pow v m + b * P.pow (I.ln (c * P.pow v n)) q)
    hd2.self_of_nhds (((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).fun_add ((K.hasDerivAt_comp'
    (f := fun v => I.ln (c * P.pow v n)) hbh.self_of_nhds
    (chain (f := fun v => c * P.pow v n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _))).const_mul _))).const_mul _).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) (p + 1) = P.pow
    (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) p *
    (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) ^ 1 :=
    K.pow_shift hbj0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.ln (c * P.pow t n)) (q + (-1)) = P.pow (I.ln (c * P.pow t n)) q /
    (I.ln (c * P.pow t n)) ^ 1 := by
    rw [K.pow_shift hbh0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbh0)).symm
  have hp3 : P.pow t (m + (-1)) = P.pow t m / t ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hbf hbg hbh hbj hbk hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) (p + 1) = W1 at *
  generalize P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) p = W2 at *
  generalize P.pow (I.ln (c * P.pow t n)) (q + (-1)) = W3 at *
  generalize P.pow (I.ln (c * P.pow t n)) q = W4 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t (m + (-1)) = W5 at *
  generalize P.pow t m = W6 at *
  generalize P.pow t n = W7 at *
  generalize hz9 : a * W6 + b * W4 = z9 at *
  generalize hw1 : a * e * m + -(b * d * n * q) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz9
  grind

theorem rubi35r21Nondeg_holdsF_real : IntegrationNum1.rubi35r21Nondeg.HoldsF .real :=
  rubi35r21Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real

/-- 3.5 #23: rewriting as another integral. -/
private theorem rubi35r23Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec97.rubi35r23Nondeg.conditions
      IntegrationRec97.rubi35r23Nondeg.body IntegrationRec97.rubi35r23Nondeg.result
      IntegrationRec97.rubi35r23Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationRec97.rubi35r23Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, ⟨⟨hbc, hbd⟩, hbe⟩, hbf⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_of_closed_neg_one hbf.self_of_nhds
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∧ ¬a * x + b * P.pow (I.ln (c * P.pow x (n))) (q) = 0 ∨
    P.powDefined (x * (a * x + b * P.pow (I.ln (c * P.pow x n)) q)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf] with x hba hbb hbc hbd hbe hbf
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbe0 := K.ne_zero _ _ hbe
    have hbf0 := K.ne_of_closed_neg_one hbf
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬a = 0 ∧ ¬a * x + b * P.pow (I.ln (c * P.pow x (n))) (q) = 0 ∨
    P.powDefined (a * (a * x + b * P.pow (I.ln (c * P.pow x n)) q)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf] with x hba hbb hbc hbd hbe hbf
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbe0 := K.ne_zero _ _ hbe
    have hbf0 := K.ne_of_closed_neg_one hbf
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((chain (f := fun v => c * P.pow v n) (lc.ln _ hbb.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).fun_mul (((((hasDerivAt_id' t).const_mul _).fun_add
    ((K.hasDerivAt_comp' (f := fun v => I.ln (c * P.pow v n)) hbe.self_of_nhds
    (chain (f := fun v => c * P.pow v n) (lc.ln _ hbb.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _))).const_mul _)).const_mul _).fun_inv (by grind))).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbf h1
  generalize P.pow (I.ln (c * P.pow t n)) q = W1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W2 at *
  generalize hz6 : (a * t + b * W1) ^ 2 = z6 at *
  field_simp
  subst hz6
  grind

theorem rubi35r23Nondeg_holdsF_real : IntegrationRec97.rubi35r23Nondeg.HoldsF .real :=
  rubi35r23Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real

/-- 3.5 #20: closed form. -/
private theorem rubi35r20Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) :
    AntiderivHoldsUnderF I P "x" IntegrationNum1.rubi35r20Nondeg.conditions
      IntegrationNum1.rubi35r20Nondeg.body IntegrationNum1.rubi35r20Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi35r20Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, ⟨hbe, ⟨hbf, hbg⟩, hbh⟩, hbj⟩, hbk⟩ := hF
  obtain ⟨he1, hn1, he2, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  subst he1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  have hbg0 := lc.ln_ne _ hbg.self_of_nhds
  have hbh0 := K.ne_zero _ _ hbh.self_of_nhds
  have hbj0 := K.ne_zero _ _ hbj.self_of_nhds
  have hbk0 := K.ne_of_closed_neg_one hbk.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * P.pow x m + b * P.pow (I.ln (c * P.pow x n)) q) (p + 1)
    :=
    hbj.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine (((K.hasDerivAt_comp' (f := fun v => a * P.pow v m + b * P.pow (I.ln (c * P.pow v n)) q)
    hd1.self_of_nhds (((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).fun_add ((K.hasDerivAt_comp'
    (f := fun v => I.ln (c * P.pow v n)) hbh.self_of_nhds
    (chain (f := fun v => c * P.pow v n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _))).const_mul _))).const_mul _).mul_const _).congr_deriv ?_
  have hp1 : P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) (p + 1) = P.pow
    (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) p *
    (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) ^ 1 :=
    K.pow_shift hbj0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.ln (c * P.pow t n)) (q + (-1)) = P.pow (I.ln (c * P.pow t n)) q /
    (I.ln (c * P.pow t n)) ^ 1 := by
    rw [K.pow_shift hbh0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbh0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hbf hbg hbh hbj hbk hd1 hp1 hp2
  generalize P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) (p + 1) = W1 at *
  generalize P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) p = W2 at *
  generalize P.pow (I.ln (c * P.pow t n)) (q + (-1)) = W3 at *
  generalize P.pow (I.ln (c * P.pow t n)) q = W4 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t m = W5 at *
  generalize P.pow t n = W6 at *
  generalize hz9 : a * W5 + b * W4 = z9 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz9
  grind

theorem rubi35r20Nondeg_holdsF_real : IntegrationNum1.rubi35r20Nondeg.HoldsF .real :=
  rubi35r20Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real

/-- 3.5 #20: closed form. -/
private theorem zeroPrimitive_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) :
    AntiderivHoldsUnderF I P "x" Lp38MiscLog.zeroPrimitive.conditions
      Lp38MiscLog.zeroPrimitive.body Lp38MiscLog.zeroPrimitive.result := by
  intro env hcs t hF
  simp [Lp38MiscLog.zeroPrimitive, IntegrationNum1.rubi35r20Nondeg, CondF, DefinedF, evalF]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, ⟨hbe, ⟨hbf, hbg⟩, hbh⟩, hbj⟩, hbk⟩ := hF
  obtain ⟨he1, hn1, he2, ⟨⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩, he3⟩ := hcs
  subst he1
  subst he3
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  have hbg0 := lc.ln_ne _ hbg.self_of_nhds
  have hbh0 := K.ne_zero _ _ hbh.self_of_nhds
  have hbj0 := K.ne_zero _ _ hbj.self_of_nhds
  have hbk0 := K.ne_of_closed_neg_one hbk.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * P.pow x m + b * P.pow (I.ln (c * P.pow x n)) q) (p + 1)
    :=
    hbj.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine (((K.hasDerivAt_comp' (f := fun v => a * P.pow v m + b * P.pow (I.ln (c * P.pow v n)) q)
    hd1.self_of_nhds (((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).fun_add ((K.hasDerivAt_comp'
    (f := fun v => I.ln (c * P.pow v n)) hbh.self_of_nhds
    (chain (f := fun v => c * P.pow v n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _))).const_mul _))).const_mul _).mul_const _).congr_deriv ?_
  have hp1 : P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) (p + 1) = P.pow
    (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) p *
    (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) ^ 1 :=
    K.pow_shift hbj0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.ln (c * P.pow t n)) (q + (-1)) = P.pow (I.ln (c * P.pow t n)) q /
    (I.ln (c * P.pow t n)) ^ 1 := by
    rw [K.pow_shift hbh0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbh0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hbf hbg hbh hbj hbk hd1 hp1 hp2
  generalize P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) (p + 1) = W1 at *
  generalize P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) p = W2 at *
  generalize P.pow (I.ln (c * P.pow t n)) (q + (-1)) = W3 at *
  generalize P.pow (I.ln (c * P.pow t n)) q = W4 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t m = W5 at *
  generalize P.pow t n = W6 at *
  generalize hz9 : a * W5 + b * W4 = z9 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz9
  grind

theorem zeroPrimitive_holdsF_real : Lp38MiscLog.zeroPrimitive.HoldsF .real :=
  zeroPrimitive_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real

/-- 3.5 #21: rewriting as another integral. -/
private theorem rubi35r21NondegConstant_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" Lp38Algebra.rubi35r21NondegConstant.conditions
      Lp38Algebra.rubi35r21NondegConstant.body Lp38Algebra.rubi35r21NondegConstant.result
      Lp38Algebra.rubi35r21NondegConstant.integrals := by
  intro env hcs t hF
  simp [Lp38Algebra.rubi35r21NondegConstant, IntegrationNum1.rubi35r21Nondeg, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "CondF" = CondF, env "Lp38Algebra" = Lp38Algebra, env "a" = a, env "b" = b, env
    "c" = c, env "d" = d, env "e" = e, env "env" = env, env "m" = m, env "n" = n, env "p" = p, env
    "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, ⟨hbe, ⟨hbf, hbg⟩, hbh⟩, hbj⟩, hbk⟩ := hF
  obtain ⟨he1, hn1, hn2, ⟨⟨⟨hn3, hn4⟩, hn5⟩, hn6⟩, ⟨⟨hn7, hn8⟩, hn9⟩, -⟩ := hcs
  subst he1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  have hbg0 := lc.ln_ne _ hbg.self_of_nhds
  have hbh0 := K.ne_zero _ _ hbh.self_of_nhds
  have hbj0 := K.ne_zero _ _ hbj.self_of_nhds
  have hbk0 := K.ne_of_closed_neg_one hbk.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a * P.pow x m + b * P.pow (I.ln (c * P.pow x n)) q) (p + 1)
    :=
    hbj.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => a * P.pow v m + b * P.pow (I.ln (c * P.pow v n)) q)
    hd2.self_of_nhds (((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).fun_add ((K.hasDerivAt_comp'
    (f := fun v => I.ln (c * P.pow v n)) hbh.self_of_nhds
    (chain (f := fun v => c * P.pow v n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _))).const_mul _))).const_mul _).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) (p + 1) = P.pow
    (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) p *
    (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) ^ 1 :=
    K.pow_shift hbj0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.ln (c * P.pow t n)) (q + (-1)) = P.pow (I.ln (c * P.pow t n)) q /
    (I.ln (c * P.pow t n)) ^ 1 := by
    rw [K.pow_shift hbh0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbh0)).symm
  have hp3 : P.pow t (m + (-1)) = P.pow t m / t ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hbf hbg hbh hbj hbk hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) (p + 1) = W1 at *
  generalize P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) p = W2 at *
  generalize P.pow (I.ln (c * P.pow t n)) (q + (-1)) = W3 at *
  generalize P.pow (I.ln (c * P.pow t n)) q = W4 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t (m + (-1)) = W5 at *
  generalize P.pow t m = W6 at *
  generalize P.pow t n = W7 at *
  generalize hz9 : a * W6 + b * W4 = z9 at *
  generalize hw1 : a * e * m + -(b * d * n * q) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz9
  grind

theorem rubi35r21NondegConstant_holdsF_real : Lp38Algebra.rubi35r21NondegConstant.HoldsF .real :=
  rubi35r21NondegConstant_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real

/-- 3.5 #23: rewriting as another integral. -/
private theorem rubi35r23NondegConstant_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" Lp38Algebra.rubi35r23NondegConstant.conditions
      Lp38Algebra.rubi35r23NondegConstant.body Lp38Algebra.rubi35r23NondegConstant.result
      Lp38Algebra.rubi35r23NondegConstant.integrals := by
  intro env hcs t hF
  simp [Lp38Algebra.rubi35r23NondegConstant, IntegrationRec97.rubi35r23Nondeg, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "CondF" = CondF, env "Lp38Algebra" = Lp38Algebra, env "a" = a, env "b" = b, env
    "c" = c, env "d" = d, env "e" = e, env "env" = env, env "n" = n, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, ⟨⟨hbc, hbd⟩, hbe⟩, hbf⟩ := hF
  obtain ⟨he1, hn1, hn2, -⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_of_closed_neg_one hbf.self_of_nhds
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∧ ¬a * x + b * P.pow (I.ln (c * P.pow x (n))) (q) = 0 ∨
    P.powDefined (x * (a * x + b * P.pow (I.ln (c * P.pow x n)) q)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf] with x hba hbb hbc hbd hbe hbf
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbe0 := K.ne_zero _ _ hbe
    have hbf0 := K.ne_of_closed_neg_one hbf
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬a = 0 ∧ ¬a * x + b * P.pow (I.ln (c * P.pow x (n))) (q) = 0 ∨
    P.powDefined (a * (a * x + b * P.pow (I.ln (c * P.pow x n)) q)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf] with x hba hbb hbc hbd hbe hbf
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbe0 := K.ne_zero _ _ hbe
    have hbf0 := K.ne_of_closed_neg_one hbf
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((chain (f := fun v => c * P.pow v n) (lc.ln _ hbb.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).fun_mul (((((hasDerivAt_id' t).const_mul _).fun_add
    ((K.hasDerivAt_comp' (f := fun v => I.ln (c * P.pow v n)) hbe.self_of_nhds
    (chain (f := fun v => c * P.pow v n) (lc.ln _ hbb.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _))).const_mul _)).const_mul _).fun_inv (by grind))).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbf h1
  generalize P.pow (I.ln (c * P.pow t n)) q = W1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W2 at *
  generalize hz6 : (a * t + b * W1) ^ 2 = z6 at *
  field_simp
  subst hz6
  grind

theorem rubi35r23NondegConstant_holdsF_real : Lp38Algebra.rubi35r23NondegConstant.HoldsF .real :=
  rubi35r23NondegConstant_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real

/-- 3.4 #2: lowering `q` by 1. -/
private theorem rubi34r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi34r2Nondeg.conditions
      IntegrationNum1.rubi34r2Nondeg.body IntegrationNum1.rubi34r2Nondeg.result
      IntegrationNum1.rubi34r2Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi34r2Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_of_closed_neg_one hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow (d + e * x⁻¹) p)) (q + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.ln (c * P.pow (d + e * v⁻¹) p)) hbd.self_of_nhds
    (((chain (f := fun v => c * P.pow (d + e * v⁻¹) p) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => d + e * v⁻¹) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_inv hba0).const_mul _).const_add _)).const_mul _)).const_mul
    _).const_add _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow (d + e * t⁻¹) p)) (q + (-1)) = P.pow
    (a + b * I.ln (c * P.pow (d + e * t⁻¹) p)) q / (a + b * I.ln (c * P.pow (d + e * t⁻¹) p)) ^ 1 := by
    rw [K.pow_shift hbd0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 hp1
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t⁻¹) p)) (q + (-1)) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t⁻¹) p)) q = W2 at *
  generalize I.ln (c * P.pow (d + e * t⁻¹) p) = ln1 at *
  generalize P.pow (d + e * t⁻¹) p = W3 at *
  generalize hz2 : d + e * t⁻¹ = z2 at *
  generalize hz4 : a + b * ln1 = z4 at *
  field_simp
  subst hz2 hz4
  grind

theorem rubi34r2Nondeg_holdsF_real : IntegrationNum1.rubi34r2Nondeg.HoldsF .real :=
  rubi34r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real OrdCalc.real

omit [CharZero 𝕜] in
/-- 3.4 #28: rewriting as another integral. -/
private theorem rubi34r28Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi34r28Nondeg.conditions
      IntegrationNum1.rubi34r28Nondeg.body IntegrationNum1.rubi34r28Nondeg.result
      IntegrationNum1.rubi34r28Nondeg.integrals IntegrationNum1.rubi34r28Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi34r28Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, -, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (f + g * t), P.powDefined x n :=
    K.defined_nhds _ _ hba.self_of_nhds
  have hu2 : ∀ᶠ x in 𝓝 (f + g * t), P.powDefined (d + e * P.pow x n) p :=
    (((K.hasDerivAt_comp' (f := fun x => x) hba.self_of_nhds
      (hasDerivAt_id' (f + g * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbb.self_of_nhds)
  have hu3 : ∀ᶠ x in 𝓝 (f + g * t), I.lnDefined (c * P.pow (d + e * P.pow x n) p) :=
    ((K.hasDerivAt_comp' (f := fun x => d + e * P.pow x n) hbb.self_of_nhds
      (((K.hasDerivAt_comp' (f := fun x => x) hba.self_of_nhds
      (hasDerivAt_id' (f + g * t))).const_mul _).const_add _)).const_mul _).continuousAt.eventually
      (lc.nhds _ hbc.self_of_nhds)
  have hu4 : ∀ᶠ x in 𝓝 (f + g * t), P.powDefined (a + b * I.ln (c * P.pow (d + e * P.pow x n) p)) q
    :=
    (((chain (f := fun x => c * P.pow (d + e * P.pow x n) p) (lc.ln _ hbc.self_of_nhds)
      ((K.hasDerivAt_comp' (f := fun x => d + e * P.pow x n) hbb.self_of_nhds
      (((K.hasDerivAt_comp' (f := fun x => x) hba.self_of_nhds
      (hasDerivAt_id' (f + g * t))).const_mul _).const_add _)).const_mul _)).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hbd.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => f + g * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  clear hu1 hu2 hu3 hu4 hba hbb hbc hbd h1
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * P.pow (f + g * t) n) p)) q = W1 at *
  generalize I.ln (c * P.pow (d + e * P.pow (f + g * t) n) p) = ln1 at *
  generalize P.pow (d + e * P.pow (f + g * t) n) p = W2 at *
  generalize P.pow (f + g * t) n = W3 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz2 : d + e * W3 = z2 at *
  generalize hz4 : a + b * ln1 = z4 at *
  field_simp

theorem rubi34r28Nondeg_holdsF_real : IntegrationNum1.rubi34r28Nondeg.HoldsF .real :=
  rubi34r28Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real OrdCalc.real

/-- 3.2.1 #1: lowering `p` by 1. -/
private theorem rubi321r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi321r1Nondeg.conditions
      IntegrationNum1.rubi321r1Nondeg.body IntegrationNum1.rubi321r1Nondeg.result
      IntegrationNum1.rubi321r1Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi321r1Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨hn1, hi1, ho1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_of_closed_neg_one hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (A + B * I.ln (e * P.pow ((a + b * x) * (c + d * x)⁻¹) n))
    (p + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => A + B * I.ln (e * P.pow ((a + b * v) * (c + d * v)⁻¹) n))
    hbd.self_of_nhds (((chain (f := fun v => e * P.pow ((a + b * v) * (c + d * v)⁻¹) n)
    (lc.ln _ hbc.self_of_nhds) ((K.hasDerivAt_comp' (f := fun v => (a + b * v) * (c + d * v)⁻¹)
    hbb.self_of_nhds ((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_inv hba0))).const_mul _)).const_mul
    _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (A + B * I.ln (e * P.pow ((a + b * t) * (c + d * t)⁻¹) n)) (p + (-1)) = P.pow
    (A + B * I.ln (e * P.pow ((a + b * t) * (c + d * t)⁻¹) n)) p /
    (A + B * I.ln (e * P.pow ((a + b * t) * (c + d * t)⁻¹) n)) ^ 1 := by
    rw [K.pow_shift hbd0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 hp1
  generalize P.pow (A + B * I.ln (e * P.pow ((a + b * t) * (c + d * t)⁻¹) n)) (p + (-1)) = W1 at *
  generalize P.pow (A + B * I.ln (e * P.pow ((a + b * t) * (c + d * t)⁻¹) n)) p = W2 at *
  generalize I.ln (e * P.pow ((a + b * t) * (c + d * t)⁻¹) n) = ln1 at *
  generalize P.pow ((a + b * t) * (c + d * t)⁻¹) n = W3 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz2 : (a + b * t) * (c + d * t)⁻¹ = z2 at *
  generalize hz4 : A + B * ln1 = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1 hz2 hz4
  grind

theorem rubi321r1Nondeg_holdsF_real : IntegrationNum1.rubi321r1Nondeg.HoldsF .real :=
  rubi321r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real OrdCalc.real

/-- 3.3 #22: raising `q` by 1 and lowering `p` by 1. -/
private theorem rubi33r22Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi33r22Nondeg.conditions
      IntegrationNum1.rubi33r22Nondeg.body IntegrationNum1.rubi33r22Nondeg.result
      IntegrationNum1.rubi33r22Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi33r22Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  obtain ⟨he1, hn1, hi1, ho1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := lc.ln_ne _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f + g * P.pow x r) (q + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow (d + e * x) n)) (p + (-1)) :=
    hbf.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬d + e * x = 0 ∨ P.powDefined (d + e * x) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf] with x hba hbb hbc hbd hbe hbf
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := K.ne_zero _ _ hbd
    have hbf0 := K.ne_zero _ _ hbf
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => f + g * P.pow v r) hd1.self_of_nhds
    (((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * I.ln
    (c * P.pow (d + e * v) n)) hbf.self_of_nhds (((chain (f := fun v => c * P.pow (d + e * v) n)
    (lc.ln _ hbe.self_of_nhds) ((K.hasDerivAt_comp' (f := fun v => d + e * v) hbd.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)).const_mul _).const_add
    _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) (p + (-1)) = P.pow
    (a + b * I.ln (c * P.pow (d + e * t) n)) p / (a + b * I.ln (c * P.pow (d + e * t) n)) ^ 1 := by
    rw [K.pow_shift hbf0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbf0)).symm
  have hp2 : P.pow (f + g * P.pow t r) (q + 1) = P.pow (f + g * P.pow t r) q * (f + g * P.pow t r)
    ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow t (r + (-1)) = P.pow t r / t ^ 1 := by
    rw [K.pow_shift hbb0 r (r + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hbf hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) p = W2 at *
  generalize P.pow (f + g * P.pow t r) (q + 1) = W3 at *
  generalize I.ln (c * P.pow (d + e * t) n) = ln1 at *
  generalize P.pow (f + g * P.pow t r) q = W4 at *
  generalize P.pow (d + e * t) n = W5 at *
  generalize P.pow t (r + (-1)) = W6 at *
  generalize P.pow t r = W7 at *
  generalize hz3 : f + g * W7 = z3 at *
  generalize hz4 : d + e * t = z4 at *
  generalize hz6 : a + b * ln1 = z6 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz3 hz4 hz6
  grind

theorem rubi33r22Nondeg_holdsF_real : IntegrationNum1.rubi33r22Nondeg.HoldsF .real :=
  rubi33r22Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real OrdCalc.real

/-- 3.3 #12: splitting into two integrals. -/
private theorem rubi33r12Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" IntegrationRec106.rubi33r12Nondeg.conditions
      IntegrationRec106.rubi33r12Nondeg.body IntegrationRec106.rubi33r12Nondeg.result
      IntegrationRec106.rubi33r12Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationRec106.rubi33r12Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hn1, hl1, ho1, ⟨⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩, ⟨hn6, hn7⟩, hn8⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f + g * x) (q + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow (d + e * x) n)) (p + 1) :=
    hbd.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => f + g * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.ln (c * P.pow (d + e * v) n)) hd2.self_of_nhds
    (((chain (f := fun v => c * P.pow (d + e * v) n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => d + e * v) hbb.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)).const_mul _).const_add
    _))).mul_const _).fun_add (h1.const_mul _)).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) (p + 1) = P.pow
    (a + b * I.ln (c * P.pow (d + e * t) n)) p * (a + b * I.ln (c * P.pow (d + e * t) n)) ^ 1 :=
    K.pow_shift hbd0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f + g * t) (q + (-1)) = P.pow (f + g * t) q / (f + g * t) ^ 1 := by
    rw [K.pow_shift hba0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) p = W2 at *
  generalize I.ln (c * P.pow (d + e * t) n) = ln1 at *
  generalize P.pow (f + g * t) (q + (-1)) = W3 at *
  generalize P.pow (f + g * t) q = W4 at *
  generalize P.pow (d + e * t) n = W5 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz2 : d + e * t = z2 at *
  generalize hz4 : a + b * ln1 = z4 at *
  generalize hw1 : e * f + -(d * g) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2 hz4
  grind

theorem rubi33r12Nondeg_holdsF_real : IntegrationRec106.rubi33r12Nondeg.HoldsF .real :=
  rubi33r12Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real OrdCalc.real real_ord

/-- 3.3 #31: lowering `p` by 1. -/
private theorem rubi33r31Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec111.rubi33r31Nondeg.conditions
      IntegrationRec111.rubi33r31Nondeg.body IntegrationRec111.rubi33r31Nondeg.result
      IntegrationRec111.rubi33r31Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationRec111.rubi33r31Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩, hbf⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_of_closed_neg_one hbf.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow (d + e * x) n)) (p + (-1)) :=
    hbe.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬d + e * x = 0 ∨ P.powDefined (d + e * x) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf] with x hba hbb hbc hbd hbe hbf
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbe0 := K.ne_zero _ _ hbe
    have hbf0 := K.ne_of_closed_neg_one hbf
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((chain (f := fun v => f * P.pow v m) (lc.ln _ hbb.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).fun_pow 2).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * I.ln
    (c * P.pow (d + e * v) n)) hbe.self_of_nhds (((chain (f := fun v => c * P.pow (d + e * v) n)
    (lc.ln _ hbd.self_of_nhds) ((K.hasDerivAt_comp' (f := fun v => d + e * v) hbc.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)).const_mul _).const_add
    _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) (p + (-1)) = P.pow
    (a + b * I.ln (c * P.pow (d + e * t) n)) p / (a + b * I.ln (c * P.pow (d + e * t) n)) ^ 1 := by
    rw [K.pow_shift hbe0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbe0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbf hd1 h1 hp1
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) p = W2 at *
  generalize I.ln (c * P.pow (d + e * t) n) = ln1 at *
  generalize I.ln (f * P.pow t m) = ln2 at *
  generalize P.pow (d + e * t) n = W3 at *
  generalize P.pow t m = W4 at *
  generalize hz3 : d + e * t = z3 at *
  generalize hz5 : a + b * ln1 = z5 at *
  field_simp
  subst hz3 hz5
  grind

theorem rubi33r31Nondeg_holdsF_real : IntegrationRec111.rubi33r31Nondeg.HoldsF .real :=
  rubi33r31Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real OrdCalc.real

/-- 3.3 #9: lowering `p` by 1. -/
private theorem rubi33r9_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec161.rubi33r9.conditions
      IntegrationRec161.rubi33r9.body IntegrationRec161.rubi33r9.result
      IntegrationRec161.rubi33r9.integrals := by
  intro env hcs t hF
  simp [IntegrationRec161.rubi33r9, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨hn1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow (d + e * x) n)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬f + g * x = 0 ∨ P.powDefined (f + g * x) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd] with x hba hbb hbc hbd
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := K.ne_of_closed_neg_one hbd
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬e * f + -(d * g) = 0 ∧ ¬f + g * x = 0 ∨ P.powDefined
    ((e * f + (-(d * g))) * (f + g * x)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd] with x hba hbb hbc hbd
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := K.ne_of_closed_neg_one hbd
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.ln (c * P.pow (d + e * v) n)) hbc.self_of_nhds
    (((chain (f := fun v => c * P.pow (d + e * v) n) (lc.ln _ hbb.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => d + e * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)).const_mul _).const_add
    _))).fun_mul (((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _).fun_inv
    (by grind))).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) (p + (-1)) = P.pow
    (a + b * I.ln (c * P.pow (d + e * t) n)) p / (a + b * I.ln (c * P.pow (d + e * t) n)) ^ 1 := by
    rw [K.pow_shift hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 hp1
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) p = W2 at *
  generalize I.ln (c * P.pow (d + e * t) n) = ln1 at *
  generalize P.pow (d + e * t) n = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz3 : a + b * ln1 = z3 at *
  generalize hz4 : (f + g * t) ^ 2 = z4 at *
  generalize hw1 : e * f + -(d * g) = w1 at *
  field_simp
  subst hw1 hz1 hz3 hz4
  grind

theorem rubi33r9_holdsF_real : IntegrationRec161.rubi33r9.HoldsF .real :=
  rubi33r9_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real OrdCalc.real

omit [CharZero 𝕜] in
/-- 3.3 #1: rewriting as another integral. -/
private theorem rubi33r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi33r1Nondeg.conditions
      IntegrationNum1.rubi33r1Nondeg.body IntegrationNum1.rubi33r1Nondeg.result
      IntegrationNum1.rubi33r1Nondeg.integrals IntegrationNum1.rubi33r1Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi33r1Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  have hn1 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined x n :=
    K.defined_nhds _ _ hba.self_of_nhds
  have hu2 : ∀ᶠ x in 𝓝 (d + e * t), I.lnDefined (c * P.pow x n) :=
    ((K.hasDerivAt_comp' (f := fun x => x) hba.self_of_nhds (hasDerivAt_id' (d + e * t))).const_mul
      _).continuousAt.eventually
      (lc.nhds _ hbb.self_of_nhds)
  have hu3 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined (a + b * I.ln (c * P.pow x n)) p :=
    (((chain (f := fun x => c * P.pow x n) (lc.ln _ hbb.self_of_nhds)
      ((K.hasDerivAt_comp' (f := fun x => x) hba.self_of_nhds
      (hasDerivAt_id' (d + e * t))).const_mul _)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => d + e * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  clear hu1 hu2 hu3 hba hbb hbc h1
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) p = W1 at *
  generalize I.ln (c * P.pow (d + e * t) n) = ln1 at *
  generalize P.pow (d + e * t) n = W2 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz3 : a + b * ln1 = z3 at *
  field_simp

theorem rubi33r1Nondeg_holdsF_real : IntegrationNum1.rubi33r1Nondeg.HoldsF .real :=
  rubi33r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real

/-- 3.3 #2: rewriting as another integral. -/
private theorem rubi33r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi33r2Nondeg.conditions
      IntegrationNum1.rubi33r2Nondeg.body IntegrationNum1.rubi33r2Nondeg.result
      IntegrationNum1.rubi33r2Nondeg.integrals IntegrationNum1.rubi33r2Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi33r2Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined (f * x * d⁻¹) q :=
    (((hasDerivAt_id' (d + e * t)).const_mul _).mul_const _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (f * (d + e * t) * d⁻¹) q
      have hw := hba.self_of_nhds
      rw [show f + g * t = f * (d + e * t) * d⁻¹ by field_simp; grind] at hw
      exact K.defined_of_eq (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined x n :=
    K.defined_nhds _ _ hbb.self_of_nhds
  have hu3 : ∀ᶠ x in 𝓝 (d + e * t), I.lnDefined (c * P.pow x n) :=
    ((K.hasDerivAt_comp' (f := fun x => x) hbb.self_of_nhds (hasDerivAt_id' (d + e * t))).const_mul
      _).continuousAt.eventually
      (lc.nhds _ hbc.self_of_nhds)
  have hu4 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined (a + b * I.ln (c * P.pow x n)) p :=
    (((chain (f := fun x => c * P.pow x n) (lc.ln _ hbc.self_of_nhds)
      ((K.hasDerivAt_comp' (f := fun x => x) hbb.self_of_nhds
      (hasDerivAt_id' (d + e * t))).const_mul _)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbd.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => d + e * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : f * (d + e * t) * d⁻¹ = f + g * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hu4 hba hbb hbc hbd h1
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) p = W1 at *
  generalize I.ln (c * P.pow (d + e * t) n) = ln1 at *
  generalize P.pow (f + g * t) q = W2 at *
  generalize P.pow (d + e * t) n = W3 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz2 : d + e * t = z2 at *
  generalize hz4 : a + b * ln1 = z4 at *
  field_simp

theorem rubi33r2Nondeg_holdsF_real : IntegrationNum1.rubi33r2Nondeg.HoldsF .real :=
  rubi33r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real

/-- 3.3 #20: rewriting as another integral. -/
private theorem rubi33r20Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi33r20Nondeg.conditions
      IntegrationNum1.rubi33r20Nondeg.body IntegrationNum1.rubi33r20Nondeg.result
      IntegrationNum1.rubi33r20Nondeg.integrals IntegrationNum1.rubi33r20Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi33r20Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "i" = i, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨he1, -, hio1, -, -, hi1, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined (g * x * e⁻¹) q :=
    (((hasDerivAt_id' (d + e * t)).const_mul _).mul_const _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (g * (d + e * t) * e⁻¹) q
      have hw := hba.self_of_nhds
      rw [show f + g * t = g * (d + e * t) * e⁻¹ by field_simp; grind] at hw
      exact K.defined_of_eq (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined ((e * h + (-(d * i))) * e⁻¹ + i * x * e⁻¹) r :=
    ((((hasDerivAt_id' (d + e * t)).const_mul _).mul_const _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined ((e * h + (-(d * i))) * e⁻¹ + i * (d + e * t) * e⁻¹) r
      have hw := hbb.self_of_nhds
      rw [show h + i * t = (e * h + (-(d * i))) * e⁻¹ + i * (d + e * t) * e⁻¹ by field_simp; grind]
        at hw
      exact K.defined_of_eq (0) hw (by push_cast; ring)))
  have hu3 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined x n :=
    K.defined_nhds _ _ hbc.self_of_nhds
  have hu4 : ∀ᶠ x in 𝓝 (d + e * t), I.lnDefined (c * P.pow x n) :=
    ((K.hasDerivAt_comp' (f := fun x => x) hbc.self_of_nhds (hasDerivAt_id' (d + e * t))).const_mul
      _).continuousAt.eventually
      (lc.nhds _ hbd.self_of_nhds)
  have hu5 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined (a + b * I.ln (c * P.pow x n)) p :=
    (((chain (f := fun x => c * P.pow x n) (lc.ln _ hbd.self_of_nhds)
      ((K.hasDerivAt_comp' (f := fun x => x) hbc.self_of_nhds
      (hasDerivAt_id' (d + e * t))).const_mul _)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbe.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => d + e * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : g * (d + e * t) * e⁻¹ = f + g * t := by
    field_simp
    grind
  have ha2 : (e * h + (-(d * i))) * e⁻¹ + i * (d + e * t) * e⁻¹ = h + i * t := by
    field_simp
    grind
  simp only [ha1, ha2]
  clear hu1 hu2 hu3 hu4 hu5 hba hbb hbc hbd hbe h1
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) p = W1 at *
  generalize I.ln (c * P.pow (d + e * t) n) = ln1 at *
  generalize P.pow (f + g * t) q = W2 at *
  generalize P.pow (h + i * t) r = W3 at *
  generalize P.pow (d + e * t) n = W4 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz2 : h + i * t = z2 at *
  generalize hz3 : d + e * t = z3 at *
  generalize hz5 : a + b * ln1 = z5 at *
  field_simp

theorem rubi33r20Nondeg_holdsF_real : IntegrationNum1.rubi33r20Nondeg.HoldsF .real :=
  rubi33r20Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real

/-- 3.3 #37: rewriting as another integral. -/
private theorem rubi33r37Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi33r37Nondeg.conditions
      IntegrationNum1.rubi33r37Nondeg.body IntegrationNum1.rubi33r37Nondeg.result
      IntegrationNum1.rubi33r37Nondeg.integrals IntegrationNum1.rubi33r37Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi33r37Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "i" = i, env "j" = j, env "k" = k, env "l" = l, env "m" = m, env
    "n" = n, env "p" = p, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, hbe, hbf⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := lc.ln_ne _ hbf.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined (k * x * d⁻¹) r :=
    (((hasDerivAt_id' (d + e * t)).const_mul _).mul_const _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (k * (d + e * t) * d⁻¹) r
      have hw := hba.self_of_nhds
      rw [show k + l * t = k * (d + e * t) * d⁻¹ by field_simp; grind] at hw
      exact K.defined_of_eq (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined x n :=
    K.defined_nhds _ _ hbb.self_of_nhds
  have hu3 : ∀ᶠ x in 𝓝 (d + e * t), I.lnDefined (c * P.pow x n) :=
    ((K.hasDerivAt_comp' (f := fun x => x) hbb.self_of_nhds (hasDerivAt_id' (d + e * t))).const_mul
      _).continuousAt.eventually
      (lc.nhds _ hbc.self_of_nhds)
  have hu4 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined (a + b * I.ln (c * P.pow x n)) p :=
    (((chain (f := fun x => c * P.pow x n) (lc.ln _ hbc.self_of_nhds)
      ((K.hasDerivAt_comp' (f := fun x => x) hbb.self_of_nhds
      (hasDerivAt_id' (d + e * t))).const_mul _)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbd.self_of_nhds)
  have hu5 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined ((e * i + (-(d * j))) * e⁻¹ + j * x * e⁻¹) m :=
    ((((hasDerivAt_id' (d + e * t)).const_mul _).mul_const _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined ((e * i + (-(d * j))) * e⁻¹ + j * (d + e * t) * e⁻¹) m
      have hw := hbe.self_of_nhds
      rw [show i + j * t = (e * i + (-(d * j))) * e⁻¹ + j * (d + e * t) * e⁻¹ by field_simp; grind]
        at hw
      exact K.defined_of_eq (0) hw (by push_cast; ring)))
  have hsa1 : (e * i + (-(d * j))) * e⁻¹ + j * (d + e * t) * e⁻¹ = i + j * t := by
    field_simp
    grind
  have hu6 : ∀ᶠ x in 𝓝 (d + e * t), I.lnDefined (h * P.pow
    ((e * i + (-(d * j))) * e⁻¹ + j * x * e⁻¹) m) :=
    ((K.hasDerivAt_comp' (f := fun x => (e * i + (-(d * j))) * e⁻¹ + j * x * e⁻¹)
      (by
        show P.powDefined ((e * i + (-(d * j))) * e⁻¹ + j * (d + e * t) * e⁻¹) m
        rw [hsa1]
        exact hbe.self_of_nhds) ((((hasDerivAt_id' (d + e * t)).const_mul _).mul_const _).const_add
          _)).const_mul _).continuousAt.eventually
      (lc.nhds _ (by
      show I.lnDefined (h * P.pow ((e * i + (-(d * j))) * e⁻¹ + j * (d + e * t) * e⁻¹) m)
      rw [hsa1]
      exact hbf.self_of_nhds))
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => d + e * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : k * (d + e * t) * d⁻¹ = k + l * t := by
    field_simp
    grind
  have ha2 : (e * i + (-(d * j))) * e⁻¹ + j * (d + e * t) * e⁻¹ = i + j * t := by
    field_simp
    grind
  simp only [ha1, ha2]
  clear hu1 hu2 hu3 hu4 hu5 hu6 hba hbb hbc hbd hbe hbf h1
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) p = W1 at *
  generalize I.ln (c * P.pow (d + e * t) n) = ln1 at *
  generalize I.ln (h * P.pow (i + j * t) m) = ln2 at *
  generalize P.pow (k + l * t) r = W2 at *
  generalize P.pow (d + e * t) n = W3 at *
  generalize P.pow (i + j * t) m = W4 at *
  generalize hz1 : k + l * t = z1 at *
  generalize hz2 : d + e * t = z2 at *
  generalize hz4 : a + b * ln1 = z4 at *
  generalize hz5 : i + j * t = z5 at *
  field_simp

theorem rubi33r37Nondeg_holdsF_real : IntegrationNum1.rubi33r37Nondeg.HoldsF .real :=
  rubi33r37Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real

omit [CharZero 𝕜] in
/-- 3.3 #46: rewriting as another integral. -/
private theorem rubi33r46Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) :
    AntiderivSubstHoldsF I P "x" IntegrationNum1.rubi33r46Nondeg.conditions
      IntegrationNum1.rubi33r46Nondeg.body IntegrationNum1.rubi33r46Nondeg.result
      IntegrationNum1.rubi33r46Nondeg.integrals IntegrationNum1.rubi33r46Nondeg.substs := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi33r46Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "i" = i, env "j" = j, env "k" = k, env "l" = l, env "m" = m, env
    "n" = n, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨hi1, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := lc.ln_ne _ hbe.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (k + l * t), P.powDefined x r :=
    K.defined_nhds _ _ hba.self_of_nhds
  have hu2 : ∀ᶠ x in 𝓝 (k + l * t), P.powDefined ((d * l + (-(e * k))) * l⁻¹ + e * x * l⁻¹) n :=
    ((((hasDerivAt_id' (k + l * t)).const_mul _).mul_const _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined ((d * l + (-(e * k))) * l⁻¹ + e * (k + l * t) * l⁻¹) n
      have hw := hbb.self_of_nhds
      rw [show d + e * t = (d * l + (-(e * k))) * l⁻¹ + e * (k + l * t) * l⁻¹ by field_simp; grind]
        at hw
      exact K.defined_of_eq (0) hw (by push_cast; ring)))
  have hsa1 : (d * l + (-(e * k))) * l⁻¹ + e * (k + l * t) * l⁻¹ = d + e * t := by
    field_simp
    grind
  have hu3 : ∀ᶠ x in 𝓝 (k + l * t), I.lnDefined (c * P.pow
    ((d * l + (-(e * k))) * l⁻¹ + e * x * l⁻¹) n) :=
    ((K.hasDerivAt_comp' (f := fun x => (d * l + (-(e * k))) * l⁻¹ + e * x * l⁻¹)
      (by
        show P.powDefined ((d * l + (-(e * k))) * l⁻¹ + e * (k + l * t) * l⁻¹) n
        rw [hsa1]
        exact hbb.self_of_nhds) ((((hasDerivAt_id' (k + l * t)).const_mul _).mul_const _).const_add
          _)).const_mul _).continuousAt.eventually
      (lc.nhds _ (by
      show I.lnDefined (c * P.pow ((d * l + (-(e * k))) * l⁻¹ + e * (k + l * t) * l⁻¹) n)
      rw [hsa1]
      exact hbc.self_of_nhds))
  have hu4 : ∀ᶠ x in 𝓝 (k + l * t), P.powDefined ((i * l + (-(j * k))) * l⁻¹ + j * x * l⁻¹) m :=
    ((((hasDerivAt_id' (k + l * t)).const_mul _).mul_const _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined ((i * l + (-(j * k))) * l⁻¹ + j * (k + l * t) * l⁻¹) m
      have hw := hbd.self_of_nhds
      rw [show i + j * t = (i * l + (-(j * k))) * l⁻¹ + j * (k + l * t) * l⁻¹ by field_simp; grind]
        at hw
      exact K.defined_of_eq (0) hw (by push_cast; ring)))
  have hsa2 : (i * l + (-(j * k))) * l⁻¹ + j * (k + l * t) * l⁻¹ = i + j * t := by
    field_simp
    grind
  have hu5 : ∀ᶠ x in 𝓝 (k + l * t), I.lnDefined (h * P.pow
    ((i * l + (-(j * k))) * l⁻¹ + j * x * l⁻¹) m) :=
    ((K.hasDerivAt_comp' (f := fun x => (i * l + (-(j * k))) * l⁻¹ + j * x * l⁻¹)
      (by
        show P.powDefined ((i * l + (-(j * k))) * l⁻¹ + j * (k + l * t) * l⁻¹) m
        rw [hsa2]
        exact hbd.self_of_nhds) ((((hasDerivAt_id' (k + l * t)).const_mul _).mul_const _).const_add
          _)).const_mul _).continuousAt.eventually
      (lc.nhds _ (by
      show I.lnDefined (h * P.pow ((i * l + (-(j * k))) * l⁻¹ + j * (k + l * t) * l⁻¹) m)
      rw [hsa2]
      exact hbe.self_of_nhds))
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => k + l * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : (d * l + (-(e * k))) * l⁻¹ + e * (k + l * t) * l⁻¹ = d + e * t := by
    field_simp
    grind
  have ha2 : (i * l + (-(j * k))) * l⁻¹ + j * (k + l * t) * l⁻¹ = i + j * t := by
    field_simp
    grind
  simp only [ha1, ha2]
  clear hu1 hu2 hu3 hu4 hu5 hba hbb hbc hbd hbe h1
  generalize I.ln (c * P.pow (d + e * t) n) = ln1 at *
  generalize I.ln (h * P.pow (i + j * t) m) = ln2 at *
  generalize P.pow (k + l * t) r = W1 at *
  generalize P.pow (d + e * t) n = W2 at *
  generalize P.pow (i + j * t) m = W3 at *
  generalize hz1 : k + l * t = z1 at *
  generalize hz2 : d + e * t = z2 at *
  generalize hz4 : i + j * t = z4 at *
  field_simp

theorem rubi33r46Nondeg_holdsF_real : IntegrationNum1.rubi33r46Nondeg.HoldsF .real :=
  rubi33r46Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real

/-- 3.2.3 #8: splitting into two integrals. -/
private theorem rubi323r8Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationRec107.rubi323r8Nondeg.conditions
      IntegrationRec107.rubi323r8Nondeg.body IntegrationRec107.rubi323r8Nondeg.result
      IntegrationRec107.rubi323r8Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationRec107.rubi323r8Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "i" = i, env "j" = j, env "k" = k, env "m" = m, env "n" = n, env
    "p" = p, env "q" = q, env "r" = r, env "s" = s, env "t" = t_ at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, ⟨⟨hbd, hbe⟩, hbf⟩, hbg⟩, hbh⟩ := hF
  obtain ⟨hn1, he1, hi1, ho1, ⟨⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩, hn6, hn7, hn8⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  have hbg0 := lc.ln_ne _ hbg.self_of_nhds
  have hbh0 := K.ne_of_closed_neg_one hbh.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (s + t_ * I.ln (i * P.pow (g + h * x) n)) (m + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 ∨ P.powDefined (a + b * x) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf, hbg, hbh] with x hba hbb hbc hbd hbe hbf hbg hbh
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := K.ne_zero _ _ hbd
    have hbe0 := K.ne_zero _ _ hbe
    have hbf0 := K.ne_zero _ _ hbf
    have hbh0 := K.ne_of_closed_neg_one hbh
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬c + d * x = 0 ∨ P.powDefined (c + d * x) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf, hbg, hbh] with x hba hbb hbc hbd hbe hbf hbg hbh
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := K.ne_zero _ _ hbd
    have hbe0 := K.ne_zero _ _ hbe
    have hbf0 := K.ne_zero _ _ hbf
    have hbh0 := K.ne_of_closed_neg_one hbh
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => s + t_ * I.ln (i * P.pow (g + h * v) n))
    hd1.self_of_nhds (((chain (f := fun v => i * P.pow (g + h * v) n) (lc.ln _ hbb.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => g + h * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)).const_mul _).const_add
    _)).fun_mul (chain (f := fun v => e * P.pow (f * P.pow (a + b * v) p * P.pow (c + d * v) q) r)
    (lc.ln _ hbg.self_of_nhds) ((K.hasDerivAt_comp' (f := fun v => f * P.pow (a + b * v) p * P.pow
    (c + d * v) q) hbf.self_of_nhds (((K.hasDerivAt_comp' (f := fun v => a + b * v)
    hbd.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => c + d * v) hbe.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)))).const_mul _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (s + t_ * I.ln (i * P.pow (g + h * t) n)) (m + 1) = P.pow
    (s + t_ * I.ln (i * P.pow (g + h * t) n)) m * (s + t_ * I.ln (i * P.pow (g + h * t) n)) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbf hbg hbh hd1 h1 h2 hp1
  generalize I.ln (e * P.pow (f * P.pow (a + b * t) p * P.pow (c + d * t) q) r) = ln1 at *
  generalize P.pow (f * P.pow (a + b * t) p * P.pow (c + d * t) q) r = W1 at *
  generalize P.pow (s + t_ * I.ln (i * P.pow (g + h * t) n)) (m + 1) = W2 at *
  generalize P.pow (s + t_ * I.ln (i * P.pow (g + h * t) n)) m = W3 at *
  generalize I.ln (i * P.pow (g + h * t) n) = ln2 at *
  generalize P.pow (g + h * t) n = W4 at *
  generalize P.pow (a + b * t) p = W5 at *
  generalize P.pow (c + d * t) q = W6 at *
  generalize hz1 : g + h * t = z1 at *
  generalize hz3 : s + t_ * ln2 = z3 at *
  generalize hz4 : a + b * t = z4 at *
  generalize hz5 : c + d * t = z5 at *
  have hbf_f : f ≠ 0 := by
    rintro rfl
    simp at hbf0
  have hbf_W5 : W5 ≠ 0 := by
    rintro rfl
    simp at hbf0
  have hbf_W6 : W6 ≠ 0 := by
    rintro rfl
    simp at hbf0
  generalize hz8 : j + k * t = z8 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz3 hz4 hz5 hz8
  grind

theorem rubi323r8Nondeg_holdsF_real : IntegrationRec107.rubi323r8Nondeg.HoldsF .real :=
  rubi323r8Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real OrdCalc.real

/-- 3.2.2 #1: rewriting as another integral. -/
private theorem rubi322r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi322r1Nondeg.conditions
      IntegrationNum1.rubi322r1Nondeg.body IntegrationNum1.rubi322r1Nondeg.result
      IntegrationNum1.rubi322r1Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi322r1Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "g" = g, env "h" = h, env "i" = i, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hn1, he1, he2, hi1, ho1, ⟨hn2, hn3⟩, ⟨hn4, hn5⟩, hn6⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f + g * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => f + g * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (((chain (f := fun v => e * P.pow ((a + b * v) * (c + d * v)⁻¹) n) (lc.ln _ hbd.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => (a + b * v) * (c + d * v)⁻¹) hbc.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_inv hbb0))).const_mul _)).const_mul
    _).const_add _)).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (f + g * t) (m + 1) = P.pow (f + g * t) m * (f + g * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 hp1
  generalize I.ln (e * P.pow ((a + b * t) * (c + d * t)⁻¹) n) = ln1 at *
  generalize P.pow ((a + b * t) * (c + d * t)⁻¹) n = W1 at *
  generalize P.pow (f + g * t) (m + 1) = W2 at *
  generalize P.pow (f + g * t) m = W3 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : (a + b * t) * (c + d * t)⁻¹ = z3 at *
  obtain rfl : f = a * g * b⁻¹ := by field_simp; linear_combination he1
  obtain rfl : h = c * i * d⁻¹ := by field_simp; linear_combination he2
  have hab : a + t * b ≠ 0 := by
    rw [mul_comm t b]
    exact left_ne_zero_of_mul hbc0
  have hab' : a + b * t ≠ 0 := left_ne_zero_of_mul hbc0
  have hee : e ≠ 0 := left_ne_zero_of_mul hbd0
  have hWW : W1 ≠ 0 := right_ne_zero_of_mul hbd0
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2 hz3
  grind

theorem rubi322r1Nondeg_holdsF_real : IntegrationNum1.rubi322r1Nondeg.HoldsF .real :=
  rubi322r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real OrdCalc.real

/-- 3.1.2 #11, the form with a power weight, fails at `c = d = -1`, `n = q = 1`, `m = 1/2`, `a = p
  = 1`,
`b = 0` and `x = -1`: the integrand contains `(-x) ^ (1/2)`, the new integral `x ^ (1/2)`. -/
theorem powerWeight_counterexample_holdsF_real : ¬LogWeight.powerWeight.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "c" ∨ s = "d" then -1 else if s = "m" then 2⁻¹ else
    if s = "b" then 0 else 1
  have hcs : ∀ c ∈ LogWeight.powerWeight.conditions, CondF Interp.real PowerExt.real env c := by
    simp [LogWeight.powerWeight]
  have hx0 : ∀ᶠ x in 𝓝 (-1 : ℝ), x ≠ 0 := isOpen_ne.mem_nhds (by norm_num)
  have hx1 : ∀ᶠ x in 𝓝 (-1 : ℝ), 0 < -x :=
    (isOpen_lt continuous_const continuous_neg).mem_nhds (by norm_num)
  have hF : ∀ᶠ v in 𝓝 (-1 : ℝ), DefinedF Interp.real PowerExt.real
      (Function.update env "x" v) LogWeight.powerWeight.body := by
    filter_upwards [hx0, hx1] with x h0 h1
    have e1 : PowerExt.real.pow x 1 = x := PowerCalc.real.pow_one x
    have d1 := PowerCalc.real.defined_one h0
    have d2 : PowerExt.real.powDefined (-x) 2⁻¹ := Or.inl h1
    have d3 := PowerCalc.real.defined_one (one_ne_zero (α := ℝ))
    have d4 : Interp.real.lnDefined (-x) := h1
    simp [LogWeight.powerWeight, LogWeight.logPower, LogWeight.logTerm, DefinedF, evalF, env,
      Function.update, e1]
    exact ⟨⟨d1, d2⟩, ⟨d1, d4⟩, d3⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [LogWeight.powerWeight, LogWeight.logPower, LogWeight.logTerm, DefinedF, evalF, env,
    Function.update] at hI
  rcases hI.1 with h | ⟨-, k, hk⟩
  · linarith
  · have h2 : (2 * k : ℝ) = 1 := by rw [← hk]; norm_num
    have h3 : 2 * k = 1 := by exact_mod_cast h2
    omega

/-- 3.1.2 #11, the form with a power weight, fails over `ℂ` at `c = d = -1`, `n = q = 1`, `m =
  1/2`, `a = p = 1`,
`b = 0` and `x = -1`: the integrand contains `(-x) ^ (1/2)`, the new integral `x ^ (1/2)`. -/
theorem powerWeight_counterexample_holdsF_complex : ¬LogWeight.powerWeight.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "c" ∨ s = "d" then -1 else if s = "m" then 2⁻¹ else
    if s = "b" then 0 else 1
  have hcs : ∀ c ∈ LogWeight.powerWeight.conditions, CondF Interp.complex PowerExt.complex env c :=
    by
    simp [LogWeight.powerWeight]
  have hx0 : ∀ᶠ x in 𝓝 (-1 : ℂ), x ≠ 0 := isOpen_ne.mem_nhds (by norm_num)
  have hx1 : ∀ᶠ x in 𝓝 (-1 : ℂ), 0 < (-x).re :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_neg)).mem_nhds (by norm_num)
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) LogWeight.powerWeight.body := by
    filter_upwards [hx0, hx1] with x h0 h1
    have e1 : PowerExt.complex.pow x 1 = x := PowerCalc.complex.pow_one x
    have d1 := PowerCalc.complex.defined_one h0
    have d2 : PowerExt.complex.powDefined (-x) 2⁻¹ := Or.inl (Or.inl h1)
    have d3 := PowerCalc.complex.defined_one (one_ne_zero (α := ℂ))
    have d4 : Interp.complex.lnDefined (-x) := neg_ne_zero.2 h0
    simp [LogWeight.powerWeight, LogWeight.logPower, LogWeight.logTerm, DefinedF, evalF, env,
      Function.update, e1]
    exact ⟨⟨d1, d2⟩, ⟨d1, d4⟩, d3⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [LogWeight.powerWeight, LogWeight.logPower, LogWeight.logTerm, DefinedF, evalF, env,
    Function.update] at hI
  rcases hI.1 with h | ⟨-, k, hk⟩
  · simp [Complex.mem_slitPlane_iff] at h; linarith
  · have h2 : (2 * k : ℂ) = 1 := by rw [← hk]; norm_num
    have h3 : 2 * k = 1 := by exact_mod_cast h2
    omega

end OSR.Rubi.Section3
