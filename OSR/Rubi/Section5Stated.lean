module

public import OSR.FractionalPower.InverseFunctions
public import OSR.Rubi.Stated.Section5_1_2
public import OSR.Rubi.Stated.Section5_1_3
public import OSR.Rubi.Stated.Section5_1_4
public import OSR.Rubi.Stated.Section5_1_5
public import OSR.Rubi.Stated.Section5_3_1
public import OSR.Rubi.Stated.Section5_3_2
public import OSR.Rubi.Stated.Section5_3_3
public import OSR.Rubi.Stated.Section5_3_4
public import OSR.Rubi.Stated.Section5_3_5
public import OSR.Rubi.Stated.Section5_3_7
public import OSR.Rubi.Stated.Section5_5_1
public import OSR.Rubi.Stated.Section5_5_2

@[expose] public section

/-! # RUBI chapter 5: inverse trigonometric functions, mechanically stated rules

Proofs under `fractional_powers/1` of rules stated in `OSR/Rubi/Stated/`. -/

namespace OSR.Rubi.Section5Stated

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

private theorem real_ord : (∀ a, Interp.real.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
    ∀ a, Interp.real.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0 := by
  refine ⟨fun a (h : 1 < a) => ⟨?_, ?_, ?_⟩, fun a (h : a < -1) => ⟨?_, ?_, ?_⟩⟩ <;> intro h0 <;>
    linarith

variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 5.1.2 #13: rewriting as the same integral. -/
private theorem rubi512r13_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_1_2.rubi512r13.conditions
      Rubi.Section5_1_2.rubi512r13.body Rubi.Section5_1_2.rubi512r13.result
      Rubi.Section5_1_2.rubi512r13.integrals := by
  intro env _ t hF
  simp [Rubi.Section5_1_2.rubi512r13, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi512r13_holdsF_real : Rubi.Section5_1_2.rubi512r13.HoldsF .real :=
  rubi512r13_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi512r13_holdsF_complex : Rubi.Section5_1_2.rubi512r13.HoldsF .complex :=
  rubi512r13_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 5.1.2 #14: rewriting as the same integral. -/
private theorem rubi512r14_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_1_2.rubi512r14.conditions
      Rubi.Section5_1_2.rubi512r14.body Rubi.Section5_1_2.rubi512r14.result
      Rubi.Section5_1_2.rubi512r14.integrals := by
  intro env _ t hF
  simp [Rubi.Section5_1_2.rubi512r14, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi512r14_holdsF_real : Rubi.Section5_1_2.rubi512r14.HoldsF .real :=
  rubi512r14_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi512r14_holdsF_complex : Rubi.Section5_1_2.rubi512r14.HoldsF .complex :=
  rubi512r14_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 5.1.3 #19: rewriting as another integral. -/
private theorem rubi513r19_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_1_3.rubi513r19.conditions
      Rubi.Section5_1_3.rubi513r19.body Rubi.Section5_1_3.rubi513r19.result
      Rubi.Section5_1_3.rubi513r19.integrals := by
  intro env hcs t hF
  simp [Rubi.Section5_1_3.rubi513r19, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hn1, hi1, -, -⟩ := hcs
  have hbbn := ic.arcsin_mul_near (r := fun x => 1 + (-(c * x) ^ 2)) hbb (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c * x) ^ 2)) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c * x) ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c * x) ^ 2)) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne hbbr3.self_of_nhds (K.ne_of_closed_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_of_closed_neg_one hbbs3.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbbr3 hbbs3 h1
  generalize P.pow (a + b * I.fn Op1.arcsin (c * t)) n = W1 at *
  generalize I.root (1 + (-(c * t) ^ 2)) 2 = z1 at *
  generalize P.pow (d + e * t ^ 2) p = W2 at *
  generalize I.fn Op1.arcsin (c * t) = z2 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hz3 : a + b * z2 = z3 at *
  generalize hw1 : c ^ 2 * d + e = w1 at *
  field_simp

theorem rubi513r19_holdsF_real : Rubi.Section5_1_3.rubi513r19.HoldsF .real :=
  rubi513r19_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rubi513r19_holdsF_complex : Rubi.Section5_1_3.rubi513r19.HoldsF .complex :=
  rubi513r19_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

omit [CharZero 𝕜] in
/-- 5.1.3 #20: rewriting as another integral. -/
private theorem rubi513r20_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_1_3.rubi513r20.conditions
      Rubi.Section5_1_3.rubi513r20.body Rubi.Section5_1_3.rubi513r20.result
      Rubi.Section5_1_3.rubi513r20.integrals := by
  intro env hcs t hF
  simp [Rubi.Section5_1_3.rubi513r20, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hn1, hi1, -, -⟩ := hcs
  have hbbn := ic.arcsin_mul_near (r := fun x => 1 + (-(c * x) ^ 2))
    (hbb.mono fun x h => (ic.arccos_iff _).1 h) (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c * x) ^ 2)) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c * x) ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c * x) ^ 2)) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne hbbr3.self_of_nhds (K.ne_of_closed_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_of_closed_neg_one hbbs3.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbbr3 hbbs3 h1
  generalize P.pow (a + b * I.fn Op1.arccos (c * t)) n = W1 at *
  generalize I.root (1 + (-(c * t) ^ 2)) 2 = z1 at *
  generalize P.pow (d + e * t ^ 2) p = W2 at *
  generalize I.fn Op1.arccos (c * t) = z2 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hz3 : a + b * z2 = z3 at *
  generalize hw1 : c ^ 2 * d + e = w1 at *
  field_simp

theorem rubi513r20_holdsF_real : Rubi.Section5_1_3.rubi513r20.HoldsF .real :=
  rubi513r20_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rubi513r20_holdsF_complex : Rubi.Section5_1_3.rubi513r20.HoldsF .complex :=
  rubi513r20_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

omit [CharZero 𝕜] in
/-- 5.1.3 #21: rewriting as the same integral. -/
private theorem rubi513r21_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_1_3.rubi513r21.conditions
      Rubi.Section5_1_3.rubi513r21.body Rubi.Section5_1_3.rubi513r21.result
      Rubi.Section5_1_3.rubi513r21.integrals := by
  intro env _ t hF
  simp [Rubi.Section5_1_3.rubi513r21, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi513r21_holdsF_real : Rubi.Section5_1_3.rubi513r21.HoldsF .real :=
  rubi513r21_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi513r21_holdsF_complex : Rubi.Section5_1_3.rubi513r21.HoldsF .complex :=
  rubi513r21_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 5.1.3 #22: rewriting as the same integral. -/
private theorem rubi513r22_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_1_3.rubi513r22.conditions
      Rubi.Section5_1_3.rubi513r22.body Rubi.Section5_1_3.rubi513r22.result
      Rubi.Section5_1_3.rubi513r22.integrals := by
  intro env _ t hF
  simp [Rubi.Section5_1_3.rubi513r22, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi513r22_holdsF_real : Rubi.Section5_1_3.rubi513r22.HoldsF .real :=
  rubi513r22_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi513r22_holdsF_complex : Rubi.Section5_1_3.rubi513r22.HoldsF .complex :=
  rubi513r22_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 5.1.4 #47: rewriting as another integral. -/
private theorem rubi514r47_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_1_4.rubi514r47.conditions
      Rubi.Section5_1_4.rubi514r47.body Rubi.Section5_1_4.rubi514r47.result
      Rubi.Section5_1_4.rubi514r47.integrals := by
  intro env hcs t hF
  simp [Rubi.Section5_1_4.rubi514r47, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hn1, hi1, ho1, hi2, hi3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbcn := ic.arcsin_mul_near (r := fun x => 1 + (-(c * x) ^ 2)) hbc (fun x => by ring)
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c * x) ^ 2)) 2 := hbcn.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c * x) ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c * x) ^ 2)) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne hbcr4.self_of_nhds (K.ne_of_closed_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_of_closed_neg_one hbcs4.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbcr4 hbcs4 h1
  generalize P.pow (a + b * I.fn Op1.arcsin (c * t)) n = W1 at *
  generalize I.root (1 + (-(c * t) ^ 2)) 2 = z1 at *
  generalize P.pow (d + e * t ^ 2) p = W2 at *
  generalize I.fn Op1.arcsin (c * t) = z2 at *
  generalize P.pow (f * t) m = W3 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz4 : a + b * z2 = z4 at *
  generalize hw1 : c ^ 2 * d + e = w1 at *
  field_simp

theorem rubi514r47_holdsF_real : Rubi.Section5_1_4.rubi514r47.HoldsF .real :=
  rubi514r47_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rubi514r47_holdsF_complex : Rubi.Section5_1_4.rubi514r47.HoldsF .complex :=
  rubi514r47_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 5.1.4 #48: rewriting as another integral. -/
private theorem rubi514r48_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_1_4.rubi514r48.conditions
      Rubi.Section5_1_4.rubi514r48.body Rubi.Section5_1_4.rubi514r48.result
      Rubi.Section5_1_4.rubi514r48.integrals := by
  intro env hcs t hF
  simp [Rubi.Section5_1_4.rubi514r48, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hn1, hi1, ho1, hi2, hi3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbcn := ic.arcsin_mul_near (r := fun x => 1 + (-(c * x) ^ 2))
    (hbc.mono fun x h => (ic.arccos_iff _).1 h) (fun x => by ring)
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c * x) ^ 2)) 2 := hbcn.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c * x) ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c * x) ^ 2)) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne hbcr4.self_of_nhds (K.ne_of_closed_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_of_closed_neg_one hbcs4.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbcr4 hbcs4 h1
  generalize P.pow (a + b * I.fn Op1.arccos (c * t)) n = W1 at *
  generalize I.root (1 + (-(c * t) ^ 2)) 2 = z1 at *
  generalize P.pow (d + e * t ^ 2) p = W2 at *
  generalize I.fn Op1.arccos (c * t) = z2 at *
  generalize P.pow (f * t) m = W3 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz4 : a + b * z2 = z4 at *
  generalize hw1 : c ^ 2 * d + e = w1 at *
  field_simp

theorem rubi514r48_holdsF_real : Rubi.Section5_1_4.rubi514r48.HoldsF .real :=
  rubi514r48_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rubi514r48_holdsF_complex : Rubi.Section5_1_4.rubi514r48.HoldsF .complex :=
  rubi514r48_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 5.1.4 #49: rewriting as the same integral. -/
private theorem rubi514r49_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_1_4.rubi514r49.conditions
      Rubi.Section5_1_4.rubi514r49.body Rubi.Section5_1_4.rubi514r49.result
      Rubi.Section5_1_4.rubi514r49.integrals := by
  intro env _ t hF
  simp [Rubi.Section5_1_4.rubi514r49, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi514r49_holdsF_real : Rubi.Section5_1_4.rubi514r49.HoldsF .real :=
  rubi514r49_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi514r49_holdsF_complex : Rubi.Section5_1_4.rubi514r49.HoldsF .complex :=
  rubi514r49_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 5.1.4 #50: rewriting as the same integral. -/
private theorem rubi514r50_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_1_4.rubi514r50.conditions
      Rubi.Section5_1_4.rubi514r50.body Rubi.Section5_1_4.rubi514r50.result
      Rubi.Section5_1_4.rubi514r50.integrals := by
  intro env _ t hF
  simp [Rubi.Section5_1_4.rubi514r50, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi514r50_holdsF_real : Rubi.Section5_1_4.rubi514r50.HoldsF .real :=
  rubi514r50_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi514r50_holdsF_complex : Rubi.Section5_1_4.rubi514r50.HoldsF .complex :=
  rubi514r50_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 5.1.5 #5: rewriting as the same integral. -/
private theorem rubi515r5_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_1_5.rubi515r5.conditions
      Rubi.Section5_1_5.rubi515r5.body Rubi.Section5_1_5.rubi515r5.result
      Rubi.Section5_1_5.rubi515r5.integrals := by
  intro env hcs t hF
  simp [Rubi.Section5_1_5.rubi515r5, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi515r5_holdsF_real : Rubi.Section5_1_5.rubi515r5.HoldsF .real :=
  rubi515r5_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi515r5_holdsF_complex : Rubi.Section5_1_5.rubi515r5.HoldsF .complex :=
  rubi515r5_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 5.1.5 #6: rewriting as the same integral. -/
private theorem rubi515r6_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_1_5.rubi515r6.conditions
      Rubi.Section5_1_5.rubi515r6.body Rubi.Section5_1_5.rubi515r6.result
      Rubi.Section5_1_5.rubi515r6.integrals := by
  intro env hcs t hF
  simp [Rubi.Section5_1_5.rubi515r6, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi515r6_holdsF_real : Rubi.Section5_1_5.rubi515r6.HoldsF .real :=
  rubi515r6_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi515r6_holdsF_complex : Rubi.Section5_1_5.rubi515r6.HoldsF .complex :=
  rubi515r6_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 5.1.5 #13: rewriting as another integral. -/
private theorem rubi515r13_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_1_5.rubi515r13.conditions
      Rubi.Section5_1_5.rubi515r13.body Rubi.Section5_1_5.rubi515r13.result
      Rubi.Section5_1_5.rubi515r13.integrals := by
  intro env hcs t hF
  simp [Rubi.Section5_1_5.rubi515r13, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hi1, ho1, hi2, ho2, hi3, ho3, -, -, -, -⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have ho3n := oc.ne _ _ ho3
  have hbcn := ic.arcsin_mul_near (r := fun x => 1 + (-(c * x) ^ 2)) hbc (fun x => by ring)
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c * x) ^ 2)) 2 := hbcn.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c * x) ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c * x) ^ 2)) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne hbcr4.self_of_nhds (K.ne_of_closed_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_of_closed_neg_one hbcs4.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbcr4 hbcs4 h1
  generalize P.pow (a + b * I.fn Op1.arcsin (c * t)) n = W1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p = W2 at *
  generalize I.root (1 + (-(c * t) ^ 2)) 2 = z1 at *
  generalize I.fn Op1.arcsin (c * t) = z2 at *
  generalize P.pow (f + g * t) m = W3 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  have hfa2 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz1 : f + g * t = z1 at *
  generalize hz4 : a + b * z2 = z4 at *
  field_simp

theorem rubi515r13_holdsF_real : Rubi.Section5_1_5.rubi515r13.HoldsF .real :=
  rubi515r13_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rubi515r13_holdsF_complex : Rubi.Section5_1_5.rubi515r13.HoldsF .complex :=
  rubi515r13_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

/-- 5.1.5 #14: rewriting as another integral. -/
private theorem rubi515r14_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_1_5.rubi515r14.conditions
      Rubi.Section5_1_5.rubi515r14.body Rubi.Section5_1_5.rubi515r14.result
      Rubi.Section5_1_5.rubi515r14.integrals := by
  intro env hcs t hF
  simp [Rubi.Section5_1_5.rubi515r14, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hi1, ho1, hi2, ho2, hi3, ho3, -, -, -, -⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have ho3n := oc.ne _ _ ho3
  have hbcn := ic.arcsin_mul_near (r := fun x => 1 + (-(c * x) ^ 2))
    (hbc.mono fun x h => (ic.arccos_iff _).1 h) (fun x => by ring)
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c * x) ^ 2)) 2 := hbcn.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c * x) ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c * x) ^ 2)) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne hbcr4.self_of_nhds (K.ne_of_closed_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_of_closed_neg_one hbcs4.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbcr4 hbcs4 h1
  generalize P.pow (a + b * I.fn Op1.arccos (c * t)) n = W1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p = W2 at *
  generalize I.root (1 + (-(c * t) ^ 2)) 2 = z1 at *
  generalize I.fn Op1.arccos (c * t) = z2 at *
  generalize P.pow (f + g * t) m = W3 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  have hfa2 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz1 : f + g * t = z1 at *
  generalize hz4 : a + b * z2 = z4 at *
  field_simp

theorem rubi515r14_holdsF_real : Rubi.Section5_1_5.rubi515r14.HoldsF .real :=
  rubi515r14_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rubi515r14_holdsF_complex : Rubi.Section5_1_5.rubi515r14.HoldsF .complex :=
  rubi515r14_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 5.1.5 #33: rewriting as the same integral. -/
private theorem rubi515r33_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_1_5.rubi515r33.conditions
      Rubi.Section5_1_5.rubi515r33.body Rubi.Section5_1_5.rubi515r33.result
      Rubi.Section5_1_5.rubi515r33.integrals := by
  intro env hcs t hF
  simp [Rubi.Section5_1_5.rubi515r33, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi515r33_holdsF_real : Rubi.Section5_1_5.rubi515r33.HoldsF .real :=
  rubi515r33_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi515r33_holdsF_complex : Rubi.Section5_1_5.rubi515r33.HoldsF .complex :=
  rubi515r33_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 5.1.5 #34: rewriting as the same integral. -/
private theorem rubi515r34_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_1_5.rubi515r34.conditions
      Rubi.Section5_1_5.rubi515r34.body Rubi.Section5_1_5.rubi515r34.result
      Rubi.Section5_1_5.rubi515r34.integrals := by
  intro env hcs t hF
  simp [Rubi.Section5_1_5.rubi515r34, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi515r34_holdsF_real : Rubi.Section5_1_5.rubi515r34.HoldsF .real :=
  rubi515r34_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi515r34_holdsF_complex : Rubi.Section5_1_5.rubi515r34.HoldsF .complex :=
  rubi515r34_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 5.1.5 #39: rewriting as the same integral. -/
private theorem rubi515r39_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_1_5.rubi515r39.conditions
      Rubi.Section5_1_5.rubi515r39.body Rubi.Section5_1_5.rubi515r39.result
      Rubi.Section5_1_5.rubi515r39.integrals := by
  intro env _ t hF
  simp [Rubi.Section5_1_5.rubi515r39, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi515r39_holdsF_real : Rubi.Section5_1_5.rubi515r39.HoldsF .real :=
  rubi515r39_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi515r39_holdsF_complex : Rubi.Section5_1_5.rubi515r39.HoldsF .complex :=
  rubi515r39_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 5.1.5 #40: rewriting as the same integral. -/
private theorem rubi515r40_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_1_5.rubi515r40.conditions
      Rubi.Section5_1_5.rubi515r40.body Rubi.Section5_1_5.rubi515r40.result
      Rubi.Section5_1_5.rubi515r40.integrals := by
  intro env _ t hF
  simp [Rubi.Section5_1_5.rubi515r40, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi515r40_holdsF_real : Rubi.Section5_1_5.rubi515r40.HoldsF .real :=
  rubi515r40_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi515r40_holdsF_complex : Rubi.Section5_1_5.rubi515r40.HoldsF .complex :=
  rubi515r40_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 5.3.1 #7: rewriting as the same integral. -/
private theorem rubi531r7_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_3_1.rubi531r7.conditions
      Rubi.Section5_3_1.rubi531r7.body Rubi.Section5_3_1.rubi531r7.result
      Rubi.Section5_3_1.rubi531r7.integrals := by
  intro env _ t hF
  simp [Rubi.Section5_3_1.rubi531r7, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi531r7_holdsF_real : Rubi.Section5_3_1.rubi531r7.HoldsF .real :=
  rubi531r7_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi531r7_holdsF_complex : Rubi.Section5_3_1.rubi531r7.HoldsF .complex :=
  rubi531r7_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 5.3.1 #8: rewriting as the same integral. -/
private theorem rubi531r8_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_3_1.rubi531r8.conditions
      Rubi.Section5_3_1.rubi531r8.body Rubi.Section5_3_1.rubi531r8.result
      Rubi.Section5_3_1.rubi531r8.integrals := by
  intro env _ t hF
  simp [Rubi.Section5_3_1.rubi531r8, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi531r8_holdsF_real : Rubi.Section5_3_1.rubi531r8.HoldsF .real :=
  rubi531r8_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi531r8_holdsF_complex : Rubi.Section5_3_1.rubi531r8.HoldsF .complex :=
  rubi531r8_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 5.3.2 #19: rewriting as the same integral. -/
private theorem rubi532r19_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_3_2.rubi532r19.conditions
      Rubi.Section5_3_2.rubi532r19.body Rubi.Section5_3_2.rubi532r19.result
      Rubi.Section5_3_2.rubi532r19.integrals := by
  intro env _ t hF
  simp [Rubi.Section5_3_2.rubi532r19, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi532r19_holdsF_real : Rubi.Section5_3_2.rubi532r19.HoldsF .real :=
  rubi532r19_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi532r19_holdsF_complex : Rubi.Section5_3_2.rubi532r19.HoldsF .complex :=
  rubi532r19_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 5.3.2 #20: rewriting as the same integral. -/
private theorem rubi532r20_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_3_2.rubi532r20.conditions
      Rubi.Section5_3_2.rubi532r20.body Rubi.Section5_3_2.rubi532r20.result
      Rubi.Section5_3_2.rubi532r20.integrals := by
  intro env _ t hF
  simp [Rubi.Section5_3_2.rubi532r20, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi532r20_holdsF_real : Rubi.Section5_3_2.rubi532r20.HoldsF .real :=
  rubi532r20_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi532r20_holdsF_complex : Rubi.Section5_3_2.rubi532r20.HoldsF .complex :=
  rubi532r20_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 5.3.3 #17: rewriting as another integral. -/
private theorem rubi533r17_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_3_3.rubi533r17.conditions
      Rubi.Section5_3_3.rubi533r17.body Rubi.Section5_3_3.rubi533r17.result
      Rubi.Section5_3_3.rubi533r17.integrals := by
  intro env hcs t hF
  simp [Rubi.Section5_3_3.rubi533r17, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, hl1, hi2, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * P.pow x n) ^ 2 = 0 ∨ P.powDefined (1 + (c * P.pow x n) ^ 2)
    (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbci h1
  generalize P.pow (a + b * I.arctan (c * P.pow t n)) p = W1 at *
  generalize I.arctan (c * P.pow t n) = z1 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize P.pow t n = W3 at *
  have hfa1 : 1 + (c * W3) ^ 2 = 1 + c ^ 2 * W3 ^ 2 := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + c ^ 2 * W3 ^ 2 = zW at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz4 : a + b * z1 = z4 at *
  field_simp

theorem rubi533r17_holdsF_real : Rubi.Section5_3_3.rubi533r17.HoldsF .real :=
  rubi533r17_holdsF Interp.real PowerExt.real PowerCalc.real ArctanCalc.real OrdCalc.real real_ord

omit [CharZero 𝕜] in
/-- 5.3.3 #18: rewriting as another integral. -/
private theorem rubi533r18_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_3_3.rubi533r18.conditions
      Rubi.Section5_3_3.rubi533r18.body Rubi.Section5_3_3.rubi533r18.result
      Rubi.Section5_3_3.rubi533r18.integrals := by
  intro env hcs t hF
  simp [Rubi.Section5_3_3.rubi533r18, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hi1, hl1, hi2, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (c * P.pow x n)⁻¹ ^ 2 = 0 ∨ P.powDefined
    (1 + (c * P.pow x n)⁻¹ ^ 2) (-1) :=
    hbd.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdi0 := K.ne_of_closed_neg_one hbdi.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbdi h1
  generalize P.pow (a + b * I.arctan ((c * P.pow t n)⁻¹)) p = W1 at *
  generalize I.arctan ((c * P.pow t n)⁻¹) = z1 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize P.pow t n = W3 at *
  have hfa1 : 1 + (c * W3)⁻¹ ^ 2 = (1 + c ^ 2 * W3 ^ 2) * ((c * W3) ^ 2)⁻¹ := by field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + c ^ 2 * W3 ^ 2 ≠ 0 := left_ne_zero_of_mul hbdi0
  generalize hzW : 1 + c ^ 2 * W3 ^ 2 = zW at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz7 : a + b * z1 = z7 at *
  field_simp

theorem rubi533r18_holdsF_real : Rubi.Section5_3_3.rubi533r18.HoldsF .real :=
  rubi533r18_holdsF Interp.real PowerExt.real PowerCalc.real ArctanCalc.real OrdCalc.real real_ord

omit [CharZero 𝕜] in
/-- 5.3.3 #19: rewriting as the same integral. -/
private theorem rubi533r19_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_3_3.rubi533r19.conditions
      Rubi.Section5_3_3.rubi533r19.body Rubi.Section5_3_3.rubi533r19.result
      Rubi.Section5_3_3.rubi533r19.integrals := by
  intro env _ t hF
  simp [Rubi.Section5_3_3.rubi533r19, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi533r19_holdsF_real : Rubi.Section5_3_3.rubi533r19.HoldsF .real :=
  rubi533r19_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi533r19_holdsF_complex : Rubi.Section5_3_3.rubi533r19.HoldsF .complex :=
  rubi533r19_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 5.3.3 #20: rewriting as the same integral. -/
private theorem rubi533r20_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_3_3.rubi533r20.conditions
      Rubi.Section5_3_3.rubi533r20.body Rubi.Section5_3_3.rubi533r20.result
      Rubi.Section5_3_3.rubi533r20.integrals := by
  intro env _ t hF
  simp [Rubi.Section5_3_3.rubi533r20, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi533r20_holdsF_real : Rubi.Section5_3_3.rubi533r20.HoldsF .real :=
  rubi533r20_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi533r20_holdsF_complex : Rubi.Section5_3_3.rubi533r20.HoldsF .complex :=
  rubi533r20_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 5.3.4 #7: rewriting as another integral. -/
private theorem rubi534r7_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_3_4.rubi534r7.conditions
      Rubi.Section5_3_4.rubi534r7.body Rubi.Section5_3_4.rubi534r7.result
      Rubi.Section5_3_4.rubi534r7.integrals := by
  intro env hcs t hF
  simp [Rubi.Section5_3_4.rubi534r7, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hi1, ho1, hi2, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * x) ^ 2 = 0 ∨ P.powDefined (1 + (c * x) ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbci h1
  generalize P.pow (a + b * I.arctan (c * t)) p = W1 at *
  generalize P.pow (d + e * t) q = W2 at *
  generalize I.arctan (c * t) = z1 at *
  generalize P.pow (f * t) m = W3 at *
  have hfa1 : 1 + (c * t) ^ 2 = 1 + c ^ 2 * t ^ 2 := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t = z2 at *
  generalize hz4 : a + b * z1 = z4 at *
  field_simp

theorem rubi534r7_holdsF_real : Rubi.Section5_3_4.rubi534r7.HoldsF .real :=
  rubi534r7_holdsF Interp.real PowerExt.real PowerCalc.real ArctanCalc.real OrdCalc.real

omit [CharZero 𝕜] in
/-- 5.3.4 #8: rewriting as another integral. -/
private theorem rubi534r8_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_3_4.rubi534r8.conditions
      Rubi.Section5_3_4.rubi534r8.body Rubi.Section5_3_4.rubi534r8.result
      Rubi.Section5_3_4.rubi534r8.integrals := by
  intro env hcs t hF
  simp [Rubi.Section5_3_4.rubi534r8, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨hi1, ho1, hi2, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbd.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdi0 := K.ne_of_closed_neg_one hbdi.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbdi h1
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) p = W1 at *
  generalize I.arctan ((c * t)⁻¹) = z1 at *
  generalize P.pow (d + e * t) q = W2 at *
  generalize P.pow (f * t) m = W3 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbdi0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t = z2 at *
  generalize hz7 : a + b * z1 = z7 at *
  field_simp

theorem rubi534r8_holdsF_real : Rubi.Section5_3_4.rubi534r8.HoldsF .real :=
  rubi534r8_holdsF Interp.real PowerExt.real PowerCalc.real ArctanCalc.real OrdCalc.real

/-- 5.3.4 #32: splitting into two integrals. -/
private theorem rubi534r32_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_3_4.rubi534r32.conditions
      Rubi.Section5_3_4.rubi534r32.body Rubi.Section5_3_4.rubi534r32.result
      Rubi.Section5_3_4.rubi534r32.integrals := by
  intro env hcs t hF
  simp [Rubi.Section5_3_4.rubi534r32, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, hl1, hl2, hn1⟩ := hcs
  subst he1
  have hl1 := ord.2 _ hl1
  have hl2 := ord.1 _ hl2
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c ^ 2 * d * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan ((c * x)⁻¹)) (p + (-2)) :=
    hbd.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan ((c * x)⁻¹)) (p + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  have hg2 : ¬d = 0 := by grind
  have hg3 : ¬(q + 1) ^ 2 = 0 := by grind
  have hg4 : ¬q + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((((K.hasDerivAt_comp' (f := fun v => d + c ^ 2 * d * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.arctan ((c * v)⁻¹)) hd3.self_of_nhds
    (((chain (f := fun v => (c * v)⁻¹) (atc.arctan _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).mul_const
    _).fun_neg).fun_add (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp'
    (f := fun v => d + c ^ 2 * d * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.arctan ((c * v)⁻¹)) hbd.self_of_nhds
    (((chain (f := fun v => (c * v)⁻¹) (atc.arctan _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).mul_const
    _).fun_neg)).fun_add (h1.const_mul _)).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-1)) = P.pow (a + b * I.arctan ((c * t)⁻¹))
    p / (a + b * I.arctan ((c * t)⁻¹)) ^ 1 := by
    rw [K.pow_shift hbd0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-2)) = P.pow (a + b * I.arctan ((c * t)⁻¹))
    p / (a + b * I.arctan ((c * t)⁻¹)) ^ 2 := by
    rw [K.pow_shift hbd0 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp3 : P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = P.pow (d + c ^ 2 * d * t ^ 2) q *
    (d + c ^ 2 * d * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbci hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-2)) = W2 at *
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) p = W3 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = W4 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) q = W5 at *
  generalize I.arctan ((c * t)⁻¹) = z1 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp <;> ring
  have hfa2 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  generalize hz6 : a + b * z1 = z6 at *
  generalize hw1 : (q + 1) ^ 2 = w1 at *
  generalize hw2 : q + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz6
  grind

theorem rubi534r32_holdsF_real : Rubi.Section5_3_4.rubi534r32.HoldsF .real :=
  rubi534r32_holdsF Interp.real PowerExt.real PowerCalc.real ArctanCalc.real real_ord

omit [CharZero 𝕜] in
/-- 5.3.4 #43: rewriting as another integral. -/
private theorem rubi534r43_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_3_4.rubi534r43.conditions
      Rubi.Section5_3_4.rubi534r43.body Rubi.Section5_3_4.rubi534r43.result
      Rubi.Section5_3_4.rubi534r43.integrals := by
  intro env hcs t hF
  simp [Rubi.Section5_3_4.rubi534r43, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, hi2, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x) ^ 2 = 0 ∨ P.powDefined (1 + (c * x) ^ 2) (-1) :=
    hbb.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbbi h1
  generalize P.pow (a + b * I.arctan (c * t)) p = W1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  generalize I.arctan (c * t) = z1 at *
  have hfa1 : 1 + (c * t) ^ 2 = 1 + c ^ 2 * t ^ 2 := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  field_simp

theorem rubi534r43_holdsF_real : Rubi.Section5_3_4.rubi534r43.HoldsF .real :=
  rubi534r43_holdsF Interp.real PowerExt.real PowerCalc.real ArctanCalc.real OrdCalc.real

omit [CharZero 𝕜] in
/-- 5.3.4 #44: rewriting as another integral. -/
private theorem rubi534r44_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_3_4.rubi534r44.conditions
      Rubi.Section5_3_4.rubi534r44.body Rubi.Section5_3_4.rubi534r44.result
      Rubi.Section5_3_4.rubi534r44.integrals := by
  intro env hcs t hF
  simp [Rubi.Section5_3_4.rubi534r44, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, hi2, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbci h1
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) p = W1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  generalize I.arctan ((c * t)⁻¹) = z1 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hz6 : a + b * z1 = z6 at *
  field_simp

theorem rubi534r44_holdsF_real : Rubi.Section5_3_4.rubi534r44.HoldsF .real :=
  rubi534r44_holdsF Interp.real PowerExt.real PowerCalc.real ArctanCalc.real OrdCalc.real

omit [CharZero 𝕜] in
/-- 5.3.4 #57: rewriting as another integral. -/
private theorem rubi534r57_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_3_4.rubi534r57.conditions
      Rubi.Section5_3_4.rubi534r57.body Rubi.Section5_3_4.rubi534r57.result
      Rubi.Section5_3_4.rubi534r57.integrals := by
  intro env hcs t hF
  simp [Rubi.Section5_3_4.rubi534r57, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hi1, -⟩ := hcs
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x) ^ 2 = 0 ∨ P.powDefined (1 + (c * x) ^ 2) (-1) :=
    hbb.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbbi h1
  generalize I.arctan (c * t) = z1 at *
  generalize P.pow t m = W1 at *
  have hfa1 : 1 + (c * t) ^ 2 = 1 + c ^ 2 * t ^ 2 := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  generalize hz3 : d + e * t ^ 2 = z3 at *
  field_simp

theorem rubi534r57_holdsF_real : Rubi.Section5_3_4.rubi534r57.HoldsF .real :=
  rubi534r57_holdsF Interp.real PowerExt.real PowerCalc.real ArctanCalc.real

omit [CharZero 𝕜] in
/-- 5.3.4 #58: rewriting as another integral. -/
private theorem rubi534r58_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_3_4.rubi534r58.conditions
      Rubi.Section5_3_4.rubi534r58.body Rubi.Section5_3_4.rubi534r58.result
      Rubi.Section5_3_4.rubi534r58.integrals := by
  intro env hcs t hF
  simp [Rubi.Section5_3_4.rubi534r58, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, -⟩ := hcs
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbci h1
  generalize I.arctan ((c * t)⁻¹) = z1 at *
  generalize P.pow t m = W1 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  generalize hz6 : d + e * t ^ 2 = z6 at *
  field_simp

theorem rubi534r58_holdsF_real : Rubi.Section5_3_4.rubi534r58.HoldsF .real :=
  rubi534r58_holdsF Interp.real PowerExt.real PowerCalc.real ArctanCalc.real

omit [CharZero 𝕜] in
/-- 5.3.4 #77: rewriting as the same integral. -/
private theorem rubi534r77_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_3_4.rubi534r77.conditions
      Rubi.Section5_3_4.rubi534r77.body Rubi.Section5_3_4.rubi534r77.result
      Rubi.Section5_3_4.rubi534r77.integrals := by
  intro env hcs t hF
  simp [Rubi.Section5_3_4.rubi534r77, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi534r77_holdsF_real : Rubi.Section5_3_4.rubi534r77.HoldsF .real :=
  rubi534r77_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi534r77_holdsF_complex : Rubi.Section5_3_4.rubi534r77.HoldsF .complex :=
  rubi534r77_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 5.3.4 #78: rewriting as the same integral. -/
private theorem rubi534r78_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_3_4.rubi534r78.conditions
      Rubi.Section5_3_4.rubi534r78.body Rubi.Section5_3_4.rubi534r78.result
      Rubi.Section5_3_4.rubi534r78.integrals := by
  intro env hcs t hF
  simp [Rubi.Section5_3_4.rubi534r78, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi534r78_holdsF_real : Rubi.Section5_3_4.rubi534r78.HoldsF .real :=
  rubi534r78_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi534r78_holdsF_complex : Rubi.Section5_3_4.rubi534r78.HoldsF .complex :=
  rubi534r78_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 5.3.4 #79: splitting into two integrals. -/
private theorem rubi534r79_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_3_4.rubi534r79.conditions
      Rubi.Section5_3_4.rubi534r79.body Rubi.Section5_3_4.rubi534r79.result
      Rubi.Section5_3_4.rubi534r79.integrals := by
  intro env hcs t hF
  simp [Rubi.Section5_3_4.rubi534r79, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, ho1, hi1, ho2, -, -⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * x) ^ 2 = 0 ∨ P.powDefined (1 + (c * x) ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c ^ 2 * d * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hg1 : ¬f ^ 2 = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + c ^ 2 * d * t ^ 2) (q + (-1)) = P.pow (d + c ^ 2 * d * t ^ 2) q /
    (d + c ^ 2 * d * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbci hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + c ^ 2 * d * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (a + b * I.arctan (c * t)) p = W2 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) q = W3 at *
  generalize P.pow (f * t) (m + 2) = W4 at *
  generalize I.arctan (c * t) = z1 at *
  generalize P.pow (f * t) m = W5 at *
  have hfa1 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  have hfa2 : 1 + (c * t) ^ 2 = 1 + c ^ 2 * t ^ 2 := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hfd_d : d ≠ 0 := by grind
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz4 : a + b * z1 = z4 at *
  field_simp
  subst hz4
  grind

theorem rubi534r79_holdsF_real : Rubi.Section5_3_4.rubi534r79.HoldsF .real :=
  rubi534r79_holdsF Interp.real PowerExt.real PowerCalc.real ArctanCalc.real OrdCalc.real

/-- 5.3.4 #80: splitting into two integrals. -/
private theorem rubi534r80_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_3_4.rubi534r80.conditions
      Rubi.Section5_3_4.rubi534r80.body Rubi.Section5_3_4.rubi534r80.result
      Rubi.Section5_3_4.rubi534r80.integrals := by
  intro env hcs t hF
  simp [Rubi.Section5_3_4.rubi534r80, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨he1, ho1, hi1, ho2, -, -⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbd.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdi0 := K.ne_of_closed_neg_one hbdi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c ^ 2 * d * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hg1 : ¬f ^ 2 = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + c ^ 2 * d * t ^ 2) (q + (-1)) = P.pow (d + c ^ 2 * d * t ^ 2) q /
    (d + c ^ 2 * d * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hbdi hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + c ^ 2 * d * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) p = W2 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) q = W3 at *
  generalize P.pow (f * t) (m + 2) = W4 at *
  generalize I.arctan ((c * t)⁻¹) = z1 at *
  generalize P.pow (f * t) m = W5 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp <;> ring
  have hfa2 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbdi0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hfd_d : d ≠ 0 := by grind
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz7 : a + b * z1 = z7 at *
  field_simp
  subst hz7
  grind

theorem rubi534r80_holdsF_real : Rubi.Section5_3_4.rubi534r80.HoldsF .real :=
  rubi534r80_holdsF Interp.real PowerExt.real PowerCalc.real ArctanCalc.real OrdCalc.real

/-- 5.3.4 #109: rewriting as another integral. -/
private theorem rubi534r109_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_3_4.rubi534r109.conditions
      Rubi.Section5_3_4.rubi534r109.body Rubi.Section5_3_4.rubi534r109.result
      Rubi.Section5_3_4.rubi534r109.integrals := by
  intro env hcs t hF
  simp [Rubi.Section5_3_4.rubi534r109, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, he1, hi2, ho2⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x) ^ 2 = 0 ∨ P.powDefined (1 + (c * x) ^ 2) (-1) :=
    hbb.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbbi h1
  generalize P.pow (a + b * I.arctan (c * t)) p = W1 at *
  generalize P.pow (f + g * t) m = W2 at *
  generalize I.arctan (c * t) = z1 at *
  have hfa1 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  have hfa2 : 1 + (c * t) ^ 2 = 1 + c ^ 2 * t ^ 2 := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz1 : f + g * t = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  field_simp

theorem rubi534r109_holdsF_real : Rubi.Section5_3_4.rubi534r109.HoldsF .real :=
  rubi534r109_holdsF Interp.real PowerExt.real PowerCalc.real ArctanCalc.real OrdCalc.real

/-- 5.3.4 #110: rewriting as another integral. -/
private theorem rubi534r110_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_3_4.rubi534r110.conditions
      Rubi.Section5_3_4.rubi534r110.body Rubi.Section5_3_4.rubi534r110.result
      Rubi.Section5_3_4.rubi534r110.integrals := by
  intro env hcs t hF
  simp [Rubi.Section5_3_4.rubi534r110, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hi1, ho1, he1, hi2, ho2⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbci h1
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) p = W1 at *
  generalize I.arctan ((c * t)⁻¹) = z1 at *
  generalize P.pow (f + g * t) m = W2 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp <;> ring
  have hfa2 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz1 : f + g * t = z1 at *
  generalize hz6 : a + b * z1 = z6 at *
  field_simp

theorem rubi534r110_holdsF_real : Rubi.Section5_3_4.rubi534r110.HoldsF .real :=
  rubi534r110_holdsF Interp.real PowerExt.real PowerCalc.real ArctanCalc.real OrdCalc.real

omit [CharZero 𝕜] in
/-- 5.3.5 #3: rewriting as the same integral. -/
private theorem rubi535r3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_3_5.rubi535r3.conditions
      Rubi.Section5_3_5.rubi535r3.body Rubi.Section5_3_5.rubi535r3.result
      Rubi.Section5_3_5.rubi535r3.integrals := by
  intro env hcs t hF
  simp [Rubi.Section5_3_5.rubi535r3, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi535r3_holdsF_real : Rubi.Section5_3_5.rubi535r3.HoldsF .real :=
  rubi535r3_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi535r3_holdsF_complex : Rubi.Section5_3_5.rubi535r3.HoldsF .complex :=
  rubi535r3_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 5.3.5 #4: rewriting as the same integral. -/
private theorem rubi535r4_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_3_5.rubi535r4.conditions
      Rubi.Section5_3_5.rubi535r4.body Rubi.Section5_3_5.rubi535r4.result
      Rubi.Section5_3_5.rubi535r4.integrals := by
  intro env hcs t hF
  simp [Rubi.Section5_3_5.rubi535r4, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi535r4_holdsF_real : Rubi.Section5_3_5.rubi535r4.HoldsF .real :=
  rubi535r4_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi535r4_holdsF_complex : Rubi.Section5_3_5.rubi535r4.HoldsF .complex :=
  rubi535r4_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 5.3.5 #11: rewriting as the same integral. -/
private theorem rubi535r11_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_3_5.rubi535r11.conditions
      Rubi.Section5_3_5.rubi535r11.body Rubi.Section5_3_5.rubi535r11.result
      Rubi.Section5_3_5.rubi535r11.integrals := by
  intro env hcs t hF
  simp [Rubi.Section5_3_5.rubi535r11, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi535r11_holdsF_real : Rubi.Section5_3_5.rubi535r11.HoldsF .real :=
  rubi535r11_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi535r11_holdsF_complex : Rubi.Section5_3_5.rubi535r11.HoldsF .complex :=
  rubi535r11_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 5.3.5 #12: rewriting as the same integral. -/
private theorem rubi535r12_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_3_5.rubi535r12.conditions
      Rubi.Section5_3_5.rubi535r12.body Rubi.Section5_3_5.rubi535r12.result
      Rubi.Section5_3_5.rubi535r12.integrals := by
  intro env hcs t hF
  simp [Rubi.Section5_3_5.rubi535r12, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi535r12_holdsF_real : Rubi.Section5_3_5.rubi535r12.HoldsF .real :=
  rubi535r12_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi535r12_holdsF_complex : Rubi.Section5_3_5.rubi535r12.HoldsF .complex :=
  rubi535r12_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 5.3.7 #5: rewriting as another integral. -/
private theorem rubi537r5_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_3_7.rubi537r5.conditions
      Rubi.Section5_3_7.rubi537r5.body Rubi.Section5_3_7.rubi537r5.result
      Rubi.Section5_3_7.rubi537r5.integrals := by
  intro env hcs t hF
  simp [Rubi.Section5_3_7.rubi537r5, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨-, -, hn1, hn2⟩ := hcs
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (a + b * P.pow x n) ^ 2 = 0 ∨ P.powDefined
    (1 + (a + b * P.pow x n) ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + n) :=
    (hba.and hbb).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (1) (0) (m + n) h h2
      (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hbb.mono fun x h => (PowerAlg.combo K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + a ^ 2 + 2 * a * b * P.pow x (n) + b ^ 2 * P.pow x (2 * n) = 0 ∨
    P.powDefined (1 + a ^ 2 + 2 * a * b * P.pow x n + b ^ 2 * P.pow x (2 * n)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbci] with x hba hbb hbc hbci
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbci0 := K.ne_of_closed_neg_one hbci
    have hbbw := al.ne_zero _ _ hbb
    have := (PowerAlg.combo K al (2) (0) (0) (2 * n) hbb hbb (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (chain (f := fun v => a + b * P.pow v n) (atc.arctan _ hbc.self_of_nhds)
    (((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp2 : P.pow t (m + n) = P.pow t m * P.pow t n := by
    have h := (PowerAlg.combo K al (1) (1) (0) (m + n) hba.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp3 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlg.combo K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbci hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize I.arctan (a + b * P.pow t n) = z1 at *
  generalize P.pow t (m + 1) = W1 at *
  generalize P.pow t (m + n) = W2 at *
  generalize P.pow t (2 * n) = W3 at *
  generalize P.pow t m = W4 at *
  generalize P.pow t n = W5 at *
  generalize hz4 : 1 + (a + b * W5) ^ 2 = z4 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz4
  grind

theorem rubi537r5_holdsF_real : Rubi.Section5_3_7.rubi537r5.HoldsF .real :=
  rubi537r5_holdsF Interp.real PowerExt.real PowerCalc.real ArctanCalc.real PowerAlg.real

/-- 5.3.7 #6: rewriting as another integral. -/
private theorem rubi537r6_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (atc : ArctanCalc I) (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_3_7.rubi537r6.conditions
      Rubi.Section5_3_7.rubi537r6.body Rubi.Section5_3_7.rubi537r6.result
      Rubi.Section5_3_7.rubi537r6.integrals := by
  intro env hcs t hF
  simp [Rubi.Section5_3_7.rubi537r6, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨-, -, hn1, hn2⟩ := hcs
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (a + b * P.pow x n)⁻¹ ^ 2 = 0 ∨ P.powDefined
    (1 + (a + b * P.pow x n)⁻¹ ^ 2) (-1) :=
    hbd.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hbdi0 := K.ne_of_closed_neg_one hbdi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + n) :=
    (hba.and hbb).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (1) (0) (m + n) h h2
      (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hbb.mono fun x h => (PowerAlg.combo K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + a ^ 2 + 2 * a * b * P.pow x (n) + b ^ 2 * P.pow x (2 * n) = 0 ∨
    P.powDefined (1 + a ^ 2 + 2 * a * b * P.pow x n + b ^ 2 * P.pow x (2 * n)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbdi] with x hba hbb hbc hbd hbdi
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := K.ne_of_closed_neg_one hbc
    have hbdi0 := K.ne_of_closed_neg_one hbdi
    have hbbw := al.ne_zero _ _ hbb
    have := (PowerAlg.combo K al (2) (0) (0) (2 * n) hbb hbb (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (chain (f := fun v => (a + b * P.pow v n)⁻¹) (atc.arctan _ hbd.self_of_nhds)
    ((((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _).fun_inv hbc0))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp2 : P.pow t (m + n) = P.pow t m * P.pow t n := by
    have h := (PowerAlg.combo K al (1) (1) (0) (m + n) hba.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp3 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlg.combo K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbdi hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize I.arctan ((a + b * P.pow t n)⁻¹) = z1 at *
  generalize P.pow t (m + 1) = W1 at *
  generalize P.pow t (m + n) = W2 at *
  generalize P.pow t (2 * n) = W3 at *
  generalize P.pow t m = W4 at *
  generalize P.pow t n = W5 at *
  have hfa1 : 1 + (a + b * W5)⁻¹ ^ 2 = (1 + (a + b * W5) ^ 2) * ((a + b * W5) ^ 2)⁻¹ := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (a + b * W5) ^ 2 ≠ 0 := left_ne_zero_of_mul hbdi0
  generalize hzW : 1 + (a + b * W5) ^ 2 = zW at *
  generalize hz3 : a + b * W5 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi537r6_holdsF_real : Rubi.Section5_3_7.rubi537r6.HoldsF .real :=
  rubi537r6_holdsF Interp.real PowerExt.real PowerCalc.real ArctanCalc.real PowerAlg.real

omit [CharZero 𝕜] in
/-- 5.5.1 #29: rewriting as the same integral. -/
private theorem rubi551r29_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_5_1.rubi551r29.conditions
      Rubi.Section5_5_1.rubi551r29.body Rubi.Section5_5_1.rubi551r29.result
      Rubi.Section5_5_1.rubi551r29.integrals := by
  intro env _ t hF
  simp [Rubi.Section5_5_1.rubi551r29, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi551r29_holdsF_real : Rubi.Section5_5_1.rubi551r29.HoldsF .real :=
  rubi551r29_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi551r29_holdsF_complex : Rubi.Section5_5_1.rubi551r29.HoldsF .complex :=
  rubi551r29_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 5.5.1 #30: rewriting as the same integral. -/
private theorem rubi551r30_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_5_1.rubi551r30.conditions
      Rubi.Section5_5_1.rubi551r30.body Rubi.Section5_5_1.rubi551r30.result
      Rubi.Section5_5_1.rubi551r30.integrals := by
  intro env _ t hF
  simp [Rubi.Section5_5_1.rubi551r30, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi551r30_holdsF_real : Rubi.Section5_5_1.rubi551r30.HoldsF .real :=
  rubi551r30_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi551r30_holdsF_complex : Rubi.Section5_5_1.rubi551r30.HoldsF .complex :=
  rubi551r30_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 5.5.2 #5: rewriting as the same integral. -/
private theorem rubi552r5_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_5_2.rubi552r5.conditions
      Rubi.Section5_5_2.rubi552r5.body Rubi.Section5_5_2.rubi552r5.result
      Rubi.Section5_5_2.rubi552r5.integrals := by
  intro env hcs t hF
  simp [Rubi.Section5_5_2.rubi552r5, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi552r5_holdsF_real : Rubi.Section5_5_2.rubi552r5.HoldsF .real :=
  rubi552r5_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi552r5_holdsF_complex : Rubi.Section5_5_2.rubi552r5.HoldsF .complex :=
  rubi552r5_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 5.5.2 #6: rewriting as the same integral. -/
private theorem rubi552r6_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_5_2.rubi552r6.conditions
      Rubi.Section5_5_2.rubi552r6.body Rubi.Section5_5_2.rubi552r6.result
      Rubi.Section5_5_2.rubi552r6.integrals := by
  intro env hcs t hF
  simp [Rubi.Section5_5_2.rubi552r6, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi552r6_holdsF_real : Rubi.Section5_5_2.rubi552r6.HoldsF .real :=
  rubi552r6_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi552r6_holdsF_complex : Rubi.Section5_5_2.rubi552r6.HoldsF .complex :=
  rubi552r6_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 5.5.2 #13: rewriting as the same integral. -/
private theorem rubi552r13_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_5_2.rubi552r13.conditions
      Rubi.Section5_5_2.rubi552r13.body Rubi.Section5_5_2.rubi552r13.result
      Rubi.Section5_5_2.rubi552r13.integrals := by
  intro env hcs t hF
  simp [Rubi.Section5_5_2.rubi552r13, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi552r13_holdsF_real : Rubi.Section5_5_2.rubi552r13.HoldsF .real :=
  rubi552r13_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi552r13_holdsF_complex : Rubi.Section5_5_2.rubi552r13.HoldsF .complex :=
  rubi552r13_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 5.5.2 #14: rewriting as the same integral. -/
private theorem rubi552r14_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_5_2.rubi552r14.conditions
      Rubi.Section5_5_2.rubi552r14.body Rubi.Section5_5_2.rubi552r14.result
      Rubi.Section5_5_2.rubi552r14.integrals := by
  intro env hcs t hF
  simp [Rubi.Section5_5_2.rubi552r14, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi552r14_holdsF_real : Rubi.Section5_5_2.rubi552r14.HoldsF .real :=
  rubi552r14_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi552r14_holdsF_complex : Rubi.Section5_5_2.rubi552r14.HoldsF .complex :=
  rubi552r14_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end OSR.Rubi.Section5Stated
