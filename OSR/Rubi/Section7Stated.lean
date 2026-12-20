module

public import OSR.FractionalPower.InverseFunctions
public import OSR.Rubi.Stated.Section7_1_2
public import OSR.Rubi.Stated.Section7_1_3
public import OSR.Rubi.Stated.Section7_1_4
public import OSR.Rubi.Stated.Section7_1_5
public import OSR.Rubi.Stated.Section7_2_2
public import OSR.Rubi.Stated.Section7_2_3
public import OSR.Rubi.Stated.Section7_2_4
public import OSR.Rubi.Stated.Section7_2_5
public import OSR.Rubi.Stated.Section7_3_1
public import OSR.Rubi.Stated.Section7_3_1List
public import OSR.Rubi.Stated.Section7_3_2
public import OSR.Rubi.Stated.Section7_3_3
public import OSR.Rubi.Stated.Section7_3_5
public import OSR.Rubi.Stated.Section7_3_6
public import OSR.Rubi.Stated.Section7_3_7
public import OSR.Rubi.Stated.Section7_5_1
public import OSR.Rubi.Stated.Section7_5_2

@[expose] public section

/-! # RUBI chapter 7: inverse hyperbolic functions, mechanically stated rules

Proofs under `fractional_powers/1` of rules stated in `OSR/Rubi/Stated/`. -/

namespace OSR.Rubi.Section7Stated

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

private theorem real_ord : (∀ a, Interp.real.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
    ∀ a, Interp.real.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0 := by
  refine ⟨fun a (h : 1 < a) => ⟨?_, ?_, ?_⟩, fun a (h : a < -1) => ⟨?_, ?_, ?_⟩⟩ <;> intro h0 <;>
    linarith

private theorem complex_ord :
    (∀ a, Interp.complex.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, Interp.complex.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0 := by
  constructor <;> intro a h <;> simp only [Interp.complex] at h <;>
    refine ⟨?_, ?_, ?_⟩ <;> intro h' <;> have h1 := congrArg Complex.re h' <;>
    simp at h1 h <;> linarith [h.1]

variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.1.2 #7: rewriting as the same integral. -/
private theorem rubi712r7_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_1_2.rubi712r7.conditions
      Rubi.Section7_1_2.rubi712r7.body Rubi.Section7_1_2.rubi712r7.result
      Rubi.Section7_1_2.rubi712r7.integrals := by
  intro env _ t hF
  simp [Rubi.Section7_1_2.rubi712r7, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi712r7_holdsF_real : Rubi.Section7_1_2.rubi712r7.HoldsF .real :=
  rubi712r7_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi712r7_holdsF_complex : Rubi.Section7_1_2.rubi712r7.HoldsF .complex :=
  rubi712r7_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 7.1.3 #10: rewriting as another integral. -/
private theorem rubi713r10_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_1_3.rubi713r10.conditions
      Rubi.Section7_1_3.rubi713r10.body Rubi.Section7_1_3.rubi713r10.result
      Rubi.Section7_1_3.rubi713r10.integrals := by
  intro env hcs t hF
  simp [Rubi.Section7_1_3.rubi713r10, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hn1, hi1, -, -⟩ := hcs
  have hbbn := ic.arcsinh_near (r := fun x => 1 + (c * x) ^ 2) hbb (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c * x) ^ 2) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c * x) ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c * x) ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne hbbr3.self_of_nhds (K.ne_of_closed_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_of_closed_neg_one hbbs3.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbbr3 hbbs3 h1
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) n = W1 at *
  generalize I.root (1 + (c * t) ^ 2) 2 = z1 at *
  generalize I.fn Op1.arcsinh (c * t) = z2 at *
  generalize P.pow (d + e * t ^ 2) p = W2 at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hz3 : a + b * z2 = z3 at *
  field_simp

theorem rubi713r10_holdsF_real : Rubi.Section7_1_3.rubi713r10.HoldsF .real :=
  rubi713r10_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rubi713r10_holdsF_complex : Rubi.Section7_1_3.rubi713r10.HoldsF .complex :=
  rubi713r10_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

omit [CharZero 𝕜] in
/-- 7.1.3 #11: rewriting as the same integral. -/
private theorem rubi713r11_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_1_3.rubi713r11.conditions
      Rubi.Section7_1_3.rubi713r11.body Rubi.Section7_1_3.rubi713r11.result
      Rubi.Section7_1_3.rubi713r11.integrals := by
  intro env _ t hF
  simp [Rubi.Section7_1_3.rubi713r11, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi713r11_holdsF_real : Rubi.Section7_1_3.rubi713r11.HoldsF .real :=
  rubi713r11_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi713r11_holdsF_complex : Rubi.Section7_1_3.rubi713r11.HoldsF .complex :=
  rubi713r11_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 7.1.4 #24: rewriting as another integral. -/
private theorem rubi714r24_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_1_4.rubi714r24.conditions
      Rubi.Section7_1_4.rubi714r24.body Rubi.Section7_1_4.rubi714r24.result
      Rubi.Section7_1_4.rubi714r24.integrals := by
  intro env hcs t hF
  simp [Rubi.Section7_1_4.rubi714r24, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hn1, hi1, ho1, hi2, hi3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbcn := ic.arcsinh_near (r := fun x => 1 + (c * x) ^ 2) hbc (fun x => by ring)
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c * x) ^ 2) 2 := hbcn.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c * x) ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c * x) ^ 2) 2) (-1) :=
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
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) n = W1 at *
  generalize I.root (1 + (c * t) ^ 2) 2 = z1 at *
  generalize I.fn Op1.arcsinh (c * t) = z2 at *
  generalize P.pow (d + e * t ^ 2) p = W2 at *
  generalize P.pow (f * t) m = W3 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz4 : a + b * z2 = z4 at *
  field_simp

theorem rubi714r24_holdsF_real : Rubi.Section7_1_4.rubi714r24.HoldsF .real :=
  rubi714r24_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rubi714r24_holdsF_complex : Rubi.Section7_1_4.rubi714r24.HoldsF .complex :=
  rubi714r24_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 7.1.4 #25: rewriting as the same integral. -/
private theorem rubi714r25_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_1_4.rubi714r25.conditions
      Rubi.Section7_1_4.rubi714r25.body Rubi.Section7_1_4.rubi714r25.result
      Rubi.Section7_1_4.rubi714r25.integrals := by
  intro env _ t hF
  simp [Rubi.Section7_1_4.rubi714r25, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi714r25_holdsF_real : Rubi.Section7_1_4.rubi714r25.HoldsF .real :=
  rubi714r25_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi714r25_holdsF_complex : Rubi.Section7_1_4.rubi714r25.HoldsF .complex :=
  rubi714r25_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 7.1.5 #3: rewriting as the same integral. -/
private theorem rubi715r3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_1_5.rubi715r3.conditions
      Rubi.Section7_1_5.rubi715r3.body Rubi.Section7_1_5.rubi715r3.result
      Rubi.Section7_1_5.rubi715r3.integrals := by
  intro env hcs t hF
  simp [Rubi.Section7_1_5.rubi715r3, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi715r3_holdsF_real : Rubi.Section7_1_5.rubi715r3.HoldsF .real :=
  rubi715r3_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi715r3_holdsF_complex : Rubi.Section7_1_5.rubi715r3.HoldsF .complex :=
  rubi715r3_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 7.1.5 #7: rewriting as another integral. -/
private theorem rubi715r7_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_1_5.rubi715r7.conditions
      Rubi.Section7_1_5.rubi715r7.body Rubi.Section7_1_5.rubi715r7.result
      Rubi.Section7_1_5.rubi715r7.integrals := by
  intro env hcs t hF
  simp [Rubi.Section7_1_5.rubi715r7, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hi1, ho1, hi2, ho2, hi3, ho3, -, -, -, -⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have ho3n := oc.ne _ _ ho3
  have hbcn := ic.arcsinh_near (r := fun x => 1 + (c * x) ^ 2) hbc (fun x => by ring)
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c * x) ^ 2) 2 := hbcn.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c * x) ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c * x) ^ 2) 2) (-1) :=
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
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) n = W1 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) p = W2 at *
  generalize I.root (1 + (c * t) ^ 2) 2 = z1 at *
  generalize I.fn Op1.arcsinh (c * t) = z2 at *
  generalize P.pow (f + g * t) m = W3 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz2 : d + c ^ 2 * d * t ^ 2 = z2 at *
  generalize hz4 : a + b * z2 = z4 at *
  field_simp

theorem rubi715r7_holdsF_real : Rubi.Section7_1_5.rubi715r7.HoldsF .real :=
  rubi715r7_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rubi715r7_holdsF_complex : Rubi.Section7_1_5.rubi715r7.HoldsF .complex :=
  rubi715r7_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex OrdCalc.complex

omit [CharZero 𝕜] in
/-- 7.1.5 #17: rewriting as another integral. -/
private theorem rubi715r17_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_1_5.rubi715r17.conditions
      Rubi.Section7_1_5.rubi715r17.body Rubi.Section7_1_5.rubi715r17.result
      Rubi.Section7_1_5.rubi715r17.integrals := by
  intro env hcs t hF
  simp [Rubi.Section7_1_5.rubi715r17, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  have hi1 := hcs
  have hbcn := ic.arcsinh_near (r := fun x => 1 + (c * x) ^ 2) hbc (fun x => by ring)
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c * x) ^ 2) 2 := hbcn.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c * x) ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c * x) ^ 2) 2) (-1) :=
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
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) n = W1 at *
  generalize I.root (1 + (c * t) ^ 2) 2 = z1 at *
  generalize I.fn Op1.arcsinh (c * t) = z2 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize P.pow (f + g * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : f + g * t = z2 at *
  generalize hz4 : a + b * z2 = z4 at *
  field_simp

theorem rubi715r17_holdsF_real : Rubi.Section7_1_5.rubi715r17.HoldsF .real :=
  rubi715r17_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rubi715r17_holdsF_complex : Rubi.Section7_1_5.rubi715r17.HoldsF .complex :=
  rubi715r17_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

omit [CharZero 𝕜] in
/-- 7.1.5 #20: rewriting as the same integral. -/
private theorem rubi715r20_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_1_5.rubi715r20.conditions
      Rubi.Section7_1_5.rubi715r20.body Rubi.Section7_1_5.rubi715r20.result
      Rubi.Section7_1_5.rubi715r20.integrals := by
  intro env _ t hF
  simp [Rubi.Section7_1_5.rubi715r20, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi715r20_holdsF_real : Rubi.Section7_1_5.rubi715r20.HoldsF .real :=
  rubi715r20_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi715r20_holdsF_complex : Rubi.Section7_1_5.rubi715r20.HoldsF .complex :=
  rubi715r20_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 7.2.2 #7: rewriting as the same integral. -/
private theorem rubi722r7_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_2_2.rubi722r7.conditions
      Rubi.Section7_2_2.rubi722r7.body Rubi.Section7_2_2.rubi722r7.result
      Rubi.Section7_2_2.rubi722r7.integrals := by
  intro env _ t hF
  simp [Rubi.Section7_2_2.rubi722r7, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi722r7_holdsF_real : Rubi.Section7_2_2.rubi722r7.HoldsF .real :=
  rubi722r7_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi722r7_holdsF_complex : Rubi.Section7_2_2.rubi722r7.HoldsF .complex :=
  rubi722r7_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 7.2.3 #19: rewriting as another integral. -/
private theorem rubi723r19_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (chc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_2_3.rubi723r19.conditions
      Rubi.Section7_2_3.rubi723r19.body Rubi.Section7_2_3.rubi723r19.result
      Rubi.Section7_2_3.rubi723r19.integrals := by
  intro env hcs t hF
  simp [Rubi.Section7_2_3.rubi723r19, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hn1, hi1, -, -⟩ := hcs
  have hbbn := chc.mul_near ic hbb
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbbn.1.mono fun _ h => h.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbbn.2.mono fun _ h => Or.inl h.1
  have hbbr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbbn.1.mono fun _ h => h.2
  have hbbs5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne hbbr3.self_of_nhds (K.ne_of_closed_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_of_closed_neg_one hbbs3.self_of_nhds
  have hbbr52 := ic.root_sq _ hbbr5.self_of_nhds
  have hbbs5u0 := ic.radicand_ne hbbr5.self_of_nhds (K.ne_of_closed_neg_one hbbs5.self_of_nhds)
  have hbbs50 := K.ne_of_closed_neg_one hbbs5.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbbr3 hbbs3 hbbr5 hbbs5 h1
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) n = W1 at *
  generalize I.fn Op1.arccosh (c * t) = z1 at *
  generalize P.pow (d + e * t ^ 2) p = W2 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  generalize hw1 : c ^ 2 * d + e = w1 at *
  field_simp

theorem rubi723r19_holdsF_real : Rubi.Section7_2_3.rubi723r19.HoldsF .real :=
  rubi723r19_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real

omit [CharZero 𝕜] in
/-- 7.2.3 #20: rewriting as the same integral. -/
private theorem rubi723r20_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_2_3.rubi723r20.conditions
      Rubi.Section7_2_3.rubi723r20.body Rubi.Section7_2_3.rubi723r20.result
      Rubi.Section7_2_3.rubi723r20.integrals := by
  intro env _ t hF
  simp [Rubi.Section7_2_3.rubi723r20, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi723r20_holdsF_real : Rubi.Section7_2_3.rubi723r20.HoldsF .real :=
  rubi723r20_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi723r20_holdsF_complex : Rubi.Section7_2_3.rubi723r20.HoldsF .complex :=
  rubi723r20_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 7.2.3 #21: rewriting as the same integral. -/
private theorem rubi723r21_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_2_3.rubi723r21.conditions
      Rubi.Section7_2_3.rubi723r21.body Rubi.Section7_2_3.rubi723r21.result
      Rubi.Section7_2_3.rubi723r21.integrals := by
  intro env _ t hF
  simp [Rubi.Section7_2_3.rubi723r21, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1,
    env "e2" = e2, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi723r21_holdsF_real : Rubi.Section7_2_3.rubi723r21.HoldsF .real :=
  rubi723r21_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi723r21_holdsF_complex : Rubi.Section7_2_3.rubi723r21.HoldsF .complex :=
  rubi723r21_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 7.2.4 #44: rewriting as another integral. -/
private theorem rubi724r44_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (chc : CoshCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_2_4.rubi724r44.conditions
      Rubi.Section7_2_4.rubi724r44.body Rubi.Section7_2_4.rubi724r44.result
      Rubi.Section7_2_4.rubi724r44.integrals := by
  intro env hcs t hF
  simp [Rubi.Section7_2_4.rubi724r44, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hn1, hi1, ho1, hi2, hi3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbcn := chc.mul_near ic hbc
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbcn.1.mono fun _ h => h.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbcn.2.mono fun _ h => Or.inl h.1
  have hbcr6 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbcn.1.mono fun _ h => h.2
  have hbcs6 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne hbcr4.self_of_nhds (K.ne_of_closed_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_of_closed_neg_one hbcs4.self_of_nhds
  have hbcr62 := ic.root_sq _ hbcr6.self_of_nhds
  have hbcs6u0 := ic.radicand_ne hbcr6.self_of_nhds (K.ne_of_closed_neg_one hbcs6.self_of_nhds)
  have hbcs60 := K.ne_of_closed_neg_one hbcs6.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbcr4 hbcs4 hbcr6 hbcs6 h1
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) n = W1 at *
  generalize I.fn Op1.arccosh (c * t) = z1 at *
  generalize P.pow (d + e * t ^ 2) p = W2 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize P.pow (f * t) m = W3 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz4 : a + b * z1 = z4 at *
  generalize hw1 : c ^ 2 * d + e = w1 at *
  field_simp

theorem rubi724r44_holdsF_real : Rubi.Section7_2_4.rubi724r44.HoldsF .real :=
  rubi724r44_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real OrdCalc.real

omit [CharZero 𝕜] in
/-- 7.2.4 #45: rewriting as the same integral. -/
private theorem rubi724r45_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_2_4.rubi724r45.conditions
      Rubi.Section7_2_4.rubi724r45.body Rubi.Section7_2_4.rubi724r45.result
      Rubi.Section7_2_4.rubi724r45.integrals := by
  intro env _ t hF
  simp [Rubi.Section7_2_4.rubi724r45, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi724r45_holdsF_real : Rubi.Section7_2_4.rubi724r45.HoldsF .real :=
  rubi724r45_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi724r45_holdsF_complex : Rubi.Section7_2_4.rubi724r45.HoldsF .complex :=
  rubi724r45_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 7.2.4 #46: rewriting as the same integral. -/
private theorem rubi724r46_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_2_4.rubi724r46.conditions
      Rubi.Section7_2_4.rubi724r46.body Rubi.Section7_2_4.rubi724r46.result
      Rubi.Section7_2_4.rubi724r46.integrals := by
  intro env _ t hF
  simp [Rubi.Section7_2_4.rubi724r46, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1,
    env "e2" = e2, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi724r46_holdsF_real : Rubi.Section7_2_4.rubi724r46.HoldsF .real :=
  rubi724r46_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi724r46_holdsF_complex : Rubi.Section7_2_4.rubi724r46.HoldsF .complex :=
  rubi724r46_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 7.2.5 #3: rewriting as the same integral. -/
private theorem rubi725r3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_2_5.rubi725r3.conditions
      Rubi.Section7_2_5.rubi725r3.body Rubi.Section7_2_5.rubi725r3.result
      Rubi.Section7_2_5.rubi725r3.integrals := by
  intro env hcs t hF
  simp [Rubi.Section7_2_5.rubi725r3, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi725r3_holdsF_real : Rubi.Section7_2_5.rubi725r3.HoldsF .real :=
  rubi725r3_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi725r3_holdsF_complex : Rubi.Section7_2_5.rubi725r3.HoldsF .complex :=
  rubi725r3_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 7.2.5 #9: rewriting as another integral. -/
private theorem rubi725r9_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (chc : CoshCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_2_5.rubi725r9.conditions
      Rubi.Section7_2_5.rubi725r9.body Rubi.Section7_2_5.rubi725r9.result
      Rubi.Section7_2_5.rubi725r9.integrals := by
  intro env hcs t hF
  simp [Rubi.Section7_2_5.rubi725r9, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1,
    env "e2" = e2, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, he2, hi1, ho1, hi2, ho2, ho3, hi3, ho4, -, -, -, -⟩ := hcs
  have hv1 : e1 = -(-(c * d1)) := by linear_combination he1
  subst hv1
  clear he1
  have hv2 : e2 = -(c * d2) := by linear_combination he2
  subst hv2
  clear he2
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have ho3n := oc.ne _ _ ho3
  have ho31n := oc.ne _ _ (oc.trans _ _ _ ho3 ho1)
  have ho32n := oc.ne _ _ (oc.trans _ _ _ ho3 ho2)
  have ho34n := oc.ne _ _ (oc.trans _ _ _ ho3 ho4)
  have ho4n := oc.ne _ _ ho4
  have hbdn := chc.mul_near ic hbd
  have hbdr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbdn.1.mono fun _ h => h.1
  have hbds5 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbdn.2.mono fun _ h => Or.inl h.1
  have hbdr7 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbdn.1.mono fun _ h => h.2
  have hbds7 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbdn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdr52 := ic.root_sq _ hbdr5.self_of_nhds
  have hbds5u0 := ic.radicand_ne hbdr5.self_of_nhds (K.ne_of_closed_neg_one hbds5.self_of_nhds)
  have hbds50 := K.ne_of_closed_neg_one hbds5.self_of_nhds
  have hbdr72 := ic.root_sq _ hbdr7.self_of_nhds
  have hbds7u0 := ic.radicand_ne hbdr7.self_of_nhds (K.ne_of_closed_neg_one hbds7.self_of_nhds)
  have hbds70 := K.ne_of_closed_neg_one hbds7.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbdr5 hbds5 hbdr7 hbds7 h1
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) n = W1 at *
  generalize P.pow (d1 + (-(-(c * d1))) * t) p = W2 at *
  generalize P.pow (d2 + (-(c * d2)) * t) p = W3 at *
  generalize I.fn Op1.arccosh (c * t) = z1 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize P.pow (f + g * t) m = W4 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz2 : d1 + (-(-(c * d1))) * t = z2 at *
  generalize hz3 : d2 + (-(c * d2)) * t = z3 at *
  generalize hz5 : a + b * z1 = z5 at *
  field_simp

theorem rubi725r9_holdsF_real : Rubi.Section7_2_5.rubi725r9.HoldsF .real :=
  rubi725r9_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real OrdCalc.real

omit [CharZero 𝕜] in
/-- 7.2.5 #19: rewriting as another integral. -/
private theorem rubi725r19_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (chc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_2_5.rubi725r19.conditions
      Rubi.Section7_2_5.rubi725r19.body Rubi.Section7_2_5.rubi725r19.result
      Rubi.Section7_2_5.rubi725r19.integrals := by
  intro env hcs t hF
  simp [Rubi.Section7_2_5.rubi725r19, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  have hi1 := hcs
  have hbcn := chc.mul_near ic hbc
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbcn.1.mono fun _ h => h.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbcn.2.mono fun _ h => Or.inl h.1
  have hbcr6 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbcn.1.mono fun _ h => h.2
  have hbcs6 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne hbcr4.self_of_nhds (K.ne_of_closed_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_of_closed_neg_one hbcs4.self_of_nhds
  have hbcr62 := ic.root_sq _ hbcr6.self_of_nhds
  have hbcs6u0 := ic.radicand_ne hbcr6.self_of_nhds (K.ne_of_closed_neg_one hbcs6.self_of_nhds)
  have hbcs60 := K.ne_of_closed_neg_one hbcs6.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbcr4 hbcs4 hbcr6 hbcs6 h1
  generalize P.pow (a + b * I.fn Op1.arccosh (c * t)) n = W1 at *
  generalize I.fn Op1.arccosh (c * t) = z1 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize P.pow (f + g * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : f + g * t = z2 at *
  generalize hz4 : a + b * z1 = z4 at *
  field_simp

theorem rubi725r19_holdsF_real : Rubi.Section7_2_5.rubi725r19.HoldsF .real :=
  rubi725r19_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real CoshCalc.real

omit [CharZero 𝕜] in
/-- 7.2.5 #22: rewriting as the same integral. -/
private theorem rubi725r22_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_2_5.rubi725r22.conditions
      Rubi.Section7_2_5.rubi725r22.body Rubi.Section7_2_5.rubi725r22.result
      Rubi.Section7_2_5.rubi725r22.integrals := by
  intro env _ t hF
  simp [Rubi.Section7_2_5.rubi725r22, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi725r22_holdsF_real : Rubi.Section7_2_5.rubi725r22.HoldsF .real :=
  rubi725r22_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi725r22_holdsF_complex : Rubi.Section7_2_5.rubi725r22.HoldsF .complex :=
  rubi725r22_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- rubi731r7Old: rewriting as the same integral. -/
private theorem rubi731r7Old_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_3_1.rubi731r7Old.conditions
      Rubi.Section7_3_1.rubi731r7Old.body Rubi.Section7_3_1.rubi731r7Old.result
      Rubi.Section7_3_1.rubi731r7Old.integrals := by
  intro env _ t hF
  simp [Rubi.Section7_3_1.rubi731r7Old, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi731r7Old_holdsF_real : Rubi.Section7_3_1.rubi731r7Old.HoldsF .real :=
  rubi731r7Old_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi731r7Old_holdsF_complex : Rubi.Section7_3_1.rubi731r7Old.HoldsF .complex :=
  rubi731r7Old_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- rubi731r8Old: rewriting as the same integral. -/
private theorem rubi731r8Old_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_3_1.rubi731r8Old.conditions
      Rubi.Section7_3_1.rubi731r8Old.body Rubi.Section7_3_1.rubi731r8Old.result
      Rubi.Section7_3_1.rubi731r8Old.integrals := by
  intro env _ t hF
  simp [Rubi.Section7_3_1.rubi731r8Old, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi731r8Old_holdsF_real : Rubi.Section7_3_1.rubi731r8Old.HoldsF .real :=
  rubi731r8Old_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi731r8Old_holdsF_complex : Rubi.Section7_3_1.rubi731r8Old.HoldsF .complex :=
  rubi731r8Old_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 7.3.1 #2: lowering `p` by 1. -/
private theorem rubi731r2_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_3_1List.rubi731r2.conditions
      Rubi.Section7_3_1List.rubi731r2.body Rubi.Section7_3_1List.rubi731r2.result
      Rubi.Section7_3_1List.rubi731r2.integrals := by
  intro env hcs t hF
  simp [Rubi.Section7_3_1List.rubi731r2, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh ((c * x)⁻¹)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ P.powDefined (1 + (-(c ^ 2 * x ^ 2))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbi] with x hba hbb hbc hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbc0 := K.ne_zero _ _ hbc
    have hbbi0 := K.ne_of_closed_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.fn Op1.arctanh ((c * v)⁻¹)) hbc.self_of_nhds
    (((chain (f := fun v => (c * v)⁻¹) (ic.arctanh_at _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + (-1)) = P.pow
    (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p / (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) ^ 1 := by
    rw [K.pow_shift hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1]
  clear hba hbb hbc hbbi hd1 h1 hp1
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p = W2 at *
  generalize I.fn Op1.arctanh ((c * t)⁻¹) = z1 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbbi0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz5 : a + b * z1 = z5 at *
  field_simp
  subst hz5
  grind

theorem rubi731r2_holdsF_real : Rubi.Section7_3_1List.rubi731r2.HoldsF .real :=
  rubi731r2_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rubi731r2_holdsF_complex : Rubi.Section7_3_1List.rubi731r2.HoldsF .complex :=
  rubi731r2_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex OrdCalc.complex

/-- 7.3.1 #169: rewriting as another integral. -/
private theorem rubi731r169_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_3_1List.rubi731r169.conditions
      Rubi.Section7_3_1List.rubi731r169.body Rubi.Section7_3_1List.rubi731r169.result
      Rubi.Section7_3_1List.rubi731r169.integrals := by
  intro env _ t hF
  simp [Rubi.Section7_3_1List.rubi731r169, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "c" = c, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n)⁻¹ ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hba.mono fun x h => (PowerAlg.combo K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * P.pow x (2 * n)) = 0 ∨ P.powDefined
    (1 + (-(c ^ 2 * P.pow x (2 * n)))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbci] with x hba hbb hbc hbci
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbci0 := K.ne_of_closed_neg_one hbci
    have := (PowerAlg.combo K al (2) (0) (0) (2 * n) hba hba (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_id' t).fun_mul (chain (f := fun v => (c * P.pow v n)⁻¹)
    (ic.arctanh_at _ hbc.self_of_nhds) (((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).fun_inv (by grind)))).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hp1 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlg.combo K al (2) (0) (0) (2 * n) hba.self_of_nhds hba.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbc hbci hd1 h1 hp1
  generalize I.fn Op1.arctanh ((c * P.pow t n)⁻¹) = z1 at *
  generalize P.pow t (2 * n) = W1 at *
  generalize P.pow t n = W2 at *
  have hfa1 : 1 + (-(c * W2)⁻¹ ^ 2) = (1 + (-(c ^ 2 * W2 ^ 2))) * (-((c * W2) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * W2 ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c ^ 2 * W2 ^ 2)) = zW at *
  field_simp
  grind

theorem rubi731r169_holdsF_real : Rubi.Section7_3_1List.rubi731r169.HoldsF .real :=
  rubi731r169_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real PowerAlg.real

theorem rubi731r169_holdsF_complex : Rubi.Section7_3_1List.rubi731r169.HoldsF .complex :=
  rubi731r169_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    PowerAlg.complex

omit [CharZero 𝕜] in
/-- rubi732r19Old: rewriting as the same integral. -/
private theorem rubi732r19Old_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_3_2.rubi732r19Old.conditions
      Rubi.Section7_3_2.rubi732r19Old.body Rubi.Section7_3_2.rubi732r19Old.result
      Rubi.Section7_3_2.rubi732r19Old.integrals := by
  intro env _ t hF
  simp [Rubi.Section7_3_2.rubi732r19Old, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi732r19Old_holdsF_real : Rubi.Section7_3_2.rubi732r19Old.HoldsF .real :=
  rubi732r19Old_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi732r19Old_holdsF_complex : Rubi.Section7_3_2.rubi732r19Old.HoldsF .complex :=
  rubi732r19Old_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- rubi732r20Old: rewriting as the same integral. -/
private theorem rubi732r20Old_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_3_2.rubi732r20Old.conditions
      Rubi.Section7_3_2.rubi732r20Old.body Rubi.Section7_3_2.rubi732r20Old.result
      Rubi.Section7_3_2.rubi732r20Old.integrals := by
  intro env _ t hF
  simp [Rubi.Section7_3_2.rubi732r20Old, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi732r20Old_holdsF_real : Rubi.Section7_3_2.rubi732r20Old.HoldsF .real :=
  rubi732r20Old_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi732r20Old_holdsF_complex : Rubi.Section7_3_2.rubi732r20Old.HoldsF .complex :=
  rubi732r20Old_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 7.3.3 #17: rewriting as another integral. -/
private theorem rubi733r17_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_3_3.rubi733r17.conditions
      Rubi.Section7_3_3.rubi733r17.body Rubi.Section7_3_3.rubi733r17.result
      Rubi.Section7_3_3.rubi733r17.integrals := by
  intro env hcs t hF
  simp [Rubi.Section7_3_3.rubi733r17, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, hl1, hi2, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbci h1
  generalize P.pow (a + b * I.fn Op1.arctanh (c * P.pow t n)) p = W1 at *
  generalize I.fn Op1.arctanh (c * P.pow t n) = z1 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize P.pow t n = W3 at *
  have hfa1 : 1 + (-(c * W3) ^ 2) = 1 + (-(c ^ 2 * W3 ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * W3 ^ 2)) = zW at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz4 : a + b * z1 = z4 at *
  field_simp

theorem rubi733r17_holdsF_real : Rubi.Section7_3_3.rubi733r17.HoldsF .real :=
  rubi733r17_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real real_ord

theorem rubi733r17_holdsF_complex : Rubi.Section7_3_3.rubi733r17.HoldsF .complex :=
  rubi733r17_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex complex_ord

omit [CharZero 𝕜] in
/-- 7.3.3 #18: rewriting as another integral. -/
private theorem rubi733r18_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_3_3.rubi733r18.conditions
      Rubi.Section7_3_3.rubi733r18.body Rubi.Section7_3_3.rubi733r18.result
      Rubi.Section7_3_3.rubi733r18.integrals := by
  intro env hcs t hF
  simp [Rubi.Section7_3_3.rubi733r18, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hi1, hl1, hi2, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n)⁻¹ ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n)⁻¹ ^ 2)) (-1) :=
    hbd.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdi0 := K.ne_of_closed_neg_one hbdi.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbdi h1
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * P.pow t n)⁻¹)) p = W1 at *
  generalize I.fn Op1.arctanh ((c * P.pow t n)⁻¹) = z1 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize P.pow t n = W3 at *
  have hfa1 : 1 + (-(c * W3)⁻¹ ^ 2) = (1 + (-(c ^ 2 * W3 ^ 2))) * (-((c * W3) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * W3 ^ 2)) ≠ 0 := left_ne_zero_of_mul hbdi0
  generalize hzW : 1 + (-(c ^ 2 * W3 ^ 2)) = zW at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz7 : a + b * z1 = z7 at *
  field_simp

theorem rubi733r18_holdsF_real : Rubi.Section7_3_3.rubi733r18.HoldsF .real :=
  rubi733r18_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real real_ord

theorem rubi733r18_holdsF_complex : Rubi.Section7_3_3.rubi733r18.HoldsF .complex :=
  rubi733r18_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex complex_ord

omit [CharZero 𝕜] in
/-- 7.3.3 #19: rewriting as the same integral. -/
private theorem rubi733r19_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_3_3.rubi733r19.conditions
      Rubi.Section7_3_3.rubi733r19.body Rubi.Section7_3_3.rubi733r19.result
      Rubi.Section7_3_3.rubi733r19.integrals := by
  intro env _ t hF
  simp [Rubi.Section7_3_3.rubi733r19, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi733r19_holdsF_real : Rubi.Section7_3_3.rubi733r19.HoldsF .real :=
  rubi733r19_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi733r19_holdsF_complex : Rubi.Section7_3_3.rubi733r19.HoldsF .complex :=
  rubi733r19_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 7.3.3 #20: rewriting as the same integral. -/
private theorem rubi733r20_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_3_3.rubi733r20.conditions
      Rubi.Section7_3_3.rubi733r20.body Rubi.Section7_3_3.rubi733r20.result
      Rubi.Section7_3_3.rubi733r20.integrals := by
  intro env _ t hF
  simp [Rubi.Section7_3_3.rubi733r20, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi733r20_holdsF_real : Rubi.Section7_3_3.rubi733r20.HoldsF .real :=
  rubi733r20_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi733r20_holdsF_complex : Rubi.Section7_3_3.rubi733r20.HoldsF .complex :=
  rubi733r20_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- rubi732r3U: rewriting as the same integral. -/
private theorem rubi732r3U_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_3_5.rubi732r3U.conditions
      Rubi.Section7_3_5.rubi732r3U.body Rubi.Section7_3_5.rubi732r3U.result
      Rubi.Section7_3_5.rubi732r3U.integrals := by
  intro env hcs t hF
  simp [Rubi.Section7_3_5.rubi732r3U, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi732r3U_holdsF_real : Rubi.Section7_3_5.rubi732r3U.HoldsF .real :=
  rubi732r3U_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi732r3U_holdsF_complex : Rubi.Section7_3_5.rubi732r3U.HoldsF .complex :=
  rubi732r3U_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- rubi732r4U: rewriting as the same integral. -/
private theorem rubi732r4U_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_3_5.rubi732r4U.conditions
      Rubi.Section7_3_5.rubi732r4U.body Rubi.Section7_3_5.rubi732r4U.result
      Rubi.Section7_3_5.rubi732r4U.integrals := by
  intro env hcs t hF
  simp [Rubi.Section7_3_5.rubi732r4U, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi732r4U_holdsF_real : Rubi.Section7_3_5.rubi732r4U.HoldsF .real :=
  rubi732r4U_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi732r4U_holdsF_complex : Rubi.Section7_3_5.rubi732r4U.HoldsF .complex :=
  rubi732r4U_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- rubi732r11U: rewriting as the same integral. -/
private theorem rubi732r11U_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_3_5.rubi732r11U.conditions
      Rubi.Section7_3_5.rubi732r11U.body Rubi.Section7_3_5.rubi732r11U.result
      Rubi.Section7_3_5.rubi732r11U.integrals := by
  intro env hcs t hF
  simp [Rubi.Section7_3_5.rubi732r11U, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi732r11U_holdsF_real : Rubi.Section7_3_5.rubi732r11U.HoldsF .real :=
  rubi732r11U_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi732r11U_holdsF_complex : Rubi.Section7_3_5.rubi732r11U.HoldsF .complex :=
  rubi732r11U_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- rubi732r12U: rewriting as the same integral. -/
private theorem rubi732r12U_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_3_5.rubi732r12U.conditions
      Rubi.Section7_3_5.rubi732r12U.body Rubi.Section7_3_5.rubi732r12U.result
      Rubi.Section7_3_5.rubi732r12U.integrals := by
  intro env hcs t hF
  simp [Rubi.Section7_3_5.rubi732r12U, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi732r12U_holdsF_real : Rubi.Section7_3_5.rubi732r12U.HoldsF .real :=
  rubi732r12U_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi732r12U_holdsF_complex : Rubi.Section7_3_5.rubi732r12U.HoldsF .complex :=
  rubi732r12U_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 7.3.3 #63: raising `p` by 1. -/
private theorem rubi733r63_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_3_6.rubi733r63.conditions
      Rubi.Section7_3_6.rubi733r63.body Rubi.Section7_3_6.rubi733r63.result
      Rubi.Section7_3_6.rubi733r63.integrals := by
  intro env hcs t hF
  simp [Rubi.Section7_3_6.rubi733r63, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, -, hl1, hn1, hn2, -⟩ := hcs
  have hv1 : d = -(a ^ 2 * c) := by linear_combination he1
  subst hv1
  clear he1
  have hl1 := ord.2 _ hl1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(a * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(a * x)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + (-(a ^ 2 * c)) * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => c + (-(a ^ 2 * c)) * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (chain (f := fun v => n * I.fn Op1.arctanh ((a * v)⁻¹)) (fc.exp _)
    ((chain (f := fun v => (a * v)⁻¹) (ic.arctanh_at _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (c + (-(a ^ 2 * c)) * t ^ 2) (p + 1) = P.pow (c + (-(a ^ 2 * c)) * t ^ 2) p *
    (c + (-(a ^ 2 * c)) * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbci hd1 h1 hp1
  generalize P.pow (c + (-(a ^ 2 * c)) * t ^ 2) (p + 1) = W1 at *
  have hex1 := fc.exp_ne (n * I.fn Op1.arctanh ((a * t)⁻¹))
  generalize I.exp (n * I.fn Op1.arctanh ((a * t)⁻¹)) = ex1 at *
  generalize P.pow (c + (-(a ^ 2 * c)) * t ^ 2) p = W2 at *
  generalize I.fn Op1.arctanh ((a * t)⁻¹) = z1 at *
  have hfa1 : 1 + (-(a * t)⁻¹ ^ 2) = (1 + (-(a ^ 2 * t ^ 2))) * (-((a * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  have hfa2 : c + (-(a ^ 2 * c)) * t ^ 2 = c * (1 + (-(a ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + (-(a ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(a ^ 2 * t ^ 2)) = zW at *
  generalize hw1 : n ^ 2 + -(4 * (p + 1) ^ 2) = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi733r63_holdsF_real : Rubi.Section7_3_6.rubi733r63.HoldsF .real :=
  rubi733r63_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real FunCalc.real real_ord

theorem rubi733r63_holdsF_complex : Rubi.Section7_3_6.rubi733r63.HoldsF .complex :=
  rubi733r63_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    FunCalc.complex complex_ord

/-- 7.3.3 #65: raising `p` by 1. -/
private theorem rubi733r65_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_3_6.rubi733r65.conditions
      Rubi.Section7_3_6.rubi733r65.body Rubi.Section7_3_6.rubi733r65.result
      Rubi.Section7_3_6.rubi733r65.integrals := by
  intro env hcs t hF
  simp [Rubi.Section7_3_6.rubi733r65, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, -, -, hn1, hn2, -⟩ := hcs
  have hv1 : d = -(a ^ 2 * c) := by linear_combination he1
  subst hv1
  clear he1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(a * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(a * x)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + (-(a ^ 2 * c)) * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬a ^ 2 = 0 := by grind
  have hg2 : ¬c = 0 := by grind
  have hg3 : ¬a = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => c + (-(a ^ 2 * c)) * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (chain (f := fun v => n * I.fn Op1.arctanh ((a * v)⁻¹)) (fc.exp _)
    ((chain (f := fun v => (a * v)⁻¹) (ic.arctanh_at _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (c + (-(a ^ 2 * c)) * t ^ 2) (p + 1) = P.pow (c + (-(a ^ 2 * c)) * t ^ 2) p *
    (c + (-(a ^ 2 * c)) * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbci hd1 h1 hp1
  generalize P.pow (c + (-(a ^ 2 * c)) * t ^ 2) (p + 1) = W1 at *
  have hex1 := fc.exp_ne (n * I.fn Op1.arctanh ((a * t)⁻¹))
  generalize I.exp (n * I.fn Op1.arctanh ((a * t)⁻¹)) = ex1 at *
  generalize P.pow (c + (-(a ^ 2 * c)) * t ^ 2) p = W2 at *
  generalize I.fn Op1.arctanh ((a * t)⁻¹) = z1 at *
  have hfa1 : 1 + (-(a * t)⁻¹ ^ 2) = (1 + (-(a ^ 2 * t ^ 2))) * (-((a * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  have hfa2 : c + (-(a ^ 2 * c)) * t ^ 2 = c * (1 + (-(a ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + (-(a ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(a ^ 2 * t ^ 2)) = zW at *
  generalize hw1 : n ^ 2 + -(4 * (p + 1) ^ 2) = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi733r65_holdsF_real : Rubi.Section7_3_6.rubi733r65.HoldsF .real :=
  rubi733r65_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real FunCalc.real

theorem rubi733r65_holdsF_complex : Rubi.Section7_3_6.rubi733r65.HoldsF .complex :=
  rubi733r65_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    FunCalc.complex

/-- 7.3.3 #67: raising `p` by 1. -/
private theorem rubi733r67_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_3_6.rubi733r67.conditions
      Rubi.Section7_3_6.rubi733r67.body Rubi.Section7_3_6.rubi733r67.result
      Rubi.Section7_3_6.rubi733r67.integrals := by
  intro env hcs t hF
  simp [Rubi.Section7_3_6.rubi733r67, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, -, -, hn1, hn2, -⟩ := hcs
  have hv1 : d = -(a ^ 2 * c) := by linear_combination he1
  subst hv1
  clear he1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(a * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(a * x)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + (-(a ^ 2 * c)) * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬(a) ^ 3 = 0 := by grind
  have hg2 : ¬c = 0 := by grind
  have hg3 : ¬a ^ 2 = 0 := by grind
  have hg4 : ¬a = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => c + (-(a ^ 2 * c)) * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (chain (f := fun v => n * I.fn Op1.arctanh ((a * v)⁻¹)) (fc.exp _)
    ((chain (f := fun v => (a * v)⁻¹) (ic.arctanh_at _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (c + (-(a ^ 2 * c)) * t ^ 2) (p + 1) = P.pow (c + (-(a ^ 2 * c)) * t ^ 2) p *
    (c + (-(a ^ 2 * c)) * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbci hd1 h1 hp1
  generalize P.pow (c + (-(a ^ 2 * c)) * t ^ 2) (p + 1) = W1 at *
  have hex1 := fc.exp_ne (n * I.fn Op1.arctanh ((a * t)⁻¹))
  generalize I.exp (n * I.fn Op1.arctanh ((a * t)⁻¹)) = ex1 at *
  generalize P.pow (c + (-(a ^ 2 * c)) * t ^ 2) p = W2 at *
  generalize I.fn Op1.arctanh ((a * t)⁻¹) = z1 at *
  have hfa1 : 1 + (-(a * t)⁻¹ ^ 2) = (1 + (-(a ^ 2 * t ^ 2))) * (-((a * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  have hfa2 : c + (-(a ^ 2 * c)) * t ^ 2 = c * (1 + (-(a ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + (-(a ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(a ^ 2 * t ^ 2)) = zW at *
  generalize hw1 : n ^ 2 + 2 * (p + 1) = w1 at *
  generalize hw2 : n ^ 2 + -(4 * (p + 1) ^ 2) = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi733r67_holdsF_real : Rubi.Section7_3_6.rubi733r67.HoldsF .real :=
  rubi733r67_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real FunCalc.real

theorem rubi733r67_holdsF_complex : Rubi.Section7_3_6.rubi733r67.HoldsF .complex :=
  rubi733r67_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    FunCalc.complex

/-- rubi734r5Misc: rewriting as another integral. -/
private theorem rubi734r5Misc_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_3_7.rubi734r5Misc.conditions
      Rubi.Section7_3_7.rubi734r5Misc.body Rubi.Section7_3_7.rubi734r5Misc.result
      Rubi.Section7_3_7.rubi734r5Misc.integrals := by
  intro env hcs t hF
  simp [Rubi.Section7_3_7.rubi734r5Misc, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨-, -, hn1, hn2⟩ := hcs
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(a + b * P.pow x n) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(a + b * P.pow x n) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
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
  have hg1 : ¬m + 1 = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -a ^ 2 + -(2 * a * b * P.pow x (n)) + -(b ^ 2 * P.pow x (2 * n)) =
    0 ∨ P.powDefined (1 + (-a ^ 2) + (-(2 * a * b * P.pow x n)) + (-(b ^ 2 * P.pow x (2 * n))))
    (-1) := by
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
    (chain (f := fun v => a + b * P.pow v n) (ic.arctanh_at _ hbc.self_of_nhds)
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
  generalize I.fn Op1.arctanh (a + b * P.pow t n) = z1 at *
  generalize P.pow t (m + 1) = W1 at *
  generalize P.pow t (m + n) = W2 at *
  generalize P.pow t (2 * n) = W3 at *
  generalize P.pow t m = W4 at *
  generalize P.pow t n = W5 at *
  generalize hz4 : 1 + (-(a + b * W5) ^ 2) = z4 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz4
  grind

theorem rubi734r5Misc_holdsF_real : Rubi.Section7_3_7.rubi734r5Misc.HoldsF .real :=
  rubi734r5Misc_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real PowerAlg.real

theorem rubi734r5Misc_holdsF_complex : Rubi.Section7_3_7.rubi734r5Misc.HoldsF .complex :=
  rubi734r5Misc_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    PowerAlg.complex

/-- 7.3.4 #6: rewriting as another integral. -/
private theorem rubi734r6_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_3_7.rubi734r6.conditions
      Rubi.Section7_3_7.rubi734r6.body Rubi.Section7_3_7.rubi734r6.result
      Rubi.Section7_3_7.rubi734r6.integrals := by
  intro env hcs t hF
  simp [Rubi.Section7_3_7.rubi734r6, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨-, -, hn1, hn2⟩ := hcs
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (-(a + b * P.pow x n)⁻¹ ^ 2) = 0 ∨ P.powDefined
    (1 + (-(a + b * P.pow x n)⁻¹ ^ 2)) (-1) :=
    hbd.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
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
  have hg1 : ¬m + 1 = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -a ^ 2 + -(2 * a * b * P.pow x (n)) + -(b ^ 2 * P.pow x (2 * n)) =
    0 ∨ P.powDefined (1 + (-a ^ 2) + (-(2 * a * b * P.pow x n)) + (-(b ^ 2 * P.pow x (2 * n))))
    (-1) := by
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
    (chain (f := fun v => (a + b * P.pow v n)⁻¹) (ic.arctanh_at _ hbd.self_of_nhds)
    ((((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _).fun_inv hbc0))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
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
  generalize I.fn Op1.arctanh ((a + b * P.pow t n)⁻¹) = z1 at *
  generalize P.pow t (m + 1) = W1 at *
  generalize P.pow t (m + n) = W2 at *
  generalize P.pow t (2 * n) = W3 at *
  generalize P.pow t m = W4 at *
  generalize P.pow t n = W5 at *
  have hfa1 : 1 + (-(a + b * W5)⁻¹ ^ 2) = (1 + (-(a + b * W5) ^ 2)) * (-((a + b * W5) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(a + b * W5) ^ 2) ≠ 0 := left_ne_zero_of_mul hbdi0
  generalize hzW : 1 + (-(a + b * W5) ^ 2) = zW at *
  generalize hz3 : a + b * W5 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi734r6_holdsF_real : Rubi.Section7_3_7.rubi734r6.HoldsF .real :=
  rubi734r6_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real PowerAlg.real

theorem rubi734r6_holdsF_complex : Rubi.Section7_3_7.rubi734r6.HoldsF .complex :=
  rubi734r6_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    PowerAlg.complex

/-- 7.3.4 #18: raising `m` by 1. -/
private theorem rubi734r18_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_3_7.rubi734r18.conditions
      Rubi.Section7_3_7.rubi734r18.body Rubi.Section7_3_7.rubi734r18.result
      Rubi.Section7_3_7.rubi734r18.integrals := by
  intro env hcs t hF
  simp [Rubi.Section7_3_7.rubi734r18, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  subst he1
  have hbei : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x * (I.root (a + c ^ 2 * x ^ 2) 2)⁻¹)⁻¹ ^ 2) = 0 ∨
    P.powDefined (1 + (-(c * x * (I.root (a + c ^ 2 * x ^ 2) 2)⁻¹)⁻¹ ^ 2)) (-1) :=
    hbe.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbcu0 := ic.radicand_ne hbb.self_of_nhds (K.ne_of_closed_neg_one hbc.self_of_nhds)
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  obtain ⟨⟨hbda0, hbdb0⟩, hbdc0⟩ :=
    hbd.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbei0 := K.ne_of_closed_neg_one hbei.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (chain (f := fun v =>
    (c * v * (I.root (a + c ^ 2 * v ^ 2) 2)⁻¹)⁻¹) (ic.arctanh_at _ hbe.self_of_nhds)
    ((((hasDerivAt_id' t).const_mul _).fun_mul ((chain (f := fun v => a + c ^ 2 * v ^ 2)
    (ic.root _ hbb.self_of_nhds hbcu0) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_inv hbc0)).fun_inv (by grind)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbei hd1 h1 hp1
  generalize I.fn Op1.arctanh ((c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹)⁻¹) = z1 at *
  generalize I.root (a + c ^ 2 * t ^ 2) 2 = z2 at *
  generalize P.pow (d * t) (m + 1) = W1 at *
  generalize P.pow (d * t) m = W2 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbdc_z2 : z2 ≠ 0 := by
    rintro rfl
    simp at hbdc0
  generalize hz9 : 1 + (-(c * t * z2⁻¹)⁻¹ ^ 2) = z9 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz9
  grind

theorem rubi734r18_holdsF_real : Rubi.Section7_3_7.rubi734r18.HoldsF .real :=
  rubi734r18_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rubi734r18_holdsF_complex : Rubi.Section7_3_7.rubi734r18.HoldsF .complex :=
  rubi734r18_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

/-- 7.5.1 #2: rewriting as another integral. -/
private theorem rubi751r2_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_5_1.rubi751r2.conditions
      Rubi.Section7_5_1.rubi751r2.body Rubi.Section7_5_1.rubi751r2.result
      Rubi.Section7_5_1.rubi751r2.integrals := by
  intro env _ t hF
  simp [Rubi.Section7_5_1.rubi751r2, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "c" = c at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hbbn := ic.arcsinh_near (r := fun x => 1 + (c ^ 2 * x ^ 2)⁻¹) hbb (fun x => by ring)
  have hbbr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c ^ 2 * x ^ 2)⁻¹) 2 := hbbn.1
  have hbbs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c ^ 2 * x ^ 2)⁻¹) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c ^ 2 * x ^ 2)⁻¹) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbbr42 := ic.root_sq _ hbbr4.self_of_nhds
  have hbbs4u0 := ic.radicand_ne hbbr4.self_of_nhds (K.ne_of_closed_neg_one hbbs4.self_of_nhds)
  have hbbs40 := K.ne_of_closed_neg_one hbbs4.self_of_nhds
  have hg1 : ¬c = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬c ^ 2 = 0 ∧ ¬x ^ 2 = 0 ∨ P.powDefined (c ^ 2 * x ^ 2) (-1) := by
    filter_upwards [hba, hbb, hbbr4, hbbs4] with x hba hbb hbbr4 hbbs4
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbbs40 := K.ne_of_closed_neg_one hbbs4
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∧ ¬I.root (1 + (c ^ 2 * x ^ 2)⁻¹) 2 = 0 ∨ P.powDefined
    (x * I.root (1 + (c ^ 2 * x ^ 2)⁻¹) 2) (-1) := by
    filter_upwards [hba, hbb, hbbr4, hbbs4] with x hba hbb hbbr4 hbbs4
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbbs40 := K.ne_of_closed_neg_one hbbs4
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_id' t).fun_mul (chain (f := fun v => (c * v)⁻¹)
    (ic.arcsinh_at (r := 1 + (c ^ 2 * t ^ 2)⁻¹) hbb.self_of_nhds (by ring))
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind)))).fun_add (h1.const_mul _)).congr_deriv ?_
  clear hba hbb hbbr4 hbbs4 h1
  generalize I.root (1 + (c ^ 2 * t ^ 2)⁻¹) 2 = z1 at *
  generalize I.fn Op1.arcsinh ((c * t)⁻¹) = z2 at *
  field_simp
  grind

theorem rubi751r2_holdsF_real : Rubi.Section7_5_1.rubi751r2.HoldsF .real :=
  rubi751r2_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rubi751r2_holdsF_complex : Rubi.Section7_5_1.rubi751r2.HoldsF .complex :=
  rubi751r2_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

/-- 7.5.1 #8: lowering `m` by 1. -/
private theorem rubi751r8_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_5_1.rubi751r8.conditions
      Rubi.Section7_5_1.rubi751r8.body Rubi.Section7_5_1.rubi751r8.result
      Rubi.Section7_5_1.rubi751r8.integrals := by
  intro env hcs t hF
  simp [Rubi.Section7_5_1.rubi751r8, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  have hn1 := hcs
  have hbcn := ic.arcsinh_near (r := fun x => 1 + (c ^ 2 * x ^ 2)⁻¹) hbc (fun x => by ring)
  have hbcr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c ^ 2 * x ^ 2)⁻¹) 2 := hbcn.1
  have hbcs5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c ^ 2 * x ^ 2)⁻¹) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c ^ 2 * x ^ 2)⁻¹) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbcr52 := ic.root_sq _ hbcr5.self_of_nhds
  have hbcs5u0 := ic.radicand_ne hbcr5.self_of_nhds (K.ne_of_closed_neg_one hbcs5.self_of_nhds)
  have hbcs50 := K.ne_of_closed_neg_one hbcs5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬c = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬c ^ 2 = 0 ∧ ¬x ^ 2 = 0 ∨ P.powDefined (c ^ 2 * x ^ 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbcr5, hbcs5] with x hba hbb hbc hbcr5 hbcs5
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbcs50 := K.ne_of_closed_neg_one hbcs5
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c ^ 2 * x ^ 2)⁻¹) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c ^ 2 * x ^ 2)⁻¹) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbcr5, hbcs5] with x hba hbb hbc hbcr5 hbcs5
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbcs50 := K.ne_of_closed_neg_one hbcs5
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (((chain (f := fun v => (c * v)⁻¹)
    (ic.arcsinh_at (r := 1 + (c ^ 2 * t ^ 2)⁻¹) hbc.self_of_nhds (by ring))
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d * t) (m + (-1)) = P.pow (d * t) m / (d * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbcr5 hbcs5 hd1 hd2 h1 hp1 hp2
  generalize I.root (1 + (c ^ 2 * t ^ 2)⁻¹) 2 = z1 at *
  generalize I.fn Op1.arcsinh ((c * t)⁻¹) = z2 at *
  generalize P.pow (d * t) (m + (-1)) = W1 at *
  generalize P.pow (d * t) (m + 1) = W2 at *
  generalize P.pow (d * t) m = W3 at *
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

theorem rubi751r8_holdsF_real : Rubi.Section7_5_1.rubi751r8.HoldsF .real :=
  rubi751r8_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rubi751r8_holdsF_complex : Rubi.Section7_5_1.rubi751r8.HoldsF .complex :=
  rubi751r8_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

omit [CharZero 𝕜] in
/-- 7.5.1 #29: rewriting as the same integral. -/
private theorem rubi751r29_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_5_1.rubi751r29.conditions
      Rubi.Section7_5_1.rubi751r29.body Rubi.Section7_5_1.rubi751r29.result
      Rubi.Section7_5_1.rubi751r29.integrals := by
  intro env _ t hF
  simp [Rubi.Section7_5_1.rubi751r29, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi751r29_holdsF_real : Rubi.Section7_5_1.rubi751r29.HoldsF .real :=
  rubi751r29_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi751r29_holdsF_complex : Rubi.Section7_5_1.rubi751r29.HoldsF .complex :=
  rubi751r29_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 7.5.1 #30: rewriting as the same integral. -/
private theorem rubi751r30_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_5_1.rubi751r30.conditions
      Rubi.Section7_5_1.rubi751r30.body Rubi.Section7_5_1.rubi751r30.result
      Rubi.Section7_5_1.rubi751r30.integrals := by
  intro env _ t hF
  simp [Rubi.Section7_5_1.rubi751r30, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi751r30_holdsF_real : Rubi.Section7_5_1.rubi751r30.HoldsF .real :=
  rubi751r30_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi751r30_holdsF_complex : Rubi.Section7_5_1.rubi751r30.HoldsF .complex :=
  rubi751r30_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 7.5.2 #5: rewriting as the same integral. -/
private theorem rubi752r5_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_5_2.rubi752r5.conditions
      Rubi.Section7_5_2.rubi752r5.body Rubi.Section7_5_2.rubi752r5.result
      Rubi.Section7_5_2.rubi752r5.integrals := by
  intro env hcs t hF
  simp [Rubi.Section7_5_2.rubi752r5, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi752r5_holdsF_real : Rubi.Section7_5_2.rubi752r5.HoldsF .real :=
  rubi752r5_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi752r5_holdsF_complex : Rubi.Section7_5_2.rubi752r5.HoldsF .complex :=
  rubi752r5_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 7.5.2 #6: rewriting as the same integral. -/
private theorem rubi752r6_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_5_2.rubi752r6.conditions
      Rubi.Section7_5_2.rubi752r6.body Rubi.Section7_5_2.rubi752r6.result
      Rubi.Section7_5_2.rubi752r6.integrals := by
  intro env hcs t hF
  simp [Rubi.Section7_5_2.rubi752r6, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi752r6_holdsF_real : Rubi.Section7_5_2.rubi752r6.HoldsF .real :=
  rubi752r6_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi752r6_holdsF_complex : Rubi.Section7_5_2.rubi752r6.HoldsF .complex :=
  rubi752r6_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 7.5.2 #13: rewriting as the same integral. -/
private theorem rubi752r13_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_5_2.rubi752r13.conditions
      Rubi.Section7_5_2.rubi752r13.body Rubi.Section7_5_2.rubi752r13.result
      Rubi.Section7_5_2.rubi752r13.integrals := by
  intro env hcs t hF
  simp [Rubi.Section7_5_2.rubi752r13, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi752r13_holdsF_real : Rubi.Section7_5_2.rubi752r13.HoldsF .real :=
  rubi752r13_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi752r13_holdsF_complex : Rubi.Section7_5_2.rubi752r13.HoldsF .complex :=
  rubi752r13_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 7.5.2 #14: rewriting as the same integral. -/
private theorem rubi752r14_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Rubi.Section7_5_2.rubi752r14.conditions
      Rubi.Section7_5_2.rubi752r14.body Rubi.Section7_5_2.rubi752r14.result
      Rubi.Section7_5_2.rubi752r14.integrals := by
  intro env hcs t hF
  simp [Rubi.Section7_5_2.rubi752r14, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi752r14_holdsF_real : Rubi.Section7_5_2.rubi752r14.HoldsF .real :=
  rubi752r14_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi752r14_holdsF_complex : Rubi.Section7_5_2.rubi752r14.HoldsF .complex :=
  rubi752r14_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end OSR.Rubi.Section7Stated
