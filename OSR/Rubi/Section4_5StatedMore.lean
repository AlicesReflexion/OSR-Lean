module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.HalfPowers
public import OSR.Rubi.Stated.Section4_1_2_1
public import OSR.Rubi.Stated.Section4_1_2_2
public import OSR.Rubi.Stated.Section4_1_3_1
public import OSR.Rubi.Stated.Section4_3_2_1
public import OSR.Rubi.Stated.Section4_5_1_2
public import OSR.Rubi.Stated.Section4_5_2_2
public import OSR.Rubi.Stated.Section5_1_3
public import OSR.Rubi.Stated.Section5_3_4

@[expose] public section

/-! # RUBI chapters 4 and 5: trigonometric and inverse trigonometric functions, mechanically stated
  rules

Proofs under `fractional_powers/1` of rules stated in `OSR/Rubi/Stated/`. -/

namespace OSR.Rubi.Section4_5StatedMore

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

private theorem real_ord : (∀ a, Interp.real.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
    ∀ a, Interp.real.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0 := by
  refine ⟨fun a (h : 1 < a) => ⟨?_, ?_, ?_⟩, fun a (h : a < -1) => ⟨?_, ?_, ?_⟩⟩ <;> intro h0 <;>
    linarith

private theorem noInt_3_2 [CharZero 𝕜] (I : Interp 𝕜) (q : ℤ → Prop) :
    (∃ n, I.toInt? (3 * 2⁻¹ : 𝕜) = some n ∧ q n) ↔ False := by
  simp only [iff_false]
  rintro ⟨n, h, -⟩
  have h1 := (I.toInt?_eq _ _).1 h
  have h2 : ((3 : ℤ) : 𝕜) = ((2 * n : ℤ) : 𝕜) := by
    push_cast
    rw [← h1]
    field_simp
  have h3 := Int.cast_injective h2
  omega

variable [CharZero 𝕜]

/-- 4.1.2.1 #68: splitting into two integrals. -/
private theorem rubi4121r68_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (hp : HalfPow I P) (ic : InvCalc I) (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_2_1.rubi4121r68.conditions
      Rubi.Section4_1_2_1.rubi4121r68.body Rubi.Section4_1_2_1.rubi4121r68.result
      Rubi.Section4_1_2_1.rubi4121r68.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_1_2_1.rubi4121r68, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [noInt_3_2 I, false_or] at *
  simp only [hp.pow_three, hp.def_three, Filter.eventually_and] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hba2 := ic.root_sq _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  obtain ⟨hbda0, hbdb0⟩ :=
    hbd.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hg1 : ¬a + -b = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * I.sin (e + f * x)) 2 = 0 ∧ ¬I.root
    (c + d * I.sin (e + f * x)) 2 = 0 ∨ P.powDefined (I.root (a + b * I.sin (e + f * x)) 2 * I.root
    (c + d * I.sin (e + f * x)) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd] with x hba hbb hbc hbd
    have hbb0 := K.ne_of_closed_neg_one hbb
    have hbd0 := hbd.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hba hbb hbc hbd h1 h2
  generalize I.root (a + b * I.sin (e + f * t)) 2 = z1 at *
  generalize I.root (c + d * I.sin (e + f * t)) 2 = z2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1 = z2 at *
  have hbda_z1 : z1 ≠ 0 := by
    rintro rfl
    simp at hbda0
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + -d ^ 2 = w3 at *
  generalize hw4 : a + -b = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz2
  grind

theorem rubi4121r68_holdsF_real : Rubi.Section4_1_2_1.rubi4121r68.HoldsF .real :=
  rubi4121r68_holdsF Interp.real PowerExt.real PowerCalc.real HalfPow.real InvCalc.real FunCalc.real

theorem rubi4121r68_holdsF_complex : Rubi.Section4_1_2_1.rubi4121r68.HoldsF .complex :=
  rubi4121r68_holdsF Interp.complex PowerExt.complex PowerCalc.complex HalfPow.complex
    InvCalc.complex FunCalc.complex

/-- 4.1.2.2 #49: splitting into two integrals. -/
private theorem rubi4122r49_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_2_2.rubi4122r49.conditions
      Rubi.Section4_1_2_2.rubi4122r49.body Rubi.Section4_1_2_2.rubi4122r49.result
      Rubi.Section4_1_2_2.rubi4122r49.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_1_2_2.rubi4122r49, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, -⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.sin (e + f * x)) (n + 4) :=
    hba.mono fun x h => K.defined_of_eq (4) h (by push_cast; ring)
  have hg1 : ¬(d) ^ 4 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add h2).congr_deriv ?_
  have hp1 : P.pow (d * I.sin (e + f * t)) (n + 4) = P.pow (d * I.sin (e + f * t)) n *
    (d * I.sin (e + f * t)) ^ 4 :=
    K.pow_shift hba0 _ _ 4 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (d * I.sin (e + f * t)) (n + 4) = W1 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W2 at *
  generalize P.pow (d * I.sin (e + f * t)) n = W3 at *
  have hsc3 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * sn1 = z2 at *
  field_simp
  subst hz2
  grind

theorem rubi4122r49_holdsF_real : Rubi.Section4_1_2_2.rubi4122r49.HoldsF .real :=
  rubi4122r49_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rubi4122r49_holdsF_complex : Rubi.Section4_1_2_2.rubi4122r49.HoldsF .complex :=
  rubi4122r49_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.1.3.1 #33: splitting into two integrals. -/
private theorem rubi4131r33_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (hp : HalfPow I P) (ic : InvCalc I) (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_1_3_1.rubi4131r33.conditions
      Rubi.Section4_1_3_1.rubi4131r33.body Rubi.Section4_1_3_1.rubi4131r33.result
      Rubi.Section4_1_3_1.rubi4131r33.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_1_3_1.rubi4131r33, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [noInt_3_2 I, false_or] at *
  simp only [hp.pow_three, hp.def_three, Filter.eventually_and] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hcs
  have hba2 := ic.root_sq _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  obtain ⟨hbda0, hbdb0⟩ :=
    hbd.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hg1 : ¬a + -b = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * I.sin (e + f * x)) 2 = 0 ∧ ¬I.root
    (c + d * I.sin (e + f * x)) 2 = 0 ∨ P.powDefined (I.root (a + b * I.sin (e + f * x)) 2 * I.root
    (c + d * I.sin (e + f * x)) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd] with x hba hbb hbc hbd
    have hbb0 := K.ne_of_closed_neg_one hbb
    have hbd0 := hbd.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb hbc hbd h1 h2
  generalize I.root (a + b * I.sin (e + f * t)) 2 = z1 at *
  generalize I.root (c + d * I.sin (e + f * t)) 2 = z2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1 = z2 at *
  have hbda_z1 : z1 ≠ 0 := by
    rintro rfl
    simp at hbda0
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + -d ^ 2 = w3 at *
  generalize hw4 : a + -b = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz2
  grind

theorem rubi4131r33_holdsF_real : Rubi.Section4_1_3_1.rubi4131r33.HoldsF .real :=
  rubi4131r33_holdsF Interp.real PowerExt.real PowerCalc.real HalfPow.real InvCalc.real FunCalc.real

theorem rubi4131r33_holdsF_complex : Rubi.Section4_1_3_1.rubi4131r33.HoldsF .complex :=
  rubi4131r33_holdsF Interp.complex PowerExt.complex PowerCalc.complex HalfPow.complex
    InvCalc.complex FunCalc.complex

/-- 4.3.2.1 #33: splitting into two integrals. -/
private theorem rubi4321r33_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (hp : HalfPow I P) (ic : InvCalc I) (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_3_2_1.rubi4321r33.conditions
      Rubi.Section4_3_2_1.rubi4321r33.body Rubi.Section4_3_2_1.rubi4321r33.result
      Rubi.Section4_3_2_1.rubi4321r33.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_3_2_1.rubi4321r33, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [noInt_3_2 I, false_or] at *
  simp only [hp.pow_three, hp.def_three, Filter.eventually_and] at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  obtain ⟨hn1, he1, hn2⟩ := hcs
  have hba0 := fc.tan_ne _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hbd0 := fc.tan_ne _ hbd.self_of_nhds
  have hbe2 := ic.root_sq _ hbe.self_of_nhds
  have hbfu0 := ic.radicand_ne hbe.self_of_nhds (K.ne_of_closed_neg_one hbf.self_of_nhds)
  have hbf0 := K.ne_of_closed_neg_one hbf.self_of_nhds
  have hg1 : ¬a = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbf h1 h2
  simp only [fc.tan_eq] at *
  generalize I.root (a + b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) 2 = z1 at *
  generalize I.root (c + d * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) 2 = z2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz3 : a + b * (sn1 * cs1⁻¹) = z3 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + d ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz3
  grind

theorem rubi4321r33_holdsF_real : Rubi.Section4_3_2_1.rubi4321r33.HoldsF .real :=
  rubi4321r33_holdsF Interp.real PowerExt.real PowerCalc.real HalfPow.real InvCalc.real FunCalc.real

theorem rubi4321r33_holdsF_complex : Rubi.Section4_3_2_1.rubi4321r33.HoldsF .complex :=
  rubi4321r33_holdsF Interp.complex PowerExt.complex PowerCalc.complex HalfPow.complex
    InvCalc.complex FunCalc.complex

/-- 4.5.1.2 #35: splitting into two integrals. -/
private theorem rubi4512r35_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (hp : HalfPow I P) (ic : InvCalc I) (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_5_1_2.rubi4512r35.conditions
      Rubi.Section4_5_1_2.rubi4512r35.body Rubi.Section4_5_1_2.rubi4512r35.result
      Rubi.Section4_5_1_2.rubi4512r35.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_5_1_2.rubi4512r35, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [noInt_3_2 I, false_or] at *
  simp only [hp.pow_three, hp.def_three, Filter.eventually_and] at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  have he1 := hcs
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hbd0 := fc.csc_ne _ hbd.self_of_nhds
  have hbe2 := ic.root_sq _ hbe.self_of_nhds
  have hbfu0 := ic.radicand_ne hbe.self_of_nhds (K.ne_of_closed_neg_one hbf.self_of_nhds)
  have hbf0 := K.ne_of_closed_neg_one hbf.self_of_nhds
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbf h1 h2
  simp only [fc.csc_eq] at *
  generalize I.root (a + b * (I.sin (e + f * t))⁻¹) 2 = z1 at *
  generalize I.root (d * (I.sin (e + f * t))⁻¹) 2 = z2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hbc_d : d ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  field_simp
  grind

theorem rubi4512r35_holdsF_real : Rubi.Section4_5_1_2.rubi4512r35.HoldsF .real :=
  rubi4512r35_holdsF Interp.real PowerExt.real PowerCalc.real HalfPow.real InvCalc.real FunCalc.real

theorem rubi4512r35_holdsF_complex : Rubi.Section4_5_1_2.rubi4512r35.HoldsF .complex :=
  rubi4512r35_holdsF Interp.complex PowerExt.complex PowerCalc.complex HalfPow.complex
    InvCalc.complex FunCalc.complex

/-- 4.5.1.2 #82: splitting into two integrals. -/
private theorem rubi4512r82_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (hp : HalfPow I P) (ic : InvCalc I) (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_5_1_2.rubi4512r82.conditions
      Rubi.Section4_5_1_2.rubi4512r82.body Rubi.Section4_5_1_2.rubi4512r82.result
      Rubi.Section4_5_1_2.rubi4512r82.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_5_1_2.rubi4512r82, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [noInt_3_2 I, false_or] at *
  simp only [hp.pow_three, hp.def_three, Filter.eventually_and] at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  have hn1 := hcs
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hbd0 := fc.csc_ne _ hbd.self_of_nhds
  have hbe2 := ic.root_sq _ hbe.self_of_nhds
  have hbfu0 := ic.radicand_ne hbe.self_of_nhds (K.ne_of_closed_neg_one hbf.self_of_nhds)
  have hbf0 := K.ne_of_closed_neg_one hbf.self_of_nhds
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbf h1 h2
  simp only [fc.csc_eq] at *
  generalize I.root (a + b * (I.sin (e + f * t))⁻¹) 2 = z1 at *
  generalize I.root (d * (I.sin (e + f * t))⁻¹) 2 = z2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz3 : a + b * sn1⁻¹ = z3 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi4512r82_holdsF_real : Rubi.Section4_5_1_2.rubi4512r82.HoldsF .real :=
  rubi4512r82_holdsF Interp.real PowerExt.real PowerCalc.real HalfPow.real InvCalc.real FunCalc.real

theorem rubi4512r82_holdsF_complex : Rubi.Section4_5_1_2.rubi4512r82.HoldsF .complex :=
  rubi4512r82_holdsF Interp.complex PowerExt.complex PowerCalc.complex HalfPow.complex
    InvCalc.complex FunCalc.complex

/-- 4.5.2.2 #25: splitting into two integrals. -/
private theorem rubi4522r25_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (hp : HalfPow I P) (ic : InvCalc I) (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section4_5_2_2.rubi4522r25.conditions
      Rubi.Section4_5_2_2.rubi4522r25.body Rubi.Section4_5_2_2.rubi4522r25.result
      Rubi.Section4_5_2_2.rubi4522r25.integrals := by
  intro env hcs t hF
  simp [Rubi.Section4_5_2_2.rubi4522r25, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [noInt_3_2 I, false_or] at *
  simp only [hp.pow_three, hp.def_three, Filter.eventually_and] at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨⟨hbd, hbe⟩, hbf⟩, hbg⟩ := hF
  obtain ⟨hn1, he1⟩ := hcs
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hbd0 := fc.csc_ne _ hbd.self_of_nhds
  have hbe2 := ic.root_sq _ hbe.self_of_nhds
  have hbf0 := fc.csc_ne _ hbf.self_of_nhds
  obtain ⟨hbga0, hbgb0⟩ :=
    hbg.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * I.fn Op1.csc (e + f * x)) 2 = 0 ∨ P.powDefined
    (I.root (a + b * I.fn Op1.csc (e + f * x)) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf, hbg] with x hba hbb hbc hbd hbe hbf hbg
    have hbc0 := K.ne_of_closed_neg_one hbc
    have hbg0 := hbg.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬c + d * I.fn Op1.csc (e + f * x) = 0 ∨ P.powDefined
    (c + d * I.fn Op1.csc (e + f * x)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf, hbg] with x hba hbb hbc hbd hbe hbf hbg
    have hbc0 := K.ne_of_closed_neg_one hbc
    have hbg0 := hbg.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbf hbg h1 h2
  simp only [fc.csc_eq] at *
  generalize I.root (a + b * (I.sin (e + f * t))⁻¹) 2 = z1 at *
  generalize I.root (g * (I.sin (e + f * t))⁻¹) 2 = z2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hbc_g : g ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hz9 : c + d * sn1⁻¹ = z9 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz9
  grind

theorem rubi4522r25_holdsF_real : Rubi.Section4_5_2_2.rubi4522r25.HoldsF .real :=
  rubi4522r25_holdsF Interp.real PowerExt.real PowerCalc.real HalfPow.real InvCalc.real FunCalc.real

theorem rubi4522r25_holdsF_complex : Rubi.Section4_5_2_2.rubi4522r25.HoldsF .complex :=
  rubi4522r25_holdsF Interp.complex PowerExt.complex PowerCalc.complex HalfPow.complex
    InvCalc.complex FunCalc.complex

/-- 5.1.3 #9: lowering `n` by 1. -/
private theorem rubi513r9_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (hp : HalfPow I P) (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_1_3.rubi513r9.conditions
      Rubi.Section5_1_3.rubi513r9.body Rubi.Section5_1_3.rubi513r9.result
      Rubi.Section5_1_3.rubi513r9.integrals := by
  intro env hcs t hF
  simp [Rubi.Section5_1_3.rubi513r9, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [noInt_3_2 I, false_or] at *
  simp only [hp.pow_three, hp.def_three, Filter.eventually_and] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨he1, ho1⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hban := ic.arcsin_mul_near (r := fun x => 1 + (-(c ^ 2 * x ^ 2))) hba (fun x => by ring)
  have hbar5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c ^ 2 * x ^ 2))) 2 := hban.1
  have hbas5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c ^ 2 * x ^ 2))) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  have hbar52 := ic.root_sq _ hbar5.self_of_nhds
  have hbas5u0 := ic.radicand_ne hbar5.self_of_nhds (K.ne_of_closed_neg_one hbas5.self_of_nhds)
  have hbas50 := K.ne_of_closed_neg_one hbas5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arcsin (c * x)) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ P.powDefined (1 + (-(c ^ 2 * x ^ 2))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbar5, hbas5] with x hba hbb hbc hbd hbe hbar5 hbas5
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_of_closed_neg_one hbd
    have hbe0 := K.ne_of_closed_neg_one hbe
    have hbe1 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := fun h => hbe0 (by rw [h]; simp)
    have hbas50 := K.ne_of_closed_neg_one hbas5
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬d = 0 ∧ ¬I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = 0 ∨ P.powDefined
    (d * I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbar5, hbas5] with x hba hbb hbc hbd hbe hbar5 hbas5
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_of_closed_neg_one hbd
    have hbe0 := K.ne_of_closed_neg_one hbe
    have hbe1 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := fun h => hbe0 (by rw [h]; simp)
    have hbas50 := K.ne_of_closed_neg_one hbas5
    exact Or.inl (by grind)
  have hdi3 : ∀ᶠ x in 𝓝 t, ¬I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbar5, hbas5] with x hba hbb hbc hbd hbe hbar5 hbas5
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_of_closed_neg_one hbd
    have hbe0 := K.ne_of_closed_neg_one hbe
    have hbe1 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := fun h => hbe0 (by rw [h]; simp)
    have hbas50 := K.ne_of_closed_neg_one hbas5
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.fn Op1.arcsin (c * v)) hbb.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arcsin_at (r := 1 + (-(c ^ 2 * t ^ 2))) hba.self_of_nhds
    hbas50 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).fun_mul
    (((chain (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) (ic.root _ hbc.self_of_nhds hbd0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).fun_inv
    (by grind))).fun_add (((((chain (f := fun v => 1 + (-(c ^ 2 * v ^ 2)))
    (ic.root _ hbar5.self_of_nhds hbas5u0) (((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).fun_neg).const_add _)).fun_mul ((chain (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hbc.self_of_nhds hbd0) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_inv (by grind))).const_mul _).fun_mul h1).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arcsin (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn Op1.arcsin (c * t)) n / (a + b * I.fn Op1.arcsin (c * t)) ^ 1 := by
    rw [K.pow_shift hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbar5 hbas5 hd1 h1 hp1
  generalize P.pow (a + b * I.fn Op1.arcsin (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arcsin (c * t)) n = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z2 at *
  generalize I.fn Op1.arcsin (c * t) = z3 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz2 : a + b * z3 = z2 at *
  have hbe_z1 : z1 ≠ 0 := by
    rintro rfl
    simp at hbe0
  field_simp
  subst hz2
  grind

theorem rubi513r9_holdsF_real : Rubi.Section5_1_3.rubi513r9.HoldsF .real :=
  rubi513r9_holdsF Interp.real PowerExt.real PowerCalc.real HalfPow.real InvCalc.real OrdCalc.real

theorem rubi513r9_holdsF_complex : Rubi.Section5_1_3.rubi513r9.HoldsF .complex :=
  rubi513r9_holdsF Interp.complex PowerExt.complex PowerCalc.complex HalfPow.complex
    InvCalc.complex OrdCalc.complex

/-- 5.1.3 #10: lowering `n` by 1. -/
private theorem rubi513r10_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (hp : HalfPow I P) (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_1_3.rubi513r10.conditions
      Rubi.Section5_1_3.rubi513r10.body Rubi.Section5_1_3.rubi513r10.result
      Rubi.Section5_1_3.rubi513r10.integrals := by
  intro env hcs t hF
  simp [Rubi.Section5_1_3.rubi513r10, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [noInt_3_2 I, false_or] at *
  simp only [hp.pow_three, hp.def_three, Filter.eventually_and] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨he1, ho1⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hban := ic.arcsin_mul_near (r := fun x => 1 + (-(c ^ 2 * x ^ 2)))
    (hba.mono fun x h => (ic.arccos_iff _).1 h) (fun x => by ring)
  have hbar5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c ^ 2 * x ^ 2))) 2 := hban.1
  have hbas5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c ^ 2 * x ^ 2))) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  have hbar52 := ic.root_sq _ hbar5.self_of_nhds
  have hbas5u0 := ic.radicand_ne hbar5.self_of_nhds (K.ne_of_closed_neg_one hbas5.self_of_nhds)
  have hbas50 := K.ne_of_closed_neg_one hbas5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arccos (c * x)) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ P.powDefined (1 + (-(c ^ 2 * x ^ 2))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbar5, hbas5] with x hba hbb hbc hbd hbe hbar5 hbas5
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_of_closed_neg_one hbd
    have hbe0 := K.ne_of_closed_neg_one hbe
    have hbe1 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := fun h => hbe0 (by rw [h]; simp)
    have hbas50 := K.ne_of_closed_neg_one hbas5
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬d = 0 ∧ ¬I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = 0 ∨ P.powDefined
    (d * I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbar5, hbas5] with x hba hbb hbc hbd hbe hbar5 hbas5
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_of_closed_neg_one hbd
    have hbe0 := K.ne_of_closed_neg_one hbe
    have hbe1 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := fun h => hbe0 (by rw [h]; simp)
    have hbas50 := K.ne_of_closed_neg_one hbas5
    exact Or.inl (by grind)
  have hdi3 : ∀ᶠ x in 𝓝 t, ¬I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbar5, hbas5] with x hba hbb hbc hbd hbe hbar5 hbas5
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_of_closed_neg_one hbd
    have hbe0 := K.ne_of_closed_neg_one hbe
    have hbe1 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := fun h => hbe0 (by rw [h]; simp)
    have hbas50 := K.ne_of_closed_neg_one hbas5
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.fn Op1.arccos (c * v)) hbb.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arccos_at (r := 1 + (-(c ^ 2 * t ^ 2))) hba.self_of_nhds
    hbas50 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).fun_mul
    (((chain (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) (ic.root _ hbc.self_of_nhds hbd0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).fun_inv
    (by grind))).fun_add ((((chain (f := fun v => 1 + (-(c ^ 2 * v ^ 2)))
    (ic.root _ hbar5.self_of_nhds hbas5u0) (((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).fun_neg).const_add _)).fun_mul ((chain (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hbc.self_of_nhds hbd0) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_inv (by grind))).const_mul _).fun_mul h1)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arccos (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn Op1.arccos (c * t)) n / (a + b * I.fn Op1.arccos (c * t)) ^ 1 := by
    rw [K.pow_shift hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbar5 hbas5 hd1 h1 hp1
  generalize P.pow (a + b * I.fn Op1.arccos (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arccos (c * t)) n = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z2 at *
  generalize I.fn Op1.arccos (c * t) = z3 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz2 : a + b * z3 = z2 at *
  have hbe_z1 : z1 ≠ 0 := by
    rintro rfl
    simp at hbe0
  field_simp
  subst hz2
  grind

theorem rubi513r10_holdsF_real : Rubi.Section5_1_3.rubi513r10.HoldsF .real :=
  rubi513r10_holdsF Interp.real PowerExt.real PowerCalc.real HalfPow.real InvCalc.real OrdCalc.real

theorem rubi513r10_holdsF_complex : Rubi.Section5_1_3.rubi513r10.HoldsF .complex :=
  rubi513r10_holdsF Interp.complex PowerExt.complex PowerCalc.complex HalfPow.complex
    InvCalc.complex OrdCalc.complex

/-- 5.3.4 #26: closed form. -/
private theorem rubi534r26_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (hp : HalfPow I P) (ic : InvCalc I) (atc : ArctanCalc I) :
    AntiderivHoldsUnderF I P "x" Rubi.Section5_3_4.rubi534r26.conditions
      Rubi.Section5_3_4.rubi534r26.body Rubi.Section5_3_4.rubi534r26.result := by
  intro env hcs t hF
  simp [Rubi.Section5_3_4.rubi534r26, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [noInt_3_2 I, false_or] at *
  simp only [hp.pow_three, hp.def_three, Filter.eventually_and] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  have he1 := hcs
  subst he1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbb.mono fun x h => Or.inl (atc.ne _ h)
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hdi1 : ∀ᶠ x in 𝓝 t, (¬c = 0 ∧ ¬d = 0) ∧ ¬I.root (d + (c ^ 2 * d) * x ^ 2) 2 = 0 ∨
    P.powDefined (c * d * I.root (d + c ^ 2 * d * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbbi] with x hba hbb hbc hbd hbe hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbd0 := K.ne_of_closed_neg_one hbd
    have hbe0 := K.ne_of_closed_neg_one hbe
    have hbe1 : I.root (d + c ^ 2 * d * x ^ 2) 2 ≠ 0 := fun h => hbe0 (by rw [h]; simp)
    have hbbi0 := K.ne_of_closed_neg_one hbbi
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬d = 0 ∧ ¬I.root (d + (c ^ 2 * d) * x ^ 2) 2 = 0 ∨ P.powDefined
    (d * I.root (d + c ^ 2 * d * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbbi] with x hba hbb hbc hbd hbe hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbd0 := K.ne_of_closed_neg_one hbd
    have hbe0 := K.ne_of_closed_neg_one hbe
    have hbe1 : I.root (d + c ^ 2 * d * x ^ 2) 2 ≠ 0 := fun h => hbe0 (by rw [h]; simp)
    have hbbi0 := K.ne_of_closed_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, ?_⟩
  refine ((((((chain (f := fun v => d + c ^ 2 * d * v ^ 2) (ic.root _ hbc.self_of_nhds hbd0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).fun_inv
    (by grind)).const_mul _).fun_neg).fun_add (((hasDerivAt_id' t).fun_mul
    (((chain (f := fun v => (c * v)⁻¹) (atc.arctan _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).fun_mul
    (((chain (f := fun v => d + c ^ 2 * d * v ^ 2) (ic.root _ hbc.self_of_nhds hbd0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).fun_inv
    (by grind)))).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbbi
  generalize I.root (d + c ^ 2 * d * t ^ 2) 2 = z1 at *
  generalize I.arctan ((c * t)⁻¹) = z2 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp <;> ring
  have hfa2 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbbi0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hfd_d : d ≠ 0 := by grind
  have hbe_z1 : z1 ≠ 0 := by
    rintro rfl
    simp at hbe0
  field_simp
  grind

theorem rubi534r26_holdsF_real : Rubi.Section5_3_4.rubi534r26.HoldsF .real :=
  rubi534r26_holdsF Interp.real PowerExt.real PowerCalc.real HalfPow.real InvCalc.real
    ArctanCalc.real

/-- 5.3.4 #30: lowering `p` by 2. -/
private theorem rubi534r30_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (hp : HalfPow I P) (ic : InvCalc I) (atc : ArctanCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" Rubi.Section5_3_4.rubi534r30.conditions
      Rubi.Section5_3_4.rubi534r30.body Rubi.Section5_3_4.rubi534r30.result
      Rubi.Section5_3_4.rubi534r30.integrals := by
  intro env hcs t hF
  simp [Rubi.Section5_3_4.rubi534r30, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [noInt_3_2 I, false_or] at *
  simp only [hp.pow_three, hp.def_three, Filter.eventually_and] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  obtain ⟨he1, hl1⟩ := hcs
  subst he1
  have hl1 := ord.1 _ hl1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbb.mono fun x h => Or.inl (atc.ne _ h)
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  have hbf0 := K.ne_of_closed_neg_one hbf.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan ((c * x)⁻¹)) (p + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan ((c * x)⁻¹)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, (¬c = 0 ∧ ¬d = 0) ∧ ¬I.root (d + (c ^ 2 * d) * x ^ 2) 2 = 0 ∨
    P.powDefined (c * d * I.root (d + c ^ 2 * d * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf, hbbi] with x hba hbb hbc hbd hbe hbf hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbc0 := K.ne_zero _ _ hbc
    have hbe0 := K.ne_of_closed_neg_one hbe
    have hbf0 := K.ne_of_closed_neg_one hbf
    have hbf1 : I.root (d + c ^ 2 * d * x ^ 2) 2 ≠ 0 := fun h => hbf0 (by rw [h]; simp)
    have hbbi0 := K.ne_of_closed_neg_one hbbi
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬d = 0 ∧ ¬I.root (d + (c ^ 2 * d) * x ^ 2) 2 = 0 ∨ P.powDefined
    (d * I.root (d + c ^ 2 * d * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf, hbbi] with x hba hbb hbc hbd hbe hbf hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbc0 := K.ne_zero _ _ hbc
    have hbe0 := K.ne_of_closed_neg_one hbe
    have hbf0 := K.ne_of_closed_neg_one hbf
    have hbf1 : I.root (d + c ^ 2 * d * x ^ 2) 2 ≠ 0 := fun h => hbf0 (by rw [h]; simp)
    have hbbi0 := K.ne_of_closed_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => a + b * I.arctan ((c * v)⁻¹)) hd2.self_of_nhds
    (((chain (f := fun v => (c * v)⁻¹) (atc.arctan _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).const_mul
    _).fun_mul (((chain (f := fun v => d + c ^ 2 * d * v ^ 2) (ic.root _ hbd.self_of_nhds hbe0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).fun_inv
    (by grind))).fun_neg).fun_add (((hasDerivAt_id' t).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.arctan ((c * v)⁻¹)) hbc.self_of_nhds
    (((chain (f := fun v => (c * v)⁻¹) (atc.arctan _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).fun_mul
    (((chain (f := fun v => d + c ^ 2 * d * v ^ 2) (ic.root _ hbd.self_of_nhds hbe0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).fun_inv
    (by grind)))).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-1)) = P.pow (a + b * I.arctan ((c * t)⁻¹))
    p / (a + b * I.arctan ((c * t)⁻¹)) ^ 1 := by
    rw [K.pow_shift hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-2)) = P.pow (a + b * I.arctan ((c * t)⁻¹))
    p / (a + b * I.arctan ((c * t)⁻¹)) ^ 2 := by
    rw [K.pow_shift hbc0 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hbf hbbi hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-2)) = W2 at *
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) p = W3 at *
  generalize I.root (d + c ^ 2 * d * t ^ 2) 2 = z1 at *
  generalize I.arctan ((c * t)⁻¹) = z2 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp <;> ring
  have hfa2 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbbi0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz5 : a + b * z2 = z5 at *
  have hbf_z1 : z1 ≠ 0 := by
    rintro rfl
    simp at hbf0
  field_simp
  subst hz5
  grind

theorem rubi534r30_holdsF_real : Rubi.Section5_3_4.rubi534r30.HoldsF .real :=
  rubi534r30_holdsF Interp.real PowerExt.real PowerCalc.real HalfPow.real InvCalc.real
    ArctanCalc.real real_ord

end OSR.Rubi.Section4_5StatedMore
