module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C5.S5_1_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_1_4

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 5.1.4 #47: rewriting as another integral. -/
theorem rubi514r47_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule55.conditions
      rule55.body rule55.result
      rule55.integrals := by
  intro env hcs t hF
  simp [rule55, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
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

theorem rule55_fractional_real : rule55.HoldsF .real :=
  rubi514r47_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rule55_fractional_complex : rule55.HoldsF .complex :=
  rubi514r47_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 5.1.4 #48: rewriting as another integral. -/
theorem rubi514r48_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule56.conditions
      rule56.body rule56.result
      rule56.integrals := by
  intro env hcs t hF
  simp [rule56, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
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

theorem rule56_fractional_real : rule56.HoldsF .real :=
  rubi514r48_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rule56_fractional_complex : rule56.HoldsF .complex :=
  rubi514r48_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 5.1.4 #49: rewriting as the same integral. -/
theorem rubi514r49_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule57.conditions
      rule57.body rule57.result
      rule57.integrals := by
  intro env _ t hF
  simp [rule57, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rule57_fractional_real : rule57.HoldsF .real :=
  rubi514r49_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule57_fractional_complex : rule57.HoldsF .complex :=
  rubi514r49_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 5.1.4 #50: rewriting as the same integral. -/
theorem rubi514r50_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule58.conditions
      rule58.body rule58.result
      rule58.integrals := by
  intro env _ t hF
  simp [rule58, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rule58_fractional_real : rule58.HoldsF .real :=
  rubi514r50_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule58_fractional_complex : rule58.HoldsF .complex :=
  rubi514r50_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

end OSR.Rubi.S5_1_4

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S5_1_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule59_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule59.conditions rule59.body rule59.result rule59.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule59, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "h" = h₀, env "m" = m, env "d" = d, env "e" = e, env "p" = p, env "f" = f,
      env "g" = g, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hq1, hq2, ⟨i, hi⟩, hni, ⟨j, hj⟩, hnj, -, hd, ⟨he, hg⟩, -⟩ := hc
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hF
  obtain ⟨s, hs⟩ : ∃ s : ℤ, p = s + 2⁻¹ := by
    obtain ⟨s, rfl | rfl⟩ := i.even_or_odd'
    · exact absurd ⟨s, by push_cast at hi; linear_combination 2⁻¹ * hi⟩ hni
    · exact ⟨s, by push_cast at hi; linear_combination 2⁻¹ * hi⟩
  obtain ⟨t, ht⟩ : ∃ t : ℤ, q = t + 2⁻¹ := by
    obtain ⟨t, rfl | rfl⟩ := j.even_or_odd'
    · exact absurd ⟨t, by push_cast at hj; linear_combination 2⁻¹ * hj⟩ hnj
    · exact ⟨t, by push_cast at hj; linear_combination 2⁻¹ * hj⟩
  have hw := L.lt_neg _ hg
  have hdd := L.lt_mul _ _ hd hd
  have h4 : f + g * x = -(g * e⁻¹) * (d + -(e * x)) := by
    field_simp
    linear_combination hq1
  have h5 : d * d * (1 + -1 * c ^ 2 * x ^ 2) = (d + e * x) * (d + -(e * x)) := by
    linear_combination -x ^ 2 * hq2
  rw [h4] at h2 ⊢
  obtain ⟨h6, h7, h8⟩ := L.scale _ _ q (.inr hw) h2
  have h9 := (L.shift (e := q) 1 (t - s) h1 rfl
    (by push_cast; linear_combination ht - hs) rfl).1
  have h10 := L.conj (d + e * x) (d + -(e * x)) d d q (.inr ⟨hd, hd⟩) (by ring)
  have h11 := h10.1.2 ⟨h9, h7⟩
  have h12 := h10.2 h11
  rw [← h5] at h11 h12
  obtain ⟨h13, h14, h15⟩ := L.scale _ _ q (.inr hdd) h11
  have hw0 := (L.root_of_pos _ hw).2
  have h16 := L.scale_mul _ _ q (.inr hw) hw0 h13
  have h17 := (L.scale _ _ q (.inr hw) h16).2.2
  have p1 := L.shift₂ (e := p + -1 * q) 1 (-1) 0 h1 h9 rfl (by push_cast; ring) rfl
  have h18 := L.pow_ne h9
  rw [h15] at h12
  rw [show -1 * d ^ 2 * g * e⁻¹ = -(g * e⁻¹) * (d * d) by ring, h17, h8, p1.2]
  refine ⟨⟨⟨⟨h0, p1.1⟩, h14⟩, h3⟩, ⟨he, h16⟩, ?_⟩
  rw [zpow_one, zpow_neg_one, zpow_zero, mul_one]
  generalize P.pow (a + b * I.fn .arcsin (c * x)) n = X1 at *
  generalize P.pow (d + e * x) q = X2 at *
  generalize P.pow (d + e * x) p = X3 at *
  generalize P.pow (d + -(e * x)) q = X4 at *
  generalize P.pow (-(g * e⁻¹)) q = X5 at *
  generalize P.pow (d * d) q = X6 at *
  generalize P.pow (1 + -1 * c ^ 2 * x ^ 2) q = X7 at *
  field_simp
  linear_combination P.pow (h₀ * x) m * X5 * X3 * X1 * h12

theorem rule59_fractional_real : rule59.HoldsF .real := rule59_linear NearLaws.real

theorem rule59_fractional_complex : rule59.HoldsF .complex := rule59_linear NearLaws.complex

theorem rule60_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule60.conditions rule60.body rule60.result rule60.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule60, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "h" = h₀, env "m" = m, env "d" = d, env "e" = e, env "p" = p, env "f" = f,
      env "g" = g, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hq1, hq2, ⟨i, hi⟩, hni, ⟨j, hj⟩, hnj, -, hd, ⟨he, hg⟩, -⟩ := hc
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hF
  obtain ⟨s, hs⟩ : ∃ s : ℤ, p = s + 2⁻¹ := by
    obtain ⟨s, rfl | rfl⟩ := i.even_or_odd'
    · exact absurd ⟨s, by push_cast at hi; linear_combination 2⁻¹ * hi⟩ hni
    · exact ⟨s, by push_cast at hi; linear_combination 2⁻¹ * hi⟩
  obtain ⟨t, ht⟩ : ∃ t : ℤ, q = t + 2⁻¹ := by
    obtain ⟨t, rfl | rfl⟩ := j.even_or_odd'
    · exact absurd ⟨t, by push_cast at hj; linear_combination 2⁻¹ * hj⟩ hnj
    · exact ⟨t, by push_cast at hj; linear_combination 2⁻¹ * hj⟩
  have hw := L.lt_neg _ hg
  have hdd := L.lt_mul _ _ hd hd
  have h4 : f + g * x = -(g * e⁻¹) * (d + -(e * x)) := by
    field_simp
    linear_combination hq1
  have h5 : d * d * (1 + -1 * c ^ 2 * x ^ 2) = (d + e * x) * (d + -(e * x)) := by
    linear_combination -x ^ 2 * hq2
  rw [h4] at h2 ⊢
  obtain ⟨h6, h7, h8⟩ := L.scale _ _ q (.inr hw) h2
  have h9 := (L.shift (e := q) 1 (t - s) h1 rfl
    (by push_cast; linear_combination ht - hs) rfl).1
  have h10 := L.conj (d + e * x) (d + -(e * x)) d d q (.inr ⟨hd, hd⟩) (by ring)
  have h11 := h10.1.2 ⟨h9, h7⟩
  have h12 := h10.2 h11
  rw [← h5] at h11 h12
  obtain ⟨h13, h14, h15⟩ := L.scale _ _ q (.inr hdd) h11
  have hw0 := (L.root_of_pos _ hw).2
  have h16 := L.scale_mul _ _ q (.inr hw) hw0 h13
  have h17 := (L.scale _ _ q (.inr hw) h16).2.2
  have p1 := L.shift₂ (e := p + -1 * q) 1 (-1) 0 h1 h9 rfl (by push_cast; ring) rfl
  have h18 := L.pow_ne h9
  rw [h15] at h12
  rw [show -1 * d ^ 2 * g * e⁻¹ = -(g * e⁻¹) * (d * d) by ring, h17, h8, p1.2]
  refine ⟨⟨⟨⟨h0, p1.1⟩, h14⟩, h3⟩, ⟨he, h16⟩, ?_⟩
  rw [zpow_one, zpow_neg_one, zpow_zero, mul_one]
  generalize P.pow (a + b * I.fn .arccos (c * x)) n = X1 at *
  generalize P.pow (d + e * x) q = X2 at *
  generalize P.pow (d + e * x) p = X3 at *
  generalize P.pow (d + -(e * x)) q = X4 at *
  generalize P.pow (-(g * e⁻¹)) q = X5 at *
  generalize P.pow (d * d) q = X6 at *
  generalize P.pow (1 + -1 * c ^ 2 * x ^ 2) q = X7 at *
  field_simp
  linear_combination P.pow (h₀ * x) m * X5 * X3 * X1 * h12

theorem rule60_fractional_real : rule60.HoldsF .real := rule60_linear NearLaws.real

theorem rule60_fractional_complex : rule60.HoldsF .complex := rule60_linear NearLaws.complex

end

end OSR.Rubi.S5_1_4
