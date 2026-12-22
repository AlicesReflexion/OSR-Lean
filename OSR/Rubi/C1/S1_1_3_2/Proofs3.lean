module

public import OSR.Calculus
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_3_2.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReciprocalSubstitution
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_2

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.3.2 #37: raising `4⁻¹` by 1. -/
theorem rubi1132r37_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule55.conditions
      rule55.body rule55.result
      rule55.integrals := by
  intro env hcs t hF
  simp [rule55, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [Toolkit.noInt_4 I, Toolkit.noInt_5_4 I, false_or] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, ho1⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 4) (5 * 4⁻¹) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬P.pow (a + b * x ^ 4) (5 * 4⁻¹) = 0 ∨ P.powDefined
    (P.pow (a + b * x ^ 4) (5 * 4⁻¹)) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have := (PowerAlg.combo K al (1) (0) (1) (5 * 4⁻¹) hba hba (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∧ ¬P.pow (a + b * x ^ 4) 4⁻¹ = 0 ∨ P.powDefined
    (x * P.pow (a + b * x ^ 4) (4⁻¹)) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbaw := al.ne_zero _ _ hba
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 4)
    hba.self_of_nhds ((((hasDerivAt_id' t).fun_pow 4).const_mul _).const_add _))).fun_inv
    (by grind)).fun_neg).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 4) (5 * 4⁻¹) = P.pow (a + b * t ^ 4) (4⁻¹) * (a + b * t ^ 4) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  generalize P.pow (a + b * t ^ 4) (5 * 4⁻¹) = W1 at *
  generalize P.pow (a + b * t ^ 4) (4⁻¹) = W2 at *
  generalize hz1 : a + b * t ^ 4 = z1 at *
  have hbba_t : t ≠ 0 := by
    rintro rfl
    simp at hbba0
  field_simp
  subst hz1
  grind

theorem rule55_fractional_real : rule55.HoldsF .real :=
  rubi1132r37_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real OrdCalc.real

theorem rule55_fractional_complex : rule55.HoldsF .complex :=
  rubi1132r37_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex
    OrdCalc.complex

end

/-! Rules whose substitution is `y = 1/x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule73_substF {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (K : PowerCalc I P) (A : PowerAlg I P) (R : PowerReciprocal P) :
    AntiderivSubstHoldsF I P rule73.x rule73.conditions rule73.body rule73.result
      rule73.integrals rule73.substs :=
  antiderivSubstHoldsF_reciprocal K (.inr rfl)
    fun env hc v hd => have hv := K.ne_zero_of_occurs "n" (by decide) hd; ⟨hv, .swap' (.inv_pow K A
    R hv) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.inv_pow R))) (.var rfl) (by decide))⟩

theorem rule73_fractional_real : CRule.HoldsF rule73 .real :=
  rule73_substF PowerCalc.real PowerAlg.real PowerReciprocal.real

theorem rule73_fractional_complex : CRule.HoldsF rule73 .complex :=
  rule73_substF PowerCalc.complex PowerAlg.complex PowerReciprocal.complex

theorem rule74_substF {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (K : PowerCalc I P) (A : PowerAlg I P) (R : PowerReciprocal P) :
    AntiderivSubstHoldsF I P rule74.x rule74.conditions rule74.body rule74.result
      rule74.integrals rule74.substs :=
  antiderivSubstHoldsF_reciprocal K (.inr rfl)
    fun env hc v hd => have hv := K.ne_zero_of_occurs "n" (by decide) hd; ⟨hv, .assoc (.swap'
    (.inv_pow K A R hv) (.app2 _ (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.inv_pow R))) (.var
    rfl) (by decide)) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.inv_pow R))) (.var rfl) (by
    decide))))⟩

theorem rule74_fractional_real : CRule.HoldsF rule74 .real :=
  rule74_substF PowerCalc.real PowerAlg.real PowerReciprocal.real

theorem rule74_fractional_complex : CRule.HoldsF rule74 .complex :=
  rule74_substF PowerCalc.complex PowerAlg.complex PowerReciprocal.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule58_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule58.conditions rule58.body rule58.result rule58.integrals := by
  refine L.reduction (derivative% rule58) rfl (by decide) fun env hc x hF => ?_
  simp only [rule58, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, H1, ⟨H2, k2, hi1⟩, ⟨H3, Ho1⟩, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : m = -(p * (k1 : 𝕜)) + (k1 : 𝕜)
      * (k2 : 𝕜) - 1 := by linear_combination (norm := (field_simp; ring)) (k1 : 𝕜) * hi1
  obtain ⟨H9, H10, H11⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hz1 : c ^ (k1 - 1) = c ^ k1
      * c⁻¹ := zpow_shift (n := k1) H4 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp2 := L.int_pow (v := c) (e := (k1 : 𝕜) + -1 * 1) (r := c ^ k1 * c⁻¹) (k1 - 1) (H4)
      (by push_cast; ring) (hz1)
  have hz2 : c ^ (1 - k1) = (c ^ k1)⁻¹
      * c := zpow_shift (n := k1) H4 (-1) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz3 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : (c * x) ^ (1 - k1) = (c ^ k1)⁻¹ * c * ((x ^ k1)⁻¹ * x) := by
    rw [show c * x = c * x by ring, mul_zpow, hz2, hz3]
  have hp3 := L.shift (v := c * x) (e := -(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1 + -1
      * (k1 : 𝕜) + 1) (r := P.pow (c * x) (-(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1)
      * ((c ^ k1)⁻¹ * c * ((x ^ k1)⁻¹ * x))) 1 (1 - k1) H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H4)
      (by ring) (rfl)
  have hz4 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_shift (n := k1) H4 (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz5 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) (-1) 0
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : (c * x) ^ (-k1) = (c ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show c * x = c * x by ring, mul_zpow, hz4, hz5]
  have hp5 := L.shift (v := c * x) (e := -(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1 + -1
      * (k1 : 𝕜) + 1 + -1) (r := P.pow (c * x) (-(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1)
      * ((c ^ k1)⁻¹ * (x ^ k1)⁻¹)) 1 (-k1) H9 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz6 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz6)
  have hp7 := L.shift (v := c * x) (e := -(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1 + -1
      * (k1 : 𝕜)) (r := P.pow (c * x) (-(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1) * ((c ^ k1)⁻¹
      * (x ^ k1)⁻¹)) 1 (-k1) H9 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2] at H11 ⊢
  have hp8 := L.shift (v := a + b * x ^ k1) (e := p + 1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp9 := L.shift (v := a + b * x ^ k1) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ k1) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp8.2, hp9.2]
  refine ⟨⟨hp7.1, hp1.1, H11⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, hp1.1, hp8.1⟩, mul_ne_zero (H7) (H1)⟩, hp4.1,
      mul_ne_zero (H7) (H1)⟩, ?_⟩
  have hx1 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H10))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx4 : (k1 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hn1 : (k2 : 𝕜) ≠ 0 := fun h => H1 (by linear_combination (k1 : 𝕜) * h)
  generalize P.pow (c * x) (-(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1) = X1 at *
  generalize x ^ k1 = X2 at *
  generalize c ^ k1 = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize eD1 : -(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1 + (k1 : 𝕜) * p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule58_fractional_real : rule58.HoldsF .real := rule58_reduction Laws.real

theorem rule58_fractional_complex : rule58.HoldsF .complex := rule58_reduction Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule60_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule60.conditions rule60.body rule60.result rule60.integrals := by
  refine L.reduction (derivative% rule60) rfl (by decide) fun env hc x hF => ?_
  simp only [rule60, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p,
      env "a2" = a2, env "b2" = b2 at *
  obtain ⟨hq1, ⟨k1, hi1⟩, Hg1, H1, ⟨H2, k2, hi2⟩, ⟨H3, Ho1⟩, H4, H5, H6, H7, H8, H9, H10, H11⟩ := hc
  obtain rfl : n = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  have hz : (k1 : 𝕜) ≠ 0 := fun h => ‹¬(k1 : 𝕜) / 2 = 0› (by rw [h, zero_div])
  obtain rfl : m = -(p * (k1 : 𝕜)) + (k1 : 𝕜)
      * (k2 : 𝕜) - 1 := by linear_combination (norm := (field_simp; ring)) (k1 : 𝕜) * hi2
  obtain rfl : a1 = -(a2 * b1) / b2 := (eq_div_iff (H11)).2 (by linear_combination hq1)
  obtain ⟨⟨H12, H13, H14⟩, H15, H16⟩ := hF
  have hz1 : c ^ (k1 - 1) = c ^ k1
      * c⁻¹ := zpow_shift (n := k1) H4 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp1 := L.int_pow (v := c) (e := 2 * ((k1 : 𝕜) / 2) + -1 * 1) (r := c ^ k1
      * c⁻¹) (k1 - 1) (H4)
      (by push_cast; ring) (hz1)
  have hz2 : c ^ (1 - k1) = (c ^ k1)⁻¹
      * c := zpow_shift (n := k1) H4 (-1) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz3 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_shift (n := k1) (L.pow.ne_zero _ _ H13) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : (c * x) ^ (1 - k1) = (c ^ k1)⁻¹ * c * ((x ^ k1)⁻¹ * x) := by
    rw [show c * x = c * x by ring, mul_zpow, hz2, hz3]
  have hp2 := L.shift (v := c * x) (e := -(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1 + -1 * 2
      * ((k1 : 𝕜) / 2) + 1) (r := P.pow (c * x) (-(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1)
      * ((c ^ k1)⁻¹ * c * ((x ^ k1)⁻¹ * x))) 1 (1 - k1) H12 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp3 := L.int_pow (v := c) (e := 2 * ((k1 : 𝕜) / 2)) (r := c ^ k1) k1 (H4)
      (by ring) (rfl)
  have hz4 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_shift (n := k1) H4 (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz5 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H13) (-1) 0
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : (c * x) ^ (-k1) = (c ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show c * x = c * x by ring, mul_zpow, hz4, hz5]
  have hp4 := L.shift (v := c * x) (e := -(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1 + -1 * 2
      * ((k1 : 𝕜) / 2) + 1 + -1) (r := P.pow (c * x) (-(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1)
      * ((c ^ k1)⁻¹ * (x ^ k1)⁻¹)) 1 (-k1) H12 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow x ((k1 : 𝕜) / 2)
      * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := c * x) (e := -(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1 + -1 * 2
      * ((k1 : 𝕜) / 2)) (r := P.pow (c * x) (-(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1)
      * ((c ^ k1)⁻¹ * (x ^ k1)⁻¹)) 1 (-k1) H12 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hp7 := L.shift (v := -(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1) (r := P.pow (-(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) p * (-(a2 * b1) / b2 + b1 * P.pow x ((k1 : 𝕜) / 2))) 1 1 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.shift (v := a2 + b2 * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1) (r := P.pow (a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) p * (a2 + b2 * P.pow x ((k1 : 𝕜) / 2))) 1 1 H16 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp9 := L.shift (v := -(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1 + -1) (r := P.pow (-(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) p) 1 0 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp10 := L.shift (v := a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1 + -1) (r := P.pow (a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) p) 1 0 H16 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp7.2, hp8.2, hp9.2, hp10.2]
  refine ⟨⟨⟨hp6.1, H13, H14⟩, H13, H16⟩, ⟨⟨⟨⟨⟨hp1.1, hp2.1⟩, H13, hp7.1⟩, H13, hp8.1⟩,
      mul_ne_zero (mul_ne_zero (H7) (H11)) (H1)⟩, hp3.1,
      mul_ne_zero (mul_ne_zero (H7) (H11)) (H1)⟩, ?_⟩
  refine eq_of_relation ((P.pow (-(a2 * b1) / b2 + b1 * P.pow x ((k1 : 𝕜) / 2)) p
      * P.pow (a2 + b2 * P.pow x ((k1 : 𝕜) / 2)) p * P.pow (c * x) (-(p * (k1 : 𝕜)) + (k1 : 𝕜)
      * (k2 : 𝕜) - 1)) / x ^ k1) (pow_of_frac L H13 (q := 2) (k := k1) (by push_cast; ring)) ?_
  have hx1 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H13))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hn1 : (k1 : 𝕜) ≠ 0 := fun h => H8 (by
    rw [show (k1 : 𝕜) / 2 = (k1 : 𝕜) * (1 / 2) by (field_simp), h, zero_mul])
  have hn2 : (k2 : 𝕜) ≠ 0 := fun h => H1 (by linear_combination (k1 : 𝕜) * h)
  generalize P.pow x ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (c * x) (-(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1) = X2 at *
  generalize c ^ k1 = X3 at *
  generalize x ^ k1 = X4 at *
  generalize P.pow (-(a2 * b1) / b2 + b1 * X1) p = X5 at *
  generalize P.pow (a2 + b2 * X1) p = X6 at *
  generalize eD1 : -(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1 + 2 * ((k1 : 𝕜) / 2) * p + 1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rule60_fractional_real : rule60.HoldsF .real := rule60_reduction Laws.real

theorem rule60_fractional_complex : rule60.HoldsF .complex := rule60_reduction Laws.complex

/-- `rule62` where the denominators of the result are not zero. -/
def rule62_nondegenerate : CRule := {rule62 with
  id := rule62.id ++ "_nondegenerate"
  conditions := rule62.conditions ++ [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)]}

theorem rule62_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule62_nondegenerate.conditions rule62_nondegenerate.body
        rule62_nondegenerate.result rule62_nondegenerate.integrals := by
  refine L.reduction (derivative% rule62_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule62_nondegenerate, rule62, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨H1, k2, hi1⟩, ⟨H2, Ho1⟩, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : m = -(p * (k1 : 𝕜)) + (k1 : 𝕜)
      * (k2 : 𝕜) - 1 := by linear_combination (norm := (field_simp; ring)) (k1 : 𝕜) * hi1
  obtain ⟨H9, H10, H11⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hp2 := L.shift (v := c * x) (e := -(p * (k1 : 𝕜)) + (k1 : 𝕜)
      * (k2 : 𝕜) - 1 + 1) (r := P.pow (c * x) (-(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1) * (c
      * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.int_pow (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H3)
      (by ring) (rfl)
  have hp4 := L.shift (v := c * x) (e := -(p * (k1 : 𝕜)) + (k1 : 𝕜)
      * (k2 : 𝕜) - 1 + 1 + -1) (r := P.pow (c * x) (-(p * (k1 : 𝕜)) + (k1 : 𝕜)
      * (k2 : 𝕜) - 1)) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz1)
  have hb1 : (c * x) ^ k1 = c ^ k1 * x ^ k1 := by
    rw [show c * x = c * x by ring, mul_zpow]
  have hp6 := L.shift (v := c * x) (e := -(p * (k1 : 𝕜)) + (k1 : 𝕜)
      * (k2 : 𝕜) - 1 + (k1 : 𝕜)) (r := P.pow (c * x) (-(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1)
      * (c ^ k1 * x ^ k1)) 1 k1 H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2] at H11 ⊢
  have hp7 := L.shift (v := a + b * x ^ k1) (e := p + 1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.shift (v := a + b * x ^ k1) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ k1) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp7.2, hp8.2]
  refine ⟨⟨hp6.1, hp1.1, H11⟩, ⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, mul_ne_zero (mul_ne_zero (H5) (H3)) (H8)⟩,
      hp3.1, mul_ne_zero (mul_ne_zero (H5) ((zpow_ne_zero k1 H3))) (H8)⟩, ?_⟩
  have hx1 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx3 : (k1 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  generalize P.pow (c * x) (-(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1) = X1 at *
  generalize x ^ k1 = X2 at *
  generalize c ^ k1 = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize eD1 : -(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1 + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule62_nondegenerate_fractional_real : rule62_nondegenerate.HoldsF .real :=
    rule62_nondegenerate_reduction Laws.real

theorem rule62_nondegenerate_fractional_complex : rule62_nondegenerate.HoldsF .complex :=
    rule62_nondegenerate_reduction Laws.complex

/-- `rule64` where the denominators of the result are not zero. -/
def rule64_nondegenerate : CRule := {rule64 with
  id := rule64.id ++ "_nondegenerate"
  conditions := rule64.conditions ++ [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)]}

theorem rule64_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule64_nondegenerate.conditions rule64_nondegenerate.body
        rule64_nondegenerate.result rule64_nondegenerate.integrals := by
  refine L.reduction (derivative% rule64_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule64_nondegenerate, rule64, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p,
      env "a2" = a2, env "b2" = b2 at *
  obtain ⟨hq1, ⟨k1, hi1⟩, Hg1, ⟨H1, k2, hi2⟩, ⟨H2, Ho1⟩, H3, H4, H5, H6, H7, H8, H9, H10, H11⟩ := hc
  obtain rfl : n = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  have hz : (k1 : 𝕜) ≠ 0 := fun h => ‹¬(k1 : 𝕜) / 2 = 0› (by rw [h, zero_div])
  obtain rfl : m = -(p * (k1 : 𝕜)) + (k1 : 𝕜)
      * (k2 : 𝕜) - 1 := by linear_combination (norm := (field_simp; ring)) (k1 : 𝕜) * hi2
  obtain rfl : a1 = -(a2 * b1) / b2 := (eq_div_iff (H10)).2 (by linear_combination hq1)
  obtain ⟨⟨H12, H13, H14⟩, H15, H16⟩ := hF
  have hp1 := L.shift (v := c * x) (e := -(p * (k1 : 𝕜)) + (k1 : 𝕜)
      * (k2 : 𝕜) - 1 + 1) (r := P.pow (c * x) (-(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1) * (c
      * x)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.int_pow (v := c) (e := 2 * ((k1 : 𝕜) / 2)) (r := c ^ k1) k1 (H3)
      (by ring) (rfl)
  have hp3 := L.shift (v := c * x) (e := -(p * (k1 : 𝕜)) + (k1 : 𝕜)
      * (k2 : 𝕜) - 1 + 1 + -1) (r := P.pow (c * x) (-(p * (k1 : 𝕜)) + (k1 : 𝕜)
      * (k2 : 𝕜) - 1)) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow x ((k1 : 𝕜) / 2)
      * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (c * x) ^ k1 = c ^ k1 * x ^ k1 := by
    rw [show c * x = c * x by ring, mul_zpow]
  have hp5 := L.shift (v := c * x) (e := -(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1 + 2
      * ((k1 : 𝕜) / 2)) (r := P.pow (c * x) (-(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1) * (c ^ k1
      * x ^ k1)) 1 k1 H12 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hp6 := L.shift (v := -(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1) (r := P.pow (-(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) p * (-(a2 * b1) / b2 + b1 * P.pow x ((k1 : 𝕜) / 2))) 1 1 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := a2 + b2 * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1) (r := P.pow (a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) p * (a2 + b2 * P.pow x ((k1 : 𝕜) / 2))) 1 1 H16 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.shift (v := -(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1 + -1) (r := P.pow (-(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) p) 1 0 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp9 := L.shift (v := a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1 + -1) (r := P.pow (a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) p) 1 0 H16 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp6.2, hp7.2, hp8.2, hp9.2]
  refine ⟨⟨⟨hp5.1, H13, H14⟩, H13, H16⟩, ⟨⟨⟨⟨hp1.1, H13, hp6.1⟩, H13, hp7.1⟩,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (H5) (H9)) (H3)) (H11)⟩, hp2.1,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (H5) (H9)) ((zpow_ne_zero k1 H3))) (H11)⟩, ?_⟩
  refine eq_of_relation ((P.pow (-(a2 * b1) / b2 + b1 * P.pow x ((k1 : 𝕜) / 2)) p
      * P.pow (a2 + b2 * P.pow x ((k1 : 𝕜) / 2)) p * P.pow (c * x) (-(p * (k1 : 𝕜)) + (k1 : 𝕜)
      * (k2 : 𝕜) - 1) * b2 ^ 2 * ((k2 : 𝕜) + 1)) / (a2 ^ 2
      * (p - (k2 : 𝕜)))) (pow_of_frac L H13 (q := 2) (k := k1) (by push_cast; ring)) ?_
  have hx1 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hn1 : (k1 : 𝕜) ≠ 0 := fun h => H7 (by
    rw [show (k1 : 𝕜) / 2 = (k1 : 𝕜) * (1 / 2) by (field_simp), h, zero_mul])
  have hn2 : p - (k2 : 𝕜) ≠ 0 := fun h => H11 (by linear_combination -(k1 : 𝕜) * h)
  have hn3 : p - (k2 : 𝕜) ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow x ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (c * x) (-(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1) = X2 at *
  generalize c ^ k1 = X3 at *
  generalize x ^ k1 = X4 at *
  generalize P.pow (-(a2 * b1) / b2 + b1 * X1) p = X5 at *
  generalize P.pow (a2 + b2 * X1) p = X6 at *
  generalize eD1 : -(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1 + 1 = D1 at *
  generalize eD2 : p - (k2 : 𝕜) = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule64_nondegenerate_fractional_real : rule64_nondegenerate.HoldsF .real :=
    rule64_nondegenerate_reduction Laws.real

theorem rule64_nondegenerate_fractional_complex : rule64_nondegenerate.HoldsF .complex :=
    rule64_nondegenerate_reduction Laws.complex

end

end OSR.Rubi.S1_1_3_2
