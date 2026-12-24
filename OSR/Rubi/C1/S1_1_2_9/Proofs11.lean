module

public import OSR.Rubi.C1.S1_1_2_9.Stated5
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.9: proofs of the rules with wider conditions -/

namespace OSR.Rubi.S1_1_2_9

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule85_complexCoefficients_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule85_complexCoefficients.conditions rule85_complexCoefficients.body
      rule85_complexCoefficients.result rule85_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule85_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hq, ha, hc, hc0, hd0⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hb : c = -(a * e ^ 2) / d ^ 2 := by field_simp; linear_combination hq
  have e1 : a + c * x ^ 2 = (d + e * x) * (a * d⁻¹ + c * e⁻¹ * x) := by
    rw [hb]; field_simp; ring
  have hj := L.conj (d + e * x) (a * d⁻¹ + c * e⁻¹ * x) d (a * d⁻¹) p
    (ha.elim Or.inl fun ha => hc.imp_right fun hc => ⟨hc, L.lt_mul _ _ ha (L.lt_inv _ hc)⟩)
    (by rw [hb]; field_simp; ring)
  rw [e1] at H3 ⊢
  have hj1 := hj.1.1 H3
  have hp := L.shift₂ (v := d + e * x) (e := m + p) (r := P.pow (d + e * x) m * P.pow (d + e * x) p)
    1 1 0 H1 hj1.1 rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  exact ⟨⟨⟨hp.1, H2⟩, ⟨hc0, hd0⟩, hj1.2⟩, by rw [hj.2 H3, hp.2]; ring⟩

theorem rule85_complexCoefficients_fractional_real : rule85_complexCoefficients.HoldsF .real :=
  rule85_complexCoefficients_linear NearLaws.real

theorem rule85_complexCoefficients_fractional_complex : rule85_complexCoefficients.HoldsF .complex :=
  rule85_complexCoefficients_linear NearLaws.complex

theorem rule85_realCoefficients_linear : AntiderivRecHoldsF Interp.real PowerExt.real "x"
    rule85_realCoefficients.conditions rule85_realCoefficients.body rule85_realCoefficients.result
    rule85_realCoefficients.integrals := by
  have L := NearLaws.real
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule85_realCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a,
      env "c" = c, env "p" = p at *
  obtain ⟨hq, ha, hc, hc0, hd0⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hb : c = -(a * e ^ 2) / d ^ 2 := by field_simp; linear_combination hq
  have e1 : a + c * x ^ 2 = (d + e * x) * (a * d⁻¹ + c * e⁻¹ * x) := by
    rw [hb]; field_simp; ring
  rw [e1] at H3 ⊢
  -- a power whose exponent is not an integer has a positive base
  have h1 : (∃ k : ℤ, p = k) ∨ Interp.real.lt 0 (d + e * x) := by
    rcases ha with (h | h) | ha
    · exact .inl h
    · exact .inr (H1.resolve_right fun h' => h h'.2)
    rcases hc with (h | h) | hc
    · exact .inl h
    · exact .inr (H1.resolve_right fun h' => h h'.2)
    have hj := L.conj (d + e * x) (a * d⁻¹ + c * e⁻¹ * x) d (a * d⁻¹) p
      (.inr ⟨hc, L.lt_mul _ _ ha (L.lt_inv _ hc)⟩) (by rw [hb]; field_simp; ring)
    exact (hj.1.1 H3).1.elim .inr fun h => .inl h.2
  obtain ⟨h3, h2, h4⟩ := L.scale _ _ p h1 H3
  have p1 := L.shift₂ (e := m + p) 1 1 0 H1 h3 rfl (by push_cast; ring) rfl
  rw [h4, p1.2, zpow_one, zpow_one, zpow_zero]
  exact ⟨⟨⟨p1.1, H2⟩, ⟨hc0, hd0⟩, h2⟩, by ring⟩

theorem rule85_realCoefficients_fractional_real : rule85_realCoefficients.HoldsF .real :=
  rule85_realCoefficients_linear

theorem rule3_complexCoefficients_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule3_complexCoefficients.conditions rule3_complexCoefficients.body
      rule3_complexCoefficients.result rule3_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule3_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨hq, hs, hd⟩ := hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have e1 : d + e * x = e * g⁻¹ * (f + g * x) := by
    field_simp
    linear_combination -hq
  rw [e1] at h1 ⊢
  obtain ⟨h4, h5, h6⟩ := L.scale _ _ m (hs.imp_right And.right) h1
  have p1 := L.shift₂ (e := m + n) 1 1 0 h5 h2 rfl (by push_cast; ring) rfl
  rw [h6, p1.2, zpow_one, zpow_one, zpow_zero]
  exact ⟨⟨p1.1, h3⟩, ⟨hd, h4⟩, by ring⟩

theorem rule3_complexCoefficients_fractional_real : rule3_complexCoefficients.HoldsF .real :=
  rule3_complexCoefficients_linear NearLaws.real

theorem rule3_complexCoefficients_fractional_complex : rule3_complexCoefficients.HoldsF .complex :=
  rule3_complexCoefficients_linear NearLaws.complex

theorem rule100_complexCoefficients_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule100_complexCoefficients.conditions rule100_complexCoefficients.body rule100_complexCoefficients.result rule100_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule100_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨ha, ⟨ha0, h4⟩, -⟩ := hc
  obtain ⟨⟨h1, h2⟩, h0⟩ := hF
  have h5 := L.root_sq _ h4
  generalize I.root (-1 * b * a⁻¹) 2 = r at *
  have h6 : a + b * x ^ 2 = a * ((1 + -1 * r * x) * (1 + r * x)) := by
    have h7 : a * r ^ 2 = -b := by rw [h5]; field_simp
    linear_combination x ^ 2 * h7
  rw [h6] at h2 h0 ⊢
  obtain ⟨h9, h10⟩ := L.root_scale _ _ ha h2
  have h11 : I.lt 0 (1 : 𝕜) := by simpa using L.lt_nat 1 one_ne_zero
  have h12 := L.root_conj (1 + -1 * r * x) (1 + r * x) 1 1 h11 h11 (by ring)
  obtain ⟨h13, h14⟩ := h12.1.1 h9
  have h15 := L.root_of_pos a ha
  have h16 := L.root_ne h15.1 h15.2
  rw [h10, h12.2 h9] at h0 ⊢
  have h17 : (e + f * x) * I.root (c + d * x) 2 * I.root (1 + -1 * r * x) 2 * I.root (1 + r
      * x) 2 ≠ 0 :=
    fun h => h0 (by linear_combination I.root a 2 * h)
  exact ⟨⟨⟨⟨h1, ⟨ha0, h4⟩, h13⟩, ⟨ha0, h4⟩, h14⟩, h17⟩, ⟨h15.1, h16⟩, by
    rw [one_mul, one_mul, one_mul, ← mul_inv]; exact congrArg _ (by ring)⟩

theorem rule100_complexCoefficients_fractional_real : rule100_complexCoefficients.HoldsF .real := rule100_complexCoefficients_linear NearLaws.real

theorem rule100_complexCoefficients_fractional_complex : rule100_complexCoefficients.HoldsF .complex := rule100_complexCoefficients_linear NearLaws.complex

end OSR.Rubi.S1_1_2_9
