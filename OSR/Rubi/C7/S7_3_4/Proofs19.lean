module

public import OSR.Rubi.C7.S7_3_4.Proofs1
public import OSR.Rubi.C7.S7_3_4.Proofs2
public import OSR.Rubi.C7.S7_3_4.Proofs3
public import OSR.Toolkit.InverseFunctionPowers

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs for every exponent -/

namespace OSR.Rubi.S7_3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule14_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule14.conditions rule14.body rule14.result rule14.integrals := by
  refine L.reduction (derivative% rule14) rfl (by decide) fun env hc x hF => ?_
  simp only [rule14, OSR.Toolkit.Statements.lp47HyperRules_mul,
      OSR.Toolkit.Statements.lp47HyperRules_pow, OSR.Toolkit.Statements.lp47HyperRules_add,
      OSR.Rubi.S7_3_4.lp47HyperRules_atanh, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
      String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
      ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and,
      false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
      Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hq1, Hg1⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨H1, H2, H3⟩ := hF
  have hp1 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + -1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + -1 * 1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hn1 : c ≠ 0 := fun h => H2 (by linear_combination x * h)
  have hn2 : 2 * q + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 1 (by decide) Hg1 Hg1
      (by push_cast; linear_combination h)
  have hn3 : 2 * c * q * (2 * q + 1) ≠ 0 := by
    rw [show 2 * c * q * (2 * q + 1) = 2 * c * q * (2 * q + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) ((L.root_of_pos _ Hg1).2))
        (hn2)
  have hn4 : 2 * q + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  refine ⟨⟨hp2.1, H2, H3⟩, ⟨⟨⟨⟨H1, hn3⟩, ⟨H1, H2, H3⟩, hn4⟩, hn4⟩,
      fun _ => FnDeriv.arctanh ic H3 rfl⟩, ?_⟩
  have hn5 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by
      linear_combination -((c * x - 1) * (c * x + 1)) * h)
  have hx1 : q ≠ 0 := (L.root_of_pos _ Hg1).2
  have hn6 : x ≠ 0 := fun h => H2 (by linear_combination c * h)
  have hx2 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H1)
  have hn7 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H3) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x - 1) * ((c * x + 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn8 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H3) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x + 1) * ((c * x - 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn9 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x)⁻¹ ^ 2 = ((c * x - 1) * (c * x + 1)) / (c ^ 2 * x ^ 2) by
        (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (hn7) (hn8)) (mul_ne_zero (pow_ne_zero _ hn1)
        (pow_ne_zero _ hn6))
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q = X1 at *
  generalize I.fn .arctanh (c * x)⁻¹ = X2 at *
  generalize eD1 : d + (-(c ^ 2 * d)) * x ^ 2 = D1 at *
  generalize eD2 : 2 * q + 1 = D2 at *
  generalize eD3 : 1 + -(c * x)⁻¹ ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule14_fractional_real : rule14.HoldsF .real := rule14_reduction Laws.real .real .real

theorem rule14_fractional_complex : rule14.HoldsF .complex :=
    rule14_reduction Laws.complex .complex .complex

theorem rule16_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule16.conditions rule16.body rule16.result rule16.integrals := by
  refine L.reduction (derivative% rule16) rfl (by decide) fun env hc x hF => ?_
  simp only [rule16, OSR.Toolkit.Statements.lp48HyperRules_mul,
      OSR.Toolkit.Statements.lp48HyperRules_pow, OSR.Toolkit.Statements.lp48HyperRules_add,
      OSR.Rubi.S7_3_4.lp48HyperRules_atanh, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
      String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
      ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and,
      false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
      Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨hq1, Hg1, Ho1⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨H1, ⟨H2, H3⟩, H4⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1 * 1) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * (a + b * I.fn .arctanh (c * x)⁻¹)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + -1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1 * 1 + -1) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * ((a + b * I.fn .arctanh (c * x)⁻¹) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * (a + b * I.fn .arctanh (c * x)⁻¹)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + -1 * 1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1 * 2) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * ((a + b * I.fn .arctanh (c * x)⁻¹) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : c ≠ 0 := fun h => H2 (by linear_combination x * h)
  have hn2 : 2 * q + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 1 (by decide) Hg1 Hg1
      (by push_cast; linear_combination h)
  have hn3 : 2 * c * q * (2 * q + 1) ≠ 0 := by
    rw [show 2 * c * q * (2 * q + 1) = 2 * c * q * (2 * q + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) ((L.root_of_pos _ Hg1).2))
        (hn2)
  have hn4 : 2 * q + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  refine ⟨⟨⟨hp5.1, ⟨H2, H3⟩, H4⟩, hp5.1, ⟨H2, H3⟩, hp6.1⟩, ⟨⟨⟨⟨⟨⟨H1, ⟨H2, H3⟩, hp1.1⟩, hn3⟩, ⟨H1,
      ⟨H2, H3⟩, H4⟩, hn4⟩, hn4⟩, mul_ne_zero (mul_ne_zero (by norm_num) ((L.root_of_pos _ Hg1).2))
      (hn4)⟩, fun _ => FnDeriv.arctanh ic H3 rfl, fun _ => FnDeriv.arctanh ic H3 rfl⟩, ?_⟩
  have hn5 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by
      linear_combination -((c * x - 1) * (c * x + 1)) * h)
  have hx1 : q ≠ 0 := (L.root_of_pos _ Hg1).2
  have hn6 : x ≠ 0 := fun h => H2 (by linear_combination c * h)
  have hx2 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H1)
  have hx3 : a + b * I.fn .arctanh (c * x)⁻¹ ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn7 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H3) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x - 1) * ((c * x + 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn8 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H3) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x + 1) * ((c * x - 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn9 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x)⁻¹ ^ 2 = ((c * x - 1) * (c * x + 1)) / (c ^ 2 * x ^ 2) by
        (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (hn7) (hn8)) (mul_ne_zero (pow_ne_zero _ hn1)
        (pow_ne_zero _ hn6))
  generalize I.fn .arctanh (c * x)⁻¹ = X1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : d + (-(c ^ 2 * d)) * x ^ 2 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  generalize eD3 : 1 + -(c * x)⁻¹ ^ 2 = D3 at *
  generalize eD4 : 2 * q + 1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rule16_fractional_real : rule16.HoldsF .real := rule16_reduction Laws.real .real .real

theorem rule16_fractional_complex : rule16.HoldsF .complex :=
    rule16_reduction Laws.complex .complex .complex

theorem rule34_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule34.conditions rule34.body rule34.result rule34.integrals := by
  refine L.reduction (derivative% rule34) rfl (by decide) fun env hc x hF => ?_
  simp only [rule34, OSR.Toolkit.Statements.lp47HyperRules_mul,
      OSR.Toolkit.Statements.lp47HyperRules_pow, OSR.Toolkit.Statements.lp47HyperRules_add,
      OSR.Rubi.S7_3_4.lp47HyperRules_atanh, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
      String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
      ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and,
      false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
      OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hq1, Ho1, H1⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨H2, H3, H4⟩ := hF
  have hp1 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)) 1 1 H2 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1 + -1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q) 1 0 H2 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : c ≠ 0 := fun h => H3 (by linear_combination x * h)
  have hn2 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination -((c * x - 1) * (c * x + 1)) * h)
  have hn3 : q + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn4 : 4 * c * d * (q + 1) ^ 2 ≠ 0 := by
    rw [show 4 * c * d * (q + 1) ^ 2 = 4 * c * d * (q + 1) ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (pow_ne_zero _ hn3)
  have hn5 : 2 * d * (q + 1) ≠ 0 := by
    rw [show 2 * d * (q + 1) = 2 * d * (q + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn3)
  refine ⟨⟨hp1.1, H3, H4⟩, ⟨⟨⟨⟨hp1.1, hn4⟩, ⟨hp1.1, H3, H4⟩, hn5⟩, hn5⟩,
      fun _ => FnDeriv.arctanh ic H4 rfl⟩, ?_⟩
  have hn6 : x ≠ 0 := fun h => H3 (by linear_combination c * h)
  have hn7 : q + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn8 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H4) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x - 1) * ((c * x + 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn9 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H4) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x + 1) * ((c * x - 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn10 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x)⁻¹ ^ 2 = ((c * x - 1) * (c * x + 1)) / (c ^ 2 * x ^ 2) by
        (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (hn8) (hn9)) (mul_ne_zero (pow_ne_zero _ hn1)
        (pow_ne_zero _ hn6))
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q = X1 at *
  generalize I.fn .arctanh (c * x)⁻¹ = X2 at *
  generalize eD1 : q + 1 = D1 at *
  generalize eD2 : 1 + -(c * x)⁻¹ ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule34_fractional_real : rule34.HoldsF .real := rule34_reduction Laws.real .real .real

theorem rule34_fractional_complex : rule34.HoldsF .complex :=
    rule34_reduction Laws.complex .complex .complex

theorem rule41_fractional_real : CRule.HoldsF rule41 .real :=
  antiderivSubstHoldsF_near (by decide) fun env H₀ => by
    have hq : (env "c") ^ 2 * (env "d") + (env "e") = 0 := by
      simpa [CondF, evalF, DefinedF, RealRule.pow_eq, Interp.real] using (H₀ _
          (List.mem_of_getElem? (i := 0) rfl))
    have hd : (env "d") ≠ 0 := value_ne_zero (e := .var "d") (H₀ _ (List.mem_of_getElem? (i :=
        4) rfl))
    have hc : (env "c") ≠ 0 := value_ne_zero (e := .var "c") (H₀ _ (List.mem_of_getElem? (i :=
        8) rfl))
    refine ⟨(env "d") ^ (env "q") * ((env "c"))⁻¹, fun v => Real.artanh ((env "c") * v),
        fun v hF => ?_⟩
    dsimp only [rule41] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_nat,
      RealRule.def_funs, RealRule.def_pow, evalF, RealRule.casts, RealRule.pow_eq, RealRule.evals,
      Function.update_self, Function.update_of_ne, true_and, and_true, ne_eq
      ] at hF ⊢
    have hF₀ := hF.self_of_nhds
    obtain ⟨k₁, k₂, k₄⟩ := hF₀
    have hu : 0 < 1 - ((env "c") * v) ^ 2 := by nlinarith [k₂.1, k₂.2]
    have e₁ : (env "d") + (env "e") * v ^ 2 = (env "d") * (1 - ((env "c") * v) ^ 2) := by
      rw [show (env "e") = -((env "c") ^ 2 * (env "d")) by linarith]
      ring
    rw [e₁] at k₁
    have hp : (∃ k : ℤ, (env "q") = k) ∨ 0 < (env "d") :=
      k₁.symm.imp (fun h => h.2) fun h => (mul_pos_iff_of_pos_right hu).1 h
    have s := Real.sqrt_pos.2 hu
    have q := Real.rpow_pos_of_pos hu (env "q")
    rw [e₁, RealRule.mul_base hp hu, Real.cosh_artanh k₂, RealRule.inv_sqrt_rpow hu]
    refine ⟨k₂, fun E hE hx => ?_, ⟨k₄, .inl (one_div_pos.2 s), (inv_pos.2 (mul_pos q hu)).ne'⟩, _,
      (RealRule.hasStrictDerivAt_artanh k₂.1 k₂.2).comp v ((hasStrictDerivAt_id v).const_mul
          (env "c")), ?_, ?_⟩
    · rw [hE "c" (by decide) (by decide), hE "d" (by decide) (by decide), hE "q" (by decide)
        (by decide)]
      exact ⟨⟨RealRule.defined_of hp hd, hc⟩, rfl⟩
    · simp [hc, hu.ne']
    · generalize (1 - ((env "c") * v) ^ 2) ^ (env "q") = Q at q ⊢
      generalize ((env "a") + (env "b") * Real.artanh ((env "c") * v)) ^ (env "p") = T
      generalize (env "d") ^ (env "q") = D
      generalize 1 - ((env "c") * v) ^ 2 = u at hu ⊢
      field_simp

theorem rule43_fractional_real : CRule.HoldsF rule43 .real :=
  antiderivSubstHoldsF_near (by decide) fun env H₀ => by
    have hq : (env "c") ^ 2 * (env "d") + (env "e") = 0 := by
      simpa [CondF, evalF, DefinedF, RealRule.pow_eq, Interp.real] using (H₀ _
          (List.mem_of_getElem? (i := 0) rfl))
    have hi : ∃ k : ℤ, (env "q") = k := RealRule.int (H₀ _ (List.mem_of_getElem? (i := 3) rfl))
    refine ⟨-(-(env "d")) ^ (env "q") * ((env "c"))⁻¹, fun v => Real.artanh ((env "c") * v)⁻¹,
        fun v hF => ?_⟩
    dsimp only [rule43] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_nat,
      RealRule.def_funs, RealRule.def_pow, evalF, RealRule.casts, RealRule.pow_eq, RealRule.evals,
      Function.update_self, Function.update_of_ne, true_and, and_true, ne_eq
      ] at hF ⊢
    have hF₀ := hF.self_of_nhds
    obtain ⟨k₁, k₂, k₄⟩ := hF₀
    have hw : (env "c") * v ≠ 0 := k₂.1
    have hc : (env "c") ≠ 0 := left_ne_zero_of_mul hw
    have hv : v ≠ 0 := right_ne_zero_of_mul hw
    have hV : 0 < 1 - ((env "c") * v)⁻¹ ^ 2 := by nlinarith [k₂.2.1, k₂.2.2]
    have eU : ((env "c") * v) ^ 2 * (1 - ((env "c") * v)⁻¹ ^ 2) = ((env "c") * v) ^ 2 - 1 :=
        by field_simp
    have hu : 0 < ((env "c") * v) ^ 2 - 1 := eU ▸ mul_pos (by positivity) hV
    have e₁ : (env "d") + (env "e") * v ^ 2 = -(env "d") * (((env "c") * v) ^ 2 - 1) := by
      rw [show (env "e") = -((env "c") ^ 2 * (env "d")) by linarith]
      ring
    rw [e₁] at k₁
    have hd : -(env "d") ≠ 0 := fun h => by rw [h, zero_mul] at k₁; simp at k₁
    have q := Real.rpow_pos_of_pos hu (env "q")
    have z : ((env "c") * v)⁻¹ / √(1 - ((env "c") * v)⁻¹ ^ 2) ≠ 0 := div_ne_zero (inv_ne_zero hw)
        (Real.sqrt_pos.2 hV).ne'
    rw [e₁, RealRule.mul_base (.inl hi) hu, Real.sinh_artanh k₂.2,
        RealRule.div_sqrt_rpow hV hw eU hi]
    refine ⟨k₂, fun E hE hx => ?_, ⟨k₄, .inr ⟨z, RealRule.two_mul_int hi⟩, (inv_pos.2
        (mul_pos q hu)).ne'⟩, _,
      HasStrictDerivAt.comp (h₂ := Real.artanh) (h := fun v => ((env "c") * v)⁻¹) v
          (RealRule.hasStrictDerivAt_artanh k₂.2.1 k₂.2.2) ((RealRule.hasStrictDerivAt_inv hw).comp
          v
        ((hasStrictDerivAt_id v).const_mul (env "c"))), ?_, ?_⟩
    · rw [hE "c" (by decide) (by decide), hE "d" (by decide) (by decide), hE "q" (by decide)
        (by decide), neg_one_mul, neg_one_mul]
      exact ⟨⟨.inr ⟨hd, hi⟩, hc⟩, rfl⟩
    · refine mul_ne_zero (by simpa using hV.ne') ?_
      simp [hc, hv]
    · generalize (((env "c") * v) ^ 2 - 1) ^ (env "q") = Q at q ⊢
      generalize ((env "a") + (env "b") * Real.artanh ((env "c") * v)⁻¹) ^ (env "p") = T
      generalize (-(env "d")) ^ (env "q") = D
      rw [← eU]
      generalize 1 - ((env "c") * v)⁻¹ ^ 2 = V at hV ⊢
      field_simp

theorem rule72_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule72.conditions rule72.body rule72.result rule72.integrals := by
  refine L.reduction (derivative% rule72) rfl (by decide) fun env hc x hF => ?_
  simp only [rule72, OSR.Toolkit.Statements.lp47HyperRules_mul,
      OSR.Toolkit.Statements.lp47HyperRules_pow, OSR.Toolkit.Statements.lp47HyperRules_add,
      OSR.Rubi.S7_3_4.lp47HyperRules_atanh, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
      String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
      ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and,
      false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
      OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hq1, Ho1, H1⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨H2, H3, H4⟩ := hF
  have hp1 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)) 1 1 H2 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1 + -1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q) 1 0 H2 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination -((c * x - 1) * (c * x + 1)) * h)
  have hn2 : q + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : c ≠ 0 := fun h => H3 (by linear_combination x * h)
  have hn4 : 4 * c ^ 3 * d * (q + 1) ^ 2 ≠ 0 := by
    rw [show 4 * c ^ 3 * d * (q + 1) ^ 2 = 4 * d * (q + 1) ^ 2 * c ^ 3 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (pow_ne_zero _ hn2))
        (pow_ne_zero _ hn3)
  have hn5 : 2 * c ^ 2 * d * (q + 1) ≠ 0 := by
    rw [show 2 * c ^ 2 * d * (q + 1) = 2 * d * (q + 1) * c ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (pow_ne_zero _ hn3)
  refine ⟨⟨hp1.1, H3, H4⟩, ⟨⟨⟨⟨hp1.1, hn4⟩, ⟨hp1.1, H3, H4⟩, hn5⟩, hn5⟩,
      fun _ => FnDeriv.arctanh ic H4 rfl⟩, ?_⟩
  have hn6 : x ≠ 0 := fun h => H3 (by linear_combination c * h)
  have hn7 : q + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn8 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H4) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x - 1) * ((c * x + 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn9 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H4) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x + 1) * ((c * x - 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn10 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x)⁻¹ ^ 2 = ((c * x - 1) * (c * x + 1)) / (c ^ 2 * x ^ 2) by
        (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (hn8) (hn9)) (mul_ne_zero (pow_ne_zero _ hn3)
        (pow_ne_zero _ hn6))
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q = X1 at *
  generalize I.fn .arctanh (c * x)⁻¹ = X2 at *
  generalize eD1 : q + 1 = D1 at *
  generalize eD2 : 1 + -(c * x)⁻¹ ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule72_fractional_real : rule72.HoldsF .real := rule72_reduction Laws.real .real .real

theorem rule72_fractional_complex : rule72.HoldsF .complex :=
    rule72_reduction Laws.complex .complex .complex

theorem rule76_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule76.conditions rule76.body rule76.result rule76.integrals := by
  refine L.reduction (derivative% rule76) rfl (by decide) fun env hc x hF => ?_
  simp only [rule76, OSR.Toolkit.Statements.lp49HyperRules_mul,
      OSR.Toolkit.Statements.lp49HyperRules_pow, OSR.Toolkit.Statements.lp49HyperRules_add,
      OSR.Rubi.S7_3_4.lp49HyperRules_atanh, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
      String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
      ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and,
      false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
      Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c at *
  obtain ⟨hq1, hq2, Ho1⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain rfl : m = (-1) * 2 * (q + 1) := by linear_combination hq2
  obtain ⟨⟨H1, H2⟩, H3, H4⟩ := hF
  have hp1 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)) 1 1 H2 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1 * 1) (r := P.pow (f * x)
      ((-1) * 2 * (q + 1)) * (f * x)⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1) (r := P.pow (f * x) ((-1) * 2 *
      (q + 1)) * (f * x)⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1 + -1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q) 1 0 H2 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1 * 1 + -1) (r := P.pow (f * x)
      ((-1) * 2 * (q + 1)) * ((f * x) ^ 2)⁻¹) 1 (-2) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1 * 2) (r := P.pow (f * x)
      ((-1) * 2 * (q + 1)) * ((f * x) ^ 2)⁻¹) 1 (-2) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : c ≠ 0 := fun h => H3 (by linear_combination x * h)
  have hn2 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination -((c * x - 1) * (c * x + 1)) * h)
  have hn3 : q + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn4 : c * d * ((-1) * 2 * (q + 1)) ^ 2 ≠ 0 := by
    rw [show c * d * ((-1) * 2 * (q + 1)) ^ 2 = 4 * c * d * (q + 1) ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (pow_ne_zero _ hn3)
  have hn5 : c ^ 2 * d * ((-1) * 2 * (q + 1)) ≠ 0 := by
    rw [show c ^ 2 * d * ((-1) * 2 * (q + 1)) = (-2) * d * (q + 1) * c ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn3)) (pow_ne_zero _ hn1)
  refine ⟨⟨⟨hp6.1, hp1.1⟩, H3, H4⟩, ⟨⟨⟨⟨⟨H1, hp1.1⟩, hn4⟩, ⟨⟨hp2.1, hp1.1⟩, H3, H4⟩, hn5⟩, hn5⟩,
      fun _ => FnDeriv.arctanh ic H4 rfl⟩, ?_⟩
  have hn6 : f ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination x * h)
  have hn7 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination f * h)
  have hn8 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H4) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x - 1) * ((c * x + 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn9 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H4) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x + 1) * ((c * x - 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn10 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x)⁻¹ ^ 2 = ((c * x - 1) * (c * x + 1)) / (c ^ 2 * x ^ 2) by
        (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (hn8) (hn9)) (mul_ne_zero (pow_ne_zero _ hn1)
        (pow_ne_zero _ hn7))
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q = X1 at *
  generalize P.pow (f * x) ((-1) * 2 * (q + 1)) = X2 at *
  generalize I.fn .arctanh (c * x)⁻¹ = X3 at *
  generalize eD1 : 1 + -(c * x)⁻¹ ^ 2 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rule76_fractional_real : rule76.HoldsF .real := rule76_reduction Laws.real .real .real

theorem rule76_fractional_complex : rule76.HoldsF .complex :=
    rule76_reduction Laws.complex .complex .complex

end OSR.Rubi.S7_3_4
