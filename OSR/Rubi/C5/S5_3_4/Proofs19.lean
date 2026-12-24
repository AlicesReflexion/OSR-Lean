module

public import OSR.Rubi.C5.S5_3_4.Proofs2
public import OSR.Rubi.C5.S5_3_4.Proofs3
public import OSR.Rubi.C5.S5_3_4.Proofs5
public import OSR.Rubi.C5.S5_3_4.Proofs6
public import OSR.Toolkit.InverseFunctionPowers

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: proofs for every exponent -/

namespace OSR.Rubi.S5_3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule41_fractional_real : CRule.HoldsF rule41 .real :=
  antiderivSubstHoldsF_near (by decide) fun env H₀ => by
    have hq : (env "e") = (env "c") ^ 2 * (env "d") := by
      simpa [CondF, evalF, DefinedF, RealRule.pow_eq, Interp.real] using (H₀ _
          (List.mem_of_getElem? (i := 0) rfl))
    have hd : (env "d") ≠ 0 := value_ne_zero (e := .var "d") (H₀ _ (List.mem_of_getElem? (i :=
        4) rfl))
    have hc : (env "c") ≠ 0 := value_ne_zero (e := .var "c") (H₀ _ (List.mem_of_getElem? (i :=
        8) rfl))
    refine ⟨(env "d") ^ (env "q") * ((env "c"))⁻¹, fun v => Real.arctan ((env "c") * v),
        fun v hF => ?_⟩
    dsimp only [rule41] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_nat,
      RealRule.def_funs, RealRule.def_pow, evalF, RealRule.casts, RealRule.pow_eq, RealRule.evals,
      Function.update_self, Function.update_of_ne, true_and, and_true, ne_eq
      ] at hF ⊢
    have hF₀ := hF.self_of_nhds
    obtain ⟨k₁, k₄⟩ := hF₀
    have hu : 0 < 1 + ((env "c") * v) ^ 2 := by positivity
    have e₁ : (env "d") + (env "e") * v ^ 2 = (env "d") * (1 + ((env "c") * v) ^ 2) := by
      rw [hq]
      ring
    rw [e₁] at k₁
    have hp : (∃ k : ℤ, (env "q") = k) ∨ 0 < (env "d") :=
      k₁.symm.imp (fun h => h.2) fun h => (mul_pos_iff_of_pos_right hu).1 h
    have s := Real.sqrt_pos.2 hu
    have q := Real.rpow_pos_of_pos hu (env "q")
    rw [e₁, RealRule.mul_base hp hu, Real.cos_arctan, RealRule.inv_sqrt_rpow hu]
    refine ⟨fun E hE hx => ?_, ⟨k₄, .inl (one_div_pos.2 s), (inv_pos.2 (mul_pos q hu)).ne'⟩, _,
      (Real.hasStrictDerivAt_arctan _).comp v ((hasStrictDerivAt_id v).const_mul (env "c")), ?_, ?_⟩
    · rw [hE "c" (by decide) (by decide), hE "d" (by decide) (by decide), hE "q" (by decide)
        (by decide)]
      exact ⟨⟨RealRule.defined_of hp hd, hc⟩, rfl⟩
    · simp [hc, hu.ne']
    · generalize (1 + ((env "c") * v) ^ 2) ^ (env "q") = Q at q ⊢
      generalize ((env "a") + (env "b") * Real.arctan ((env "c") * v)) ^ (env "p") = T
      generalize (env "d") ^ (env "q") = D
      field_simp

theorem rule43_fractional_real : CRule.HoldsF rule43 .real :=
  antiderivSubstHoldsF_near (by decide) fun env H₀ => by
    have hq : (env "e") = (env "c") ^ 2 * (env "d") := by
      simpa [CondF, evalF, DefinedF, RealRule.pow_eq, Interp.real] using (H₀ _
          (List.mem_of_getElem? (i := 0) rfl))
    have hi : ∃ k : ℤ, (env "q") = k := RealRule.int (H₀ _ (List.mem_of_getElem? (i := 3) rfl))
    refine ⟨-(env "d") ^ (env "q") * ((env "c"))⁻¹, fun v => Real.arctan ((env "c") * v)⁻¹,
        fun v hF => ?_⟩
    dsimp only [rule43] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_nat,
      RealRule.def_funs, RealRule.def_pow, evalF, RealRule.casts, RealRule.pow_eq, RealRule.evals,
      Function.update_self, Function.update_of_ne, true_and, and_true, ne_eq
      ] at hF ⊢
    have hF₀ := hF.self_of_nhds
    obtain ⟨k₁, k₂, k₄⟩ := hF₀
    have hw : (env "c") * v ≠ 0 := k₂
    have hc : (env "c") ≠ 0 := left_ne_zero_of_mul hw
    have hv : v ≠ 0 := right_ne_zero_of_mul hw
    have hV : 0 < 1 + ((env "c") * v)⁻¹ ^ 2 := by positivity
    have eU : ((env "c") * v) ^ 2 * (1 + ((env "c") * v)⁻¹ ^ 2) = 1 + ((env "c") * v) ^ 2 :=
        by field_simp; ring
    have hu : 0 < 1 + ((env "c") * v) ^ 2 := eU ▸ mul_pos (by positivity) hV
    have e₁ : (env "d") + (env "e") * v ^ 2 = (env "d") * (1 + ((env "c") * v) ^ 2) := by
      rw [hq]
      ring
    rw [e₁] at k₁
    have hd : (env "d") ≠ 0 := fun h => by rw [h, zero_mul] at k₁; simp at k₁
    have q := Real.rpow_pos_of_pos hu (env "q")
    have z : ((env "c") * v)⁻¹ / √(1 + ((env "c") * v)⁻¹ ^ 2) ≠ 0 := div_ne_zero (inv_ne_zero hw)
        (Real.sqrt_pos.2 hV).ne'
    rw [e₁, RealRule.mul_base (.inl hi) hu, Real.sin_arctan, RealRule.div_sqrt_rpow hV hw eU hi]
    refine ⟨hw, fun E hE hx => ?_, ⟨k₄, .inr ⟨z, RealRule.two_mul_int hi⟩, (inv_pos.2
        (mul_pos q hu)).ne'⟩, _,
      (Real.hasStrictDerivAt_arctan _).comp v ((RealRule.hasStrictDerivAt_inv hw).comp v
        ((hasStrictDerivAt_id v).const_mul (env "c"))), ?_, ?_⟩
    · rw [hE "c" (by decide) (by decide), hE "d" (by decide) (by decide), hE "q" (by decide)
        (by decide), neg_one_mul]
      exact ⟨⟨.inr ⟨hd, hi⟩, hc⟩, rfl⟩
    · refine mul_ne_zero (by simpa using hV.ne') ?_
      simp [hc, hv]
    · generalize (1 + ((env "c") * v) ^ 2) ^ (env "q") = Q at q ⊢
      generalize ((env "a") + (env "b") * Real.arctan ((env "c") * v)⁻¹) ^ (env "p") = T
      generalize (env "d") ^ (env "q") = D
      rw [← eU]
      field_simp

theorem rule53_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule53.conditions rule53.body rule53.result rule53.integrals := by
  refine L.reduction (derivative% rule53) rfl (by decide) fun env hc x hF => ?_
  simp only [rule53, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p,
      env "d" = d, env "e" = e at *
  obtain ⟨Hg1, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := f * x) (e := m + -1 * 2) (r := P.pow (f * x) m * ((f * x) ^ 2)⁻¹) 1
      (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨hp1.1, H7, H8⟩, ⟨hp1.1, H7, H8⟩, H9⟩, ⟨H5, H5⟩, ?_⟩
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by linear_combination f * h)
  generalize I.arctan (c * x) = X1 at *
  generalize P.pow (f * x) m = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule53_fractional_real : rule53.HoldsF .real := rule53_reduction Laws.real

theorem rule53_fractional_complex : rule53.HoldsF .complex := rule53_reduction Laws.complex

theorem rule53_listRule45_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule53_listRule45.conditions rule53_listRule45.body
        rule53_listRule45.result rule53_listRule45.integrals := by
  refine L.reduction (derivative% rule53_listRule45) rfl (by decide) fun env hc x hF => ?_
  simp only [rule53_listRule45, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
      String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
      ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and,
      false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
      Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p,
      env "d" = d, env "e" = e at *
  obtain ⟨Hg1, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := f * x) (e := m + -1 * 2) (r := P.pow (f * x) m * ((f * x) ^ 2)⁻¹) 1
      (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨hp1.1, H7, H8⟩, ⟨hp1.1, H7, H8⟩, H9⟩, ⟨H5, H5⟩, ?_⟩
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by linear_combination f * h)
  generalize I.arctan (c * x) = X1 at *
  generalize P.pow (f * x) m = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule53_listRule45_fractional_complex : rule53_listRule45.HoldsF .complex :=
    rule53_listRule45_reduction Laws.complex

theorem rule119_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule119.conditions rule119.body rule119.result rule119.integrals :=
        by
  refine L.reduction (derivative% rule119) rfl (by decide) fun env hc x hF => ?_
  simp only [rule119, Conds, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.false_eq_true, false_and, false_or, Int.reduceLT, zpow_ofNat,
      IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c at *
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  refine ⟨⟨⟨H1, H2⟩, ⟨H1, H2⟩, H3⟩, ?_⟩
  ring

theorem rule119_fractional_complex : rule119.HoldsF .complex := rule119_reduction Laws.complex

theorem rule120_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule120.conditions rule120.body rule120.result rule120.integrals :=
        by
  refine L.reduction (derivative% rule120) rfl (by decide) fun env hc x hF => ?_
  simp only [rule120, OSR.Toolkit.Statements.lp42HyperRules_mul,
      OSR.Toolkit.Statements.lp42HyperRules_pow, OSR.Toolkit.Statements.lp42HyperRules_add,
      OSR.Toolkit.Statements.lp42HyperRules_atan, Conds, Doms, Dom, val, withHoles, Expr.closed,
      String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
      ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or,
      Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, IsEmpty.forall_iff,
      Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c at *
  obtain ⟨⟨H1, H2⟩, H3, H4⟩ := hF
  refine ⟨⟨⟨H1, H2⟩, ⟨H1, H2⟩, H3, H4⟩, ?_⟩
  ring

theorem rule120_fractional_complex : rule120.HoldsF .complex := rule120_reduction Laws.complex

theorem rule144_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule144.conditions rule144.body rule144.result rule144.integrals :=
        by
  refine L.reduction (derivative% rule144) rfl (by decide) fun env hc x hF => ?_
  simp only [rule144, Conds, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
      zpow_neg, zpow_ofNat, pow_one, Smooth] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨⟨⟨H1, H2⟩, H3, H4⟩, H5⟩ := hF
  refine ⟨⟨⟨⟨H1, H2⟩, (L.pow.ne_zero _ _ H1)⟩, ⟨⟨H1, H2⟩, H3, H4⟩, (L.pow.ne_zero _ _ H1)⟩, ?_⟩
  ring

theorem rule144_fractional_complex : rule144.HoldsF .complex := rule144_reduction Laws.complex

theorem rule145_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule145.conditions rule145.body rule145.result rule145.integrals :=
        by
  refine L.reduction (derivative% rule145) rfl (by decide) fun env hc x hF => ?_
  simp only [rule145, OSR.Toolkit.Statements.lp42HyperRules_mul,
      OSR.Toolkit.Statements.lp42HyperRules_ln, OSR.Toolkit.Statements.lp42HyperRules_pow,
      OSR.Toolkit.Statements.lp42HyperRules_add, OSR.Toolkit.Statements.lp42HyperRules_atan, Conds,
      Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
      Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, Smooth] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨⟨⟨H1, H2⟩, ⟨H3, H4⟩, H5⟩, H6⟩ := hF
  refine ⟨⟨⟨⟨H1, H2⟩, (L.pow.ne_zero _ _ H1)⟩, ⟨⟨H1, H2⟩, ⟨H3, H4⟩, H5⟩, (L.pow.ne_zero _ _ H1)⟩,
      ?_⟩
  ring

theorem rule145_fractional_complex : rule145.HoldsF .complex := rule145_reduction Laws.complex

end OSR.Rubi.S5_3_4
