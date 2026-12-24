module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_1_12.Stated2
public import OSR.Toolkit.FactorReduction
public import OSR.Toolkit.HeadFree
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.RootLeaves
public import OSR.Toolkit.RootSubstitution
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.TrigReduction
public import OSR.Toolkit.ImaginaryVariable
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_12

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule7_v2fractional_real : CRule.HoldsFX rule7.heads rule7 .real :=
  ⟨by simp [Supported, rule7.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule7_v2fractional_complex : CRule.HoldsFX rule7.heads rule7 .complex :=
  ⟨by simp [Supported, rule7.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule8_v2fractional_real : CRule.HoldsFX rule8.heads rule8 .real :=
  ⟨by simp [Supported, rule8.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex :=
  ⟨by simp [Supported, rule8.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule17_v2fractional_real : CRule.HoldsFX rule17.heads rule17 .real :=
  ⟨by simp [Supported, rule17.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule17_v2fractional_complex : CRule.HoldsFX rule17.heads rule17 .complex :=
  ⟨by simp [Supported, rule17.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule18_v2fractional_real : CRule.HoldsFX rule18.heads rule18 .real :=
  ⟨by simp [Supported, rule18.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule18_v2fractional_complex : CRule.HoldsFX rule18.heads rule18 .complex :=
  ⟨by simp [Supported, rule18.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule53_v2fractional_real : CRule.HoldsFX rule53.heads rule53 .real :=
  ⟨by simp [Supported, rule53.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule53_v2fractional_complex : CRule.HoldsFX rule53.heads rule53 .complex :=
  ⟨by simp [Supported, rule53.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule54_v2fractional_real : CRule.HoldsFX rule54.heads rule54 .real :=
  ⟨by simp [Supported, rule54.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule54_v2fractional_complex : CRule.HoldsFX rule54.heads rule54 .complex :=
  ⟨by simp [Supported, rule54.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule51_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule51.x rule51.conditions rule51.body rule51.result
      rule51.integrals rule51.substs :=
  antiderivSubstHoldsF_root K A D (.inr (.inl ⟨"e", by decide, by decide, fun _ hc => ne_zero_of_ne
  (hc _ (List.mem_of_getElem? (i := 5) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 3) rfl)).2)
    fun env hc q v y w r => .mul_right (.root_pow K r) (.pow (.app2 _ (.var rfl) (.app2 _ (.var
    rfl) (.app1 _ (.app2 _ (.var rfl) (.root_param K r (ne_zero_of_ne (hc _ (List.mem_of_getElem?
    (i := 5) rfl))) (hc _ (List.mem_of_getElem? (i := 1) rfl))))))) (.var rfl) (by decide))

theorem rule51_v2fractional_real : CRule.HoldsFX rule51.heads rule51 .real :=
  ⟨by simp [Supported, rule51.heads, Heads.denominator], fun E hE => rule51_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule51.heads]) _ rfl)⟩

theorem rule51_v2fractional_complex : CRule.HoldsFX rule51.heads rule51 .complex :=
  ⟨by simp [Supported, rule51.heads, Heads.denominator], fun E hE => rule51_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule51.heads]) _ rfl)⟩

theorem rule52_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule52.x rule52.conditions rule52.body rule52.result
      rule52.integrals rule52.substs :=
  antiderivSubstHoldsF_root K A D (.inr (.inl ⟨"e", by decide, by decide, fun _ hc => ne_zero_of_ne
  (hc _ (List.mem_of_getElem? (i := 5) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 3) rfl)).2)
    fun env hc q v y w r => .mul_right (.root_pow K r) (.pow (.app2 _ (.var rfl) (.app2 _ (.var
    rfl) (.app1 _ (.app2 _ (.var rfl) (.root_param K r (ne_zero_of_ne (hc _ (List.mem_of_getElem?
    (i := 5) rfl))) (hc _ (List.mem_of_getElem? (i := 1) rfl))))))) (.var rfl) (by decide))

theorem rule52_v2fractional_real : CRule.HoldsFX rule52.heads rule52 .real :=
  ⟨by simp [Supported, rule52.heads, Heads.denominator], fun E hE => rule52_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule52.heads]) _ rfl)⟩

theorem rule52_v2fractional_complex : CRule.HoldsFX rule52.heads rule52 .complex :=
  ⟨by simp [Supported, rule52.heads, Heads.denominator], fun E hE => rule52_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule52.heads]) _ rfl)⟩

theorem rule65_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule65.x rule65.conditions rule65.body rule65.result
      rule65.integrals rule65.substs :=
  antiderivSubstHoldsF_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .mul_right (.root_any K L r) (.pow (.app2 _ (.var rfl) (.app2 _ (.var
    rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.root_pow K r)))))) (.var rfl) (by
    decide))

theorem rule65_v2fractional_real : CRule.HoldsFX rule65.heads rule65 .real :=
  ⟨by simp [Supported, rule65.heads, Heads.denominator], fun E hE => rule65_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule65.heads]) _ rfl)⟩

theorem rule65_v2fractional_complex : CRule.HoldsFX rule65.heads rule65 .complex :=
  ⟨by simp [Supported, rule65.heads, Heads.denominator], fun E hE => rule65_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule65.heads]) _ rfl)⟩

theorem rule66_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule66.x rule66.conditions rule66.body rule66.result
      rule66.integrals rule66.substs :=
  antiderivSubstHoldsF_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .mul_right (.root_any K L r) (.pow (.app2 _ (.var rfl) (.app2 _ (.var
    rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.root_pow K r)))))) (.var rfl) (by
    decide))

theorem rule66_v2fractional_real : CRule.HoldsFX rule66.heads rule66 .real :=
  ⟨by simp [Supported, rule66.heads, Heads.denominator], fun E hE => rule66_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule66.heads]) _ rfl)⟩

theorem rule66_v2fractional_complex : CRule.HoldsFX rule66.heads rule66 .complex :=
  ⟨by simp [Supported, rule66.heads, Heads.denominator], fun E hE => rule66_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule66.heads]) _ rfl)⟩

end

/-! Roots of a linear term -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule13_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule13.x rule13.conditions rule13.body rule13.result
      rule13.integrals rule13.substs :=
  antiderivSubstHoldsF_root K A D (.inr (.inr ⟨"e", "f", by decide, by decide, by decide, fun _ hc
  => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 6) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc =>
  (hc _ (List.mem_of_getElem? (i := 2) rfl)).2)
    fun env hc q v y w r => .root_one K r (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _
    (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.root_base_pow K r)))))) (.var rfl) (by decide))

theorem rule13_v2fractional_real : CRule.HoldsFX rule13.heads rule13 .real :=
  ⟨by simp [Supported, rule13.heads, Heads.denominator], fun E hE => rule13_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule13.heads]) _ rfl)⟩

theorem rule13_v2fractional_complex : CRule.HoldsFX rule13.heads rule13 .complex :=
  ⟨by simp [Supported, rule13.heads, Heads.denominator], fun E hE => rule13_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule13.heads]) _ rfl)⟩

theorem rule14_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule14.x rule14.conditions rule14.body rule14.result
      rule14.integrals rule14.substs :=
  antiderivSubstHoldsF_root K A D (.inr (.inr ⟨"e", "f", by decide, by decide, by decide, fun _ hc
  => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 6) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc =>
  (hc _ (List.mem_of_getElem? (i := 2) rfl)).2)
    fun env hc q v y w r => .root_one K r (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _
    (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.root_base_pow K r)))))) (.var rfl) (by decide))

theorem rule14_v2fractional_real : CRule.HoldsFX rule14.heads rule14 .real :=
  ⟨by simp [Supported, rule14.heads, Heads.denominator], fun E hE => rule14_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule14.heads]) _ rfl)⟩

theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex :=
  ⟨by simp [Supported, rule14.heads, Heads.denominator], fun E hE => rule14_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule14.heads]) _ rfl)⟩

end

/-! Substitutions with one more condition over ℝ -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule63_nondegenerate_v2fractional_real : CRule.HoldsFX rule63_nondegenerate.heads rule63_nondegenerate .real :=
  ⟨by simp [Supported, rule63_nondegenerate.heads, rule63.heads], fun E _ => antiderivSubstHoldsF_withExt E (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (antiderivSubstHoldsF_const (by decide) fun env H₀ => by
      have hm : ¬ ∃ k : ℤ, env "m" = k := fun ⟨k, h⟩ =>
        (show CondF Interp.real PowerExt.real env (.nrat (.var "m")) from (H₀ _ (List.mem_of_getElem?
          (i := 4) rfl))).2 ⟨k, by simpa [evalF] using h⟩
      have he : 0 < env "e" := by
        simpa [CondF, evalF, DefinedF, Interp.real] using (H₀ _ (List.mem_of_getElem? (i := 8) rfl))
      refine ⟨-(env "e") ^ env "m", fun v => v⁻¹, fun v hF => ?_⟩
      dsimp only [rule63_nondegenerate] at hF ⊢
      simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
        RealRule.def_inv, RealRule.def_sq, RealRule.def_nat, RealRule.def_quarter, RealRule.def_root,
        RealRule.def_funs, RealRule.def_ratios, RealRule.def_pow, evalF, RealRule.casts,
        RealRule.pow_eq, RealRule.evals, RealRule.eval_ratios, Function.update_self,
        Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true] at hF ⊢
      have k₁ := RealRule.pos_of_not_int hm hF.1
      have hv := (mul_pos_iff_of_pos_left he).1 k₁
      have i₁ : v⁻¹ ^ (-1 * env "n") = v ^ env "n" := by
        rw [neg_one_mul, Real.inv_rpow hv.le, Real.rpow_neg hv.le, inv_inv]
      have k₂ := Real.rpow_pos_of_pos hv (env "m")
      rw [i₁, RealRule.inv_rpow_add_two hv]
      refine ⟨hv.ne', fun E hE hx => ?_, by
          (try casesm* _ ∧ _)
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              positivity | (change _ ≠ _; positivity), _, RealRule.hasStrictDerivAt_inv hv.ne',
        neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 hv.ne')), ?_⟩
      · rw [hx, hE "e" (by decide) (by decide), hE "m" (by decide) (by decide)]
        refine ⟨by
          casesm* _ ∧ _
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              positivity | (change _ ≠ _; positivity), ?_⟩
        rw [Real.mul_rpow he.le hv.le, mul_assoc, mul_assoc, RealRule.rpow_mul_inv_rpow hv, mul_one,
          neg_one_mul]
      · rw [Real.mul_rpow he.le hv.le]
        generalize v ^ env "m" = V at *
        field_simp)⟩

theorem rule64_nondegenerate_v2fractional_real : CRule.HoldsFX rule64_nondegenerate.heads rule64_nondegenerate .real :=
  ⟨by simp [Supported, rule64_nondegenerate.heads, rule64.heads], fun E _ => antiderivSubstHoldsF_withExt E (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (antiderivSubstHoldsF_const (by decide) fun env H₀ => by
      have hm : ¬ ∃ k : ℤ, env "m" = k := fun ⟨k, h⟩ =>
        (show CondF Interp.real PowerExt.real env (.nrat (.var "m")) from (H₀ _ (List.mem_of_getElem?
          (i := 4) rfl))).2 ⟨k, by simpa [evalF] using h⟩
      have he : 0 < env "e" := by
        simpa [CondF, evalF, DefinedF, Interp.real] using (H₀ _ (List.mem_of_getElem? (i := 8) rfl))
      refine ⟨-(env "e") ^ env "m", fun v => v⁻¹, fun v hF => ?_⟩
      dsimp only [rule64_nondegenerate] at hF ⊢
      simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
        RealRule.def_inv, RealRule.def_sq, RealRule.def_nat, RealRule.def_quarter, RealRule.def_root,
        RealRule.def_funs, RealRule.def_ratios, RealRule.def_pow, evalF, RealRule.casts,
        RealRule.pow_eq, RealRule.evals, RealRule.eval_ratios, Function.update_self,
        Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true] at hF ⊢
      have k₁ := RealRule.pos_of_not_int hm hF.1
      have hv := (mul_pos_iff_of_pos_left he).1 k₁
      have i₁ : v⁻¹ ^ (-1 * env "n") = v ^ env "n" := by
        rw [neg_one_mul, Real.inv_rpow hv.le, Real.rpow_neg hv.le, inv_inv]
      have k₂ := Real.rpow_pos_of_pos hv (env "m")
      rw [i₁, RealRule.inv_rpow_add_two hv]
      refine ⟨hv.ne', fun E hE hx => ?_, by
          (try casesm* _ ∧ _)
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              positivity | (change _ ≠ _; positivity), _, RealRule.hasStrictDerivAt_inv hv.ne',
        neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 hv.ne')), ?_⟩
      · rw [hx, hE "e" (by decide) (by decide), hE "m" (by decide) (by decide)]
        refine ⟨by
          casesm* _ ∧ _
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              positivity | (change _ ≠ _; positivity), ?_⟩
        rw [Real.mul_rpow he.le hv.le, mul_assoc, mul_assoc, RealRule.rpow_mul_inv_rpow hv, mul_one,
          neg_one_mul]
      · rw [Real.mul_rpow he.le hv.le]
        generalize v ^ env "m" = V at *
        field_simp)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule31_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule31.conditions rule31.body rule31.result rule31.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule31)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule31, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d,
      env "n" = n, env "p" = p at *
  have hdk : I.ext.fnDefined "k" [m] := hc.1.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [m] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1⟩ := hc
  obtain ⟨H1, H2, H3⟩ := hF
  have hn1 : e ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination x * h)
  have hp1 := L.int_pow (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (hn1)
      (by push_cast; ring) (rfl)
  have hz1 : e ^ (-k1) = (e ^ k1)⁻¹ := zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H2) (-1) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (e * x) ^ (-k1) = (e ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show e * x = e * x by ring, mul_zpow, hz1, hz2]
  have hp2 := L.shift (v := e * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ *
      (x ^ k1)⁻¹)) 1 (-k1) H1 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hn3 : 1 / e ≠ 0 := by
    rw [show 1 / e = (1) / (e) by (field_simp <;> ring)]
    exact div_ne_zero (one_ne_zero) (hn1)
  have hc1 : PowerIs P (1 / e) (m + -1 * (k1 : 𝕜)) _ := Mo.const (int_or Ho1 Ho1 1 0 (-k1)
      (by push_cast; ring)) (1 / e) hn3 (by first | ring1 | (field_simp <;> ring)) L.pow hn1
  have hm1 : PowerIs P (x) (m + -1 * (k1 : 𝕜)) (P.pow (e * x) m * ((e ^ k1)⁻¹ * (x ^ k1)⁻¹) * P.pow
      (1 / e) (m + -1 * (k1 : 𝕜))) := (Mo.mul hp2 hc1).congr (by
      have hz0 : x ≠ 0 := (L.pow.ne_zero _ _ H2); have hz1 : e ≠ 0 := hn1; first | ring1 |
        (field_simp <;> ring))
  have hp3 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ *
      (x ^ k1)⁻¹) * P.pow (1 / e) (m + -1 * (k1 : 𝕜))) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz3 : e ^ (-k1 - 1) = (e ^ k1)⁻¹ * e⁻¹ := zpow_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : x ^ (-k1 - 1) = (x ^ k1)⁻¹ * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H2) (-1)
      (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (e * x) ^ (-k1 - 1) = (e ^ k1)⁻¹ * e⁻¹ * ((x ^ k1)⁻¹ * x⁻¹) := by
    rw [show e * x = e * x by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := e * x) (e := m + -1 * (k1 : 𝕜) + -1) (r := P.pow (e * x) m *
      ((e ^ k1)⁻¹ * e⁻¹ * ((x ^ k1)⁻¹ * x⁻¹))) 1 (-k1 - 1) H1 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜) + -1) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ *
      (x ^ k1)⁻¹) * P.pow (1 / e) (m + -1 * (k1 : 𝕜)) * x⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hb3 : x ^ k1 = x ^ k1 := rfl
  have hp6 := L.shift (v := x) (e := m) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ * (x ^ k1)⁻¹) * P.pow
      (1 / e) (m + -1 * (k1 : 𝕜)) * x ^ k1) 1 k1 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2, hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨hp6.1, H2, H3⟩, ⟨⟨hp1.1, hp2.1⟩, hp3.1, mul_ne_zero (mul_ne_zero ((L.pow_ne H1))
      (mul_ne_zero (inv_ne_zero ((zpow_ne_zero k1 hn1))) (inv_ne_zero ((zpow_ne_zero k1
      (L.pow.ne_zero _ _ H2)))))) ((L.pow_ne hc1.1))⟩, fun ψ => ?_⟩
  have hc2 : PowerIs P (1 / e) (m + -1 * (k1 : 𝕜)) _ := Mo.const (int_or Ho1 Ho1 1 0 (-k1)
      (by push_cast; ring)) (1 / e) hn3 (by first | ring1 | (field_simp <;> ring)) L.pow hn1
  have hm2 : PowerIs P (1 / e) (m + -1 * (k1 : 𝕜)) (P.pow (1 / e) (m + -1 * (k1 : 𝕜))) := hc2.congr
      (by have hz0 : e ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hp7 := L.shift (v := 1 / e) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (1 / e) (m + -1 *
      (k1 : 𝕜))) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (1 / e) (m + -1 * (k1 : 𝕜)) ≠ 0 := (L.pow_ne hc1.1)
  have hx2 : P.pow (e * x) m ≠ 0 := (L.pow_ne H1)
  have hx3 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx4 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H2))
  have hx5 : x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize e ^ k1 = X3 at *
  generalize x ^ k1 = X4 at *
  generalize P.pow (1 / e) (m + -1 * (k1 : 𝕜)) = X5 at *
  generalize I.sin (c + d * X2) = X6 at *
  generalize P.pow (a + b * X6) p = X7 at *
  field_simp
  ring

theorem rule31_v2fractional_real : CRule.HoldsFX rule31.heads rule31 .real :=
  ⟨by
      simp [Supported, rule31.heads], fun E _ => rule31_reduction (Laws.realWith E)
        (MonomialLaws.realWith E) (CoshCalc.realWith E)⟩

theorem rule32_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule32.conditions rule32.body rule32.result rule32.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule32)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule32, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d,
      env "n" = n, env "p" = p at *
  have hdk : I.ext.fnDefined "k" [m] := hc.1.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [m] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1⟩ := hc
  obtain ⟨H1, H2, H3⟩ := hF
  have hn1 : e ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination x * h)
  have hp1 := L.int_pow (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (hn1)
      (by push_cast; ring) (rfl)
  have hz1 : e ^ (-k1) = (e ^ k1)⁻¹ := zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H2) (-1) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (e * x) ^ (-k1) = (e ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show e * x = e * x by ring, mul_zpow, hz1, hz2]
  have hp2 := L.shift (v := e * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ *
      (x ^ k1)⁻¹)) 1 (-k1) H1 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hn3 : 1 / e ≠ 0 := by
    rw [show 1 / e = (1) / (e) by (field_simp <;> ring)]
    exact div_ne_zero (one_ne_zero) (hn1)
  have hc1 : PowerIs P (1 / e) (m + -1 * (k1 : 𝕜)) _ := Mo.const (int_or Ho1 Ho1 1 0 (-k1)
      (by push_cast; ring)) (1 / e) hn3 (by first | ring1 | (field_simp <;> ring)) L.pow hn1
  have hm1 : PowerIs P (x) (m + -1 * (k1 : 𝕜)) (P.pow (e * x) m * ((e ^ k1)⁻¹ * (x ^ k1)⁻¹) * P.pow
      (1 / e) (m + -1 * (k1 : 𝕜))) := (Mo.mul hp2 hc1).congr (by
      have hz0 : x ≠ 0 := (L.pow.ne_zero _ _ H2); have hz1 : e ≠ 0 := hn1; first | ring1 |
        (field_simp <;> ring))
  have hp3 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ *
      (x ^ k1)⁻¹) * P.pow (1 / e) (m + -1 * (k1 : 𝕜))) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz3 : e ^ (-k1 - 1) = (e ^ k1)⁻¹ * e⁻¹ := zpow_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : x ^ (-k1 - 1) = (x ^ k1)⁻¹ * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H2) (-1)
      (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (e * x) ^ (-k1 - 1) = (e ^ k1)⁻¹ * e⁻¹ * ((x ^ k1)⁻¹ * x⁻¹) := by
    rw [show e * x = e * x by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := e * x) (e := m + -1 * (k1 : 𝕜) + -1) (r := P.pow (e * x) m *
      ((e ^ k1)⁻¹ * e⁻¹ * ((x ^ k1)⁻¹ * x⁻¹))) 1 (-k1 - 1) H1 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜) + -1) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ *
      (x ^ k1)⁻¹) * P.pow (1 / e) (m + -1 * (k1 : 𝕜)) * x⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hb3 : x ^ k1 = x ^ k1 := rfl
  have hp6 := L.shift (v := x) (e := m) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ * (x ^ k1)⁻¹) * P.pow
      (1 / e) (m + -1 * (k1 : 𝕜)) * x ^ k1) 1 k1 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2, hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨hp6.1, H2, H3⟩, ⟨⟨hp1.1, hp2.1⟩, hp3.1, mul_ne_zero (mul_ne_zero ((L.pow_ne H1))
      (mul_ne_zero (inv_ne_zero ((zpow_ne_zero k1 hn1))) (inv_ne_zero ((zpow_ne_zero k1
      (L.pow.ne_zero _ _ H2)))))) ((L.pow_ne hc1.1))⟩, fun ψ => ?_⟩
  have hc2 : PowerIs P (1 / e) (m + -1 * (k1 : 𝕜)) _ := Mo.const (int_or Ho1 Ho1 1 0 (-k1)
      (by push_cast; ring)) (1 / e) hn3 (by first | ring1 | (field_simp <;> ring)) L.pow hn1
  have hm2 : PowerIs P (1 / e) (m + -1 * (k1 : 𝕜)) (P.pow (1 / e) (m + -1 * (k1 : 𝕜))) := hc2.congr
      (by have hz0 : e ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hp7 := L.shift (v := 1 / e) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (1 / e) (m + -1 *
      (k1 : 𝕜))) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (1 / e) (m + -1 * (k1 : 𝕜)) ≠ 0 := (L.pow_ne hc1.1)
  have hx2 : P.pow (e * x) m ≠ 0 := (L.pow_ne H1)
  have hx3 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx4 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H2))
  have hx5 : x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize e ^ k1 = X3 at *
  generalize x ^ k1 = X4 at *
  generalize P.pow (1 / e) (m + -1 * (k1 : 𝕜)) = X5 at *
  generalize I.cos (c + d * X2) = X6 at *
  generalize P.pow (a + b * X6) p = X7 at *
  field_simp
  ring

theorem rule32_v2fractional_real : CRule.HoldsFX rule32.heads rule32 .real :=
  ⟨by
      simp [Supported, rule32.heads], fun E _ => rule32_reduction (Laws.realWith E)
        (MonomialLaws.realWith E) (CoshCalc.realWith E)⟩

theorem rule67_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule67.conditions rule67.body rule67.result rule67.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule67)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule67, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d,
      env "n" = n, env "p" = p at *
  have hdk : I.ext.fnDefined "k" [m] := hc.1.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [m] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1⟩ := hc
  obtain ⟨H1, H2, H3⟩ := hF
  have hn1 : e ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination x * h)
  have hp1 := L.int_pow (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (hn1)
      (by push_cast; ring) (rfl)
  have hz1 : e ^ (-k1) = (e ^ k1)⁻¹ := zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H2) (-1) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (e * x) ^ (-k1) = (e ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show e * x = e * x by ring, mul_zpow, hz1, hz2]
  have hp2 := L.shift (v := e * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ *
      (x ^ k1)⁻¹)) 1 (-k1) H1 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hn3 : 1 / e ≠ 0 := by
    rw [show 1 / e = (1) / (e) by (field_simp <;> ring)]
    exact div_ne_zero (one_ne_zero) (hn1)
  have hc1 : PowerIs P (1 / e) (m + -1 * (k1 : 𝕜)) _ := Mo.const (int_or Ho1 Ho1 1 0 (-k1)
      (by push_cast; ring)) (1 / e) hn3 (by first | ring1 | (field_simp <;> ring)) L.pow hn1
  have hm1 : PowerIs P (x) (m + -1 * (k1 : 𝕜)) (P.pow (e * x) m * ((e ^ k1)⁻¹ * (x ^ k1)⁻¹) * P.pow
      (1 / e) (m + -1 * (k1 : 𝕜))) := (Mo.mul hp2 hc1).congr (by
      have hz0 : x ≠ 0 := (L.pow.ne_zero _ _ H2); have hz1 : e ≠ 0 := hn1; first | ring1 |
        (field_simp <;> ring))
  have hp3 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ *
      (x ^ k1)⁻¹) * P.pow (1 / e) (m + -1 * (k1 : 𝕜))) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz3 : e ^ (-k1 - 1) = (e ^ k1)⁻¹ * e⁻¹ := zpow_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : x ^ (-k1 - 1) = (x ^ k1)⁻¹ * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H2) (-1)
      (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (e * x) ^ (-k1 - 1) = (e ^ k1)⁻¹ * e⁻¹ * ((x ^ k1)⁻¹ * x⁻¹) := by
    rw [show e * x = e * x by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := e * x) (e := m + -1 * (k1 : 𝕜) + -1) (r := P.pow (e * x) m *
      ((e ^ k1)⁻¹ * e⁻¹ * ((x ^ k1)⁻¹ * x⁻¹))) 1 (-k1 - 1) H1 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜) + -1) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ *
      (x ^ k1)⁻¹) * P.pow (1 / e) (m + -1 * (k1 : 𝕜)) * x⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hb3 : x ^ k1 = x ^ k1 := rfl
  have hp6 := L.shift (v := x) (e := m) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ * (x ^ k1)⁻¹) * P.pow
      (1 / e) (m + -1 * (k1 : 𝕜)) * x ^ k1) 1 k1 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2, hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨hp6.1, H2, H3⟩, ⟨⟨hp1.1, hp2.1⟩, hp3.1, mul_ne_zero (mul_ne_zero ((L.pow_ne H1))
      (mul_ne_zero (inv_ne_zero ((zpow_ne_zero k1 hn1))) (inv_ne_zero ((zpow_ne_zero k1
      (L.pow.ne_zero _ _ H2)))))) ((L.pow_ne hc1.1))⟩, fun ψ => ?_⟩
  have hc2 : PowerIs P (1 / e) (m + -1 * (k1 : 𝕜)) _ := Mo.const (int_or Ho1 Ho1 1 0 (-k1)
      (by push_cast; ring)) (1 / e) hn3 (by first | ring1 | (field_simp <;> ring)) L.pow hn1
  have hm2 : PowerIs P (1 / e) (m + -1 * (k1 : 𝕜)) (P.pow (1 / e) (m + -1 * (k1 : 𝕜))) := hc2.congr
      (by have hz0 : e ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hp7 := L.shift (v := 1 / e) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (1 / e) (m + -1 *
      (k1 : 𝕜))) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (1 / e) (m + -1 * (k1 : 𝕜)) ≠ 0 := (L.pow_ne hc1.1)
  have hx2 : P.pow (e * x) m ≠ 0 := (L.pow_ne H1)
  have hx3 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx4 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H2))
  have hx5 : x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize e ^ k1 = X3 at *
  generalize x ^ k1 = X4 at *
  generalize P.pow (1 / e) (m + -1 * (k1 : 𝕜)) = X5 at *
  generalize I.sin (c + d * X2) = X6 at *
  generalize P.pow (a + b * X6) p = X7 at *
  field_simp
  ring

theorem rule67_v2fractional_real : CRule.HoldsFX rule67.heads rule67 .real :=
  ⟨by
      simp [Supported, rule67.heads], fun E _ => rule67_reduction (Laws.realWith E)
        (MonomialLaws.realWith E) (CoshCalc.realWith E)⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule5_reduction [CharZero 𝕜] (L : Laws I P) (H : EulerLaws I) :
    AntiderivRecHoldsF I P "x" (rule5.imaginaryVar "ι").conditions (rule5.imaginaryVar "ι").body (rule5.imaginaryVar "ι").result (rule5.imaginaryVar "ι").integrals := by
  refine L.reduction (derivative% (rule5.imaginaryVar "ι")) rfl (by decide) fun env hc x hF => ?_
  simp only [CRule.imaginaryVar, imaginaryVar, imaginaryCond, and_self, rule5, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env "ι" = ι at *
  have hq1 := hc
  have hw1 : ι ≠ 0 := fun h => (one_ne_zero : (1 : 𝕜) ≠ 0) (by linear_combination hq1 - ι * h)
  refine ⟨⟨hF, hF⟩, ?_⟩
  refine eq_of_relation ((ι) / 2) (H.exp_neg hq1 (v := -1 * c * ι + -1 * d * ι * P.pow (e + f * x) n) (u := c + d * P.pow (e + f * x) n) (by ring)) ?_
  refine eq_of_relation ((-ι) / 2) (H.exp hq1 (v := c * ι + d * ι * P.pow (e + f * x) n) (u := c + d * P.pow (e + f * x) n) (by ring)) ?_
  refine eq_of_relation (-I.sin (c + d * P.pow (e + f * x) n)) hq1 ?_
  ring

theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  ⟨by simp [Supported, rule5.heads, Heads.imaginaryUnit], fun E hE =>
    antiderivRecHoldsF_imaginary_complex (z := "ι") hE (by simp [rule5.heads]) rule5 (by decide) (by decide)
      (rule5_reduction (Laws.complexWith E) (EulerLaws.complexWith E))⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule6_reduction [CharZero 𝕜] (L : Laws I P) (H : EulerLaws I) :
    AntiderivRecHoldsF I P "x" (rule6.imaginaryVar "ι").conditions (rule6.imaginaryVar "ι").body (rule6.imaginaryVar "ι").result (rule6.imaginaryVar "ι").integrals := by
  refine L.reduction (derivative% (rule6.imaginaryVar "ι")) rfl (by decide) fun env hc x hF => ?_
  simp only [CRule.imaginaryVar, imaginaryVar, imaginaryCond, and_self, rule6, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env "ι" = ι at *
  have hq1 := hc
  have hw1 : ι ≠ 0 := fun h => (one_ne_zero : (1 : 𝕜) ≠ 0) (by linear_combination hq1 - ι * h)
  refine ⟨⟨hF, hF⟩, ?_⟩
  refine eq_of_relation ((1) / 2) (H.exp_neg hq1 (v := -1 * c * ι + -1 * d * ι * P.pow (e + f * x) n) (u := c + d * P.pow (e + f * x) n) (by ring)) ?_
  refine eq_of_relation ((1) / 2) (H.exp hq1 (v := c * ι + d * ι * P.pow (e + f * x) n) (u := c + d * P.pow (e + f * x) n) (by ring)) ?_
  ring

theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex :=
  ⟨by simp [Supported, rule6.heads, Heads.imaginaryUnit], fun E hE =>
    antiderivRecHoldsF_imaginary_complex (z := "ι") hE (by simp [rule6.heads]) rule6 (by decide) (by decide)
      (rule6_reduction (Laws.complexWith E) (EulerLaws.complexWith E))⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule15_reduction [CharZero 𝕜] (L : Laws I P) (H : EulerLaws I) :
    AntiderivRecHoldsF I P "x" (rule15.imaginaryVar "ι").conditions (rule15.imaginaryVar "ι").body (rule15.imaginaryVar "ι").result (rule15.imaginaryVar "ι").integrals := by
  refine L.reduction (derivative% (rule15.imaginaryVar "ι")) rfl (by decide) fun env hc x hF => ?_
  simp only [CRule.imaginaryVar, imaginaryVar, imaginaryCond, and_self, rule15, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env "ι" = ι at *
  have hq1 := hc
  have hw1 : ι ≠ 0 := fun h => (one_ne_zero : (1 : 𝕜) ≠ 0) (by linear_combination hq1 - ι * h)
  refine ⟨⟨hF, hF⟩, ?_⟩
  refine eq_of_relation ((ι) / 2) (H.exp_neg hq1 (v := -1 * c * ι + -1 * d * ι * P.pow (e + f * x) n) (u := c + d * P.pow (e + f * x) n) (by ring)) ?_
  refine eq_of_relation ((-ι) / 2) (H.exp hq1 (v := c * ι + d * ι * P.pow (e + f * x) n) (u := c + d * P.pow (e + f * x) n) (by ring)) ?_
  refine eq_of_relation (-I.sin (c + d * P.pow (e + f * x) n)) hq1 ?_
  ring

theorem rule15_v2fractional_complex : CRule.HoldsFX rule15.heads rule15 .complex :=
  ⟨by simp [Supported, rule15.heads, Heads.imaginaryUnit], fun E hE =>
    antiderivRecHoldsF_imaginary_complex (z := "ι") hE (by simp [rule15.heads]) rule15 (by decide) (by decide)
      (rule15_reduction (Laws.complexWith E) (EulerLaws.complexWith E))⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule16_reduction [CharZero 𝕜] (L : Laws I P) (H : EulerLaws I) :
    AntiderivRecHoldsF I P "x" (rule16.imaginaryVar "ι").conditions (rule16.imaginaryVar "ι").body (rule16.imaginaryVar "ι").result (rule16.imaginaryVar "ι").integrals := by
  refine L.reduction (derivative% (rule16.imaginaryVar "ι")) rfl (by decide) fun env hc x hF => ?_
  simp only [CRule.imaginaryVar, imaginaryVar, imaginaryCond, and_self, rule16, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env "ι" = ι at *
  have hq1 := hc
  have hw1 : ι ≠ 0 := fun h => (one_ne_zero : (1 : 𝕜) ≠ 0) (by linear_combination hq1 - ι * h)
  refine ⟨⟨hF, hF⟩, ?_⟩
  refine eq_of_relation ((1) / 2) (H.exp_neg hq1 (v := -1 * c * ι + -1 * d * ι * P.pow (e + f * x) n) (u := c + d * P.pow (e + f * x) n) (by ring)) ?_
  refine eq_of_relation ((1) / 2) (H.exp hq1 (v := c * ι + d * ι * P.pow (e + f * x) n) (u := c + d * P.pow (e + f * x) n) (by ring)) ?_
  ring

theorem rule16_v2fractional_complex : CRule.HoldsFX rule16.heads rule16 .complex :=
  ⟨by simp [Supported, rule16.heads, Heads.imaginaryUnit], fun E hE =>
    antiderivRecHoldsF_imaginary_complex (z := "ι") hE (by simp [rule16.heads]) rule16 (by decide) (by decide)
      (rule16_reduction (Laws.complexWith E) (EulerLaws.complexWith E))⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule39_reduction [CharZero 𝕜] (L : Laws I P) (H : EulerLaws I) :
    AntiderivRecHoldsF I P "x" (rule39.imaginaryVar "ι").conditions (rule39.imaginaryVar "ι").body (rule39.imaginaryVar "ι").result (rule39.imaginaryVar "ι").integrals := by
  refine L.reduction (derivative% (rule39.imaginaryVar "ι")) rfl (by decide) fun env hc x hF => ?_
  simp only [CRule.imaginaryVar, imaginaryVar, imaginaryCond, and_self, rule39, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "ι" = ι at *
  have hq1 := hc
  have hw1 : ι ≠ 0 := fun h => (one_ne_zero : (1 : 𝕜) ≠ 0) (by linear_combination hq1 - ι * h)
  obtain ⟨H4, H5⟩ := hF
  refine ⟨⟨⟨H4, H5⟩, H4, H5⟩, ?_⟩
  refine eq_of_relation ((P.pow (e * x) m * ι) / 2) (H.exp_neg hq1 (v := -1 * c * ι + -1 * d * ι * P.pow x n) (u := c + d * P.pow x n) (by ring)) ?_
  refine eq_of_relation ((-(P.pow (e * x) m * ι)) / 2) (H.exp hq1 (v := c * ι + d * ι * P.pow x n) (u := c + d * P.pow x n) (by ring)) ?_
  refine eq_of_relation (-(P.pow (e * x) m * I.sin (c + d * P.pow x n))) hq1 ?_
  ring

theorem rule39_v2fractional_complex : CRule.HoldsFX rule39.heads rule39 .complex :=
  ⟨by simp [Supported, rule39.heads, Heads.imaginaryUnit], fun E hE =>
    antiderivRecHoldsF_imaginary_complex (z := "ι") hE (by simp [rule39.heads]) rule39 (by decide) (by decide)
      (rule39_reduction (Laws.complexWith E) (EulerLaws.complexWith E))⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule40_reduction [CharZero 𝕜] (L : Laws I P) (H : EulerLaws I) :
    AntiderivRecHoldsF I P "x" (rule40.imaginaryVar "ι").conditions (rule40.imaginaryVar "ι").body (rule40.imaginaryVar "ι").result (rule40.imaginaryVar "ι").integrals := by
  refine L.reduction (derivative% (rule40.imaginaryVar "ι")) rfl (by decide) fun env hc x hF => ?_
  simp only [CRule.imaginaryVar, imaginaryVar, imaginaryCond, and_self, rule40, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "ι" = ι at *
  have hq1 := hc
  have hw1 : ι ≠ 0 := fun h => (one_ne_zero : (1 : 𝕜) ≠ 0) (by linear_combination hq1 - ι * h)
  obtain ⟨H4, H5⟩ := hF
  refine ⟨⟨⟨H4, H5⟩, H4, H5⟩, ?_⟩
  refine eq_of_relation ((P.pow (e * x) m) / 2) (H.exp_neg hq1 (v := -1 * c * ι + -1 * d * ι * P.pow x n) (u := c + d * P.pow x n) (by ring)) ?_
  refine eq_of_relation ((P.pow (e * x) m) / 2) (H.exp hq1 (v := c * ι + d * ι * P.pow x n) (u := c + d * P.pow x n) (by ring)) ?_
  ring

theorem rule40_v2fractional_complex : CRule.HoldsFX rule40.heads rule40 .complex :=
  ⟨by simp [Supported, rule40.heads, Heads.imaginaryUnit], fun E hE =>
    antiderivRecHoldsF_imaginary_complex (z := "ι") hE (by simp [rule40.heads]) rule40 (by decide) (by decide)
      (rule40_reduction (Laws.complexWith E) (EulerLaws.complexWith E))⟩

end

end OSR.Rubi.S4_1_12
