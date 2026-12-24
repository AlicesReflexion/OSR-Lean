module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C6.S6_1_12.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.RootSubstitution
public import OSR.Toolkit.HeadFree
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 6.1.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S6_1_12

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule3_v2fractional_real : CRule.HoldsFX rule3.heads rule3 .real :=
  ⟨by simp [Supported, rule3.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  ⟨by simp [Supported, rule3.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨by simp [Supported, rule4.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨by simp [Supported, rule4.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule11_v2fractional_real : CRule.HoldsFX rule11.heads rule11 .real :=
  ⟨by simp [Supported, rule11.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule11_v2fractional_complex : CRule.HoldsFX rule11.heads rule11 .complex :=
  ⟨by simp [Supported, rule11.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule12_v2fractional_real : CRule.HoldsFX rule12.heads rule12 .real :=
  ⟨by simp [Supported, rule12.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule12_v2fractional_complex : CRule.HoldsFX rule12.heads rule12 .complex :=
  ⟨by simp [Supported, rule12.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule43_v2fractional_real : CRule.HoldsFX rule43.heads rule43 .real :=
  ⟨by simp [Supported, rule43.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule43_v2fractional_complex : CRule.HoldsFX rule43.heads rule43 .complex :=
  ⟨by simp [Supported, rule43.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule44_v2fractional_real : CRule.HoldsFX rule44.heads rule44 .real :=
  ⟨by simp [Supported, rule44.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule44_v2fractional_complex : CRule.HoldsFX rule44.heads rule44 .complex :=
  ⟨by simp [Supported, rule44.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule65_v2fractional_real : CRule.HoldsFX rule65.heads rule65 .real :=
  ⟨by simp [Supported, rule65.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule65_v2fractional_complex : CRule.HoldsFX rule65.heads rule65 .complex :=
  ⟨by simp [Supported, rule65.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule66_v2fractional_real : CRule.HoldsFX rule66.heads rule66 .real :=
  ⟨by simp [Supported, rule66.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule66_v2fractional_complex : CRule.HoldsFX rule66.heads rule66 .complex :=
  ⟨by simp [Supported, rule66.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule7_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule7.x rule7.conditions rule7.body rule7.result
      rule7.integrals rule7.substs :=
  antiderivSubstHoldsF_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .root_one K r (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _
    (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.root_pow K r)))))) (.var rfl) (by decide))

theorem rule7_v2fractional_real : CRule.HoldsFX rule7.heads rule7 .real :=
  ⟨by simp [Supported, rule7.heads, Heads.denominator], fun E hE => rule7_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule7.heads]) _ rfl)⟩

theorem rule7_v2fractional_complex : CRule.HoldsFX rule7.heads rule7 .complex :=
  ⟨by simp [Supported, rule7.heads, Heads.denominator], fun E hE => rule7_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule7.heads]) _ rfl)⟩

theorem rule8_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule8.x rule8.conditions rule8.body rule8.result
      rule8.integrals rule8.substs :=
  antiderivSubstHoldsF_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .root_one K r (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _
    (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.root_pow K r)))))) (.var rfl) (by decide))

theorem rule8_v2fractional_real : CRule.HoldsFX rule8.heads rule8 .real :=
  ⟨by simp [Supported, rule8.heads, Heads.denominator], fun E hE => rule8_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule8.heads]) _ rfl)⟩

theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex :=
  ⟨by simp [Supported, rule8.heads, Heads.denominator], fun E hE => rule8_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule8.heads]) _ rfl)⟩

theorem rule41_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule41.x rule41.conditions rule41.body rule41.result
      rule41.integrals rule41.substs :=
  antiderivSubstHoldsF_root K A D (.inr (.inl ⟨"e", by decide, by decide, fun _ hc => ne_zero_of_ne
  (hc _ (List.mem_of_getElem? (i := 5) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 3) rfl)).2)
    fun env hc q v y w r => .mul_right (.root_pow K r) (.pow (.app2 _ (.var rfl) (.app2 _ (.var
    rfl) (.app1 _ (.app2 _ (.var rfl) (.root_param K r (ne_zero_of_ne (hc _ (List.mem_of_getElem?
    (i := 5) rfl))) (hc _ (List.mem_of_getElem? (i := 1) rfl))))))) (.var rfl) (by decide))

theorem rule41_v2fractional_real : CRule.HoldsFX rule41.heads rule41 .real :=
  ⟨by simp [Supported, rule41.heads, Heads.denominator], fun E hE => rule41_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule41.heads]) _ rfl)⟩

theorem rule41_v2fractional_complex : CRule.HoldsFX rule41.heads rule41 .complex :=
  ⟨by simp [Supported, rule41.heads, Heads.denominator], fun E hE => rule41_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule41.heads]) _ rfl)⟩

theorem rule42_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule42.x rule42.conditions rule42.body rule42.result
      rule42.integrals rule42.substs :=
  antiderivSubstHoldsF_root K A D (.inr (.inl ⟨"e", by decide, by decide, fun _ hc => ne_zero_of_ne
  (hc _ (List.mem_of_getElem? (i := 5) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 3) rfl)).2)
    fun env hc q v y w r => .mul_right (.root_pow K r) (.pow (.app2 _ (.var rfl) (.app2 _ (.var
    rfl) (.app1 _ (.app2 _ (.var rfl) (.root_param K r (ne_zero_of_ne (hc _ (List.mem_of_getElem?
    (i := 5) rfl))) (hc _ (List.mem_of_getElem? (i := 1) rfl))))))) (.var rfl) (by decide))

theorem rule42_v2fractional_real : CRule.HoldsFX rule42.heads rule42 .real :=
  ⟨by simp [Supported, rule42.heads, Heads.denominator], fun E hE => rule42_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule42.heads]) _ rfl)⟩

theorem rule42_v2fractional_complex : CRule.HoldsFX rule42.heads rule42 .complex :=
  ⟨by simp [Supported, rule42.heads, Heads.denominator], fun E hE => rule42_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule42.heads]) _ rfl)⟩

theorem rule55_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule55.x rule55.conditions rule55.body rule55.result
      rule55.integrals rule55.substs :=
  antiderivSubstHoldsF_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .mul_right (.root_any K L r) (.pow (.app2 _ (.var rfl) (.app2 _ (.var
    rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.root_pow K r)))))) (.var rfl) (by
    decide))

theorem rule55_v2fractional_real : CRule.HoldsFX rule55.heads rule55 .real :=
  ⟨by simp [Supported, rule55.heads, Heads.denominator], fun E hE => rule55_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule55.heads]) _ rfl)⟩

theorem rule55_v2fractional_complex : CRule.HoldsFX rule55.heads rule55 .complex :=
  ⟨by simp [Supported, rule55.heads, Heads.denominator], fun E hE => rule55_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule55.heads]) _ rfl)⟩

theorem rule56_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule56.x rule56.conditions rule56.body rule56.result
      rule56.integrals rule56.substs :=
  antiderivSubstHoldsF_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .mul_right (.root_any K L r) (.pow (.app2 _ (.var rfl) (.app2 _ (.var
    rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.root_pow K r)))))) (.var rfl) (by
    decide))

theorem rule56_v2fractional_real : CRule.HoldsFX rule56.heads rule56 .real :=
  ⟨by simp [Supported, rule56.heads, Heads.denominator], fun E hE => rule56_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule56.heads]) _ rfl)⟩

theorem rule56_v2fractional_complex : CRule.HoldsFX rule56.heads rule56 .complex :=
  ⟨by simp [Supported, rule56.heads, Heads.denominator], fun E hE => rule56_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule56.heads]) _ rfl)⟩

end

/-! Substitutions with one more condition over ℝ -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule53_nondegenerate_v2fractional_real : CRule.HoldsFX rule53_nondegenerate.heads rule53_nondegenerate .real :=
  ⟨by simp [Supported, rule53_nondegenerate.heads, rule53.heads], fun E _ => antiderivSubstHoldsF_withExt E (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (antiderivSubstHoldsF_const (by decide) fun env H₀ => by
      have hm : ¬ ∃ k : ℤ, env "m" = k := fun ⟨k, h⟩ =>
        (show CondF Interp.real PowerExt.real env (.nrat (.var "m")) from (H₀ _ (List.mem_of_getElem?
          (i := 3) rfl))).2 ⟨k, by simpa [evalF] using h⟩
      have he : 0 < env "e" := by
        simpa [CondF, evalF, DefinedF, Interp.real] using (H₀ _ (List.mem_of_getElem? (i := 8) rfl))
      refine ⟨-(env "e") ^ env "m", fun v => v⁻¹, fun v hF => ?_⟩
      dsimp only [rule53_nondegenerate] at hF ⊢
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

theorem rule54_nondegenerate_v2fractional_real : CRule.HoldsFX rule54_nondegenerate.heads rule54_nondegenerate .real :=
  ⟨by simp [Supported, rule54_nondegenerate.heads, rule54.heads], fun E _ => antiderivSubstHoldsF_withExt E (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (antiderivSubstHoldsF_const (by decide) fun env H₀ => by
      have hm : ¬ ∃ k : ℤ, env "m" = k := fun ⟨k, h⟩ =>
        (show CondF Interp.real PowerExt.real env (.nrat (.var "m")) from (H₀ _ (List.mem_of_getElem?
          (i := 3) rfl))).2 ⟨k, by simpa [evalF] using h⟩
      have he : 0 < env "e" := by
        simpa [CondF, evalF, DefinedF, Interp.real] using (H₀ _ (List.mem_of_getElem? (i := 8) rfl))
      refine ⟨-(env "e") ^ env "m", fun v => v⁻¹, fun v hF => ?_⟩
      dsimp only [rule54_nondegenerate] at hF ⊢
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

end OSR.Rubi.S6_1_12
