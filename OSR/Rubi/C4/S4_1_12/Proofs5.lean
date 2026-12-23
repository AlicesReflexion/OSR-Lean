module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_1_12.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.RootSubstitution
public import OSR.Toolkit.RootLeaves
public import OSR.Toolkit.HeadFree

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

end OSR.Rubi.S4_1_12
