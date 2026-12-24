module

public import OSR.Rubi.C5.S5_3_7.Proofs1
public import OSR.Rubi.C5.S5_3_7.Proofs9
public import OSR.Rubi.C5.S5_3_7.Stated
public import OSR.Toolkit.ArctanByParts
public import OSR.Toolkit.BranchCutConstants
public import OSR.Toolkit.LawsWithHeads

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# Rubi section 5.3.7: integration by parts with `arctan w` and `arctan (1/w)`, over ℝ and, off the branch cuts, over ℂ

Here `w` is `a + b x^n`, `c x/√(a + b x²)`, `tanh (a + b x)`, or `coth (a + b x)`.
-/

namespace OSR.Rubi.S5_3_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `a + b x^n` varies, or it is a constant `c` with `g c > 0`, for `g c = 1 + c²` or `g c = 1 + 1/c²`. -/
theorem monomial_cases {E : Ext ℂ} (g : ℂ → ℂ) {a b n : ℂ}
    (hb : b ≠ 0 ∨ (Interp.complex.withExt E).lt 0 (g a)) (hn : n ≠ 0 ∨ (Interp.complex.withExt E).lt 0 (g (a + b))) :
    (b ≠ 0 ∧ n ≠ 0) ∨ ∀ t, g (a + b * (PowerExt.complexWith E).pow t n) ∈ Complex.slitPlane := by
  by_cases b0 : b = 0
  · exact .inr fun t => by simpa [b0] using slitPlane_of_gt (hb.resolve_left (not_not.2 b0))
  by_cases n0 : n = 0
  · refine .inr fun t => ?_
    have := (Laws.complexWith E).pow.pow_int t 0
    simp only [Int.cast_zero, zpow_zero] at this
    simpa [n0, this] using slitPlane_of_gt (hn.resolve_left (not_not.2 n0))
  · exact .inl ⟨b0, n0⟩

theorem rule1_v2fractional_real : CRule.HoldsFX rule1.heads rule1 .real :=
  ⟨by simp [Supported, rule1.heads], fun E _ =>
    rubi537r1_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E) (PowerAlg.realWith E)⟩

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule1_v2fractional_complex : CRule.HoldsFX rule1.heads rule1 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule1.heads]) (fun E _ => cutThin_or fun env hc => by
      simp only [rule1] at hc ⊢
      read_rule at hc ⊢
      obtain ⟨h1, h2⟩ | h := monomial_cases (E := E) (fun u => 1 + u ^ 2) hc.1 hc.2
      · exact .inl ⟨[.ne (.var "b") (.int 0), .ne (.var "n") (.int 0)], by simp [CondF, DefinedF, evalF, h1, h2], cutThin_of_moves (by decide)⟩
      · exact .inr fun t ht => ⟨ht.1, h t⟩)
    fun E _ => rubi537r1_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E) (PowerAlg.offLog E)

theorem rule2_v2fractional_real : CRule.HoldsFX rule2.heads rule2 .real :=
  ⟨by simp [Supported, rule2.heads], fun E _ =>
    cotMonomialParts_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E) (PowerAlg.realWith E)⟩

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule2_v2fractional_complex : CRule.HoldsFX rule2.heads rule2 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule2.heads]) (fun E _ => cutThin_or fun env hc => by
      simp only [rule2] at hc ⊢
      read_rule at hc ⊢
      obtain ⟨h1, h2⟩ | h := monomial_cases (E := E) (fun u => 1 + (u ^ 2)⁻¹) (hc.1.imp_right And.right) (hc.2.imp_right And.right)
      · exact .inl ⟨[.ne (.var "b") (.int 0), .ne (.var "n") (.int 0)], by simp [CondF, DefinedF, evalF, h1, h2], cutThin_of_moves (by decide)⟩
      · exact .inr fun t ht => ⟨ht.1, by simpa using h t⟩)
    fun E _ => cotMonomialParts_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E) (PowerAlg.offLog E)

theorem rule5_v2fractional_real : CRule.HoldsFX rule5.heads rule5 .real :=
  ⟨by simp [Supported, rule5.heads], fun E _ =>
    rubi537r5_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E) (PowerAlg.realWith E)⟩

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule5.heads]) (fun E _ => cutThin_or fun env hc => by
      simp only [rule5] at hc ⊢
      read_rule at hc ⊢
      obtain ⟨-, hc⟩ := hc
      obtain ⟨h1, h2⟩ | h := monomial_cases (E := E) (fun u => 1 + u ^ 2) hc.1 hc.2
      · exact .inl ⟨[.ne (.var "b") (.int 0), .ne (.var "n") (.int 0)], by simp [CondF, DefinedF, evalF, h1, h2], cutThin_of_moves (by decide)⟩
      · exact .inr fun t ht => ⟨ht.2.1, h t⟩)
    fun E _ => rubi537r5_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E) (PowerAlg.offLog E)

theorem rule6_v2fractional_real : CRule.HoldsFX rule6.heads rule6 .real :=
  ⟨by simp [Supported, rule6.heads], fun E _ =>
    rubi537r6_holdsF _ _ (PowerCalc.realWith E) (ArctanCalc.realWith E) (PowerAlg.realWith E)⟩

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule6.heads]) (fun E _ => cutThin_or fun env hc => by
      simp only [rule6] at hc ⊢
      read_rule at hc ⊢
      obtain ⟨-, hc⟩ := hc
      obtain ⟨h1, h2⟩ | h := monomial_cases (E := E) (fun u => 1 + (u ^ 2)⁻¹) (hc.1.imp_right And.right) (hc.2.imp_right And.right)
      · exact .inl ⟨[.ne (.var "b") (.int 0), .ne (.var "n") (.int 0)], by simp [CondF, DefinedF, evalF, h1, h2], cutThin_of_moves (by decide)⟩
      · exact .inr fun t ht => ⟨ht.2.1, by simpa using h t⟩)
    fun E _ => rubi537r6_holdsF _ _ (Laws.offLog E).pow (ArctanCalc.offLog E) (PowerAlg.offLog E)

/-- `arctan w` and `arctan (1/w)` where they are defined, from the derivative of `w`. -/
theorem hasDerivAt_arctan_of (A : ArctanCalc I) {w : 𝕜 → 𝕜} {w' t : 𝕜} (hw : HasDerivAt w w' t) :
    (I.arctanDefined (w t) → 1 + w t ^ 2 ≠ 0 ∧ HasDerivAt (fun v => I.arctan (w v)) (w' * (1 + w t ^ 2)⁻¹) t) ∧
      (w t ≠ 0 → I.arctanDefined (w t)⁻¹ →
        1 + w t ^ 2 ≠ 0 ∧ HasDerivAt (fun v => I.arctan (w v)⁻¹) (-(w' * (1 + w t ^ 2)⁻¹)) t) := by
  refine ⟨fun h => ⟨A.ne _ h, (chain (A.arctan _ h) hw).congr_deriv (by ring)⟩, fun h0 h => ?_⟩
  have h1 : 1 + w t ^ 2 ≠ 0 := fun e => A.ne _ h (by field_simp; linear_combination e)
  refine ⟨h1, (chain (f := fun v => (w v)⁻¹) (A.arctan _ h) (hw.fun_inv h0)).congr_deriv ?_⟩
  have h3 : 1 + (w t)⁻¹ ^ 2 = (1 + w t ^ 2) * ((w t) ^ 2)⁻¹ := by field_simp; ring
  rw [h3, mul_inv, inv_inv]
  field_simp

/-- The derivative of `w = c x/√(a + b x²)`, divided by `1 + w²`, for `b = -c²`. -/
theorem over_root_deriv (ic : InvCalc I) {a b c t : 𝕜} (hb : b + c ^ 2 = 0) (h : I.rootDefined (a + b * t ^ 2) 2)
    (h0 : I.root (a + b * t ^ 2) 2 ≠ 0) :
    ∃ w', HasDerivAt (fun v => c * v * (I.root (a + b * v ^ 2) 2)⁻¹) w' t ∧
      (1 + (c * t * (I.root (a + b * t ^ 2) 2)⁻¹) ^ 2 ≠ 0 →
        w' * (1 + (c * t * (I.root (a + b * t ^ 2) 2)⁻¹) ^ 2)⁻¹ = c * (I.root (a + b * t ^ 2) 2)⁻¹) := by
  have h1 := ic.root_sq _ h
  have h2 := ic.radicand_ne h h0
  have hr := chain (f := fun v => a + b * v ^ 2) (ic.root _ h h2)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul b).const_add a)
  refine ⟨_, ((hasDerivAt_id' t).const_mul c).fun_mul (hr.fun_inv h0), fun h3 => ?_⟩
  obtain rfl : b = -c ^ 2 := by linear_combination hb
  generalize I.root (a + -c ^ 2 * t ^ 2) 2 = r at *
  have h4 : r ^ 2 + (c * t) ^ 2 ≠ 0 := fun e => h3 (by field_simp; linear_combination e)
  have h5 : 1 + (c * t * r⁻¹) ^ 2 = (r ^ 2 + (c * t) ^ 2) * (r ^ 2)⁻¹ := by field_simp
  have h6 : c ^ 2 * t ^ 2 + r ^ 2 ≠ 0 := fun e => h4 (by linear_combination e)
  have h7 : r ^ 2 + c ^ 2 * t ^ 2 ≠ 0 := fun e => h4 (by linear_combination e)
  rw [h5]
  field_simp
  ring

theorem rule13_parts (L : Laws I P) (ic : InvCalc I) (A : ArctanCalc I) :
    AntiderivRecHoldsF I P rule13.x rule13.conditions rule13.body rule13.result rule13.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule13] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hr, r0⟩, hA⟩ := ht
  obtain ⟨w', hw, e⟩ := over_root_deriv ic hc hr r0
  obtain ⟨h1, h2⟩ := (hasDerivAt_arctan_of A hw).1 hA
  rw [e h1] at h2
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, (hasDerivAt_id' t).fun_mul h2, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hr, r0, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · simp only [hr, r0, hA, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · ring

theorem rule13_v2fractional_real : CRule.HoldsFX rule13.heads rule13 .real :=
  ⟨by simp [Supported, rule13.heads], fun E _ => rule13_parts (Laws.realWith E) (InvCalc.realWith E) (ArctanCalc.realWith E)⟩

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule13_v2fractional_complex : CRule.HoldsFX rule13.heads rule13 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule13.heads])
    (fun E _ => cutThin_arctan_sqrt (cs := rule13.conditions) (a := "a") (b := "b") (c := "c")
      (by decide) (by decide) (by decide) (fun env h => by
        have H := h (.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0)) (by simp [rule13])
        simpa [CondF, DefinedF, evalF, (PowerCalc.complexWith E).pow_two] using H) (by decide))
    fun E _ => rule13_parts (Laws.offLog E) (invCalc_offLog E) (ArctanCalc.offLog E)

theorem rule14_parts (L : Laws I P) (ic : InvCalc I) (A : ArctanCalc I) :
    AntiderivRecHoldsF I P rule14.x rule14.conditions rule14.body rule14.result rule14.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule14] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hr, r0⟩, w0⟩, hA⟩ := ht
  obtain ⟨w', hw, e⟩ := over_root_deriv ic hc hr r0
  obtain ⟨h1, h2⟩ := (hasDerivAt_arctan_of A hw).2 w0 hA
  rw [e h1] at h2
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, (hasDerivAt_id' t).fun_mul h2, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hr, r0, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · simp only [hr, r0, hA, w0, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · ring

theorem rule14_v2fractional_real : CRule.HoldsFX rule14.heads rule14 .real :=
  ⟨by simp [Supported, rule14.heads], fun E _ => rule14_parts (Laws.realWith E) (InvCalc.realWith E) (ArctanCalc.realWith E)⟩

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule14.heads])
    (fun E _ => cutThin_arctan_sqrt_inv (cs := rule14.conditions) (a := "a") (b := "b") (c := "c")
      (by decide) (by decide) (by decide) (fun env h => by
        have H := h (.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0)) (by simp [rule14])
        simpa [CondF, DefinedF, evalF, (PowerCalc.complexWith E).pow_two] using H) (by decide))
    fun E _ => rule14_parts (Laws.offLog E) (invCalc_offLog E) (ArctanCalc.offLog E)

theorem tanh_ratio (F : FunCalc I) {a b t : 𝕜} (h0 : I.fn .cosh (a + b * t) ≠ 0) (h1 : 1 + I.fn .tanh (a + b * t) ^ 2 ≠ 0) :
    I.fn .cosh (2 * a + 2 * b * t) ≠ 0 ∧ (I.fn .cosh (a + b * t) ^ 2)⁻¹ * b * (1 + I.fn .tanh (a + b * t) ^ 2)⁻¹ =
      b * I.fn .sech (2 * a + 2 * b * t) := by
  rw [F.sech_eq, show 2 * a + 2 * b * t = 2 * (a + b * t) by ring, cosh_double F]
  rw [F.tanh_eq] at h1 ⊢
  generalize I.fn .cosh (a + b * t) = C at *
  generalize I.fn .sinh (a + b * t) = S at *
  have h4 : C ^ 2 + S ^ 2 ≠ 0 := fun h => h1 (by field_simp; linear_combination h)
  refine ⟨h4, ?_⟩
  rw [show 1 + (S * C⁻¹) ^ 2 = (C ^ 2 + S ^ 2) * (C ^ 2)⁻¹ by field_simp]
  field_simp

theorem coth_ratio (F : FunCalc I) {a b t : 𝕜} (h0 : I.fn .sinh (a + b * t) ≠ 0) (h1 : 1 + I.fn .coth (a + b * t) ^ 2 ≠ 0) :
    I.fn .cosh (2 * a + 2 * b * t) ≠ 0 ∧ -(I.fn .sinh (a + b * t) ^ 2)⁻¹ * b * (1 + I.fn .coth (a + b * t) ^ 2)⁻¹ =
      -(b * I.fn .sech (2 * a + 2 * b * t)) := by
  rw [F.sech_eq, show 2 * a + 2 * b * t = 2 * (a + b * t) by ring, cosh_double F]
  rw [F.coth_eq] at h1 ⊢
  generalize I.fn .cosh (a + b * t) = C at *
  generalize I.fn .sinh (a + b * t) = S at *
  have h4 : C ^ 2 + S ^ 2 ≠ 0 := fun h => h1 (by field_simp; linear_combination h)
  refine ⟨h4, ?_⟩
  rw [show 1 + (C * S⁻¹) ^ 2 = (C ^ 2 + S ^ 2) * (S ^ 2)⁻¹ by field_simp; ring]
  field_simp

theorem rule45_parts (L : Laws I P) (F : FunCalc I) (A : ArctanCalc I) :
    AntiderivRecHoldsF I P rule45.x rule45.conditions rule45.body rule45.result rule45.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule45] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hT, hA⟩ := ht
  clear hc
  have h0 := F.tanh_ne _ hT
  have hw := chain (f := fun v => env "a" + env "b" * v) (hasDerivAt_tanh F h0) (hasStrictDerivAt_affine (env "a") (env "b") t).hasDerivAt
  obtain ⟨h1, h2⟩ := (hasDerivAt_arctan_of A hw).1 hA
  obtain ⟨h3, e⟩ := tanh_ratio F h0 h1
  have h4 := F.sech_of _ h3
  rw [e] at h2
  have hAU := (hasDerivAt_id' t).fun_mul h2
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [h4, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · simp only [hT, hA, mul_eq_zero, or_self, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · ring

theorem rule45_v2fractional_real : CRule.HoldsFX rule45.heads rule45 .real :=
  ⟨by simp [Supported, rule45.heads], fun E _ => rule45_parts (Laws.realWith E) (FunCalc.realWith E) (ArctanCalc.realWith E)⟩

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule45_v2fractional_complex : CRule.HoldsFX rule45.heads rule45 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule45.heads]) (fun E _ => cutThin_or fun env hc => by
      by_cases b0 : env "b" = 0
      · refine .inr fun t ht => ?_
        simp only [rule45] at hc ht ⊢
        read_rule at hc ht ⊢
        have h := slitPlane_of_gt (hc.resolve_left (not_not.2 b0)).2
        exact ⟨ht.1, by simpa [b0] using h⟩
      refine .inl ⟨[.ne (.var "b") (.int 0)], by simp [CondF, DefinedF, evalF, b0], cutThin_arctan_of_deriv fun env hc t ht => ?_⟩
      simp only [rule45] at hc ht ⊢
      read_rule at hc ht ⊢
      obtain ⟨hT, hA⟩ := ht
      have b0 := hc
      have R := ExpRatio.tanh hT
      have hw := R.hasDerivAt 0 1
      simp only [zero_add, one_mul] at hw
      have h0 := R.slope_ne one_ne_zero (mul_ne_zero two_ne_zero b0)
      exact ⟨_, hT, hw, h0⟩)
    fun E _ => rule45_parts (Laws.offLog E) (FunCalc.offLog E) (ArctanCalc.offLog E)

theorem rule46_parts (L : Laws I P) (F : FunCalc I) (A : ArctanCalc I) :
    AntiderivRecHoldsF I P rule46.x rule46.conditions rule46.body rule46.result rule46.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule46] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hT, w0⟩, hA⟩ := ht
  clear hc
  have h0 := F.tanh_ne _ hT
  have hw := chain (f := fun v => env "a" + env "b" * v) (hasDerivAt_tanh F h0) (hasStrictDerivAt_affine (env "a") (env "b") t).hasDerivAt
  obtain ⟨h1, h2⟩ := (hasDerivAt_arctan_of A hw).2 w0 hA
  obtain ⟨h3, e⟩ := tanh_ratio F h0 h1
  have h4 := F.sech_of _ h3
  rw [e] at h2
  have hAU := (hasDerivAt_id' t).fun_mul h2
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [h4, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · simp only [hT, hA, w0, mul_eq_zero, or_self, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · ring

theorem rule46_v2fractional_real : CRule.HoldsFX rule46.heads rule46 .real :=
  ⟨by simp [Supported, rule46.heads], fun E _ => rule46_parts (Laws.realWith E) (FunCalc.realWith E) (ArctanCalc.realWith E)⟩

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule46_v2fractional_complex : CRule.HoldsFX rule46.heads rule46 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule46.heads]) (fun E _ => cutThin_or fun env hc => by
      by_cases b0 : env "b" = 0
      · refine .inr fun t ht => ?_
        simp only [rule46] at hc ht ⊢
        read_rule at hc ht ⊢
        have h := slitPlane_of_gt (hc.resolve_left (not_not.2 b0)).2
        have F := FunCalc.complexWith E
        exact ⟨ht.1, by simpa [b0, F.tanh_eq, F.coth_eq, mul_comm] using h⟩
      refine .inl ⟨[.ne (.var "b") (.int 0)], by simp [CondF, DefinedF, evalF, b0], cutThin_arctan_of_deriv fun env hc t ht => ?_⟩
      simp only [rule46] at hc ht ⊢
      read_rule at hc ht ⊢
      obtain ⟨⟨hT, w0⟩, hA⟩ := ht
      have b0 := hc
      have R := ExpRatio.tanh hT
      have hw := R.hasDerivAt 0 1
      simp only [zero_add, one_mul] at hw
      have h0 := R.slope_ne one_ne_zero (mul_ne_zero two_ne_zero b0)
      exact ⟨_, ⟨hT, w0⟩, hw.fun_inv w0, div_ne_zero (neg_ne_zero.2 h0) (pow_ne_zero 2 w0)⟩)
    fun E _ => rule46_parts (Laws.offLog E) (FunCalc.offLog E) (ArctanCalc.offLog E)

theorem rule47_parts (L : Laws I P) (F : FunCalc I) (A : ArctanCalc I) :
    AntiderivRecHoldsF I P rule47.x rule47.conditions rule47.body rule47.result rule47.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule47] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hT, hA⟩ := ht
  clear hc
  have h0 := F.coth_ne _ hT
  have hw := chain (f := fun v => env "a" + env "b" * v) (hasDerivAt_coth F h0) (hasStrictDerivAt_affine (env "a") (env "b") t).hasDerivAt
  obtain ⟨h1, h2⟩ := (hasDerivAt_arctan_of A hw).1 hA
  obtain ⟨h3, e⟩ := coth_ratio F h0 h1
  have h4 := F.sech_of _ h3
  rw [e] at h2
  have hAU := (hasDerivAt_id' t).fun_mul h2
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [h4, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · simp only [hT, hA, mul_eq_zero, or_self, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · ring

theorem rule47_v2fractional_real : CRule.HoldsFX rule47.heads rule47 .real :=
  ⟨by simp [Supported, rule47.heads], fun E _ => rule47_parts (Laws.realWith E) (FunCalc.realWith E) (ArctanCalc.realWith E)⟩

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule47_v2fractional_complex : CRule.HoldsFX rule47.heads rule47 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule47.heads]) (fun E _ => cutThin_or fun env hc => by
      by_cases b0 : env "b" = 0
      · refine .inr fun t ht => ?_
        simp only [rule47] at hc ht ⊢
        read_rule at hc ht ⊢
        have h := slitPlane_of_gt (hc.resolve_left (not_not.2 b0)).2
        exact ⟨ht.1, by simpa [b0] using h⟩
      refine .inl ⟨[.ne (.var "b") (.int 0)], by simp [CondF, DefinedF, evalF, b0], cutThin_arctan_of_deriv fun env hc t ht => ?_⟩
      simp only [rule47] at hc ht ⊢
      read_rule at hc ht ⊢
      obtain ⟨hT, hA⟩ := ht
      have b0 := hc
      have R := ExpRatio.coth hT
      have hw := R.hasDerivAt 0 1
      simp only [zero_add, one_mul] at hw
      have h0 := R.slope_ne one_ne_zero (mul_ne_zero two_ne_zero b0)
      exact ⟨_, hT, hw, h0⟩)
    fun E _ => rule47_parts (Laws.offLog E) (FunCalc.offLog E) (ArctanCalc.offLog E)

theorem rule48_parts (L : Laws I P) (F : FunCalc I) (A : ArctanCalc I) :
    AntiderivRecHoldsF I P rule48.x rule48.conditions rule48.body rule48.result rule48.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule48] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hT, w0⟩, hA⟩ := ht
  clear hc
  have h0 := F.coth_ne _ hT
  have hw := chain (f := fun v => env "a" + env "b" * v) (hasDerivAt_coth F h0) (hasStrictDerivAt_affine (env "a") (env "b") t).hasDerivAt
  obtain ⟨h1, h2⟩ := (hasDerivAt_arctan_of A hw).2 w0 hA
  obtain ⟨h3, e⟩ := coth_ratio F h0 h1
  have h4 := F.sech_of _ h3
  rw [e] at h2
  have hAU := (hasDerivAt_id' t).fun_mul h2
  refine ⟨_, fun _ => -1 * env "b", _, fun _ _ => by ring, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [h4, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · simp only [hT, hA, w0, mul_eq_zero, or_self, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · ring

theorem rule48_v2fractional_real : CRule.HoldsFX rule48.heads rule48 .real :=
  ⟨by simp [Supported, rule48.heads], fun E _ => rule48_parts (Laws.realWith E) (FunCalc.realWith E) (ArctanCalc.realWith E)⟩

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule48_v2fractional_complex : CRule.HoldsFX rule48.heads rule48 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule48.heads]) (fun E _ => cutThin_or fun env hc => by
      by_cases b0 : env "b" = 0
      · refine .inr fun t ht => ?_
        simp only [rule48] at hc ht ⊢
        read_rule at hc ht ⊢
        have h := slitPlane_of_gt (hc.resolve_left (not_not.2 b0)).2
        have F := FunCalc.complexWith E
        exact ⟨ht.1, by simpa [b0, F.tanh_eq, F.coth_eq, mul_comm] using h⟩
      refine .inl ⟨[.ne (.var "b") (.int 0)], by simp [CondF, DefinedF, evalF, b0], cutThin_arctan_of_deriv fun env hc t ht => ?_⟩
      simp only [rule48] at hc ht ⊢
      read_rule at hc ht ⊢
      obtain ⟨⟨hT, w0⟩, hA⟩ := ht
      have b0 := hc
      have R := ExpRatio.coth hT
      have hw := R.hasDerivAt 0 1
      simp only [zero_add, one_mul] at hw
      have h0 := R.slope_ne one_ne_zero (mul_ne_zero two_ne_zero b0)
      exact ⟨_, ⟨hT, w0⟩, hw.fun_inv w0, div_ne_zero (neg_ne_zero.2 h0) (pow_ne_zero 2 w0)⟩)
    fun E _ => rule48_parts (Laws.offLog E) (FunCalc.offLog E) (ArctanCalc.offLog E)

theorem rule50_parts (L : Laws I P) (F : FunCalc I) (A : ArctanCalc I) :
    AntiderivRecHoldsF I P rule50.x rule50.conditions rule50.body rule50.result rule50.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule50] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, ⟨hT, w0⟩, hA⟩ := ht
  obtain ⟨m1, f0, -⟩ := hc
  have h0 := F.tanh_ne _ hT
  have hw := chain (f := fun v => env "a" + env "b" * v) (hasDerivAt_tanh F h0) (hasStrictDerivAt_affine (env "a") (env "b") t).hasDerivAt
  obtain ⟨h1, h2⟩ := (hasDerivAt_arctan_of A hw).2 w0 hA
  obtain ⟨h3, e⟩ := tanh_ratio F h0 h1
  have h4 := F.sech_of _ h3
  rw [e] at h2
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul h2).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [h4, hm1, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · simp only [hT, hA, w0, hm1, m1, f0, mul_eq_zero, or_self, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · field_simp
    ring

theorem rule50_v2fractional_real : CRule.HoldsFX rule50.heads rule50 .real :=
  ⟨by simp [Supported, rule50.heads], fun E _ => rule50_parts (Laws.realWith E) (FunCalc.realWith E) (ArctanCalc.realWith E)⟩

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule50_v2fractional_complex : CRule.HoldsFX rule50.heads rule50 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule50.heads]) (fun E _ => cutThin_arctan_of_deriv fun env hc t ht => by
      simp only [rule50] at hc ht ⊢
      read_rule at hc ht ⊢
      obtain ⟨hm, ⟨hT, w0⟩, hA⟩ := ht
      obtain ⟨m1, f0, b0⟩ := hc
      have R := ExpRatio.tanh hT
      have hw := R.hasDerivAt 0 1
      simp only [zero_add, one_mul] at hw
      have h0 := R.slope_ne one_ne_zero (mul_ne_zero two_ne_zero b0)
      exact ⟨_, ⟨hT, w0⟩, hw.fun_inv w0, div_ne_zero (neg_ne_zero.2 h0) (pow_ne_zero 2 w0)⟩)
    fun E _ => rule50_parts (Laws.offLog E) (FunCalc.offLog E) (ArctanCalc.offLog E)

theorem rule52_parts (L : Laws I P) (F : FunCalc I) (A : ArctanCalc I) :
    AntiderivRecHoldsF I P rule52.x rule52.conditions rule52.body rule52.result rule52.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule52] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, ⟨hT, w0⟩, hA⟩ := ht
  obtain ⟨m1, f0, -⟩ := hc
  have h0 := F.coth_ne _ hT
  have hw := chain (f := fun v => env "a" + env "b" * v) (hasDerivAt_coth F h0) (hasStrictDerivAt_affine (env "a") (env "b") t).hasDerivAt
  obtain ⟨h1, h2⟩ := (hasDerivAt_arctan_of A hw).2 w0 hA
  obtain ⟨h3, e⟩ := coth_ratio F h0 h1
  have h4 := F.sech_of _ h3
  rw [e] at h2
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul h2).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => -1 * (env "b" * (env "f" * (env "m" + 1))⁻¹), _, fun _ _ => by ring, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [h4, hm1, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · simp only [hT, hA, w0, hm1, m1, f0, mul_eq_zero, or_self, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · field_simp
    ring

theorem rule52_v2fractional_real : CRule.HoldsFX rule52.heads rule52 .real :=
  ⟨by simp [Supported, rule52.heads], fun E _ => rule52_parts (Laws.realWith E) (FunCalc.realWith E) (ArctanCalc.realWith E)⟩

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule52_v2fractional_complex : CRule.HoldsFX rule52.heads rule52 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule52.heads]) (fun E _ => cutThin_arctan_of_deriv fun env hc t ht => by
      simp only [rule52] at hc ht ⊢
      read_rule at hc ht ⊢
      obtain ⟨hm, ⟨hT, w0⟩, hA⟩ := ht
      obtain ⟨m1, f0, b0⟩ := hc
      have R := ExpRatio.coth hT
      have hw := R.hasDerivAt 0 1
      simp only [zero_add, one_mul] at hw
      have h0 := R.slope_ne one_ne_zero (mul_ne_zero two_ne_zero b0)
      exact ⟨_, ⟨hT, w0⟩, hw.fun_inv w0, div_ne_zero (neg_ne_zero.2 h0) (pow_ne_zero 2 w0)⟩)
    fun E _ => rule52_parts (Laws.offLog E) (FunCalc.offLog E) (ArctanCalc.offLog E)

end OSR.Rubi.S5_3_7
