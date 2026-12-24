module

public import OSR.HeadSemantics
public import OSR.Rubi.C5.S5_3_4.Stated5
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: proofs by parts with any first integral -/

namespace OSR.Rubi.S5_3_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `1 + (c x)²` is on the cut only on curves, also for `c = 0`. -/
theorem cutThin_arctan {E : Ext ℂ} (F : Expr) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" [] F
      [.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2))] := by
  intro env _ t ht
  by_cases hc : env "c" = 0
  · refine (eventually_eventually_nhds.2 (ht.mono fun v hv =>
      (definedF_cutAway_complex F _).2 ⟨hv, ?_⟩)).frequently
    simp [DefinedF, evalF, hc, (Laws.complexWith E).pow.pow_two]
  · refine cutThin_of_varies (cs := [.ne (.var "c") (.int 0)]) (fun env' hc' t _ e he => ?_) env
      (by simp [CondF, DefinedF, evalF, hc]) t ht
    obtain rfl := List.mem_singleton.1 he
    have h1 : env' "c" ≠ 0 := ne_of_condF hc' "c" (by simp)
    refine ⟨.of_forall fun v => by simp [DefinedF, evalF],
      (((Varies.sq t).const_mul (pow_ne_zero 2 h1)).const_add 1).congr fun v => ?_⟩
    simp [evalF, mul_pow, (Laws.complexWith E).pow.pow_two]

/-- `1 + 1/(c x)²` is on the cut only on curves where it has a value. -/
theorem cutThin_arccot {E : Ext ℂ} {F : Expr}
    (hF : Within (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) F = true) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" [] F
      [.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))
        (.int 2))] := by
  refine cutThin_of_varies fun env _ t ht e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have hd := ht.mono fun _ hd => (definedF_within F hF).1 hd
  have h0 : ∀ᶠ v in 𝓝 t, env "c" * v ≠ 0 := hd.mono fun v hv => by
    have hv : (¬env "c" = 0 ∧ ¬v = 0) ∨ (PowerExt.complexWith E).powDefined (env "c" * v) (-1) := by
      simpa [DefinedF, evalF] using hv
    exact hv.elim (fun h => mul_ne_zero h.1 h.2) ((Laws.complexWith E).pow.ne_zero _ _)
  have h1 : env "c" ≠ 0 := left_ne_zero_of_mul h0.self_of_nhds
  have K := (Laws.complexWith E).pow
  refine ⟨h0.mono fun v hv => by
    have hv : ¬env "c" = 0 ∧ ¬v = 0 := by simpa using hv
    simp [DefinedF, evalF, hv.1, hv.2], ?_⟩
  refine ((Varies.moebius (a := 1) (b := 0) (c := 0) (d := env "c") (by simpa using h1)
    (h0.mono fun v hv => by simpa using hv)).comp (g := fun w => 1 + w ^ 2) (g' := fun w => 2 * w)
      (h0.mono fun v hv => ⟨by simpa using (hasDerivAt_pow 2 _).const_add (1 : ℂ),
        mul_ne_zero two_ne_zero (by
          simpa [and_comm] using hv)⟩)).congr fun v => ?_
  simp [evalF, K.pow_two, K.pow_neg_one]

theorem rule113_by_parts [CharZero 𝕜] (L : Laws I P) (ac : ArctanCalc I) :
    AntiderivSharedHoldsF I P "x" rule113.conditions rule113.body rule113.result rule113.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rule113 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c")
          (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rule113 with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rule113, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, Smooth, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.arctanDefined (env "c" * x) := by tauto
  have z0 : 1 + (env "c" * x) ^ 2 ≠ 0 := ac.ne _ l0
  obtain ⟨s0, o0⟩ := FnDeriv.arctan ac l0 rfl
  have e0 : 1 + (env "c" * x) ^ 2 = 1 + env "c" ^ 2 * x ^ 2 := by ring
  have g0 : 1 + env "c" ^ 2 * x ^ 2 ≠ 0 := fun h => z0 (e0.trans h)
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp; ring1)

theorem rule113_v2fractional_real : CRule.HoldsFX rule113.heads rule113 .real :=
  ⟨by simp [Supported, rule113.heads], fun E _ => rule113_by_parts (.realWith E)
    (ArctanCalc.realWith E)⟩

/-- Off the branch cut of the arctangent. -/
theorem rule113_v2fractional_complex : CRule.HoldsFX rule113.heads rule113 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule113.heads]) (fun _ _ => cutThin_arctan _)
    fun E _ => rule113_by_parts (.offLog E) (ArctanCalc.offLog E)

theorem rule114_by_parts [CharZero 𝕜] (L : Laws I P) (ac : ArctanCalc I) :
    AntiderivSharedHoldsF I P "x" rule114.conditions rule114.body rule114.result rule114.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow
      (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rule114 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var
          "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
    (T' := derivative% {rule114 with
      result := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rule114, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, Smooth, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.arctanDefined ((env "c" * x)⁻¹) := by tauto
  have z0 : 1 + (env "c" * x)⁻¹ ^ 2 ≠ 0 := ac.ne _ l0
  obtain ⟨s0, o0⟩ := FnDeriv.arctan ac l0 rfl
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have e0 : 1 + (env "c" * x)⁻¹ ^ 2 = (1 + env "c" ^ 2 * x ^ 2) * ((env "c" * x) ^ 2)⁻¹ := by
    field_simp
    ring
  have g0 : 1 + env "c" ^ 2 * x ^ 2 ≠ 0 := fun h => z0 (e0.trans (by rw [h]; ring))
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp; ring1)

theorem rule114_v2fractional_real : CRule.HoldsFX rule114.heads rule114 .real :=
  ⟨by simp [Supported, rule114.heads], fun E _ => rule114_by_parts (.realWith E)
    (ArctanCalc.realWith E)⟩

/-- Off the branch cut of the arctangent. -/
theorem rule114_v2fractional_complex : CRule.HoldsFX rule114.heads rule114 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule114.heads]) (fun _ _ => cutThin_arccot (by decide))
    fun E _ => rule114_by_parts (.offLog E) (ArctanCalc.offLog E)

theorem listRule154_by_parts [CharZero 𝕜] (L : Laws I P) (ac : ArctanCalc I) :
    AntiderivSharedHoldsF I P "x" listRule154.conditions listRule154.body listRule154.result listRule154.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {listRule154 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c")
          (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {listRule154 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [listRule154, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, Smooth, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.arctanDefined (env "c" * x) := by tauto
  have z0 : 1 + (env "c" * x) ^ 2 ≠ 0 := ac.ne _ l0
  obtain ⟨s0, o0⟩ := FnDeriv.arctan ac l0 rfl
  have e0 : 1 + (env "c" * x) ^ 2 = 1 + env "c" ^ 2 * x ^ 2 := by ring
  have g0 : 1 + env "c" ^ 2 * x ^ 2 ≠ 0 := fun h => z0 (e0.trans h)
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp; ring1)

theorem listRule154_v2fractional_real : CRule.HoldsFX listRule154.heads listRule154 .real :=
  ⟨by simp [Supported, listRule154.heads], fun E _ => listRule154_by_parts (.realWith E)
    (ArctanCalc.realWith E)⟩

/-- Off the branch cut of the arctangent. -/
theorem listRule154_v2fractional_complex : CRule.HoldsFX listRule154.heads listRule154 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, listRule154.heads]) (fun _ _ => cutThin_arctan _)
    fun E _ => listRule154_by_parts (.offLog E) (ArctanCalc.offLog E)

theorem listRule155_by_parts [CharZero 𝕜] (L : Laws I P) (ac : ArctanCalc I) :
    AntiderivSharedHoldsF I P "x" listRule155.conditions listRule155.body listRule155.result listRule155.integrals := by
  refine L.shared_reduction (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow
      (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {listRule155 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var
          "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
    (T' := derivative% {listRule155 with
      result := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [listRule155, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, Smooth, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.arctanDefined ((env "c" * x)⁻¹) := by tauto
  have z0 : 1 + (env "c" * x)⁻¹ ^ 2 ≠ 0 := ac.ne _ l0
  obtain ⟨s0, o0⟩ := FnDeriv.arctan ac l0 rfl
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have e0 : 1 + (env "c" * x)⁻¹ ^ 2 = (1 + env "c" ^ 2 * x ^ 2) * ((env "c" * x) ^ 2)⁻¹ := by
    field_simp
    ring
  have g0 : 1 + env "c" ^ 2 * x ^ 2 ≠ 0 := fun h => z0 (e0.trans (by rw [h]; ring))
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp; ring1)

theorem listRule155_v2fractional_real : CRule.HoldsFX listRule155.heads listRule155 .real :=
  ⟨by simp [Supported, listRule155.heads], fun E _ => listRule155_by_parts (.realWith E)
    (ArctanCalc.realWith E)⟩

/-- Off the branch cut of the arctangent. -/
theorem listRule155_v2fractional_complex : CRule.HoldsFX listRule155.heads listRule155 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, listRule155.heads]) (fun _ _ => cutThin_arccot (by decide))
    fun E _ => listRule155_by_parts (.offLog E) (ArctanCalc.offLog E)

end

end OSR.Rubi.S5_3_4
