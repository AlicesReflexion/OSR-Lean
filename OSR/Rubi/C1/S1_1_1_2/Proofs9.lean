module

public import OSR.HeadSemantics
public import OSR.Rubi.C1.S1_1_1_2.Stated5
public import OSR.Toolkit.CubeRootSubstitution
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Nonconstant

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.2: a cube root in the denominator, with `ln |u|` over ℝ -/

namespace OSR.Rubi.S1_1_1_2

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule35` with `ln |u|` for `ln u`: over ℝ, `k (a + b x)` is negative on one side of `-a/b`. -/
def rule35_corrected : CRule := {rule35 with
  id := rule35.id ++ "_corrected"
  result := match rule35.result with
    | .app2 .add (.app2 .add (.app2 .mul (.app2 .mul m (.app1 .ln u)) c) i₁) i₂ =>
      .app2 .add (.app2 .add (.app2 .mul (.app2 .mul m (.app1 .ln (.app1 .abs u))) c) i₁) i₂
    | e => e
  offCutComplex := [] }

/-- The heads `rule35_corrected` uses, with their registered meanings. -/
noncomputable def rule35_corrected.heads : List OSR.HeadSem := []

theorem rule35_corrected_subst [CharZero 𝕜] (L : PolyLaws I P) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env rule35.body)
    (hV : ∀ env, evalF I P env F = evalF I P env rule35.body)
    (hL : ∀ (env : String → 𝕜) (x : 𝕜), I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x) ≠ 0 →
      DefinedF I P (Function.update env "x" x) F → (I.fnDefined .abs (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x)) ∧ I.lnDefined (I.fn .abs (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x)))) ∧
        HasDerivAt (fun u => I.ln (I.fn .abs u)) (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x))⁻¹ (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x))) :
    AntiderivSubstHoldsF I P "x" rule35.conditions F rule35_corrected.result rule35.integrals rule35.substs := by
  refine L.toLaws.subst_two (by decide) fun env hc => ⟨-1 * 3 * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"])⁻¹, 3 * (2 * env "b")⁻¹, fun v => -1 * I.ln (I.fn .abs (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * v))) * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"])⁻¹,
    fun v => P.pow (env "c" + env "d" * v) (1 * 3⁻¹), fun v => by simp [val], fun x hF => ?_⟩
  have hl := fun h => hL env x h ((L.read _ _).2.2 hF)
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  replace hF := (L.read _ _).2.1 (hD _ ((L.read _ _).2.2 hF))
  simp only [rule35_corrected, rule35, L.pow.pow_neg_one, String.reduceBEq, Conds, CondVal, CondF, Doms, Dom, val, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, substEnvF, substAtF, List.lookup,
    List.mem_cons, List.not_mem_nil, or_false, or_true, true_or, beq_self_eq_true] at hc hF ⊢
  obtain ⟨⟨kr, hR0⟩, ⟨-, -, hR⟩, ⟨kk, hK0⟩, hb, hd⟩ := hc
  obtain ⟨hu', hw⟩ := hF
  have w0 := left_ne_zero_of_mul hw
  have hu : P.powDefined (env "c" + env "d" * x) (1 * 3⁻¹) := of_thirds (.inl rfl) hu'
  obtain ⟨e, u0, hy⟩ := L.cube_root hu
  obtain ⟨hl1, hl2⟩ := hl (mul_ne_zero hK0 w0)
  have h1 : HasDerivAt (fun v => I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * v)) (I.ext.fn "k" [env "a", env "b"] * env "b") x := by
    simpa using (((hasDerivAt_id x).const_mul (env "b")).const_add (env "a")).const_mul (I.ext.fn "k" [env "a", env "b"])
  have hA : HasDerivAt (fun v => -1 * I.ln (I.fn .abs (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * v))) * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"])⁻¹)
      (-1 * ((I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x))⁻¹ * (I.ext.fn "k" [env "a", env "b"] * env "b")) * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"])⁻¹) x :=
    ((hl2.comp x h1).const_mul (-1)).mul_const _
  generalize P.pow (env "c" + env "d" * x) (1 * 3⁻¹) = y at *
  generalize I.ext.fn "r" [env "b", env "c", env "a", env "d"] = R at *
  have h : env "b" * (y ^ 3 - R ^ 3) = env "d" * (env "a" + env "b" * x) := by
    rw [e]
    field_simp at hR
    linear_combination -hR
  obtain ⟨f1, f2⟩ := cube_factors hd w0 h
  have hH : ∀ᶠ y in 𝓝 y, R + -1 * y ≠ 0 ∧ R ^ 2 + R * y + y ^ 2 ≠ 0 :=
    (ContinuousAt.eventually_ne (g := fun y => R + -1 * y) (by fun_prop) f1).and
      (ContinuousAt.eventually_ne (g := fun y => R ^ 2 + R * y + y ^ 2) (by fun_prop) f2)
  have n1 : ¬2 * env "b" * R = 0 := mul_ne_zero (mul_ne_zero two_ne_zero hb) hR0
  have n2 : ¬2 * env "b" = 0 := mul_ne_zero two_ne_zero hb
  refine ⟨_, _, by tauto, hy, hH.mono fun u hu => by tauto, hA, ?_, by tauto⟩
  exact cube_fractions_one hb hd hR0 hK0 w0 u0 h

theorem rule35_corrected_v2fractional_real :
    CRule.HoldsFX rule35_corrected.heads rule35_corrected .real :=
  ⟨by simp [Supported, rule35_corrected.heads], fun E _ =>
    rule35_corrected_subst (.realWith E) (fun _ h => h) (fun _ => rfl) fun env x h _ =>
      ⟨⟨trivial, abs_pos.2 h⟩, (Real.hasDerivAt_log h).congr_of_eventuallyEq (.of_forall fun u => Real.log_abs u)⟩⟩

/-- `rule36` with `ln |u|` for `ln u`: over ℝ, `k (a + b x)` is negative on one side of `-a/b`. -/
def rule36_corrected : CRule := {rule36 with
  id := rule36.id ++ "_corrected"
  result := match rule36.result with
    | .app2 .add (.app2 .add (.app2 .mul (.app1 .ln u) c) i₁) i₂ =>
      .app2 .add (.app2 .add (.app2 .mul (.app1 .ln (.app1 .abs u)) c) i₁) i₂
    | e => e
  offCutComplex := [] }

/-- The heads `rule36_corrected` uses, with their registered meanings. -/
noncomputable def rule36_corrected.heads : List OSR.HeadSem := []

theorem rule36_corrected_subst [CharZero 𝕜] (L : PolyLaws I P) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env rule36.body)
    (hV : ∀ env, evalF I P env F = evalF I P env rule36.body)
    (hL : ∀ (env : String → 𝕜) (x : 𝕜), I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x) ≠ 0 →
      DefinedF I P (Function.update env "x" x) F → (I.fnDefined .abs (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x)) ∧ I.lnDefined (I.fn .abs (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x)))) ∧
        HasDerivAt (fun u => I.ln (I.fn .abs u)) (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x))⁻¹ (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x))) :
    AntiderivSubstHoldsF I P "x" rule36.conditions F rule36_corrected.result rule36.integrals rule36.substs := by
  refine L.toLaws.subst_two (by decide) fun env hc => ⟨-1 * 3 * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"])⁻¹, 3 * (2 * env "b")⁻¹, fun v => I.ln (I.fn .abs (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * v))) * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"])⁻¹,
    fun v => P.pow (env "c" + env "d" * v) (1 * 3⁻¹), fun v => by simp [val], fun x hF => ?_⟩
  have hl := fun h => hL env x h ((L.read _ _).2.2 hF)
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  replace hF := (L.read _ _).2.1 (hD _ ((L.read _ _).2.2 hF))
  simp only [rule36_corrected, rule36, L.pow.pow_neg_one, String.reduceBEq, Conds, CondVal, CondF, Doms, Dom, val, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, substEnvF, substAtF, List.lookup,
    List.mem_cons, List.not_mem_nil, or_false, or_true, true_or, beq_self_eq_true] at hc hF ⊢
  obtain ⟨⟨kr, hR0⟩, ⟨-, -, hR⟩, ⟨kk, hK0⟩, hb, hd⟩ := hc
  obtain ⟨hu', hw⟩ := hF
  have w0 := left_ne_zero_of_mul hw
  have hu : P.powDefined (env "c" + env "d" * x) (1 * 3⁻¹) := of_thirds (.inl rfl) hu'
  obtain ⟨e, u0, hy⟩ := L.cube_root hu
  obtain ⟨hl1, hl2⟩ := hl (mul_ne_zero hK0 w0)
  have h1 : HasDerivAt (fun v => I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * v)) (I.ext.fn "k" [env "a", env "b"] * env "b") x := by
    simpa using (((hasDerivAt_id x).const_mul (env "b")).const_add (env "a")).const_mul (I.ext.fn "k" [env "a", env "b"])
  have hA : HasDerivAt (fun v => I.ln (I.fn .abs (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * v))) * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"])⁻¹)
      (((I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x))⁻¹ * (I.ext.fn "k" [env "a", env "b"] * env "b")) * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"])⁻¹) x :=
    (hl2.comp x h1).mul_const _
  generalize P.pow (env "c" + env "d" * x) (1 * 3⁻¹) = y at *
  generalize I.ext.fn "r" [env "b", env "c", env "a", env "d"] = R at *
  have h : env "b" * (y ^ 3 - (-R) ^ 3) = env "d" * (env "a" + env "b" * x) := by
    rw [e]
    field_simp at hR
    linear_combination hR
  obtain ⟨f1, f2⟩ := cube_factors hd w0 h
  replace f1 : R + y ≠ 0 := fun h => f1 (by linear_combination -h)
  replace f2 : R ^ 2 + -1 * R * y + y ^ 2 ≠ 0 := fun h => f2 (by linear_combination h)
  have hH : ∀ᶠ y in 𝓝 y, R + y ≠ 0 ∧ R ^ 2 + -1 * R * y + y ^ 2 ≠ 0 :=
    (ContinuousAt.eventually_ne (g := fun y => R + y) (by fun_prop) f1).and
      (ContinuousAt.eventually_ne (g := fun y => R ^ 2 + -1 * R * y + y ^ 2) (by fun_prop) f2)
  have n1 : ¬2 * env "b" * R = 0 := mul_ne_zero (mul_ne_zero two_ne_zero hb) hR0
  have n2 : ¬2 * env "b" = 0 := mul_ne_zero two_ne_zero hb
  refine ⟨_, _, by tauto, hy, hH.mono fun u hu => by tauto, hA, ?_, by tauto⟩
  refine (cube_fractions_one hb hd (neg_ne_zero.2 hR0) hK0 w0 u0 h).trans ?_
  rw [show -R + -1 * y = -(R + y) by ring, show (-R) ^ 2 + -R * y + y ^ 2 = R ^ 2 + -1 * R * y + y ^ 2 by ring,
    inv_neg]
  ring

theorem rule36_corrected_v2fractional_real :
    CRule.HoldsFX rule36_corrected.heads rule36_corrected .real :=
  ⟨by simp [Supported, rule36_corrected.heads], fun E _ =>
    rule36_corrected_subst (.realWith E) (fun _ h => h) (fun _ => rfl) fun env x h _ =>
      ⟨⟨trivial, abs_pos.2 h⟩, (Real.hasDerivAt_log h).congr_of_eventuallyEq (.of_forall fun u => Real.log_abs u)⟩⟩

/-- `rule37` with `ln |u|` for `ln u`: over ℝ, `k (a + b x)` is negative on one side of `-a/b`. -/
def rule37_corrected : CRule := {rule37 with
  id := rule37.id ++ "_corrected"
  result := match rule37.result with
    | .app2 .add (.app2 .add (.app2 .mul (.app2 .mul m (.app1 .ln u)) c) i₁) i₂ =>
      .app2 .add (.app2 .add (.app2 .mul (.app2 .mul m (.app1 .ln (.app1 .abs u))) c) i₁) i₂
    | e => e
  offCutComplex := [] }

/-- The heads `rule37_corrected` uses, with their registered meanings. -/
noncomputable def rule37_corrected.heads : List OSR.HeadSem := []

theorem rule37_corrected_subst [CharZero 𝕜] (L : PolyLaws I P) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env rule37.body)
    (hV : ∀ env, evalF I P env F = evalF I P env rule37.body)
    (hL : ∀ (env : String → 𝕜) (x : 𝕜), I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x) ≠ 0 →
      DefinedF I P (Function.update env "x" x) F → (I.fnDefined .abs (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x)) ∧ I.lnDefined (I.fn .abs (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x)))) ∧
        HasDerivAt (fun u => I.ln (I.fn .abs u)) (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x))⁻¹ (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x))) :
    AntiderivSubstHoldsF I P "x" rule37.conditions F rule37_corrected.result rule37.integrals rule37.substs := by
  refine L.toLaws.subst_two (by decide) fun env hc => ⟨-1 * 3 * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"] ^ 2)⁻¹, -1 * 3 * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"])⁻¹, fun v => -1 * I.ln (I.fn .abs (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * v))) * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"] ^ 2)⁻¹,
    fun v => P.pow (env "c" + env "d" * v) (1 * 3⁻¹), fun v => by simp [val], fun x hF => ?_⟩
  have hl := fun h => hL env x h ((L.read _ _).2.2 hF)
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  replace hF := (L.read _ _).2.1 (hD _ ((L.read _ _).2.2 hF))
  simp only [rule37_corrected, rule37, L.pow.pow_neg_one, String.reduceBEq, Conds, CondVal, CondF, Doms, Dom, val, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, substEnvF, substAtF, List.lookup,
    List.mem_cons, List.not_mem_nil, or_false, or_true, true_or, beq_self_eq_true] at hc hF ⊢
  obtain ⟨⟨kr, hR0⟩, ⟨-, -, hR⟩, ⟨kk, hK0⟩, hb, hd⟩ := hc
  obtain ⟨hu', hw⟩ := hF
  have w0 := left_ne_zero_of_mul hw
  have hu2 : P.powDefined (env "c" + env "d" * x) (2 * 3⁻¹) := of_thirds (.inr rfl) hu'
  obtain ⟨hu, e2⟩ := L.cube_root_sq hu2
  rw [e2]
  obtain ⟨e, u0, hy⟩ := L.cube_root hu
  obtain ⟨hl1, hl2⟩ := hl (mul_ne_zero hK0 w0)
  have h1 : HasDerivAt (fun v => I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * v)) (I.ext.fn "k" [env "a", env "b"] * env "b") x := by
    simpa using (((hasDerivAt_id x).const_mul (env "b")).const_add (env "a")).const_mul (I.ext.fn "k" [env "a", env "b"])
  have hA : HasDerivAt (fun v => -1 * I.ln (I.fn .abs (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * v))) * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"] ^ 2)⁻¹)
      (-1 * ((I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x))⁻¹ * (I.ext.fn "k" [env "a", env "b"] * env "b")) * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"] ^ 2)⁻¹) x :=
    ((hl2.comp x h1).const_mul (-1)).mul_const _
  generalize P.pow (env "c" + env "d" * x) (1 * 3⁻¹) = y at *
  generalize I.ext.fn "r" [env "b", env "c", env "a", env "d"] = R at *
  have h : env "b" * (y ^ 3 - R ^ 3) = env "d" * (env "a" + env "b" * x) := by
    rw [e]
    field_simp at hR
    linear_combination -hR
  obtain ⟨f1, f2⟩ := cube_factors hd w0 h
  have hH : ∀ᶠ y in 𝓝 y, R + -1 * y ≠ 0 ∧ R ^ 2 + R * y + y ^ 2 ≠ 0 :=
    (ContinuousAt.eventually_ne (g := fun y => R + -1 * y) (by fun_prop) f1).and
      (ContinuousAt.eventually_ne (g := fun y => R ^ 2 + R * y + y ^ 2) (by fun_prop) f2)
  have n1 : ¬2 * env "b" * R ^ 2 = 0 := mul_ne_zero (mul_ne_zero two_ne_zero hb) (pow_ne_zero 2 hR0)
  have n2 : ¬2 * env "b" * R = 0 := mul_ne_zero (mul_ne_zero two_ne_zero hb) hR0
  refine ⟨_, _, by tauto, hy, hH.mono fun u hu => by tauto, hA, ?_, by tauto⟩
  exact cube_fractions_two hb hd hR0 hK0 w0 u0 h

theorem rule37_corrected_v2fractional_real :
    CRule.HoldsFX rule37_corrected.heads rule37_corrected .real :=
  ⟨by simp [Supported, rule37_corrected.heads], fun E _ =>
    rule37_corrected_subst (.realWith E) (fun _ h => h) (fun _ => rfl) fun env x h _ =>
      ⟨⟨trivial, abs_pos.2 h⟩, (Real.hasDerivAt_log h).congr_of_eventuallyEq (.of_forall fun u => Real.log_abs u)⟩⟩

/-- `rule38` with `ln |u|` for `ln u`: over ℝ, `k (a + b x)` is negative on one side of `-a/b`. -/
def rule38_corrected : CRule := {rule38 with
  id := rule38.id ++ "_corrected"
  result := match rule38.result with
    | .app2 .add (.app2 .add (.app2 .mul (.app2 .mul m (.app1 .ln u)) c) i₁) i₂ =>
      .app2 .add (.app2 .add (.app2 .mul (.app2 .mul m (.app1 .ln (.app1 .abs u))) c) i₁) i₂
    | e => e
  offCutComplex := [] }

/-- The heads `rule38_corrected` uses, with their registered meanings. -/
noncomputable def rule38_corrected.heads : List OSR.HeadSem := []

theorem rule38_corrected_subst [CharZero 𝕜] (L : PolyLaws I P) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env rule38.body)
    (hV : ∀ env, evalF I P env F = evalF I P env rule38.body)
    (hL : ∀ (env : String → 𝕜) (x : 𝕜), I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x) ≠ 0 →
      DefinedF I P (Function.update env "x" x) F → (I.fnDefined .abs (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x)) ∧ I.lnDefined (I.fn .abs (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x)))) ∧
        HasDerivAt (fun u => I.ln (I.fn .abs u)) (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x))⁻¹ (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x))) :
    AntiderivSubstHoldsF I P "x" rule38.conditions F rule38_corrected.result rule38.integrals rule38.substs := by
  refine L.toLaws.subst_two (by decide) fun env hc => ⟨3 * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"] ^ 2)⁻¹, 3 * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"])⁻¹, fun v => -1 * I.ln (I.fn .abs (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * v))) * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"] ^ 2)⁻¹,
    fun v => P.pow (env "c" + env "d" * v) (1 * 3⁻¹), fun v => by simp [val], fun x hF => ?_⟩
  have hl := fun h => hL env x h ((L.read _ _).2.2 hF)
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  replace hF := (L.read _ _).2.1 (hD _ ((L.read _ _).2.2 hF))
  simp only [rule38_corrected, rule38, L.pow.pow_neg_one, String.reduceBEq, Conds, CondVal, CondF, Doms, Dom, val, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, substEnvF, substAtF, List.lookup,
    List.mem_cons, List.not_mem_nil, or_false, or_true, true_or, beq_self_eq_true] at hc hF ⊢
  obtain ⟨⟨kr, hR0⟩, ⟨-, -, hR⟩, ⟨kk, hK0⟩, hb, hd⟩ := hc
  obtain ⟨hu', hw⟩ := hF
  have w0 := left_ne_zero_of_mul hw
  have hu2 : P.powDefined (env "c" + env "d" * x) (2 * 3⁻¹) := of_thirds (.inr rfl) hu'
  obtain ⟨hu, e2⟩ := L.cube_root_sq hu2
  rw [e2]
  obtain ⟨e, u0, hy⟩ := L.cube_root hu
  obtain ⟨hl1, hl2⟩ := hl (mul_ne_zero hK0 w0)
  have h1 : HasDerivAt (fun v => I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * v)) (I.ext.fn "k" [env "a", env "b"] * env "b") x := by
    simpa using (((hasDerivAt_id x).const_mul (env "b")).const_add (env "a")).const_mul (I.ext.fn "k" [env "a", env "b"])
  have hA : HasDerivAt (fun v => -1 * I.ln (I.fn .abs (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * v))) * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"] ^ 2)⁻¹)
      (-1 * ((I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x))⁻¹ * (I.ext.fn "k" [env "a", env "b"] * env "b")) * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"] ^ 2)⁻¹) x :=
    ((hl2.comp x h1).const_mul (-1)).mul_const _
  generalize P.pow (env "c" + env "d" * x) (1 * 3⁻¹) = y at *
  generalize I.ext.fn "r" [env "b", env "c", env "a", env "d"] = R at *
  have h : env "b" * (y ^ 3 - (-R) ^ 3) = env "d" * (env "a" + env "b" * x) := by
    rw [e]
    field_simp at hR
    linear_combination hR
  obtain ⟨f1, f2⟩ := cube_factors hd w0 h
  replace f1 : R + y ≠ 0 := fun h => f1 (by linear_combination -h)
  replace f2 : R ^ 2 + -1 * R * y + y ^ 2 ≠ 0 := fun h => f2 (by linear_combination h)
  have hH : ∀ᶠ y in 𝓝 y, R + y ≠ 0 ∧ R ^ 2 + -1 * R * y + y ^ 2 ≠ 0 :=
    (ContinuousAt.eventually_ne (g := fun y => R + y) (by fun_prop) f1).and
      (ContinuousAt.eventually_ne (g := fun y => R ^ 2 + -1 * R * y + y ^ 2) (by fun_prop) f2)
  have n1 : ¬2 * env "b" * R ^ 2 = 0 := mul_ne_zero (mul_ne_zero two_ne_zero hb) (pow_ne_zero 2 hR0)
  have n2 : ¬2 * env "b" * R = 0 := mul_ne_zero (mul_ne_zero two_ne_zero hb) hR0
  refine ⟨_, _, by tauto, hy, hH.mono fun u hu => by tauto, hA, ?_, by tauto⟩
  refine (cube_fractions_two hb hd (neg_ne_zero.2 hR0) hK0 w0 u0 h).trans ?_
  rw [show -R + -1 * y = -(R + y) by ring, show (-R) ^ 2 + -R * y + y ^ 2 = R ^ 2 + -1 * R * y + y ^ 2 by ring,
    inv_neg]
  ring

theorem rule38_corrected_v2fractional_real :
    CRule.HoldsFX rule38_corrected.heads rule38_corrected .real :=
  ⟨by simp [Supported, rule38_corrected.heads], fun E _ =>
    rule38_corrected_subst (.realWith E) (fun _ h => h) (fun _ => rfl) fun env x h _ =>
      ⟨⟨trivial, abs_pos.2 h⟩, (Real.hasDerivAt_log h).congr_of_eventuallyEq (.of_forall fun u => Real.log_abs u)⟩⟩

end

end OSR.Rubi.S1_1_1_2
