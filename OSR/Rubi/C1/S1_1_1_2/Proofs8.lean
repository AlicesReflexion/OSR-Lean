module

public import OSR.HeadSemantics
public import OSR.Rubi.C1.S1_1_1_2.Stated5
public import OSR.Toolkit.CubeRootSubstitution
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Nonconstant

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.2: a cube root in the denominator -/

namespace OSR.Rubi.S1_1_1_2

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule35_subst [CharZero 𝕜] (L : PolyLaws I P) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env rule35.body)
    (hV : ∀ env, evalF I P env F = evalF I P env rule35.body)
    (hL : ∀ (env : String → 𝕜) (x : 𝕜), I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x) ≠ 0 →
      DefinedF I P (Function.update env "x" x) F → (I.lnDefined (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x))) ∧
        HasDerivAt I.ln (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x))⁻¹ (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x))) :
    AntiderivSubstHoldsF I P "x" rule35.conditions F rule35.result rule35.integrals rule35.substs := by
  refine L.toLaws.subst_two (by decide) fun env hc => ⟨-1 * 3 * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"])⁻¹, 3 * (2 * env "b")⁻¹, fun v => -1 * I.ln (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * v)) * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"])⁻¹,
    fun v => P.pow (env "c" + env "d" * v) (1 * 3⁻¹), fun v => by simp [val], fun x hF => ?_⟩
  have hl := fun h => hL env x h ((L.read _ _).2.2 hF)
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  replace hF := (L.read _ _).2.1 (hD _ ((L.read _ _).2.2 hF))
  simp only [rule35, L.pow.pow_neg_one, String.reduceBEq, Conds, CondVal, CondF, Doms, Dom, val, evalF, DefinedF,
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
  have hA : HasDerivAt (fun v => -1 * I.ln (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * v)) * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"])⁻¹)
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

theorem rule36_subst [CharZero 𝕜] (L : PolyLaws I P) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env rule36.body)
    (hV : ∀ env, evalF I P env F = evalF I P env rule36.body)
    (hL : ∀ (env : String → 𝕜) (x : 𝕜), I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x) ≠ 0 →
      DefinedF I P (Function.update env "x" x) F → (I.lnDefined (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x))) ∧
        HasDerivAt I.ln (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x))⁻¹ (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x))) :
    AntiderivSubstHoldsF I P "x" rule36.conditions F rule36.result rule36.integrals rule36.substs := by
  refine L.toLaws.subst_two (by decide) fun env hc => ⟨-1 * 3 * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"])⁻¹, 3 * (2 * env "b")⁻¹, fun v => I.ln (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * v)) * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"])⁻¹,
    fun v => P.pow (env "c" + env "d" * v) (1 * 3⁻¹), fun v => by simp [val], fun x hF => ?_⟩
  have hl := fun h => hL env x h ((L.read _ _).2.2 hF)
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  replace hF := (L.read _ _).2.1 (hD _ ((L.read _ _).2.2 hF))
  simp only [rule36, L.pow.pow_neg_one, String.reduceBEq, Conds, CondVal, CondF, Doms, Dom, val, evalF, DefinedF,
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
  have hA : HasDerivAt (fun v => I.ln (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * v)) * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"])⁻¹)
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

theorem rule37_subst [CharZero 𝕜] (L : PolyLaws I P) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env rule37.body)
    (hV : ∀ env, evalF I P env F = evalF I P env rule37.body)
    (hL : ∀ (env : String → 𝕜) (x : 𝕜), I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x) ≠ 0 →
      DefinedF I P (Function.update env "x" x) F → (I.lnDefined (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x))) ∧
        HasDerivAt I.ln (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x))⁻¹ (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x))) :
    AntiderivSubstHoldsF I P "x" rule37.conditions F rule37.result rule37.integrals rule37.substs := by
  refine L.toLaws.subst_two (by decide) fun env hc => ⟨-1 * 3 * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"] ^ 2)⁻¹, -1 * 3 * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"])⁻¹, fun v => -1 * I.ln (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * v)) * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"] ^ 2)⁻¹,
    fun v => P.pow (env "c" + env "d" * v) (1 * 3⁻¹), fun v => by simp [val], fun x hF => ?_⟩
  have hl := fun h => hL env x h ((L.read _ _).2.2 hF)
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  replace hF := (L.read _ _).2.1 (hD _ ((L.read _ _).2.2 hF))
  simp only [rule37, L.pow.pow_neg_one, String.reduceBEq, Conds, CondVal, CondF, Doms, Dom, val, evalF, DefinedF,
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
  have hA : HasDerivAt (fun v => -1 * I.ln (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * v)) * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"] ^ 2)⁻¹)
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

theorem rule38_subst [CharZero 𝕜] (L : PolyLaws I P) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env rule38.body)
    (hV : ∀ env, evalF I P env F = evalF I P env rule38.body)
    (hL : ∀ (env : String → 𝕜) (x : 𝕜), I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x) ≠ 0 →
      DefinedF I P (Function.update env "x" x) F → (I.lnDefined (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x))) ∧
        HasDerivAt I.ln (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x))⁻¹ (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x))) :
    AntiderivSubstHoldsF I P "x" rule38.conditions F rule38.result rule38.integrals rule38.substs := by
  refine L.toLaws.subst_two (by decide) fun env hc => ⟨3 * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"] ^ 2)⁻¹, 3 * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"])⁻¹, fun v => -1 * I.ln (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * v)) * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"] ^ 2)⁻¹,
    fun v => P.pow (env "c" + env "d" * v) (1 * 3⁻¹), fun v => by simp [val], fun x hF => ?_⟩
  have hl := fun h => hL env x h ((L.read _ _).2.2 hF)
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  replace hF := (L.read _ _).2.1 (hD _ ((L.read _ _).2.2 hF))
  simp only [rule38, L.pow.pow_neg_one, String.reduceBEq, Conds, CondVal, CondF, Doms, Dom, val, evalF, DefinedF,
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
  have hA : HasDerivAt (fun v => -1 * I.ln (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * v)) * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"] ^ 2)⁻¹)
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

theorem rule35_v2fractional_complex : CRule.HoldsFX rule35.heads rule35 .complex :=
  ⟨by simp [Supported, rule35.heads], fun E _ => ⟨by
    refine cutThin_of_varies fun env hc t _ e he => ?_
    obtain rfl := List.mem_singleton.1 he
    have hb : env "b" ≠ 0 := ne_of_condF hc "b" (by simp [rule35])
    have hk : (Interp.complex.withExt E).ext.fn "k" [env "a", env "b"] ≠ 0 := by
      have h := hc (.ne (.fn "k" (.args [.var "a", .var "b"])) (.int 0)) (by simp [rule35])
      simp only [CondF, DefinedF, evalF, evalArgsF, Int.cast_zero] at h
      tauto
    have hk' : (Interp.complex.withExt E).ext.fnDefined "k" [env "a", env "b"] := by
      have h := hc (.ne (.fn "k" (.args [.var "a", .var "b"])) (.int 0)) (by simp [rule35])
      simp only [CondF, DefinedF, DefinedArgsF, evalF, evalArgsF] at h
      tauto
    exact ⟨.of_forall fun v => by simpa [DefinedF, DefinedArgsF, evalF, evalArgsF, rule35] using hk', (((Varies.var t).const_mul hb).const_add (env "a")).const_mul hk⟩,
    rule35_subst (.complexWith E) (fun _ h => ((definedF_cutAway_complex _ _).1 h).1)
      (fun _ => evalF_cutAway _ _) fun env x _ hF => by
        have h := (((definedF_cutAway_complex _ _).1 hF).2 _ (List.mem_singleton_self _)).2
        simp only [evalF, evalArgsF, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self] at h
        exact ⟨Complex.slitPlane_ne_zero h, Complex.hasDerivAt_log h⟩⟩⟩

theorem rule36_v2fractional_complex : CRule.HoldsFX rule36.heads rule36 .complex :=
  ⟨by simp [Supported, rule36.heads], fun E _ => ⟨by
    refine cutThin_of_varies fun env hc t _ e he => ?_
    obtain rfl := List.mem_singleton.1 he
    have hb : env "b" ≠ 0 := ne_of_condF hc "b" (by simp [rule36])
    have hk : (Interp.complex.withExt E).ext.fn "k" [env "a", env "b"] ≠ 0 := by
      have h := hc (.ne (.fn "k" (.args [.var "a", .var "b"])) (.int 0)) (by simp [rule36])
      simp only [CondF, DefinedF, evalF, evalArgsF, Int.cast_zero] at h
      tauto
    have hk' : (Interp.complex.withExt E).ext.fnDefined "k" [env "a", env "b"] := by
      have h := hc (.ne (.fn "k" (.args [.var "a", .var "b"])) (.int 0)) (by simp [rule36])
      simp only [CondF, DefinedF, DefinedArgsF, evalF, evalArgsF] at h
      tauto
    exact ⟨.of_forall fun v => by simpa [DefinedF, DefinedArgsF, evalF, evalArgsF, rule36] using hk', (((Varies.var t).const_mul hb).const_add (env "a")).const_mul hk⟩,
    rule36_subst (.complexWith E) (fun _ h => ((definedF_cutAway_complex _ _).1 h).1)
      (fun _ => evalF_cutAway _ _) fun env x _ hF => by
        have h := (((definedF_cutAway_complex _ _).1 hF).2 _ (List.mem_singleton_self _)).2
        simp only [evalF, evalArgsF, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self] at h
        exact ⟨Complex.slitPlane_ne_zero h, Complex.hasDerivAt_log h⟩⟩⟩

theorem rule37_v2fractional_complex : CRule.HoldsFX rule37.heads rule37 .complex :=
  ⟨by simp [Supported, rule37.heads], fun E _ => ⟨by
    refine cutThin_of_varies fun env hc t _ e he => ?_
    obtain rfl := List.mem_singleton.1 he
    have hb : env "b" ≠ 0 := ne_of_condF hc "b" (by simp [rule37])
    have hk : (Interp.complex.withExt E).ext.fn "k" [env "a", env "b"] ≠ 0 := by
      have h := hc (.ne (.fn "k" (.args [.var "a", .var "b"])) (.int 0)) (by simp [rule37])
      simp only [CondF, DefinedF, evalF, evalArgsF, Int.cast_zero] at h
      tauto
    have hk' : (Interp.complex.withExt E).ext.fnDefined "k" [env "a", env "b"] := by
      have h := hc (.ne (.fn "k" (.args [.var "a", .var "b"])) (.int 0)) (by simp [rule37])
      simp only [CondF, DefinedF, DefinedArgsF, evalF, evalArgsF] at h
      tauto
    exact ⟨.of_forall fun v => by simpa [DefinedF, DefinedArgsF, evalF, evalArgsF, rule37] using hk', (((Varies.var t).const_mul hb).const_add (env "a")).const_mul hk⟩,
    rule37_subst (.complexWith E) (fun _ h => ((definedF_cutAway_complex _ _).1 h).1)
      (fun _ => evalF_cutAway _ _) fun env x _ hF => by
        have h := (((definedF_cutAway_complex _ _).1 hF).2 _ (List.mem_singleton_self _)).2
        simp only [evalF, evalArgsF, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self] at h
        exact ⟨Complex.slitPlane_ne_zero h, Complex.hasDerivAt_log h⟩⟩⟩

theorem rule38_v2fractional_complex : CRule.HoldsFX rule38.heads rule38 .complex :=
  ⟨by simp [Supported, rule38.heads], fun E _ => ⟨by
    refine cutThin_of_varies fun env hc t _ e he => ?_
    obtain rfl := List.mem_singleton.1 he
    have hb : env "b" ≠ 0 := ne_of_condF hc "b" (by simp [rule38])
    have hk : (Interp.complex.withExt E).ext.fn "k" [env "a", env "b"] ≠ 0 := by
      have h := hc (.ne (.fn "k" (.args [.var "a", .var "b"])) (.int 0)) (by simp [rule38])
      simp only [CondF, DefinedF, evalF, evalArgsF, Int.cast_zero] at h
      tauto
    have hk' : (Interp.complex.withExt E).ext.fnDefined "k" [env "a", env "b"] := by
      have h := hc (.ne (.fn "k" (.args [.var "a", .var "b"])) (.int 0)) (by simp [rule38])
      simp only [CondF, DefinedF, DefinedArgsF, evalF, evalArgsF] at h
      tauto
    exact ⟨.of_forall fun v => by simpa [DefinedF, DefinedArgsF, evalF, evalArgsF, rule38] using hk', (((Varies.var t).const_mul hb).const_add (env "a")).const_mul hk⟩,
    rule38_subst (.complexWith E) (fun _ h => ((definedF_cutAway_complex _ _).1 h).1)
      (fun _ => evalF_cutAway _ _) fun env x _ hF => by
        have h := (((definedF_cutAway_complex _ _).1 hF).2 _ (List.mem_singleton_self _)).2
        simp only [evalF, evalArgsF, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self] at h
        exact ⟨Complex.slitPlane_ne_zero h, Complex.hasDerivAt_log h⟩⟩⟩

end

end OSR.Rubi.S1_1_1_2
