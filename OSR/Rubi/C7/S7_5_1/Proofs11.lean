module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_5_1.Stated
public import OSR.Rubi.C7.S7_5_1.Stated2
public import OSR.Toolkit.InverseHyperbolicSecantParts
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SharedTwoIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 7.5.1: integration by parts of `arccosh(1/(c x))` -/

namespace OSR.Rubi.S7_5_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule1_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc' : CoshCalc I) (R : ReciprocalRoots I) (S : RootConjugate I) :
    AntiderivRecHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule1] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨h, hW, hφ, -⟩ := hc'.arcsech_mul ic R S (hF.mono fun v hv => (by tauto : env "c" * v ≠ 0 ∧ I.fnDefined .arccosh (env "c" * v)⁻¹))
  have u0 : env "c" * t ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have hf : I.fnDefined .arccosh (env "c" * t)⁻¹ := by tauto
  have k1 := h.minus.1
  have k2 := h.plus.1
  have k3 := h.inv.1
  have k4 := h.plus.2
  have k5 := h.sq.1
  have k6 := h.root_sq
  have k7 := h.prod_ne
  have k8 := h.one
  have e1 : 1 + -1 * env "c" * t = 1 + -(env "c" * t) := by ring
  have e2 : 1 + -1 * env "c" ^ 2 * t ^ 2 = 1 + -(env "c" * t) ^ 2 := by ring
  have hA := (hasDerivAt_id' t).fun_mul hW
  simp only [one_mul, e2, k6] at hφ ⊢
  refine ⟨fun v => v * I.fn .arccosh (env "c" * v)⁻¹, fun v => (I.root (1 + env "c" * v) 2 * I.root (1 + env "c" * v)⁻¹ 2), _, fun v z => ?_, hA, hφ, ?_, ?_, ?_⟩
  · beta_reduce
    ring
  rotate_right
  · clear hA hW hφ
    beta_reduce
    simp only [k8]
    generalize I.root (1 + -(env "c" * t)) 2 * I.root (1 + env "c" * t) 2 = s at *
    generalize I.fn .arccosh (env "c" * t)⁻¹ = Y
    field_simp
    try ring
  all_goals
    repeat' apply And.intro
    all_goals first | assumption | tauto

theorem rule1_v2fractional_real : CRule.HoldsFX rule1.heads rule1 .real :=
  ⟨by simp [Supported, rule1.heads], fun E _ => rule1_by_parts (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E) (.real E) (.real E)⟩

theorem rule1_v2fractional_complex : CRule.HoldsFX rule1.heads rule1 .complex :=
  ⟨by simp [Supported, rule1.heads], fun E _ => rule1_by_parts (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E) (.complex E) (.complex E)⟩

theorem rule7_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc' : CoshCalc I) (R : ReciprocalRoots I) (S : RootConjugate I) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body rule7.result rule7.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule7] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨h, hW, hφ, -⟩ := hc'.arcsech_mul ic R S (hF.mono fun v hv => (by tauto : env "c" * v ≠ 0 ∧ I.fnDefined .arccosh (env "c" * v)⁻¹))
  have u0 : env "c" * t ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have hf : I.fnDefined .arccosh (env "c" * t)⁻¹ := by tauto
  have k1 := h.minus.1
  have k2 := h.plus.1
  have k3 := h.inv.1
  have k4 := h.plus.2
  have k5 := h.sq.1
  have k6 := h.root_sq
  have k7 := h.prod_ne
  have k8 := h.one
  have e1 : 1 + -1 * env "c" * t = 1 + -(env "c" * t) := by ring
  have e2 : 1 + -1 * env "c" ^ 2 * t ^ 2 = 1 + -(env "c" * t) ^ 2 := by ring
  have m1 : env "m" + 1 ≠ 0 := fun h => hc (by linear_combination h)
  have hU : P.powDefined (env "d" * t) (env "m") := by tauto
  have d0 : env "d" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hU)
  obtain ⟨d1, q1⟩ := L.pow_succ_exponent hU
  have q0 : ¬env "d" * (env "m" + 1) = 0 := mul_ne_zero d0 m1
  have dU : HasDerivAt (fun v => env "d" * v) (env "d") t := by simpa using (hasDerivAt_id' t).const_mul (env "d")
  have hA := ((L.deriv_pow dU (.inr d1)).fun_mul ((hW.const_mul (env "b")).const_add (env "a"))).mul_const (env "d" * (env "m" + 1))⁻¹
  simp only [one_mul, e1] at hφ ⊢
  refine ⟨fun v => P.pow (env "d" * v) (env "m" + 1) * (env "a" + env "b" * I.fn .arccosh (env "c" * v)⁻¹) * (env "d" * (env "m" + 1))⁻¹, fun v => env "b" * (env "m" + 1)⁻¹ * (I.root (1 + env "c" * v) 2 * I.root (1 + env "c" * v)⁻¹ 2), _, fun v z => ?_, hA, (hφ.const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_⟩
  · beta_reduce
    ring
  rotate_right
  · clear hA hW hφ
    beta_reduce
    simp only [k8]
    rw [show env "m" + 1 + -1 = env "m" by ring, q1]
    generalize P.pow (env "d" * t) (env "m") = X
    generalize I.root (1 + -(env "c" * t)) 2 * I.root (1 + env "c" * t) 2 = s at *
    generalize I.fn .arccosh (env "c" * t)⁻¹ = Y
    field_simp
    try ring
  all_goals
    repeat' apply And.intro
    all_goals first | assumption | tauto

theorem rule7_v2fractional_real : CRule.HoldsFX rule7.heads rule7 .real :=
  ⟨by simp [Supported, rule7.heads], fun E _ => rule7_by_parts (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E) (.real E) (.real E)⟩

theorem rule7_v2fractional_complex : CRule.HoldsFX rule7.heads rule7 .complex :=
  ⟨by simp [Supported, rule7.heads], fun E _ => rule7_by_parts (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E) (.complex E) (.complex E)⟩

theorem rule12_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc' : CoshCalc I) (R : ReciprocalRoots I) (S : RootConjugate I) :
    AntiderivRecHoldsF I P "x" rule12.conditions rule12.body rule12.result rule12.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule12] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨h, hW, hφ, -⟩ := hc'.arcsech_mul ic R S (hF.mono fun v hv => (by tauto : env "c" * v ≠ 0 ∧ I.fnDefined .arccosh (env "c" * v)⁻¹))
  have u0 : env "c" * t ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have hf : I.fnDefined .arccosh (env "c" * t)⁻¹ := by tauto
  have k1 := h.minus.1
  have k2 := h.plus.1
  have k3 := h.inv.1
  have k4 := h.plus.2
  have k5 := h.sq.1
  have k6 := h.root_sq
  have k7 := h.prod_ne
  have k8 := h.one
  have e1 : 1 + -1 * env "c" * t = 1 + -(env "c" * t) := by ring
  have e2 : 1 + -1 * env "c" ^ 2 * t ^ 2 = 1 + -(env "c" * t) ^ 2 := by ring
  obtain ⟨m1, e0⟩ := hc
  replace m1 : env "m" + 1 ≠ 0 := m1
  have hU : P.powDefined (env "d" + env "e" * t) (env "m") := by tauto
  obtain ⟨d1, q1⟩ := L.pow_succ_exponent hU
  have q0 : ¬env "e" * (env "m" + 1) = 0 := mul_ne_zero e0 m1
  have q2 : ¬t * (I.root (1 + -(env "c" * t)) 2 * I.root (1 + env "c" * t) 2) = 0 := mul_ne_zero t0 k7
  have dU : HasDerivAt (fun v => env "d" + env "e" * v) (env "e") t := by simpa using ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
  have hA := ((L.deriv_pow dU (.inr d1)).fun_mul ((hW.const_mul (env "b")).const_add (env "a"))).mul_const (env "e" * (env "m" + 1))⁻¹
  simp only [one_mul, e2, k6] at hφ ⊢
  refine ⟨fun v => P.pow (env "d" + env "e" * v) (env "m" + 1) * (env "a" + env "b" * I.fn .arccosh (env "c" * v)⁻¹) * (env "e" * (env "m" + 1))⁻¹, fun v => env "b" * (env "e" * (env "m" + 1))⁻¹ * (I.root (1 + env "c" * v) 2 * I.root (1 + env "c" * v)⁻¹ 2), _, fun v z => ?_, hA, (hφ.const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_⟩
  · beta_reduce
    ring
  rotate_right
  · clear hA hW hφ
    beta_reduce
    simp only [k8]
    rw [show env "m" + 1 + -1 = env "m" by ring, q1]
    generalize P.pow (env "d" + env "e" * t) (env "m") = X
    generalize env "d" + env "e" * t = Z
    generalize I.root (1 + -(env "c" * t)) 2 * I.root (1 + env "c" * t) 2 = s at *
    generalize I.fn .arccosh (env "c" * t)⁻¹ = Y
    field_simp
    try ring
  all_goals
    repeat' apply And.intro
    all_goals first | assumption | tauto

theorem rule12_v2fractional_real : CRule.HoldsFX rule12.heads rule12 .real :=
  ⟨by simp [Supported, rule12.heads], fun E _ => rule12_by_parts (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E) (.real E) (.real E)⟩

theorem rule12_v2fractional_complex : CRule.HoldsFX rule12.heads rule12 .complex :=
  ⟨by simp [Supported, rule12.heads], fun E _ => rule12_by_parts (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E) (.complex E) (.complex E)⟩

theorem rule23_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc' : CoshCalc I) (R : ReciprocalRoots I) (S : RootConjugate I) :
    AntiderivRecHoldsF I P "x" rule23.conditions rule23.body rule23.result rule23.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule23] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨h, hW, hφ, -⟩ := hc'.arcsech_mul ic R S (hF.mono fun v hv => (by tauto : env "c" * v ≠ 0 ∧ I.fnDefined .arccosh (env "c" * v)⁻¹))
  have u0 : env "c" * t ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have hf : I.fnDefined .arccosh (env "c" * t)⁻¹ := by tauto
  have k1 := h.minus.1
  have k2 := h.plus.1
  have k3 := h.inv.1
  have k4 := h.plus.2
  have k5 := h.sq.1
  have k6 := h.root_sq
  have k7 := h.prod_ne
  have k8 := h.one
  have e1 : 1 + -1 * env "c" * t = 1 + -(env "c" * t) := by ring
  have e2 : 1 + -1 * env "c" ^ 2 * t ^ 2 = 1 + -(env "c" * t) ^ 2 := by ring
  obtain ⟨m1, e0⟩ := hc
  replace m1 : env "p" + 1 ≠ 0 := m1
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  obtain ⟨d1, q1⟩ := L.pow_succ_exponent hU
  have q0 : ¬2 * env "e" * (env "p" + 1) = 0 := mul_ne_zero (mul_ne_zero two_ne_zero e0) m1
  have q2 : ¬t * I.root (1 + -(env "c" * t)) 2 * I.root (1 + env "c" * t) 2 = 0 := by rw [mul_assoc]; exact mul_ne_zero t0 k7
  have dU : HasDerivAt (fun v => env "d" + env "e" * v ^ 2) (2 * env "e" * t) t :=
    (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d")).congr_deriv (by simp; ring)
  have hA := ((L.deriv_pow dU (.inr d1)).fun_mul ((hW.const_mul (env "b")).const_add (env "a"))).mul_const (2 * env "e" * (env "p" + 1))⁻¹
  simp only [one_mul, e1] at hφ ⊢
  refine ⟨fun v => P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * (env "a" + env "b" * I.fn .arccosh (env "c" * v)⁻¹) * (2 * env "e" * (env "p" + 1))⁻¹, fun v => env "b" * (2 * env "e" * (env "p" + 1))⁻¹ * (I.root (1 + env "c" * v) 2 * I.root (1 + env "c" * v)⁻¹ 2), _, fun v z => ?_, hA, (hφ.const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_⟩
  · beta_reduce
    ring
  rotate_right
  · clear hA hW hφ
    beta_reduce
    simp only [k8]
    rw [show env "p" + 1 + -1 = env "p" by ring, q1, mul_assoc t]
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X
    generalize env "d" + env "e" * t ^ 2 = Z
    generalize I.root (1 + -(env "c" * t)) 2 * I.root (1 + env "c" * t) 2 = s at *
    generalize I.fn .arccosh (env "c" * t)⁻¹ = Y
    field_simp
    try ring
  all_goals
    repeat' apply And.intro
    all_goals first | assumption | tauto

theorem rule23_v2fractional_real : CRule.HoldsFX rule23.heads rule23 .real :=
  ⟨by simp [Supported, rule23.heads], fun E _ => rule23_by_parts (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E) (.real E) (.real E)⟩

theorem rule23_v2fractional_complex : CRule.HoldsFX rule23.heads rule23 .complex :=
  ⟨by simp [Supported, rule23.heads], fun E _ => rule23_by_parts (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E) (.complex E) (.complex E)⟩

theorem rule15_by_parts [CharZero 𝕜] (L : Laws I P) (hc : CoshCalc I) (R : ReciprocalRoots I) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env rule15.body)
    (hV : ∀ env, evalF I P env F = evalF I P env rule15.body) :
    AntiderivSharedHoldsF I P "x" rule15.conditions F rule15.result rule15.integrals := by
  refine L.shared_factor (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow
      (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rule15 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (C := (.app2 .mul (.app2 .mul (.var "b") (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var
        "c") (.var "x"))) (.int 2))) (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1)
        (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))) (.int 2))))
    (C' := derivative% {rule15 with
      result := (.app2 .mul (.app2 .mul (.var "b") (.app2 .root (.app2 .add (.int 1) (.app2 .mul
          (.var "c") (.var "x"))) (.int 2))) (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .add
          (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))) (.int 2)))
      integrals := []})
    (.inl rfl) rfl (by decide +kernel) (by decide) 1 (.inl ⟨rfl, rfl⟩) fun env hb x hF hN y z hz => ?_
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  replace hF := (L.read _ _).2.1 (hD _ ((L.read _ _).2.2 hF))
  replace hN := hN.mono fun v hv => (L.read _ _).2.1 (hD _ ((L.read _ _).2.2 hv))
  simp only [rule15, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, Smooth, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh ((env "c" * x)⁻¹) := by tauto
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have z0 : -1 + (env "c" * x)⁻¹ ≠ 0 := by
    have h1 : HasDerivAt (fun v => (env "c" * v)⁻¹) (-env "c" / (env "c" * x) ^ 2) x := by
      exact (((hasDerivAt_id' x).const_mul (env "c")).fun_inv q0).congr_deriv (by rw [mul_one])
    exact hc.ne _ _ x (hN.mono fun v hv => by tauto) h1
      (div_ne_zero (neg_ne_zero.2 q1) (pow_ne_zero 2 q0))
  have o0 := FnDeriv.arccosh hc l0 z0 rfl
  obtain ⟨r1, r2, r3⟩ := hc.root _ l0
  obtain ⟨k1, k2, k3, k4⟩ := R.arccosh q0 ⟨r1, z0⟩ ⟨r2, r3⟩
  have e1 : 1 + -1 * env "c" * x = 1 + -(env "c" * x) := by ring
  have w1 := R.ne _ k1
  have w2 := R.ne _ k2
  have w3 := R.ne _ ⟨r1, z0⟩
  have w4 := R.ne _ ⟨r2, r3⟩
  have w5 : ¬x * I.root (1 + -(env "c" * x)) 2 * I.root (1 + env "c" * x) 2 = 0 :=
    mul_ne_zero (mul_ne_zero q2 w1) w2
  have k5 : (x * I.root (1 + -(env "c" * x)) 2 * I.root (1 + env "c" * x) 2)⁻¹ =
      (x * (env "c" * x * (I.root (-1 + (env "c" * x)⁻¹) 2 * I.root (1 + (env "c" * x)⁻¹) 2)))⁻¹ := by
    rw [mul_assoc, k4]
  have k6 := k2.1
  have k7 := k2.2
  have k8 := k3.1.1
  have k9 := k3.1.2
  have l1 := k1.1
  obtain ⟨o1, o2⟩ := o0
  subst hz
  simp only [Int.cast_ofNat, e1, one_mul, k3.2]
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (rw [k5]
       generalize I.root (-1 + (env "c" * x)⁻¹) 2 = p, I.root (1 + (env "c" * x)⁻¹) 2 = q at *
       field_simp
       ring1)
    | (field_simp
       ring1)

theorem rule15_v2fractional_real : CRule.HoldsFX rule15.heads rule15 .real :=
  ⟨by simp [Supported, rule15.heads], fun E _ => rule15_by_parts (.realWith E) (CoshCalc.realWith E)
    (.real E) (fun _ h => h) fun _ => rfl⟩

theorem rule15_v2fractional_complex : CRule.HoldsFX rule15.heads rule15 .complex :=
  ⟨by simp [Supported, rule15.heads], fun E _ => rule15_by_parts (.complexWith E) (CoshCalc.complexWith E)
    (.complex E) (fun _ h => h) fun _ => rfl⟩

theorem listRule31_by_parts [CharZero 𝕜] (L : Laws I P) (hc : CoshCalc I) (R : ReciprocalRoots I) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env listRule31.body)
    (hV : ∀ env, evalF I P env F = evalF I P env listRule31.body) :
    AntiderivSharedHoldsF I P "x" listRule31.conditions F listRule31.result listRule31.integrals := by
  refine L.shared_factor (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow
      (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {listRule31 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (C := (.app2 .mul (.app2 .mul (.var "b") (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var
        "c") (.var "x"))) (.int 2))) (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1)
        (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))) (.int 2))))
    (C' := derivative% {listRule31 with
      result := (.app2 .mul (.app2 .mul (.var "b") (.app2 .root (.app2 .add (.int 1) (.app2 .mul
          (.var "c") (.var "x"))) (.int 2))) (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .add
          (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))) (.int 2)))
      integrals := []})
    (.inl rfl) rfl (by decide +kernel) (by decide) 1 (.inl ⟨rfl, rfl⟩) fun env hb x hF hN y z hz => ?_
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  replace hF := (L.read _ _).2.1 (hD _ ((L.read _ _).2.2 hF))
  replace hN := hN.mono fun v hv => (L.read _ _).2.1 (hD _ ((L.read _ _).2.2 hv))
  simp only [listRule31, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, Smooth, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh ((env "c" * x)⁻¹) := by tauto
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have z0 : -1 + (env "c" * x)⁻¹ ≠ 0 := by
    have h1 : HasDerivAt (fun v => (env "c" * v)⁻¹) (-env "c" / (env "c" * x) ^ 2) x := by
      exact (((hasDerivAt_id' x).const_mul (env "c")).fun_inv q0).congr_deriv (by rw [mul_one])
    exact hc.ne _ _ x (hN.mono fun v hv => by tauto) h1
      (div_ne_zero (neg_ne_zero.2 q1) (pow_ne_zero 2 q0))
  have o0 := FnDeriv.arccosh hc l0 z0 rfl
  obtain ⟨r1, r2, r3⟩ := hc.root _ l0
  obtain ⟨k1, k2, k3, k4⟩ := R.arccosh q0 ⟨r1, z0⟩ ⟨r2, r3⟩
  have e1 : 1 + -1 * env "c" * x = 1 + -(env "c" * x) := by ring
  have w1 := R.ne _ k1
  have w2 := R.ne _ k2
  have w3 := R.ne _ ⟨r1, z0⟩
  have w4 := R.ne _ ⟨r2, r3⟩
  have w5 : ¬x * I.root (1 + -(env "c" * x)) 2 * I.root (1 + env "c" * x) 2 = 0 :=
    mul_ne_zero (mul_ne_zero q2 w1) w2
  have k5 : (x * I.root (1 + -(env "c" * x)) 2 * I.root (1 + env "c" * x) 2)⁻¹ =
      (x * (env "c" * x * (I.root (-1 + (env "c" * x)⁻¹) 2 * I.root (1 + (env "c" * x)⁻¹) 2)))⁻¹ := by
    rw [mul_assoc, k4]
  have k6 := k2.1
  have k7 := k2.2
  have k8 := k3.1.1
  have k9 := k3.1.2
  have l1 := k1.1
  obtain ⟨o1, o2⟩ := o0
  subst hz
  simp only [Int.cast_ofNat, e1, one_mul, k3.2]
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (rw [k5]
       generalize I.root (-1 + (env "c" * x)⁻¹) 2 = p, I.root (1 + (env "c" * x)⁻¹) 2 = q at *
       field_simp
       ring1)
    | (field_simp
       ring1)

theorem listRule31_v2fractional_real : CRule.HoldsFX listRule31.heads listRule31 .real :=
  ⟨by simp [Supported, listRule31.heads], fun E _ => listRule31_by_parts (.realWith E) (CoshCalc.realWith E)
    (.real E) (fun _ h => h) fun _ => rfl⟩

theorem listRule31_v2fractional_complex : CRule.HoldsFX listRule31.heads listRule31 .complex :=
  ⟨by simp [Supported, listRule31.heads], fun E _ => listRule31_by_parts (.complexWith E) (CoshCalc.complexWith E)
    (.complex E) (fun _ h => h) fun _ => rfl⟩

theorem rule33_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc' : CoshCalc I) (R : ReciprocalRoots I) (S : RootConjugate I) :
    AntiderivSharedHoldsF I P "x" rule33.conditions rule33.body rule33.result rule33.integrals := by
  refine L.shared_two fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule33] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨h, hW, -, hS⟩ := hc'.arcsech_mul ic R S (hF.mono fun v hv => (by tauto : env "c" * v ≠ 0 ∧ I.fnDefined .arccosh (env "c" * v)⁻¹))
  have u0 : env "c" * t ≠ 0 := by tauto
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have hf : I.fnDefined .arccosh (env "c" * t)⁻¹ := by tauto
  obtain ⟨r1, r2, -⟩ := hc'.root _ hf
  have k5 := h.sq.1
  have k6 := h.root_sq
  have k7 := h.prod_ne
  have k8 := h.prod
  have k9 : ¬env "c" * t * I.root (-1 + (env "c" * t)⁻¹) 2 * I.root (1 + (env "c" * t)⁻¹) 2 = 0 := by rw [mul_assoc, ← k8]; exact k7
  have e2 : ∀ v, 1 + -1 * env "c" ^ 2 * v ^ 2 = 1 + -(env "c" * v) ^ 2 := fun v => by ring
  have hφ : HasDerivAt (fun v => env "b" * (I.root (1 + -(env "c" * v) ^ 2) 2 *
      (env "c" * v * I.root (-1 + (env "c" * v)⁻¹) 2 * I.root (1 + (env "c" * v)⁻¹) 2)⁻¹)) 0 t :=
    (hasDerivAt_const t (env "b")).congr_of_eventuallyEq (hS.mono fun v hv => by beta_reduce; rw [hv.ratio, mul_one])
  have q2 : ¬t * I.root (1 + -(env "c" * t) ^ 2) 2 = 0 := by rw [k6]; exact mul_ne_zero t0 k7
  simp only [one_mul, e2]
  refine ⟨_, _, _, fun v y z => ?_, (hW.const_mul (env "b")).const_add (env "a"), hφ, ?_, ?_, ?_, ?_, ?_⟩
  · ring
  rotate_right
  · intros
    beta_reduce
    rw [h.ratio, k6]
    ring
  all_goals
    intros
    repeat' apply And.intro
    all_goals first | assumption | tauto | ring1

theorem rule33_v2fractional_real : CRule.HoldsFX rule33.heads rule33 .real :=
  ⟨by simp [Supported, rule33.heads], fun E _ => rule33_by_parts (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E) (.real E) (.real E)⟩

theorem rule33_v2fractional_complex : CRule.HoldsFX rule33.heads rule33 .complex :=
  ⟨by simp [Supported, rule33.heads], fun E _ => rule33_by_parts (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E) (.complex E) (.complex E)⟩

theorem listRule35_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc' : CoshCalc I) (R : ReciprocalRoots I) (S : RootConjugate I) :
    AntiderivSharedHoldsF I P "x" listRule35.conditions listRule35.body listRule35.result listRule35.integrals := by
  refine L.shared_two fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [listRule35] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨h, hW, -, hS⟩ := hc'.arcsech_mul ic R S (hF.mono fun v hv => (by tauto : env "c" * v ≠ 0 ∧ I.fnDefined .arccosh (env "c" * v)⁻¹))
  have u0 : env "c" * t ≠ 0 := by tauto
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have hf : I.fnDefined .arccosh (env "c" * t)⁻¹ := by tauto
  obtain ⟨r1, r2, -⟩ := hc'.root _ hf
  have k5 := h.sq.1
  have k6 := h.root_sq
  have k7 := h.prod_ne
  have k8 := h.prod
  have k9 : ¬env "c" * t * I.root (-1 + (env "c" * t)⁻¹) 2 * I.root (1 + (env "c" * t)⁻¹) 2 = 0 := by rw [mul_assoc, ← k8]; exact k7
  have e2 : ∀ v, 1 + -1 * env "c" ^ 2 * v ^ 2 = 1 + -(env "c" * v) ^ 2 := fun v => by ring
  have hφ : HasDerivAt (fun v => env "b" * (I.root (1 + -(env "c" * v) ^ 2) 2 *
      (env "c" * v * I.root (-1 + (env "c" * v)⁻¹) 2 * I.root (1 + (env "c" * v)⁻¹) 2)⁻¹)) 0 t :=
    (hasDerivAt_const t (env "b")).congr_of_eventuallyEq (hS.mono fun v hv => by beta_reduce; rw [hv.ratio, mul_one])
  have q2 : ¬t * I.root (1 + -(env "c" * t) ^ 2) 2 = 0 := by rw [k6]; exact mul_ne_zero t0 k7
  simp only [one_mul, e2]
  refine ⟨_, _, _, fun v y z => ?_, (hW.const_mul (env "b")).const_add (env "a"), hφ, ?_, ?_, ?_, ?_, ?_⟩
  · ring
  rotate_right
  · intros
    beta_reduce
    rw [h.ratio, k6]
    ring
  all_goals
    intros
    repeat' apply And.intro
    all_goals first | assumption | tauto | ring1

theorem listRule35_v2fractional_real : CRule.HoldsFX listRule35.heads listRule35 .real :=
  ⟨by simp [Supported, listRule35.heads], fun E _ => listRule35_by_parts (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E) (.real E) (.real E)⟩

theorem listRule35_v2fractional_complex : CRule.HoldsFX listRule35.heads listRule35 .complex :=
  ⟨by simp [Supported, listRule35.heads], fun E _ => listRule35_by_parts (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E) (.complex E) (.complex E)⟩

end OSR.Rubi.S7_5_1
