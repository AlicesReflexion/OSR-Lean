module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_5_1.Proofs5
public import OSR.Rubi.C7.S7_5_1.Proofs6
public import OSR.Rubi.C7.S7_5_1.Stated
public import OSR.Toolkit.InverseHyperbolicSecant
public import OSR.Toolkit.ReciprocalQuadratic
public import OSR.Toolkit.ReductionTwoIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 7.5.1: integration by parts of `arcsinh(1/(c x))` -/

namespace OSR.Rubi.S7_5_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule16_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (R : ReciprocalRoots I) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env rule16.body ∧
      (env "c" * env "x" ≠ 0 → RootOK I (-1 * env "c" ^ 2 * env "x" ^ 2)))
    (hV : ∀ env, evalF I P env F = evalF I P env rule16.body) :
    AntiderivSharedHoldsF I P "x" rule16.conditions F rule16.result rule16.integrals := by
  refine L.shared_factor (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow
      (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rule16 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (C := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")) (.pow (.app2 .root
        (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))
        (.int 2)) (.int (-1)))))
    (C' := derivative% {rule16 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")) (.pow (.app2
          .root (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x")
          (.int 2))) (.int 2)) (.int (-1))))
      integrals := []})
    (.inl rfl) rfl rfl (by decide) (-1) (.inr ⟨rfl, rfl⟩) fun env hb x hF hN y z hz => ?_
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  have hS := (hD _ ((L.read _ _).2.2 hF)).2
  replace hF := (L.read _ _).2.1 (hD _ ((L.read _ _).2.2 hF)).1
  replace hN := hN.mono fun v hv => (L.read _ _).2.1 (hD _ ((L.read _ _).2.2 hv)).1
  simp only [rule16, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, Smooth, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz hS ⊢
  have l0 : I.fnDefined .arcsinh ((env "c" * x)⁻¹) := by tauto
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have o0 := FnDeriv.arcsinh ic l0 rfl
  have k0 : RootOK I (-1 * env "c" ^ 2 * x ^ 2) := hS q0
  have u0 : 1 + (env "c" * x)⁻¹ ^ 2 = 1 + -(-1 * env "c" ^ 2 * x ^ 2)⁻¹ := by
    field_simp
  have k1 : RootOK I (1 + -(-1 * env "c" ^ 2 * x ^ 2)⁻¹) := u0 ▸ ic.arcsinh_root _ l0
  obtain ⟨k2, k3⟩ := R.mul_ratio k0 k1
  have v0 : -1 + -1 * env "c" ^ 2 * x ^ 2 = -1 * env "c" ^ 2 * x ^ 2 + -1 := by ring
  have v1 := u0
  obtain ⟨o1, o2⟩ := o0
  have w0 := R.ne _ k0
  have w1 := R.ne _ k1
  have w2 := R.sq _ k0
  have w3 : ¬x * (I.root (-1 * env "c" ^ 2 * x ^ 2) 2 * I.root (1 + -(-1 * env "c" ^ 2 * x ^ 2)⁻¹) 2) = 0 := mul_ne_zero q2 (mul_ne_zero w0 w1)
  have w4 := k0.1
  have w5 := k0.2
  have w6 := k2.1
  subst hz
  simp only [Int.cast_ofNat, v0, v1, k3]
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (generalize I.root (-1 * env "c" ^ 2 * x ^ 2) 2 = r at *
       generalize I.root (1 + -(-1 * env "c" ^ 2 * x ^ 2)⁻¹) 2 = q at *
       have w8 : (env "c" * x) ^ 2 = -r ^ 2 := by linear_combination 1 * w2
       try simp only [w8]
       field_simp
       try ring1)

/-- Off the branch cut of `√(c² x²)`, which is the one of `√(-c² x²)`. -/
theorem rule16_v2fractional_complex : CRule.HoldsFX rule16.heads rule16 .complex :=
  ⟨by simp [Supported, rule16.heads], fun E _ => ⟨cutThin_neg_sq (by decide),
    rule16_by_parts (.complexWith E) (InvCalc.complexWith E) (.complex E)
      (fun _ h => ((definedF_cutAway_complex _ _).1 h).imp id fun h _ => rootOK_complex.2 (by
        simpa [evalF, (Laws.complexWith E).pow.pow_two] using (h _ (List.mem_singleton_self _)).2)) fun _ => evalF_cutAway _ _⟩⟩

theorem listRule32_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (R : ReciprocalRoots I) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env listRule32.body ∧
      (env "c" * env "x" ≠ 0 → RootOK I (-1 * env "c" ^ 2 * env "x" ^ 2)))
    (hV : ∀ env, evalF I P env F = evalF I P env listRule32.body) :
    AntiderivSharedHoldsF I P "x" listRule32.conditions F listRule32.result listRule32.integrals := by
  refine L.shared_factor (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow
      (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {listRule32 with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (C := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "x")) (.pow (.app2 .root
        (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))
        (.int 2)) (.int (-1)))))
    (C' := derivative% {listRule32 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "x")) (.pow (.app2
          .root (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x")
          (.int 2))) (.int 2)) (.int (-1))))
      integrals := []})
    (.inl rfl) rfl rfl (by decide) 1 (.inl ⟨rfl, rfl⟩) fun env hb x hF hN y z hz => ?_
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  have hS := (hD _ ((L.read _ _).2.2 hF)).2
  replace hF := (L.read _ _).2.1 (hD _ ((L.read _ _).2.2 hF)).1
  replace hN := hN.mono fun v hv => (L.read _ _).2.1 (hD _ ((L.read _ _).2.2 hv)).1
  simp only [listRule32, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, Smooth, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz hS ⊢
  have l0 : I.fnDefined .arcsinh ((env "c" * x)⁻¹) := by tauto
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have o0 := FnDeriv.arcsinh ic l0 rfl
  have k0 : RootOK I (-1 * env "c" ^ 2 * x ^ 2) := hS q0
  have u0 : 1 + (env "c" * x)⁻¹ ^ 2 = 1 + -(-1 * env "c" ^ 2 * x ^ 2)⁻¹ := by
    field_simp
  have k1 : RootOK I (1 + -(-1 * env "c" ^ 2 * x ^ 2)⁻¹) := u0 ▸ ic.arcsinh_root _ l0
  obtain ⟨k2, k3⟩ := R.mul_ratio k0 k1
  have v0 : -1 + -1 * env "c" ^ 2 * x ^ 2 = -1 * env "c" ^ 2 * x ^ 2 + -1 := by ring
  have v1 := u0
  obtain ⟨o1, o2⟩ := o0
  have w0 := R.ne _ k0
  have w1 := R.ne _ k1
  have w2 := R.sq _ k0
  have w3 : ¬x * (I.root (-1 * env "c" ^ 2 * x ^ 2) 2 * I.root (1 + -(-1 * env "c" ^ 2 * x ^ 2)⁻¹) 2) = 0 := mul_ne_zero q2 (mul_ne_zero w0 w1)
  have w4 := k0.1
  have w5 := k0.2
  have w6 := k2.1
  subst hz
  simp only [Int.cast_ofNat, v0, v1, k3]
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | (generalize I.root (-1 * env "c" ^ 2 * x ^ 2) 2 = r at *
       generalize I.root (1 + -(-1 * env "c" ^ 2 * x ^ 2)⁻¹) 2 = q at *
       have w8 : (env "c" * x) ^ 2 = -r ^ 2 := by linear_combination 1 * w2
       try simp only [w8]
       field_simp
       try ring1)

/-- Off the branch cut of `√(c² x²)`, which is the one of `√(-c² x²)`. -/
theorem listRule32_v2fractional_complex : CRule.HoldsFX listRule32.heads listRule32 .complex :=
  ⟨by simp [Supported, listRule32.heads], fun E _ => ⟨cutThin_neg_sq (by decide),
    listRule32_by_parts (.complexWith E) (InvCalc.complexWith E) (.complex E)
      (fun _ h => ((definedF_cutAway_complex _ _).1 h).imp id fun h _ => rootOK_complex.2 (by
        simpa [evalF, (Laws.complexWith E).pow.pow_two] using (h _ (List.mem_singleton_self _)).2)) fun _ => evalF_cutAway _ _⟩⟩

/-- The cut is a curve where `1/(c x)` has a value. -/
theorem cutThin_neg_sq' {E : Ext ℂ} {F : Expr} {cs : List Cond}
    (hF : Within (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) F = true) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" cs F
      [.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2))] := by
  refine cutThin_of_varies fun env _ t ht e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have h0 : env "c" * t ≠ 0 := by
    have h : (¬env "c" = 0 ∧ ¬t = 0) ∨ (PowerExt.complexWith E).powDefined (env "c" * t) (-1) := by
      simpa [DefinedF, evalF] using ((definedF_within F hF).1 ht.self_of_nhds)
    exact h.elim (fun h => mul_ne_zero h.1 h.2) ((Laws.complexWith E).pow.ne_zero _ _)
  refine ⟨.of_forall fun v => by simp [DefinedF, evalF], ((Varies.sq t).const_mul
    (c := -1 * env "c" ^ 2) (by simpa using left_ne_zero_of_mul h0)).congr fun v => ?_⟩
  simp [evalF, (Laws.complexWith E).pow.pow_two]

theorem rule24_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (R : ReciprocalRoots I) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env rule24.body ∧
      (env "c" * env "x" ≠ 0 → RootOK I (-1 * env "c" ^ 2 * env "x" ^ 2)))
    (hV : ∀ env, evalF I P env F = evalF I P env rule24.body) :
    AntiderivRecHoldsF I P "x" rule24.conditions F rule24.result rule24.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have hS := (hD _ ((L.read _ _).2.2 hF.self_of_nhds)).2
  replace hF := hF.mono fun v hv => (L.read _ _).2.1 (hD _ ((L.read _ _).2.2 hv)).1
  have ht := hF.self_of_nhds
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  simp only [rule24] at hc hF ht ⊢
  read_rule at hc hF ht hS ⊢
  obtain ⟨p1, e0⟩ := hc
  have u0 : env "c" * t ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have hf : I.fnDefined .arcsinh (env "c" * t)⁻¹ := by tauto
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  obtain ⟨d1, e1⟩ := L.pow_succ_exponent hU
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨s0, hW⟩ := ic.arcsinh_inverse hu u0 hf
  have k0 : RootOK I (-1 * env "c" ^ 2 * t ^ 2) := hS u0
  have z1 : 1 + (env "c" * t)⁻¹ ^ 2 = 1 + -(-1 * env "c" ^ 2 * t ^ 2)⁻¹ := by field_simp
  have k1 : RootOK I (1 + -(-1 * env "c" ^ 2 * t ^ 2)⁻¹) :=
    z1 ▸ ic.arcsinh_root _ hf
  obtain ⟨k2, k3⟩ := R.mul_ratio k0 k1
  have v0 : -1 + -1 * env "c" ^ 2 * t ^ 2 = -1 * env "c" ^ 2 * t ^ 2 + -1 := by ring
  have sS : SlopeAt (fun v => -1 * env "c" ^ 2 * v ^ 2) (2 * t⁻¹) t :=
    ⟨k0.2, ((hasDerivAt_pow 2 t).const_mul (-1 * env "c" ^ 2)).congr_deriv (by simp; field_simp)⟩
  have hφ : HasDerivAt (fun v => -(env "b" * env "c") * (2 * env "e" * (env "p" + 1))⁻¹ * (v * (I.root (-1 * env "c" ^ 2 * v ^ 2) 2)⁻¹)) 0 t :=
    ((((slope_id t0).mul (sS.root L k0.1).inv).deriv_zero (by field_simp; ring)).const_mul _).congr_deriv (mul_zero _)
  have dU : HasDerivAt (fun v => env "d" + env "e" * v ^ 2) (2 * env "e" * t) t :=
    (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d")).congr_deriv (by simp; ring)
  have hA := ((L.deriv_pow dU (.inr d1)).fun_mul ((hW.const_mul (env "b")).const_add (env "a"))).mul_const (2 * env "e" * (env "p" + 1))⁻¹
  have q0 := R.ne _ k0
  have q1 := R.ne _ k1
  have q2 := R.sq _ k0
  have q3 := k0.1
  have q4 := k2.1
  have q5 : ¬(t * (I.root (-1 * env "c" ^ 2 * t ^ 2) 2 * I.root (1 + -(-1 * env "c" ^ 2 * t ^ 2)⁻¹) 2)) = 0 := mul_ne_zero t0 (mul_ne_zero q0 q1)
  have q6 : ¬(2 * env "e" * (env "p" + 1)) = 0 := mul_ne_zero (mul_ne_zero two_ne_zero e0) p1
  have q7 : ¬(2 * env "e" * (env "p" + 1) * I.root (-1 * env "c" ^ 2 * t ^ 2) 2) = 0 := mul_ne_zero q6 q0
  rw [z1, add_assoc, add_neg_cancel, add_zero] at hA
  simp only [v0, k3]
  refine ⟨fun v => P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * (env "a" + env "b" * I.fn .arcsinh (env "c" * v)⁻¹) * (2 * env "e" * (env "p" + 1))⁻¹,
    fun v => -(env "b" * env "c") * (2 * env "e" * (env "p" + 1))⁻¹ * (v * (I.root (-1 * env "c" ^ 2 * v ^ 2) 2)⁻¹), _, fun v z => ?_, hA, hφ, ?_, ?_, ?_⟩
  · simp only [mul_inv]
    ring
  rotate_right
  · clear hA hφ sS hW hu
    beta_reduce
    rw [e1]
    generalize I.root (1 + -(-1 * env "c" ^ 2 * t ^ 2)⁻¹) 2 = s at *
    generalize I.root (-1 * env "c" ^ 2 * t ^ 2) 2 = q at *
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X
    generalize I.fn .arcsinh (env "c" * t)⁻¹ = Y
    generalize (env "d" + env "e" * t ^ 2) = Z
    have q8 : (env "c" * t) ^ 2 = -q ^ 2 := by rw [q2]; ring
    rw [q8]
    have p2 : env "p" + 1 ≠ 0 := p1
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals tauto

/-- Off the branch cut of `√(-c² x²)`. -/
theorem rule24_v2fractional_complex : CRule.HoldsFX rule24.heads rule24 .complex :=
  ⟨by simp [Supported, rule24.heads], fun E _ => ⟨cutThin_neg_sq' (by decide),
    rule24_by_parts (.complexWith E) (InvCalc.complexWith E) (.complex E)
      (fun _ h => ((definedF_cutAway_complex _ _).1 h).imp id fun h _ => rootOK_complex.2 (by
        simpa [evalF, (Laws.complexWith E).pow.pow_two] using (h _ (List.mem_singleton_self _)).2)) fun _ => evalF_cutAway _ _⟩⟩

/-- `rule24` with real roots: neither root of the printed result is ever real, and with the opposite signs under both
roots their product changes its sign. -/
def rule24_real_form : CRule := {rule24 with
  id := rule24.id ++ "_real_form"
  offCutComplex := []
  result := .app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e")
      (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b")
      (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
      (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1))))
    (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x"))
      (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1)))
        (.app2 .root (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.int 1)
      (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]}

/-- The heads `rule24_real_form` uses. -/
def rule24_real_form.heads : List OSR.HeadSem := []

theorem rule24_real_form_v2fractional_real : CRule.HoldsFX rule24_real_form.heads rule24_real_form .real := by
  refine ⟨by simp [Supported, rule24_real_form.heads], fun E _ => ?_⟩
  have L := Laws.realWith E
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule24_real_form, rule24] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨p1, e0⟩ := hc
  replace p1 : env "p" + 1 ≠ 0 := p1
  have u0 : env "c" * t ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have hU : (PowerExt.realWith E).powDefined (env "d" + env "e" * t ^ 2) (env "p") := ht.1
  obtain ⟨d1, e1⟩ := L.pow_succ_exponent hU
  have k0 : 0 < env "c" ^ 2 * t ^ 2 := by positivity
  have k1 : 0 < 1 + env "c" ^ 2 * t ^ 2 := by positivity
  have hW : HasDerivAt (fun v => (Interp.real.withExt E).fn .arcsinh (env "c" * v)⁻¹)
      (-(env "c" * t * ((Interp.real.withExt E).root (env "c" ^ 2 * t ^ 2) 2)⁻¹) *
        (t * (Interp.real.withExt E).root (1 + env "c" ^ 2 * t ^ 2) 2)⁻¹) t := hasDerivAt_arsinh_inv c0 t0
  have o0 : RootOK (Interp.real.withExt E) (env "c" ^ 2 * t ^ 2) := rootOK_real.2 k0
  have o1 : RootOK (Interp.real.withExt E) (1 + env "c" ^ 2 * t ^ 2) := rootOK_real.2 k1
  have R := ReciprocalRoots.real E
  have sS : SlopeAt (fun v => env "c" ^ 2 * v ^ 2) (2 * t⁻¹) t :=
    ⟨o0.2, ((hasDerivAt_pow 2 t).const_mul (env "c" ^ 2)).congr_deriv (by simp; field_simp)⟩
  have hφ : HasDerivAt (fun v => env "b" * env "c" * (2 * env "e" * (env "p" + 1))⁻¹ *
      (v * ((Interp.real.withExt E).root (env "c" ^ 2 * v ^ 2) 2)⁻¹)) 0 t :=
    ((((slope_id t0).mul (sS.root L o0.1).inv).deriv_zero (by field_simp; ring)).const_mul _).congr_deriv (mul_zero _)
  have dU : HasDerivAt (fun v => env "d" + env "e" * v ^ 2) (2 * env "e" * t) t :=
    (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d")).congr_deriv (by simp; ring)
  have hA := ((L.deriv_pow dU (.inr d1)).fun_mul ((hW.const_mul (env "b")).const_add (env "a"))).mul_const
    (2 * env "e" * (env "p" + 1))⁻¹
  have q0 := R.ne _ o0
  have q1 := R.ne _ o1
  have q3 := o0.1
  have q4 := o1.1
  have q5 : ¬t * (Interp.real.withExt E).root (1 + env "c" ^ 2 * t ^ 2) 2 = 0 := mul_ne_zero t0 q1
  have q6 : ¬2 * env "e" * (env "p" + 1) = 0 := mul_ne_zero (mul_ne_zero two_ne_zero e0) p1
  have q7 : ¬2 * env "e" * (env "p" + 1) * (Interp.real.withExt E).root (env "c" ^ 2 * t ^ 2) 2 = 0 := mul_ne_zero q6 q0
  refine ⟨_, _, _, fun v z => ?_, hA, hφ, ?_, ?_, ?_⟩
  · simp only [mul_inv]
    ring
  rotate_right
  · clear hA hφ sS hW
    beta_reduce
    rw [show env "p" + 1 + -1 = env "p" by ring, e1]
    generalize (Interp.real.withExt E).root (1 + env "c" ^ 2 * t ^ 2) 2 = s at *
    generalize (Interp.real.withExt E).root (env "c" ^ 2 * t ^ 2) 2 = q at *
    generalize (PowerExt.realWith E).pow (env "d" + env "e" * t ^ 2) (env "p") = X
    generalize (Interp.real.withExt E).fn .arcsinh (env "c" * t)⁻¹ = Y
    generalize env "d" + env "e" * t ^ 2 = Z
    field_simp
    ring
  all_goals
    repeat' first | assumption | apply And.intro
    all_goals tauto

/-- `listRule32` with the result of `rule16_real_form`; the integrands are the same. -/
def listRule32_real_form : CRule := {listRule32 with
  id := listRule32.id ++ "_real_form"
  offCutComplex := []
  result := rule16_real_form.result
  integrals := rule16_real_form.integrals}

/-- The heads `listRule32_real_form` uses. -/
def listRule32_real_form.heads : List OSR.HeadSem := []

theorem listRule32_real_form_v2fractional_real : CRule.HoldsFX listRule32_real_form.heads listRule32_real_form .real :=
  ⟨by simp [Supported, listRule32_real_form.heads], fun E _ =>
    rule16_real_form_v2fractional_real.2 E (by simp [Ext.Admits, rule16_real_form.heads])⟩

end OSR.Rubi.S7_5_1
