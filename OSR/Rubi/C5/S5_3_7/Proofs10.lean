module

public import OSR.HeadSemantics
public import OSR.Rubi.C5.S5_3_7.Stated5
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.VariesQuadratic
public import OSR.Toolkit.InverseTangentSubstitution
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.7: a function of an inverse tangent and a power of a quadratic -/

namespace OSR.Rubi.S5_3_7

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type}

theorem rule27_subst [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (C : CosArctan I)
    (A : FunCalc I) : AntiderivSubstHoldsF I P "x" rule27.conditions rule27.body rule27.result
      rule27.integrals rule27.substs := by
  refine L.subst_one fun env hc => ⟨P.pow (-1 * (env "v1" ^ 2 + -1 * (4 * env "v0" * env "v2")) * (4 * env "v2")⁻¹) (env "n") * (env "b")⁻¹,
    fun x => I.arctan (env "a" + env "b" * x), fun v => ?_, fun x hF => ?_⟩
  · simp [val]
  replace hF := hF.self_of_nhds
  simp only [rule27, Conds, CondVal, CondF, Doms, Dom, val, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, substEnvF, substAtF, List.lookup,
    List.mem_cons, List.not_mem_nil, or_false, or_true, true_or, beq_self_eq_true] at hc hF ⊢
  obtain ⟨⟨k, hk⟩, hb, hv, e1, e2, e3⟩ := hc
  have hl : I.arctanDefined (env "a" + env "b" * x) := by tauto
  obtain ⟨s1, s2⟩ := C.sec A hl
  have h4 : (4 : 𝕜) * env "v2" ≠ 0 := mul_ne_zero (by norm_num) hv
  have key : env "v0" + env "v1" * x + env "v2" * x ^ 2 = (-1 * (env "v1" ^ 2 + -1 * (4 * env "v0" * env "v2")) * (4 * env "v2")⁻¹) *
      (1 + (env "a" + env "b" * x) ^ 2) := by
    rw [mul_right_comm, eq_mul_inv_iff_mul_eq₀ h4]
    linear_combination e1 + x * e2 + x ^ 2 * e3
  have hp : P.powDefined (env "v0" + env "v1" * x + env "v2" * x ^ 2) (env "n") := by tauto
  have q0 := L.pow.ne_zero _ _ hp
  rw [key] at q0
  have w0 := right_ne_zero_of_mul q0
  have k0 := left_ne_zero_of_mul q0
  have p1 : P.powDefined (-1 * (env "v1" ^ 2 + -1 * (4 * env "v0" * env "v2")) * (4 * env "v2")⁻¹) (env "n") := by
    rw [hk]
    exact L.pow.int_defined _ _ k0
  have s3 : I.fn .sec (I.arctan (env "a" + env "b" * x)) ≠ 0 := fun h => w0 (by rw [← s2, h]; simp)
  have p2 : P.powDefined (I.fn .sec (I.arctan (env "a" + env "b" * x))) (2 * (env "n" + 1)) := by
    rw [hk, show 2 * ((k : 𝕜) + 1) = ((2 * (k + 1) : ℤ) : 𝕜) by push_cast; rfl]
    exact L.pow.int_defined _ _ s3
  have p3 : P.pow (I.fn .sec (I.arctan (env "a" + env "b" * x))) (2 * (env "n" + 1)) = (1 + (env "a" + env "b" * x) ^ 2) ^ k * (1 + (env "a" + env "b" * x) ^ 2) := by
    rw [hk, show 2 * ((k : 𝕜) + 1) = ((2 * (k + 1) : ℤ) : 𝕜) by push_cast; rfl, L.pow.pow_int,
      zpow_mul, zpow_ofNat, s2, zpow_add_one₀ w0]
  refine ⟨(1 + (env "a" + env "b" * x) ^ 2)⁻¹ * env "b", by tauto, ?_, ?_, ?_, ?_, ?_⟩
  · -- the derivative
    exact (C.strict hl).comp x (hasStrictDerivAt_affine _ _ x)
  · exact mul_ne_zero (inv_ne_zero w0) hb
  · tauto
  · rw [p3, key, hk, L.pow.pow_int, L.pow.pow_int, mul_zpow]
    generalize (-1 * (env "v1" ^ 2 + -1 * (4 * env "v0" * env "v2")) * (4 * env "v2")⁻¹) ^ k = X, (1 + (env "a" + env "b" * x) ^ 2) = V at *
    field_simp
  · tauto

theorem rule28_subst [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (C : CosArctan I)
    (A : FunCalc I) : AntiderivSubstHoldsF I P "x" rule28.conditions rule28.body rule28.result
      rule28.integrals rule28.substs := by
  refine L.subst_one fun env hc => ⟨-1 * P.pow (-1 * (env "v1" ^ 2 + -1 * (4 * env "v0" * env "v2")) * (4 * env "v2")⁻¹) (env "n") * (env "b")⁻¹,
    fun x => I.arctan (env "a" + env "b" * x)⁻¹, fun v => ?_, fun x hF => ?_⟩
  · simp [val]
  replace hF := hF.self_of_nhds
  simp only [rule28, L.pow.pow_neg_one, Conds, CondVal, CondF, Doms, Dom, val, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, substEnvF, substAtF, List.lookup,
    List.mem_cons, List.not_mem_nil, or_false, or_true, true_or, beq_self_eq_true] at hc hF ⊢
  obtain ⟨⟨k, hk⟩, hb, hv, e1, e2, e3⟩ := hc
  have hl : I.arctanDefined (env "a" + env "b" * x)⁻¹ := by tauto
  have w1 : env "a" + env "b" * x ≠ 0 := L.ne_of_inv hF.1.1.1
  obtain ⟨s1, s2⟩ := C.csc A hl w1
  have h4 : (4 : 𝕜) * env "v2" ≠ 0 := mul_ne_zero (by norm_num) hv
  have key : env "v0" + env "v1" * x + env "v2" * x ^ 2 = (-1 * (env "v1" ^ 2 + -1 * (4 * env "v0" * env "v2")) * (4 * env "v2")⁻¹) *
      (1 + (env "a" + env "b" * x) ^ 2) := by
    rw [mul_right_comm, eq_mul_inv_iff_mul_eq₀ h4]
    linear_combination e1 + x * e2 + x ^ 2 * e3
  have hp : P.powDefined (env "v0" + env "v1" * x + env "v2" * x ^ 2) (env "n") := by tauto
  have q0 := L.pow.ne_zero _ _ hp
  rw [key] at q0
  have w0 := right_ne_zero_of_mul q0
  have k0 := left_ne_zero_of_mul q0
  have p1 : P.powDefined (-1 * (env "v1" ^ 2 + -1 * (4 * env "v0" * env "v2")) * (4 * env "v2")⁻¹) (env "n") := by
    rw [hk]
    exact L.pow.int_defined _ _ k0
  have s3 : I.fn .csc (I.arctan (env "a" + env "b" * x)⁻¹) ≠ 0 := fun h => w0 (by rw [← s2, h]; simp)
  have p2 : P.powDefined (I.fn .csc (I.arctan (env "a" + env "b" * x)⁻¹)) (2 * (env "n" + 1)) := by
    rw [hk, show 2 * ((k : 𝕜) + 1) = ((2 * (k + 1) : ℤ) : 𝕜) by push_cast; rfl]
    exact L.pow.int_defined _ _ s3
  have p3 : P.pow (I.fn .csc (I.arctan (env "a" + env "b" * x)⁻¹)) (2 * (env "n" + 1)) = (1 + (env "a" + env "b" * x) ^ 2) ^ k * (1 + (env "a" + env "b" * x) ^ 2) := by
    rw [hk, show 2 * ((k : 𝕜) + 1) = ((2 * (k + 1) : ℤ) : 𝕜) by push_cast; rfl, L.pow.pow_int,
      zpow_mul, zpow_ofNat, s2, zpow_add_one₀ w0]
  refine ⟨-((1 + (env "a" + env "b" * x) ^ 2)⁻¹ * env "b"), by tauto, ?_, ?_, ?_, ?_, ?_⟩
  · -- the derivative
    refine ((C.strict hl).comp x (hasStrictDerivAt_affine_inv w1)).congr_deriv ?_
    have w2 : 1 + (env "a" + env "b" * x)⁻¹ ^ 2 ≠ 0 := C.ne _ hl
    generalize env "a" + env "b" * x = w at *
    have w3 : w ^ 2 + 1 ≠ 0 := fun h => w2 (by field_simp; linear_combination h)
    have w4 : 1 + w ^ 2 ≠ 0 := fun h => w3 (by linear_combination h)
    field_simp
    ring
  · exact neg_ne_zero.2 (mul_ne_zero (inv_ne_zero w0) hb)
  · tauto
  · rw [p3, key, hk, L.pow.pow_int, L.pow.pow_int, mul_zpow]
    generalize (-1 * (env "v1" ^ 2 + -1 * (4 * env "v0" * env "v2")) * (4 * env "v2")⁻¹) ^ k = X, (1 + (env "a" + env "b" * x) ^ 2) = V at *
    field_simp
  · tauto

theorem rule27_v2fractional_real : CRule.HoldsFX rule27.heads rule27 .real :=
  ⟨by simp [Supported, rule27.heads], fun E _ =>
    rule27_subst (.realWith E) (.realWith E) (.realWith E)⟩

theorem rule28_v2fractional_real : CRule.HoldsFX rule28.heads rule28 .real :=
  ⟨by simp [Supported, rule28.heads], fun E _ =>
    rule28_subst (.realWith E) (.realWith E) (.realWith E)⟩

/-- Off the branch cut of the arctangent. -/
theorem rule27_v2fractional_complex : CRule.HoldsFX rule27.heads rule27 .complex :=
  holdsFX_offCut_subst (by decide) (by simp [Supported, rule27.heads]) (fun E _ => by
    refine cutThin_of_varies fun env hc t _ e he => ?_
    obtain rfl := List.mem_singleton.1 he
    have hb : env "b" ≠ 0 := ne_of_condF hc "b" (by simp [rule27])
    refine ⟨.of_forall fun v => by simp [rule27, DefinedF, evalF], (varies_one_add_sq
      (((Varies.var t).const_mul hb).const_add (env "a"))
        (.of_forall fun v => by fun_prop)).congr fun v => ?_⟩
    simp [rule27, evalF, (Laws.complexWith E).pow.pow_two])
    fun E _ => rule27_subst (.offLog E) (.offLog E) (FunCalc.offLog E)

/-- Off the branch cut of the arctangent. -/
theorem rule28_v2fractional_complex : CRule.HoldsFX rule28.heads rule28 .complex :=
  holdsFX_offCut_subst (by decide) (by simp [Supported, rule28.heads]) (fun E _ => by
    have K := (Laws.complexWith E).pow
    refine cutThin_of_varies fun env hc t ht e he => ?_
    obtain rfl := List.mem_singleton.1 he
    have hb : env "b" ≠ 0 := ne_of_condF hc "b" (by simp [rule28])
    have h0 : ∀ᶠ v in 𝓝 t, env "a" + env "b" * v ≠ 0 := ht.mono fun v hv => by
      simp only [rule28, Conds, CondVal, CondF, Doms, Dom, val, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, substEnvF, substAtF, List.lookup,
    List.mem_cons, List.not_mem_nil, or_false, or_true, true_or, beq_self_eq_true] at hv
      exact (Laws.complexWith E).ne_of_inv hv.1.1.1
    have h2 : Varies t fun v => (1 + 0 * v) * (env "a" + env "b" * v)⁻¹ :=
      Varies.moebius (by simpa using hb) h0
    refine ⟨h0.mono fun v hv => by simp [rule28, DefinedF, evalF, hv], (varies_one_add_sq h2
      (h0.mono fun v hv => by fun_prop (disch := assumption))).congr fun v => ?_⟩
    simp [rule28, evalF, K.pow_two, K.pow_neg_one])
    fun E _ => rule28_subst (.offLog E) (.offLog E) (FunCalc.offLog E)

end

end OSR.Rubi.S5_3_7
