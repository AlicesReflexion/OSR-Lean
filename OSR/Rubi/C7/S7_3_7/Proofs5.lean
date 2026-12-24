module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_3_7.Stated4
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.VariesQuadratic
public import OSR.Toolkit.InverseTangentSubstitution
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.7: a function of an inverse tangent and a power of a quadratic -/

namespace OSR.Rubi.S7_3_7

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type}

theorem rule25_subst [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (C : CoshArctanh I)
    (A : FunCalc I) : AntiderivSubstHoldsF I P "x" rule25.conditions rule25.body rule25.result
      rule25.integrals rule25.substs := by
  refine L.subst_one fun env hc => ⟨P.pow (-1 * (env "v1" ^ 2 + -1 * (4 * env "v0" * env "v2")) * (4 * env "v2")⁻¹) (env "n") * (env "b")⁻¹,
    fun x => I.fn .arctanh (env "a" + env "b" * x), fun v => ?_, fun x hF => ?_⟩
  · simp [val]
  replace hF := hF.self_of_nhds
  simp only [rule25, Conds, CondVal, CondF, Doms, Dom, val, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, substEnvF, substAtF, List.lookup,
    List.mem_cons, List.not_mem_nil, or_false, or_true, true_or, beq_self_eq_true] at hc hF ⊢
  obtain ⟨⟨k, hk⟩, hb, hv, e1, e2, e3⟩ := hc
  have hl : I.fnDefined .arctanh (env "a" + env "b" * x) := by tauto
  obtain ⟨s1, s2⟩ := C.sech A hl
  have h4 : (4 : 𝕜) * env "v2" ≠ 0 := mul_ne_zero (by norm_num) hv
  have key : env "v0" + env "v1" * x + env "v2" * x ^ 2 = (-1 * (env "v1" ^ 2 + -1 * (4 * env "v0" * env "v2")) * (4 * env "v2")⁻¹) *
      (1 - (env "a" + env "b" * x) ^ 2) := by
    rw [mul_right_comm, eq_mul_inv_iff_mul_eq₀ h4]
    linear_combination -e1 - x * e2 - x ^ 2 * e3
  have hp : P.powDefined (env "v0" + env "v1" * x + env "v2" * x ^ 2) (env "n") := by tauto
  have q0 := L.pow.ne_zero _ _ hp
  rw [key] at q0
  have w0 := right_ne_zero_of_mul q0
  have k0 := left_ne_zero_of_mul q0
  have p1 : P.powDefined (-1 * (env "v1" ^ 2 + -1 * (4 * env "v0" * env "v2")) * (4 * env "v2")⁻¹) (env "n") := by
    rw [hk]
    exact L.pow.int_defined _ _ k0
  have s3 : I.fn .sech (I.fn .arctanh (env "a" + env "b" * x)) ≠ 0 := fun h => w0 (by rw [← s2, h]; simp)
  have p2 : P.powDefined (I.fn .sech (I.fn .arctanh (env "a" + env "b" * x))) (2 * (env "n" + 1)) := by
    rw [hk, show 2 * ((k : 𝕜) + 1) = ((2 * (k + 1) : ℤ) : 𝕜) by push_cast; rfl]
    exact L.pow.int_defined _ _ s3
  have p3 : P.pow (I.fn .sech (I.fn .arctanh (env "a" + env "b" * x))) (2 * (env "n" + 1)) = (1 - (env "a" + env "b" * x) ^ 2) ^ k * (1 - (env "a" + env "b" * x) ^ 2) := by
    rw [hk, show 2 * ((k : 𝕜) + 1) = ((2 * (k + 1) : ℤ) : 𝕜) by push_cast; rfl, L.pow.pow_int,
      zpow_mul, zpow_ofNat, s2, zpow_add_one₀ w0]
  refine ⟨(1 - (env "a" + env "b" * x) ^ 2)⁻¹ * env "b", by tauto, ?_, ?_, ?_, ?_, ?_⟩
  · -- the derivative
    exact (C.strict hl).comp x (hasStrictDerivAt_affine _ _ x)
  · exact mul_ne_zero (inv_ne_zero w0) hb
  · tauto
  · rw [p3, key, hk, L.pow.pow_int, L.pow.pow_int, mul_zpow]
    generalize (-1 * (env "v1" ^ 2 + -1 * (4 * env "v0" * env "v2")) * (4 * env "v2")⁻¹) ^ k = X, (1 - (env "a" + env "b" * x) ^ 2) = V at *
    field_simp
  · tauto

theorem rule26_subst [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (C : CoshArctanh I)
    (A : FunCalc I) : AntiderivSubstHoldsF I P "x" rule26.conditions rule26.body rule26.result
      rule26.integrals rule26.substs := by
  refine L.subst_one fun env hc => ⟨P.pow (-1 * (env "v1" ^ 2 + -1 * (4 * env "v0" * env "v2")) * (4 * env "v2")⁻¹) (env "n") * (env "b")⁻¹,
    fun x => I.fn .arctanh (env "a" + env "b" * x)⁻¹, fun v => ?_, fun x hF => ?_⟩
  · simp [val]
  replace hF := hF.self_of_nhds
  simp only [rule26, L.pow.pow_neg_one, Conds, CondVal, CondF, Doms, Dom, val, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, substEnvF, substAtF, List.lookup,
    List.mem_cons, List.not_mem_nil, or_false, or_true, true_or, beq_self_eq_true] at hc hF ⊢
  obtain ⟨⟨k, hk⟩, hb, hv, e1, e2, e3⟩ := hc
  have hl : I.fnDefined .arctanh (env "a" + env "b" * x)⁻¹ := by tauto
  have w1 : env "a" + env "b" * x ≠ 0 := L.ne_of_inv hF.1.1.1
  obtain ⟨s1, s2⟩ := C.csch A hl w1
  have h4 : (4 : 𝕜) * env "v2" ≠ 0 := mul_ne_zero (by norm_num) hv
  have key : env "v0" + env "v1" * x + env "v2" * x ^ 2 = (-1 * (env "v1" ^ 2 + -1 * (4 * env "v0" * env "v2")) * (4 * env "v2")⁻¹) *
      (1 - (env "a" + env "b" * x) ^ 2) := by
    rw [mul_right_comm, eq_mul_inv_iff_mul_eq₀ h4]
    linear_combination -e1 - x * e2 - x ^ 2 * e3
  have hp : P.powDefined (env "v0" + env "v1" * x + env "v2" * x ^ 2) (env "n") := by tauto
  have q0 := L.pow.ne_zero _ _ hp
  rw [key] at q0
  have w0 := right_ne_zero_of_mul q0
  have k0 := left_ne_zero_of_mul q0
  have p1 : P.powDefined (-1 * (env "v1" ^ 2 + -1 * (4 * env "v0" * env "v2")) * (4 * env "v2")⁻¹) (env "n") := by
    rw [hk]
    exact L.pow.int_defined _ _ k0
  have p2 : P.powDefined (-1 * I.fn .csch (I.fn .arctanh (env "a" + env "b" * x)⁻¹) ^ 2) (env "n" + 1) := by
    rw [s2, hk, show (k : 𝕜) + 1 = ((k + 1 : ℤ) : 𝕜) by push_cast; rfl]
    exact L.pow.int_defined _ _ w0
  have p3 : P.pow (-1 * I.fn .csch (I.fn .arctanh (env "a" + env "b" * x)⁻¹) ^ 2) (env "n" + 1) = (1 - (env "a" + env "b" * x) ^ 2) ^ k * (1 - (env "a" + env "b" * x) ^ 2) := by
    rw [s2, hk, show (k : 𝕜) + 1 = ((k + 1 : ℤ) : 𝕜) by push_cast; rfl, L.pow.pow_int,
      zpow_add_one₀ w0]
  refine ⟨(1 - (env "a" + env "b" * x) ^ 2)⁻¹ * env "b", by tauto, ?_, ?_, ?_, ?_, ?_⟩
  · -- the derivative
    refine ((C.strict hl).comp x (hasStrictDerivAt_affine_inv w1)).congr_deriv ?_
    have w2 : 1 - (env "a" + env "b" * x)⁻¹ ^ 2 ≠ 0 := C.arctanh_ne _ hl
    generalize env "a" + env "b" * x = w at *
    have w3 : w ^ 2 - 1 ≠ 0 := fun h => w2 (by field_simp; linear_combination h)
    have w4 : 1 - w ^ 2 ≠ 0 := fun h => w3 (by linear_combination -h)
    field_simp
    ring
  · exact mul_ne_zero (inv_ne_zero w0) hb
  · tauto
  · rw [p3, key, hk, L.pow.pow_int, L.pow.pow_int, mul_zpow]
    generalize (-1 * (env "v1" ^ 2 + -1 * (4 * env "v0" * env "v2")) * (4 * env "v2")⁻¹) ^ k = X, (1 - (env "a" + env "b" * x) ^ 2) = V at *
    field_simp
  · tauto

theorem rule25_v2fractional_real : CRule.HoldsFX rule25.heads rule25 .real :=
  ⟨by simp [Supported, rule25.heads], fun E _ =>
    rule25_subst (.realWith E) (.realWith E) (.realWith E)⟩

theorem rule25_v2fractional_complex : CRule.HoldsFX rule25.heads rule25 .complex :=
  ⟨by simp [Supported, rule25.heads], fun E _ =>
    rule25_subst (.complexWith E) (.complexWith E) (.complexWith E)⟩

theorem rule26_v2fractional_real : CRule.HoldsFX rule26.heads rule26 .real :=
  ⟨by simp [Supported, rule26.heads], fun E _ =>
    rule26_subst (.realWith E) (.realWith E) (.realWith E)⟩

theorem rule26_v2fractional_complex : CRule.HoldsFX rule26.heads rule26 .complex :=
  ⟨by simp [Supported, rule26.heads], fun E _ =>
    rule26_subst (.complexWith E) (.complexWith E) (.complexWith E)⟩

end

end OSR.Rubi.S7_3_7
