module

public import OSR.HeadSemantics
public import OSR.Rubi.C9.S9_3.Stated6
public import OSR.Toolkit.EulerSubstitutions
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section

/-! # Rubi section 9.3: Euler's substitutions for a function of `x` and `√(a + b x + c x²)` -/

namespace OSR.Rubi.S9_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type}

theorem rule56_subst [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (Q : RootEdge I) :
    AntiderivSubstHoldsF I P "x" rule56.conditions (away rule56.body [.var "x"]) rule56.result
      rule56.integrals rule56.substs := by
  refine L.subst_one fun env hc => ⟨2, fun x => (-1 * I.root (env "a") 2 + I.root (env "a" + env "b" * x + env "c" * x ^ 2) 2) * x⁻¹,
    fun v => by simp [val], fun x hF => ?_⟩
  have hG := hF.mono fun v hv => (definedF_away _ _ _ _ _).1 ((L.read _ _).2.2 hv)
  replace hG := hG.mono fun v hv => And.intro ((L.read _ _).2.1 hv.1) hv.2
  have hF0 : val I P (Function.update env "x" x) (away rule56.body [.var "x"]) =
      val I P (Function.update env "x" x) rule56.body := by
    rw [← (L.read _ _).1, evalF_away, (L.read _ _).1]
  rw [hF0]
  simp only [rule56, L.pow.pow_two, L.pow.pow_neg_one, L.pow_two_defined, L.pow_neg_one_defined, Conds, CondVal, CondF, Doms, Dom, val, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, substEnvF, substAtF, List.lookup,
    List.mem_cons, List.not_mem_nil, or_false, or_true, true_or, beq_self_eq_true] at hc hG ⊢
  have hr : ∀ᶠ v in 𝓝 x, I.rootDefined (env "a" + env "b" * v + env "c" * v ^ 2) 2 := hG.mono fun v hv => by tauto
  have hf : I.ext.fnDefined "f" [x, I.root (env "a" + env "b" * x + env "c" * x ^ 2) 2] := by
    have := hG.self_of_nhds; tauto
  have hr0 := hr.self_of_nhds
  have x0 : x ≠ 0 := by
    have := hG.self_of_nhds
    simpa [evalF] using (this.2 _ rfl).2
  have hd : env "b" ^ 2 - 4 * env "a" * env "c" ≠ 0 := by
    have := hc.1
    contrapose! this
    linear_combination this
  have ha := L.root_sq (env "a") (by tauto)
  obtain ⟨r1, r2, r3⟩ := quadratic_root L Q hd hr
  have r4 := (r3.const_add (-1 * I.root (env "a") 2)).mul (hasStrictDerivAt_inv x0)
  generalize I.root (env "a" + env "b" * x + env "c" * x ^ 2) 2 = R at *
  generalize hy : (-1 * I.root (env "a") 2 + R) * x⁻¹ = y at *
  obtain ⟨w0, ix, iR, i1⟩ := euler_first hd ha r1 r2 x0 hy.symm
  have w2 : (env "c" + -1 * y ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 w0
  refine ⟨_, by tauto, r4, ?_, ?_, ?_⟩
  · intro h
    rw [h] at i1
    simp at i1
  · rw [ix, iR]
    tauto
  · rw [ix, iR]
    have i3 : (env "c" * I.root (env "a") 2 + -1 * (env "b" * y) + I.root (env "a") 2 * y ^ 2) * ((env "c" + -1 * y ^ 2) ^ 2)⁻¹ = R * (env "c" + -1 * y ^ 2)⁻¹ := by
      rw [← iR, ← inv_pow]
      ring
    generalize I.ext.fn "f" [x, R] = T
    linear_combination (-(2 * T * ((env "b" + 2 * env "c" * x) * (2 * R)⁻¹ * x⁻¹ + (-1 * I.root (env "a") 2 + R) * -(x ^ 2)⁻¹))) * i3 - T * i1

theorem rule57_subst [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (Q : RootEdge I) :
    AntiderivSubstHoldsF I P "x" rule57.conditions rule57.body rule57.result
      rule57.integrals rule57.substs := by
  refine L.subst_one fun env hc => ⟨2, fun x => I.root (env "c") 2 * x + I.root (env "a" + env "b" * x + env "c" * x ^ 2) 2,
    fun v => by simp [val], fun x hF => ?_⟩
  have hG := hF
  simp only [rule57, L.pow.pow_two, L.pow.pow_neg_one, L.pow_two_defined, L.pow_neg_one_defined, Conds, CondVal, CondF, Doms, Dom, val, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, substEnvF, substAtF, List.lookup,
    List.mem_cons, List.not_mem_nil, or_false, or_true, true_or, beq_self_eq_true] at hc hG ⊢
  have hr : ∀ᶠ v in 𝓝 x, I.rootDefined (env "a" + env "b" * v + env "c" * v ^ 2) 2 := hG.mono fun v hv => by tauto
  have hf : I.ext.fnDefined "f" [x, I.root (env "a" + env "b" * x + env "c" * x ^ 2) 2] := by
    have := hG.self_of_nhds; tauto
  have hr0 := hr.self_of_nhds
  have hd : env "b" ^ 2 - 4 * env "a" * env "c" ≠ 0 := by
    have := hc.1
    contrapose! this
    linear_combination this
  have ha := L.root_sq (env "c") (by tauto)
  obtain ⟨r1, r2, r3⟩ := quadratic_root L Q hd hr
  have r4 := ((hasStrictDerivAt_id x).const_mul (I.root (env "c") 2)).add r3
  rw [mul_one] at r4
  generalize I.root (env "a" + env "b" * x + env "c" * x ^ 2) 2 = R at *
  generalize hy : I.root (env "c") 2 * x + R = y at *
  obtain ⟨w0, ix, iR, i1⟩ := euler_second hd ha r1 r2 hy.symm
  have w2 : (env "b" + 2 * I.root (env "c") 2 * y) ^ 2 ≠ 0 := pow_ne_zero 2 w0
  refine ⟨_, by tauto, r4, ?_, ?_, ?_⟩
  · intro h
    rw [h] at i1
    simp at i1
  · rw [ix, iR]
    tauto
  · rw [ix, iR]
    have i3 : (env "a" * I.root (env "c") 2 + env "b" * y + I.root (env "c") 2 * y ^ 2) * ((env "b" + 2 * I.root (env "c") 2 * y) ^ 2)⁻¹ = R * (env "b" + 2 * I.root (env "c") 2 * y)⁻¹ := by
      rw [← iR, ← inv_pow]
      ring
    generalize I.ext.fn "f" [x, R] = T
    linear_combination (-(2 * T * (I.root (env "c") 2 + (env "b" + 2 * env "c" * x) * (2 * R)⁻¹))) * i3 - T * i1

theorem rule58_subst [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (Q : RootEdge I) :
    AntiderivSubstHoldsF I P "x" rule58.conditions rule58.body rule58.result
      rule58.integrals rule58.substs := by
  refine L.subst_one fun env hc => ⟨2, fun x => 2 * env "c" * I.root (env "a" + env "b" * x + env "c" * x ^ 2) 2 * (env "b" + -1 * I.root (env "b" ^ 2 + -1 * (4 * env "a" * env "c")) 2 + 2 * env "c" * x)⁻¹,
    fun v => by simp [val], fun x hF => ?_⟩
  have hG := hF
  simp only [rule58, L.pow.pow_two, L.pow.pow_neg_one, L.pow_two_defined, L.pow_neg_one_defined, Conds, CondVal, CondF, Doms, Dom, val, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, substEnvF, substAtF, List.lookup,
    List.mem_cons, List.not_mem_nil, or_false, or_true, true_or, beq_self_eq_true] at hc hG ⊢
  have hr : ∀ᶠ v in 𝓝 x, I.rootDefined (env "a" + env "b" * v + env "c" * v ^ 2) 2 := hG.mono fun v hv => by tauto
  have hf : I.ext.fnDefined "f" [x, I.root (env "a" + env "b" * x + env "c" * x ^ 2) 2] := by
    have := hG.self_of_nhds; tauto
  have hr0 := hr.self_of_nhds
  have hD : I.root (env "b" ^ 2 + -1 * (4 * env "a" * env "c")) 2 ≠ 0 := by tauto
  have hc0 : env "c" ≠ 0 := by tauto
  have hs := L.root_sq (env "b" ^ 2 + -1 * (4 * env "a" * env "c")) (by tauto)
  have hd : env "b" ^ 2 - 4 * env "a" * env "c" ≠ 0 := by
    have := pow_ne_zero 2 hD
    contrapose! this
    linear_combination hs + this
  obtain ⟨r1, r2, r3⟩ := quadratic_root L Q hd hr
  have p0 := (euler_third hD hs hc0 r1 r2 rfl).1
  have r4 := (r3.const_mul (2 * env "c")).mul
    (hasStrictDerivAt_affine_inv p0)
  replace r4 := r4.congr_deriv (show _ = 2 * env "c" * ((env "b" + 2 * env "c" * x) * (2 * I.root (env "a" + env "b" * x + env "c" * x ^ 2) 2)⁻¹) *
      (env "b" + -1 * I.root (env "b" ^ 2 + -1 * (4 * env "a" * env "c")) 2 + 2 * env "c" * x)⁻¹ + 2 * env "c" * I.root (env "a" + env "b" * x + env "c" * x ^ 2) 2 *
        (-(2 * env "c") * ((env "b" + -1 * I.root (env "b" ^ 2 + -1 * (4 * env "a" * env "c")) 2 + 2 * env "c" * x) ^ 2)⁻¹) by ring)
  generalize I.root (env "a" + env "b" * x + env "c" * x ^ 2) 2 = R at *
  generalize hy : 2 * env "c" * R * (env "b" + -1 * I.root (env "b" ^ 2 + -1 * (4 * env "a" * env "c")) 2 + 2 * env "c" * x)⁻¹ = y at *
  obtain ⟨-, w0, ix, iR, i1⟩ := euler_third hD hs hc0 r1 r2 hy.symm
  have w3 := mul_ne_zero (mul_ne_zero two_ne_zero hc0) w0
  have w2 : (env "c" + -1 * y ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 w0
  refine ⟨_, by tauto, r4, ?_, ?_, ?_⟩
  · intro h
    rw [h] at i1
    simp at i1
  · rw [ix, iR]
    tauto
  · rw [ix, iR]
    have i3 : (-1 * I.root (env "b" ^ 2 + -1 * (4 * env "a" * env "c")) 2 * y) * ((env "c" + -1 * y ^ 2) ^ 2)⁻¹ = R * (env "c" + -1 * y ^ 2)⁻¹ := by
      rw [← iR, ← inv_pow]
      ring
    generalize I.ext.fn "f" [x, R] = T
    linear_combination (-(2 * T * (2 * env "c" * ((env "b" + 2 * env "c" * x) * (2 * R)⁻¹) * (env "b" + -1 * I.root (env "b" ^ 2 + -1 * (4 * env "a" * env "c")) 2 + 2 * env "c" * x)⁻¹ + 2 * env "c" * R * (-(2 * env "c") * ((env "b" + -1 * I.root (env "b" ^ 2 + -1 * (4 * env "a" * env "c")) 2 + 2 * env "c" * x) ^ 2)⁻¹)))) * i3 - T * i1

theorem rule56_v2fractional_real : CRule.HoldsFX rule56.heads rule56 .real :=
  ⟨by simp [Supported, rule56.heads], fun E _ =>
    ⟨excludedIsolated_x _ _, rule56_subst (.realWith E) (.realWith E)⟩⟩

theorem rule56_v2fractional_complex : CRule.HoldsFX rule56.heads rule56 .complex :=
  ⟨by simp [Supported, rule56.heads], fun E _ =>
    ⟨excludedIsolated_x _ _, rule56_subst (.complexWith E) (.complexWith E)⟩⟩

theorem rule57_v2fractional_real : CRule.HoldsFX rule57.heads rule57 .real :=
  ⟨by simp [Supported, rule57.heads], fun E _ =>
    rule57_subst (.realWith E) (.realWith E)⟩

theorem rule57_v2fractional_complex : CRule.HoldsFX rule57.heads rule57 .complex :=
  ⟨by simp [Supported, rule57.heads], fun E _ =>
    rule57_subst (.complexWith E) (.complexWith E)⟩

theorem rule58_v2fractional_real : CRule.HoldsFX rule58.heads rule58 .real :=
  ⟨by simp [Supported, rule58.heads], fun E _ =>
    rule58_subst (.realWith E) (.realWith E)⟩

theorem rule58_v2fractional_complex : CRule.HoldsFX rule58.heads rule58 .complex :=
  ⟨by simp [Supported, rule58.heads], fun E _ =>
    rule58_subst (.complexWith E) (.complexWith E)⟩

end

end OSR.Rubi.S9_3
