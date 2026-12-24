module

public import OSR.Rubi.C5.S5_3_4.Proofs18
public import OSR.Rubi.C5.S5_3_4.Stated
public import OSR.Rubi.C5.S5_3_4.Stated2
public import OSR.Toolkit.CutResultLaws
public import OSR.Toolkit.InverseTangentValues

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: powers of `a + b arctan(c x)` by parts, over ℝ and, off the branch cuts, over ℂ

The other factor is `(f x)^m (d + e x)^q` with any antiderivative, or `1/(x (d + e x))` with a logarithm. -/

namespace OSR.Rubi.S5_3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule9_by_parts [CharZero 𝕜] (L : Laws I P) (ac : ArctanCalc I) :
    AntiderivSharedHoldsF I P "x" rule9.conditions rule9.body rule9.result rule9.integrals := by
  refine L.shared_reduction (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
    (V' := derivative% {rule9 with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.var "I2"))))
    (T' := derivative% {rule9 with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rule9, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, mul_one, IsEmpty.forall_iff, Smooth,
    Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.arctan (env "c" * x))) (env "p") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.arctan (env "c" * x))) (env "p" + -1) = P.pow (env "a" + (env "b" * I.arctan (env "c" * x))) (env "p") * (env "a" + (env "b" * I.arctan (env "c" * x)))⁻¹ := by
    have := L.pow.pow_eq (-1) n0 (rfl : (env "p" + ((-1 : ℤ) : 𝕜)) = env "p" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l0 : I.arctanDefined (env "c" * x) := by tauto
  have z0 : 1 + (env "c" * x) ^ 2 ≠ 0 := ac.ne _ l0
  obtain ⟨s0, o0⟩ := FnDeriv.arctan ac l0 rfl
  have e0 : 1 + (env "c" * x) ^ 2 = 1 + env "c" ^ 2 * x ^ 2 := by ring
  have g0 : 1 + env "c" ^ 2 * x ^ 2 ≠ 0 := fun h => z0 (e0.trans h)
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1

theorem rule9_v2fractional_real : CRule.HoldsFX rule9.heads rule9 .real :=
  ⟨by simp [Supported, rule9.heads], fun E _ => rule9_by_parts (.realWith E) (ArctanCalc.realWith E)⟩

/-- Off the branch cut of the arctangent. -/
theorem rule9_v2fractional_complex : CRule.HoldsFX rule9.heads rule9 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule9.heads]) (fun _ _ => cutThin_arctan _)
    fun E _ => rule9_by_parts (.offLog E) (ArctanCalc.offLog E)

theorem listRule150_by_parts [CharZero 𝕜] (L : Laws I P) (ac : ArctanCalc I) :
    AntiderivSharedHoldsF I P "x" listRule150.conditions listRule150.body listRule150.result listRule150.integrals := by
  refine L.shared_reduction (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
    (V' := derivative% {listRule150 with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.var "I2")))
    (T' := derivative% {listRule150 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [listRule150, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, mul_one, IsEmpty.forall_iff, Smooth,
    Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.arctan (env "c" * x))) (env "p") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.arctan (env "c" * x))) (env "p" + -1) = P.pow (env "a" + (env "b" * I.arctan (env "c" * x))) (env "p") * (env "a" + (env "b" * I.arctan (env "c" * x)))⁻¹ := by
    have := L.pow.pow_eq (-1) n0 (rfl : (env "p" + ((-1 : ℤ) : 𝕜)) = env "p" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l0 : I.arctanDefined (env "c" * x) := by tauto
  have z0 : 1 + (env "c" * x) ^ 2 ≠ 0 := ac.ne _ l0
  obtain ⟨s0, o0⟩ := FnDeriv.arctan ac l0 rfl
  have e0 : 1 + (env "c" * x) ^ 2 = 1 + env "c" ^ 2 * x ^ 2 := by ring
  have g0 : 1 + env "c" ^ 2 * x ^ 2 ≠ 0 := fun h => z0 (e0.trans h)
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1

theorem listRule150_v2fractional_real : CRule.HoldsFX listRule150.heads listRule150 .real :=
  ⟨by simp [Supported, listRule150.heads], fun E _ => listRule150_by_parts (.realWith E) (ArctanCalc.realWith E)⟩

/-- Off the branch cut of the arctangent. -/
theorem listRule150_v2fractional_complex : CRule.HoldsFX listRule150.heads listRule150 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, listRule150.heads]) (fun _ _ => cutThin_arctan _)
    fun E _ => listRule150_by_parts (.offLog E) (ArctanCalc.offLog E)

theorem rule10_by_parts [CharZero 𝕜] (L : Laws I P) (ac : ArctanCalc I) :
    AntiderivSharedHoldsF I P "x" rule10.conditions rule10.body rule10.result rule10.integrals := by
  refine L.shared_reduction (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
    (V' := derivative% {rule10 with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.var "I2")))
    (T' := derivative% {rule10 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rule10, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, mul_one, IsEmpty.forall_iff, Smooth,
    Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.arctan ((env "c" * x)⁻¹))) (env "p") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.arctan ((env "c" * x)⁻¹))) (env "p" + -1) = P.pow (env "a" + (env "b" * I.arctan ((env "c" * x)⁻¹))) (env "p") * (env "a" + (env "b" * I.arctan ((env "c" * x)⁻¹)))⁻¹ := by
    have := L.pow.pow_eq (-1) n0 (rfl : (env "p" + ((-1 : ℤ) : 𝕜)) = env "p" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l0 : I.arctanDefined ((env "c" * x)⁻¹) := by tauto
  have z0 : 1 + ((env "c" * x)⁻¹) ^ 2 ≠ 0 := ac.ne _ l0
  obtain ⟨s0, o0⟩ := FnDeriv.arctan ac l0 rfl
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have e0 : 1 + (env "c" * x)⁻¹ ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)) * ((env "c" * x) ^ 2)⁻¹ := by
    field_simp
    ring
  have g0 : (1 + (env "c" ^ 2 * x ^ 2)) ≠ 0 := fun h => z0 ((e0.trans (by rw [h]; ring)))
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0, e0]; field_simp; ring1)

theorem rule10_v2fractional_real : CRule.HoldsFX rule10.heads rule10 .real :=
  ⟨by simp [Supported, rule10.heads], fun E _ => rule10_by_parts (.realWith E) (ArctanCalc.realWith E)⟩

/-- Off the branch cut of the arctangent. -/
theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule10.heads]) (fun _ _ => cutThin_arccot (by decide))
    fun E _ => rule10_by_parts (.offLog E) (ArctanCalc.offLog E)

theorem listRule151_by_parts [CharZero 𝕜] (L : Laws I P) (ac : ArctanCalc I) :
    AntiderivSharedHoldsF I P "x" listRule151.conditions listRule151.body listRule151.result listRule151.integrals := by
  refine L.shared_reduction (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
    (V' := derivative% {listRule151 with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.var "I2")))
    (T' := derivative% {listRule151 with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [listRule151, Dom, val, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, mul_one, IsEmpty.forall_iff, Smooth,
    Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.arctan ((env "c" * x)⁻¹))) (env "p") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.arctan ((env "c" * x)⁻¹))) (env "p" + -1) = P.pow (env "a" + (env "b" * I.arctan ((env "c" * x)⁻¹))) (env "p") * (env "a" + (env "b" * I.arctan ((env "c" * x)⁻¹)))⁻¹ := by
    have := L.pow.pow_eq (-1) n0 (rfl : (env "p" + ((-1 : ℤ) : 𝕜)) = env "p" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l0 : I.arctanDefined ((env "c" * x)⁻¹) := by tauto
  have z0 : 1 + ((env "c" * x)⁻¹) ^ 2 ≠ 0 := ac.ne _ l0
  obtain ⟨s0, o0⟩ := FnDeriv.arctan ac l0 rfl
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have e0 : 1 + (env "c" * x)⁻¹ ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)) * ((env "c" * x) ^ 2)⁻¹ := by
    field_simp
    ring
  have g0 : (1 + (env "c" ^ 2 * x ^ 2)) ≠ 0 := fun h => z0 ((e0.trans (by rw [h]; ring)))
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0, e0]; field_simp; ring1)

theorem listRule151_v2fractional_real : CRule.HoldsFX listRule151.heads listRule151 .real :=
  ⟨by simp [Supported, listRule151.heads], fun E _ => listRule151_by_parts (.realWith E) (ArctanCalc.realWith E)⟩

/-- Off the branch cut of the arctangent. -/
theorem listRule151_v2fractional_complex : CRule.HoldsFX listRule151.heads listRule151 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, listRule151.heads]) (fun _ _ => cutThin_arccot (by decide))
    fun E _ => listRule151_by_parts (.offLog E) (ArctanCalc.offLog E)

theorem hasDerivAt_mul_const_left (c t : 𝕜) : HasDerivAt (fun v => c * v) c t := by
  simpa using (hasDerivAt_id' t).const_mul c

/-- The derivative of `(a + b arctan w)^p`. -/
theorem hasDerivAt_pow_arctan (L : Laws I P) (A : ArctanCalc I) {w : 𝕜 → 𝕜} {w' a b p t : 𝕜} (hw : HasDerivAt w w' t)
    (hA : I.arctanDefined (w t)) (hP : P.powDefined (a + b * I.arctan (w t)) p) :
    P.powDefined (a + b * I.arctan (w t)) (p + -1) ∧ 1 + w t ^ 2 ≠ 0 ∧
      HasDerivAt (fun v => P.pow (a + b * I.arctan (w v)) p)
        (p * P.pow (a + b * I.arctan (w t)) (p + -1) * (b * ((1 + w t ^ 2)⁻¹ * w'))) t := by
  refine ⟨by simpa using L.pow.shift_defined _ _ (-1) hP, A.ne _ hA, L.deriv_pow ?_ (.inr hP)⟩
  exact (((A.arctan _ hA).comp t hw).const_mul b).const_add a

/-- The logarithmic derivative of `2 - 2/(1 + e x/d) = 2 e x/(d + e x)`. -/
theorem hasDerivAt_two_sub [CharZero 𝕜] {d e t : 𝕜} (d0 : d ≠ 0) (h : d + e * t ≠ 0) (t0 : t ≠ 0) (e0 : e ≠ 0) :
    1 + e * t * d⁻¹ ≠ 0 ∧ 2 * e * d * ((d + e * t) ^ 2)⁻¹ ≠ 0 ∧
      HasDerivAt (fun v => 2 + -2 * (1 + e * v * d⁻¹)⁻¹) (2 * e * d * ((d + e * t) ^ 2)⁻¹) t ∧
        (2 + -2 * (1 + e * t * d⁻¹)⁻¹)⁻¹ * (2 * e * d * ((d + e * t) ^ 2)⁻¹) = d * (t * (d + e * t))⁻¹ := by
  have h1 : 1 + e * t * d⁻¹ = (d + e * t) * d⁻¹ := by field_simp
  have h2 : 1 + e * t * d⁻¹ ≠ 0 := h1 ▸ mul_ne_zero h (inv_ne_zero d0)
  have h3 : 2 + -2 * (1 + e * t * d⁻¹)⁻¹ = 2 * (e * t) * (d + e * t)⁻¹ := by
    rw [h1]
    field_simp
    ring
  have hd : HasDerivAt (fun v => 1 + e * v * d⁻¹) (e * 1 * d⁻¹) t :=
    ((((hasDerivAt_id' t).const_mul e).mul_const d⁻¹).const_add 1)
  refine ⟨h2, by simp [e0, d0, h], (((hd.fun_inv h2).const_mul (-2)).const_add 2).congr_deriv ?_, ?_⟩
  · rw [h1]
    field_simp
  · rw [h3]
    field_simp

theorem rule3_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule3.conditions
    rule3.body rule3.offCutComplex :=
  cutThin_cons_of_deriv (fun env _ => cutThin_arctan _ env (by simp)) fun env hc t hF => by
    simp only [rule3] at hc hF ⊢
    read_rule at hc hF ⊢
    obtain ⟨hcd, e0⟩ := hc
    have d0 : env "d" ≠ 0 := fun h => e0 (by simpa [h] using hcd)
    have key : ∀ᶠ v in 𝓝 t, v ≠ 0 ∧ env "d" + env "e" * v ≠ 0 := hF.mono fun v hv => by
      have h1 : ¬v * (env "d" + env "e" * v) = 0 := by tauto
      exact ⟨left_ne_zero_of_mul h1, right_ne_zero_of_mul h1⟩
    refine ⟨fun v => 2 * env "e" * env "d" * ((env "d" + env "e" * v) ^ 2)⁻¹, key.mono fun v hv => ?_⟩
    obtain ⟨h1, h2, h3, -⟩ := hasDerivAt_two_sub d0 hv.2 hv.1 e0
    exact ⟨⟨d0, h1⟩, h3, h2⟩

/-- Off the branch cuts of the arctangent and of the logarithm in the result. -/
theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex := by
  refine holdsFX_offCut_near_rec (n := "I1") (by decide) rfl (by simp [Supported, rule3.heads])
    (fun E _ => rule3_thin E) fun E _ env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule3, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  have L := Laws.offLog E
  have A := ArctanCalc.offLog E
  obtain ⟨hcd, e0⟩ := hc
  have d0 : env "d" ≠ 0 := fun h => e0 (by simpa [h] using hcd)
  obtain ⟨⟨⟨hA, hP⟩, h1⟩, hS, -⟩ := ht
  have t0 := left_ne_zero_of_mul h1
  have u0 := right_ne_zero_of_mul h1
  have hw := hasDerivAt_mul_const_left (env "c") t
  obtain ⟨g1, g2, g3⟩ := hasDerivAt_pow_arctan L A hw hA (a := env "a") (b := env "b") (p := env "p") hP
  obtain ⟨k1, -, k3, k4⟩ := hasDerivAt_two_sub d0 u0 t0 e0
  have hl := (LogOn.offLog E).comp k3 hS
  rw [k4] at hl
  have sW : (offLog E).lnDefined (2 + -2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹) := hS
  have e1 : 1 + (env "c" * t) ^ 2 = 1 + env "c" ^ 2 * t ^ 2 := by ring
  have g4 : 1 + env "c" ^ 2 * t ^ 2 ≠ 0 := e1 ▸ g2
  have m2 : (-1 : ℂ) * 2 = -2 := by norm_num
  simp only [mul_one, m2]
  refine ⟨_, fun _ => -1 * env "b" * env "c" * env "p" * (env "d")⁻¹, _, fun v z => rfl, (g3.fun_mul hl).mul_const (env "d")⁻¹,
    hasDerivAt_const _ _, by tauto, by tauto, ?_⟩
  beta_reduce
  rw [e1]
  field_simp
  ring

theorem rule4_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule4.conditions
    rule4.body rule4.offCutComplex :=
  cutThin_cons_of_deriv (fun env _ => cutThin_arccot (by decide) env (by simp)) fun env hc t hF => by
    simp only [rule4] at hc hF ⊢
    read_rule at hc hF ⊢
    obtain ⟨hcd, e0⟩ := hc
    have d0 : env "d" ≠ 0 := fun h => e0 (by simpa [h] using hcd)
    have key : ∀ᶠ v in 𝓝 t, v ≠ 0 ∧ env "d" + env "e" * v ≠ 0 := hF.mono fun v hv => by
      have h1 : ¬v * (env "d" + env "e" * v) = 0 := by tauto
      exact ⟨left_ne_zero_of_mul h1, right_ne_zero_of_mul h1⟩
    refine ⟨fun v => 2 * env "e" * env "d" * ((env "d" + env "e" * v) ^ 2)⁻¹, key.mono fun v hv => ?_⟩
    obtain ⟨h1, h2, h3, -⟩ := hasDerivAt_two_sub d0 hv.2 hv.1 e0
    exact ⟨⟨d0, h1⟩, h3, h2⟩

/-- Off the branch cuts of the arctangent and of the logarithm in the result. -/
theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex := by
  refine holdsFX_offCut_near_rec (n := "I1") (by decide) rfl (by simp [Supported, rule4.heads])
    (fun E _ => rule4_thin E) fun E _ env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule4, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  have L := Laws.offLog E
  have A := ArctanCalc.offLog E
  obtain ⟨hcd, e0⟩ := hc
  have d0 : env "d" ≠ 0 := fun h => e0 (by simpa [h] using hcd)
  obtain ⟨⟨⟨hA, hP⟩, h1⟩, hS, -⟩ := ht
  have t0 := left_ne_zero_of_mul h1
  have u0 := right_ne_zero_of_mul h1
  have q0 : env "c" * t ≠ 0 := hA.1
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have hw := (hasDerivAt_mul_const_left (env "c") t).fun_inv q0
  obtain ⟨g1, g2, g3⟩ := hasDerivAt_pow_arctan L A hw hA.2 (a := env "a") (b := env "b") (p := env "p") hP
  obtain ⟨k1, -, k3, k4⟩ := hasDerivAt_two_sub d0 u0 t0 e0
  have hl := (LogOn.offLog E).comp k3 hS
  rw [k4] at hl
  have sW : (offLog E).lnDefined (2 + -2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹) := hS
  have e1 : 1 + (env "c" * t)⁻¹ ^ 2 = (1 + env "c" ^ 2 * t ^ 2) * ((env "c" * t) ^ 2)⁻¹ := by
    field_simp
    ring
  have g4 : 1 + env "c" ^ 2 * t ^ 2 ≠ 0 := fun h => g2 (by rw [e1, h, zero_mul])
  have m2 : (-1 : ℂ) * 2 = -2 := by norm_num
  simp only [mul_one, m2]
  refine ⟨_, fun _ => env "b" * env "c" * env "p" * (env "d")⁻¹, _, fun v z => rfl, (g3.fun_mul hl).mul_const (env "d")⁻¹,
    hasDerivAt_const _ _, by tauto, by tauto, ?_⟩
  beta_reduce
  rw [e1]
  field_simp
  ring

end OSR.Rubi.S5_3_4
