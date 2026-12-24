module

public import OSR.Rubi.C9.S9_2.Stated2
public import OSR.Toolkit.LogAbs
public import OSR.Toolkit.EllipticPiComplex
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PiecewiseLinearRoots

@[expose] public section
noncomputable section

/-! # Rubi section 9.2: roots of piecewise linear functions

Rule #6 of the list integrates `1/(u √v)` for piecewise linear `u` and `v`.  Over ℝ the `arctanh`
in its result has no value where `v > (u' v - v' u)/u'`.  Here the result has a logarithm of an
absolute value instead, which has a value wherever the integrand has one.  `rule6` itself is not
stated on the part where its result has a value: `u` and `v` can be defined on the other part only. -/

namespace OSR.Rubi.S9_2
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule6` over ℝ with `ln|(1 + z)/(1 - z)|/2` instead of `arctanh(z)`: it holds on both sides of `z = 1`. -/
def rule6_corrected : CRule := {rule6 with
  id := rule6.id ++ "_corrected"
  result := (.app2 .mul (.app2 .mul (.int (-2)) (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .root (.fn "v" (.args [(.var "x")])) (.int 2)) (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")]))))) (.pow (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.int (-1)))) (.int 2)) (.int (-1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .root (.fn "v" (.args [(.var "x")])) (.int 2)) (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")]))))) (.pow (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.int (-1)))) (.int 2)) (.int (-1)))))) (.int (-1)))))))) (.pow (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")]))))) (.pow (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.int (-1)))) (.int 2))) (.int (-1))))
  offCutReal := []
  offCutComplex := []}

noncomputable def rule6_corrected.heads : List OSR.HeadSem := rule6.heads

/-- The derivative of `ln|(1 + z)/(1 - z)|/2` away from `z = 1` and `z = -1`. -/
theorem log_ratio_deriv {z : ℝ} (h : 1 + -1 * z ^ 2 ≠ 0) :
    (1 + z) * (1 + -1 * z)⁻¹ ≠ 0 ∧ 1 + -1 * z ≠ 0 ∧
      HasDerivAt (fun y => 2⁻¹ * Real.log ((1 + y) * (1 + -1 * y)⁻¹)) (1 + -1 * z ^ 2)⁻¹ z := by
  have h1 : 1 + z ≠ 0 := fun h0 => h (by linear_combination (1 - z) * h0)
  have h2 : 1 + -1 * z ≠ 0 := fun h0 => h (by linear_combination (1 + z) * h0)
  refine ⟨mul_ne_zero h1 (inv_ne_zero h2), h2, ?_⟩
  have d1 := (hasDerivAt_id z).const_add 1
  have d2 := (((hasDerivAt_id z).const_mul (-1)).const_add 1).fun_inv h2
  refine (((d1.fun_mul d2).log (mul_ne_zero h1 (inv_ne_zero h2))).const_mul 2⁻¹).congr_deriv ?_
  rw [show 1 + -1 * z ^ 2 = (1 + z) * (1 + -1 * z) by ring]
  simp only [id_eq]
  generalize hw : 1 + -1 * z = w at *
  field_simp
  rw [← hw]
  ring

theorem rule6_corrected_v2fractional_real :
    CRule.HoldsFX rule6_corrected.heads rule6_corrected .real := by
  refine ⟨by simp [Supported, rule6_corrected.heads, rule6.heads, Heads.derivative, Heads.piecewiseLinear, Heads.above],
    fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have R := EllipticRoot.real E
  have rd := readsDerivative_real (by simp [rule6_corrected.heads, rule6.heads]) hE
  have hP := hE Heads.piecewiseLinear (by simp [rule6_corrected.heads, rule6.heads]) _ rfl
  have hA := hE Heads.above (by simp [rule6_corrected.heads, rule6.heads]) _ rfl
  simp only [rule6_corrected, rule6, CondF, Expr.closed, evalF, DefinedF,
    evalArgsF, DefinedArgsF, ne_eq,
    Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT, toInt?_neg_one, Option.some.injEq, exists_eq_left',
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, ln_abs_real, lnDefined_abs_real, absDefined_real, evalBodies, evalFns, eval, evalArgs, Defined,
    DefinedArgs, DefinedSomewhere, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, K.pow_neg_one] at hcs hF ⊢
  obtain ⟨⟨-, c1⟩, ⟨-, c2⟩, -, c3⟩ := hcs
  obtain ⟨a, a0, hu⟩ := PiecewiseLinear.reads hP rd c1
  obtain ⟨b, b0, hv⟩ := PiecewiseLinear.reads hP rd c2
  replace hu := hu t (hF.mono fun y hy => by tauto)
  replace hv := hv t (hF.mono fun y hy => by tauto)
  have hk := PiecewiseLinear.apart (hu.mono fun y hy => hy.1) (hv.mono fun y hy => hy.1)
  have c3 := (hA _ _).1 c3
  have hF0 : ∀ᶠ y in 𝓝 t, (Interp.real.withExt E).ext.fn "u" [y] ≠ 0 ∧ RootOK (Interp.real.withExt E) ((Interp.real.withExt E).ext.fn "v" [y]) := hF.mono fun y hy => by
    have h := K.ne_of_closed_neg_one hy.2
    exact ⟨left_ne_zero_of_mul h, .of_ne R hy.1.2.2 (right_ne_zero_of_mul h)⟩
  obtain ⟨r, r0, hr⟩ := c3 t trivial (by
    obtain ⟨-, e1, u1⟩ := hu.self_of_nhds
    obtain ⟨-, e2, v1⟩ := hv.self_of_nhds
    simp only [e1]
    tauto)
  simp only [hu.self_of_nhds.2.1, hv.self_of_nhds.2.1, RCLike.ofReal_real_eq_id, id_eq] at hr
  have hκ : ∀ᶠ y in 𝓝 t, -1 * (b * (Interp.real.withExt E).ext.fn "u" [y] + -1 * a * (Interp.real.withExt E).ext.fn "v" [y]) * a⁻¹ = r :=
    hk.mono fun y hy => by rw [hy]; linear_combination hr
  obtain ⟨d1, n1⟩ := R.pos _ (show (0 : ℝ) < r from r0)
  have q0 := R.root_ne d1 n1
  have hq := R.sq _ d1
  have hz : ∀ᶠ y in 𝓝 t, 1 + -1 * ((Interp.real.withExt E).root ((Interp.real.withExt E).ext.fn "v" [y]) 2 * ((Interp.real.withExt E).root r 2)⁻¹) ^ 2 ≠ 0 := by
    filter_upwards [hu, hv, hF0, hκ] with y h1 h2 h3 h4
    rw [mul_pow, inv_pow, hq, R.sq _ h3.2.1]
    have h6 : b * (Interp.real.withExt E).ext.fn "u" [y] + -1 * a * (Interp.real.withExt E).ext.fn "v" [y] = -1 * (a * r) := by
      rw [← h4]; field_simp
    intro h
    refine mul_ne_zero b0 h3.1 ?_
    have h7 : r + -1 * (Interp.real.withExt E).ext.fn "v" [y] = 0 := by
      have := congrArg (· * r) h
      field_simp at this
      linear_combination this
    linear_combination h6 - a * h7
  refine ⟨?_, ?_⟩
  · filter_upwards [hu, hv, hF, hκ, hz] with y h1 h2 h3 h4 h5
    obtain ⟨n2, n3, -⟩ := log_ratio_deriv h5
    obtain ⟨-, e1, u1⟩ := h1
    obtain ⟨-, e2, v1⟩ := h2
    rw [e1, e2, h4]
    have h6 := mul_ne_zero a0 q0
    have two : (2 : ℝ) ≠ 0 := two_ne_zero
    tauto
  · have h := linear_root_deriv (u := fun y => (Interp.real.withExt E).ext.fn "u" [y]) (v := fun y => (Interp.real.withExt E).ext.fn "v" [y]) (ε := -1)
      (k := -1 * r) R InvCalc.real.root hF0.self_of_nhds.1 hv.self_of_nhds.1 hF0.self_of_nhds.2 a0 b0 (by norm_num) q0
      (by rw [hq]; ring) (by rw [← hκ.self_of_nhds]; field_simp) (log_ratio_deriv hz.self_of_nhds).2.2
    refine (h.congr_deriv (one_mul _).symm).congr_of_eventuallyEq ?_
    filter_upwards [hu, hv, hκ] with y h1 h2 h4
    rw [h1.2.1, h2.2.1, h4]
    ring

end
end OSR.Rubi.S9_2
