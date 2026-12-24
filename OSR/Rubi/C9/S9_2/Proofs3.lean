module

public import OSR.Rubi.C9.S9_2.Stated2
public import OSR.Toolkit.EllipticPiComplex
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PiecewiseLinearRoots

@[expose] public section
noncomputable section

/-! # Rubi section 9.2: roots of piecewise linear functions

`1/(u √v)` and `1/(√u √v)` for piecewise linear `u` and `v` (rules #5, #6, #9, and #10 of the
list).  Rule #6 is proved over ℂ only: over ℝ its `arctanh` has no value where
`v > (u' v - v' u)/u'`. -/

namespace OSR.Rubi.S9_2
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule5_near (K : PowerCalc I P) (R : EllipticRoot I P) (rd : ReadsDerivative I)
    (hP : I.ext.Gives Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning)
    (hA : I.ext.Gives Heads.above.sym Heads.aboveMeaning)
    (hlt : ∀ r : ℝ, 0 < r → I.lt 0 (r : 𝕜))
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    (env : String → 𝕜) (t : 𝕜) (hcs : ∀ c ∈ rule5.conditions, CondF I P env c)
    (hF : ∀ᶠ y in 𝓝 t, DefinedF I P (Function.update env "x" y) rule5.body)
    (hg : ∀ᶠ y in 𝓝 t, ∀ z : 𝕜, 1 + 1 * z ^ 2 =
        evalF I P (Function.update env "x" y) (rule5.offCutComplex.headD (.int 0)) →
        I.arctanDefined z ∧ HasDerivAt I.arctan (1 + 1 * z ^ 2)⁻¹ z) :
    (∀ᶠ y in 𝓝 t, DefinedF I P (Function.update env "x" y) rule5.result) ∧
      HasDerivAt (fun y => evalF I P (Function.update env "x" y) rule5.result)
        (evalF I P (Function.update env "x" t) rule5.body) t := by
  simp only [rule5, List.headD_cons, CondF, Expr.closed, evalF, DefinedF,
    evalArgsF, DefinedArgsF, ne_eq,
    Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT, toInt?_neg_one, Option.some.injEq, exists_eq_left',
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, evalBodies, evalFns, eval, evalArgs, Defined,
    DefinedArgs, DefinedSomewhere, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, K.pow_neg_one] at hcs hF hg ⊢
  obtain ⟨⟨-, c1⟩, ⟨-, c2⟩, -, c3⟩ := hcs
  obtain ⟨a, a0, hu⟩ := PiecewiseLinear.reads hP rd c1
  obtain ⟨b, b0, hv⟩ := PiecewiseLinear.reads hP rd c2
  replace hu := hu t (hF.mono fun y hy => by tauto)
  replace hv := hv t (hF.mono fun y hy => by tauto)
  have hk := PiecewiseLinear.apart (hu.mono fun y hy => hy.1) (hv.mono fun y hy => hy.1)
  have c3 := (hA _ _).1 c3
  have hF0 : ∀ᶠ y in 𝓝 t, I.ext.fn "u" [y] ≠ 0 ∧ RootOK I (I.ext.fn "v" [y]) := hF.mono fun y hy => by
    have h := K.ne_of_closed_neg_one hy.2
    exact ⟨left_ne_zero_of_mul h, .of_ne R hy.1.2.2 (right_ne_zero_of_mul h)⟩
  obtain ⟨r, r0, hr⟩ := c3 t (by
    obtain ⟨-, e1, u1⟩ := hu.self_of_nhds
    obtain ⟨-, e2, v1⟩ := hv.self_of_nhds
    simp only [e1]
    tauto) trivial
  simp only [hu.self_of_nhds.2.1, hv.self_of_nhds.2.1] at hr
  have hκ : ∀ᶠ y in 𝓝 t, (b * I.ext.fn "u" [y] + -1 * a * I.ext.fn "v" [y]) * a⁻¹ = (r : 𝕜) :=
    hk.mono fun y hy => by rw [hy, hr, zero_add]
  obtain ⟨d1, n1⟩ := R.pos _ (hlt r r0)
  have q0 := R.root_ne d1 n1
  have hq := R.sq _ d1
  have hz : ∀ᶠ y in 𝓝 t, I.arctanDefined (I.root (I.ext.fn "v" [y]) 2 * (I.root (r : 𝕜) 2)⁻¹) ∧
      HasDerivAt I.arctan (1 + 1 * (I.root (I.ext.fn "v" [y]) 2 * (I.root (r : 𝕜) 2)⁻¹) ^ 2)⁻¹
        (I.root (I.ext.fn "v" [y]) 2 * (I.root (r : 𝕜) 2)⁻¹) := by
    filter_upwards [hu, hv, hF0, hκ, hg] with y h1 h2 h3 h4 h5
    refine h5 _ ?_
    rw [h1.2.1, h2.2.1, mul_pow, inv_pow, hq, R.sq _ h3.2.1]
    have h6 : b * I.ext.fn "u" [y] + -1 * a * I.ext.fn "v" [y] = 1 * (a * r) := by
      rw [← h4]; field_simp
    rw [h6]
    field_simp
    linear_combination -h6
  refine ⟨?_, ?_⟩
  · filter_upwards [hu, hv, hF, hκ, hz] with y h1 h2 h3 h4 h5
    obtain ⟨-, e1, u1⟩ := h1
    obtain ⟨-, e2, v1⟩ := h2
    rw [e1, e2, h4]
    have h6 := mul_ne_zero a0 q0
    tauto
  · have h := linear_root_deriv (u := fun y => I.ext.fn "u" [y]) (v := fun y => I.ext.fn "v" [y]) (ε := 1)
      (k := 1 * r) R Rt hF0.self_of_nhds.1 hv.self_of_nhds.1 hF0.self_of_nhds.2 a0 b0 (by norm_num) q0
      (by rw [hq]; ring) (by rw [← hκ.self_of_nhds]; field_simp) hz.self_of_nhds.2
    refine (h.congr_deriv (one_mul _).symm).congr_of_eventuallyEq ?_
    filter_upwards [hu, hv, hκ] with y h1 h2 h4
    rw [h1.2.1, h2.2.1, h4]
    ring

/-- RUBI 9.2 #5, over ℝ. -/
theorem rule5_v2fractional_real : CRule.HoldsFX rule5.heads rule5 .real := by
  refine ⟨by simp [Supported, rule5.heads, Heads.derivative, Heads.piecewiseLinear, Heads.above], fun E hE => ?_⟩
  intro env hcs t hF
  exact rule5_near (.realWith E) (.real E) (readsDerivative_real (by simp [rule5.heads]) hE)
    (hE Heads.piecewiseLinear (by simp [rule5.heads]) _ rfl) (hE Heads.above (by simp [rule5.heads]) _ rfl)
    (fun _ h => h) InvCalc.real.root env t hcs hF (.of_forall fun y z _ => arctan_off_real E z)

theorem rule5_thin (E : Ext ℂ) (hE : E.Admits HeadSem.complex rule5.heads) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
      rule5.conditions rule5.body rule5.offCutComplex := by
  refine cutThin_mixed fun env hcs t hF e he => ?_
  have K := PowerCalc.complexWith E
  have R := EllipticRoot.complex E
  have rd := readsDerivative_complex (by simp [rule5.heads]) hE
  have hP := hE Heads.piecewiseLinear (by simp [rule5.heads]) _ rfl
  have hA := hE Heads.above (by simp [rule5.heads]) _ rfl
  obtain rfl : e = rule5.offCutComplex.headD (.int 0) := by simpa [rule5] using he
  simp only [rule5, List.headD_cons, CondF, Expr.closed, evalF, DefinedF,
    evalArgsF, DefinedArgsF, ne_eq,
    Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT, toInt?_neg_one, Option.some.injEq, exists_eq_left',
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, evalBodies, evalFns, eval, evalArgs, Defined,
    DefinedArgs, DefinedSomewhere, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, K.pow_neg_one] at hcs hF ⊢
  obtain ⟨⟨-, c1⟩, ⟨-, c2⟩, -, c3⟩ := hcs
  obtain ⟨a, a0, hu⟩ := PiecewiseLinear.reads hP rd c1
  obtain ⟨b, b0, hv⟩ := PiecewiseLinear.reads hP rd c2
  replace hu := hu t (hF.mono fun y hy => by tauto)
  replace hv := hv t (hF.mono fun y hy => by tauto)
  have hk := PiecewiseLinear.apart (hu.mono fun y hy => hy.1) (hv.mono fun y hy => hy.1)
  have c3 := (hA _ _).1 c3
  have hD0 : b * (Interp.complex.withExt E).ext.fn "u" [t] + -1 * a * (Interp.complex.withExt E).ext.fn "v" [t] ≠ 0 := fun h => by
    obtain ⟨-, e1, u1⟩ := hu.self_of_nhds
    obtain ⟨-, e2, v1⟩ := hv.self_of_nhds
    obtain ⟨r, r0, hr⟩ := c3 t (by simp only [e1]; tauto) trivial
    simp only [e1, e2] at hr
    rw [h] at hr
    refine r0.ne' ?_
    simpa using hr.symm
  refine ⟨?_, .inl ⟨fun _ => b * a * (b * (Interp.complex.withExt E).ext.fn "u" [t] + -1 * a * (Interp.complex.withExt E).ext.fn "v" [t])⁻¹, ?_⟩⟩
  · filter_upwards [hu, hv, hk] with y h1 h2 h4
    obtain ⟨-, e1, u1⟩ := h1
    obtain ⟨-, e2, v1⟩ := h2
    rw [e1, e2, h4]
    tauto
  · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [hu, (hu.and (hv.and hk)).eventually_nhds] with y h1 h2
    refine ⟨((h1.1.const_mul b).mul_const _).congr_of_eventuallyEq ?_,
      mul_ne_zero (mul_ne_zero b0 a0) (inv_ne_zero hD0)⟩
    filter_upwards [h2] with w hw
    simp only [hw.1.2.1, hw.2.1.2.1, hw.2.2]

/-- RUBI 9.2 #5, over ℂ, off the cuts of the arctan in the result. -/
theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex := by
  refine holdsFX_offCut_plain rfl rfl (by simp [rule5])
    (by simp [Supported, rule5.heads, Heads.derivative, Heads.piecewiseLinear, Heads.above])
    (fun E hE => rule5_thin E hE) fun E hE env hcs t hF hC => ?_
  exact rule5_near (.complexWith E) (.complex E) (readsDerivative_complex (by simp [rule5.heads]) hE)
    (hE Heads.piecewiseLinear (by simp [rule5.heads]) _ rfl) (hE Heads.above (by simp [rule5.heads]) _ rfl)
    (fun r h => ⟨rfl, Complex.ofReal_im r, by simpa using h⟩) InvCalc.complex.root env t hcs hF
    (hC.mono fun y hy z hz => arctan_off_complex E (by rw [hz]; exact hy _ (by simp [rule5])))

theorem rule6_near (K : PowerCalc I P) (R : EllipticRoot I P) (rd : ReadsDerivative I)
    (hP : I.ext.Gives Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning)
    (hA : I.ext.Gives Heads.above.sym Heads.aboveMeaning)
    (hlt : ∀ r : ℝ, 0 < r → I.lt 0 (r : 𝕜))
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    (env : String → 𝕜) (t : 𝕜) (hcs : ∀ c ∈ rule6.conditions, CondF I P env c)
    (hF : ∀ᶠ y in 𝓝 t, DefinedF I P (Function.update env "x" y) rule6.body)
    (hg : ∀ᶠ y in 𝓝 t, ∀ z : 𝕜, 1 + -1 * z ^ 2 =
        evalF I P (Function.update env "x" y) (rule6.offCutComplex.headD (.int 0)) →
        I.fnDefined .arctanh z ∧ HasDerivAt (I.fn .arctanh) (1 + -1 * z ^ 2)⁻¹ z) :
    (∀ᶠ y in 𝓝 t, DefinedF I P (Function.update env "x" y) rule6.result) ∧
      HasDerivAt (fun y => evalF I P (Function.update env "x" y) rule6.result)
        (evalF I P (Function.update env "x" t) rule6.body) t := by
  simp only [rule6, List.headD_cons, CondF, Expr.closed, evalF, DefinedF,
    evalArgsF, DefinedArgsF, ne_eq,
    Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT, toInt?_neg_one, Option.some.injEq, exists_eq_left',
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, evalBodies, evalFns, eval, evalArgs, Defined,
    DefinedArgs, DefinedSomewhere, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, K.pow_neg_one] at hcs hF hg ⊢
  obtain ⟨⟨-, c1⟩, ⟨-, c2⟩, -, c3⟩ := hcs
  obtain ⟨a, a0, hu⟩ := PiecewiseLinear.reads hP rd c1
  obtain ⟨b, b0, hv⟩ := PiecewiseLinear.reads hP rd c2
  replace hu := hu t (hF.mono fun y hy => by tauto)
  replace hv := hv t (hF.mono fun y hy => by tauto)
  have hk := PiecewiseLinear.apart (hu.mono fun y hy => hy.1) (hv.mono fun y hy => hy.1)
  have c3 := (hA _ _).1 c3
  have hF0 : ∀ᶠ y in 𝓝 t, I.ext.fn "u" [y] ≠ 0 ∧ RootOK I (I.ext.fn "v" [y]) := hF.mono fun y hy => by
    have h := K.ne_of_closed_neg_one hy.2
    exact ⟨left_ne_zero_of_mul h, .of_ne R hy.1.2.2 (right_ne_zero_of_mul h)⟩
  obtain ⟨r, r0, hr⟩ := c3 t trivial (by
    obtain ⟨-, e1, u1⟩ := hu.self_of_nhds
    obtain ⟨-, e2, v1⟩ := hv.self_of_nhds
    simp only [e1]
    tauto)
  simp only [hu.self_of_nhds.2.1, hv.self_of_nhds.2.1] at hr
  have hκ : ∀ᶠ y in 𝓝 t, -1 * (b * I.ext.fn "u" [y] + -1 * a * I.ext.fn "v" [y]) * a⁻¹ = (r : 𝕜) :=
    hk.mono fun y hy => by rw [hy]; linear_combination hr
  obtain ⟨d1, n1⟩ := R.pos _ (hlt r r0)
  have q0 := R.root_ne d1 n1
  have hq := R.sq _ d1
  have hz : ∀ᶠ y in 𝓝 t, I.fnDefined .arctanh (I.root (I.ext.fn "v" [y]) 2 * (I.root (r : 𝕜) 2)⁻¹) ∧
      HasDerivAt (I.fn .arctanh) (1 + -1 * (I.root (I.ext.fn "v" [y]) 2 * (I.root (r : 𝕜) 2)⁻¹) ^ 2)⁻¹
        (I.root (I.ext.fn "v" [y]) 2 * (I.root (r : 𝕜) 2)⁻¹) := by
    filter_upwards [hu, hv, hF0, hκ, hg] with y h1 h2 h3 h4 h5
    refine h5 _ ?_
    rw [h1.2.1, h2.2.1, mul_pow, inv_pow, hq, R.sq _ h3.2.1]
    have h6 : b * I.ext.fn "u" [y] + -1 * a * I.ext.fn "v" [y] = -1 * (a * r) := by
      rw [← h4]; field_simp
    rw [h6]
    field_simp
    linear_combination h6
  refine ⟨?_, ?_⟩
  · filter_upwards [hu, hv, hF, hκ, hz] with y h1 h2 h3 h4 h5
    obtain ⟨-, e1, u1⟩ := h1
    obtain ⟨-, e2, v1⟩ := h2
    rw [e1, e2, h4]
    have h6 := mul_ne_zero a0 q0
    tauto
  · have h := linear_root_deriv (u := fun y => I.ext.fn "u" [y]) (v := fun y => I.ext.fn "v" [y]) (ε := -1)
      (k := -1 * r) R Rt hF0.self_of_nhds.1 hv.self_of_nhds.1 hF0.self_of_nhds.2 a0 b0 (by norm_num) q0
      (by rw [hq]; ring) (by rw [← hκ.self_of_nhds]; field_simp) hz.self_of_nhds.2
    refine (h.congr_deriv (one_mul _).symm).congr_of_eventuallyEq ?_
    filter_upwards [hu, hv, hκ] with y h1 h2 h4
    rw [h1.2.1, h2.2.1, h4]
    ring

theorem rule6_thin (E : Ext ℂ) (hE : E.Admits HeadSem.complex rule6.heads) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
      rule6.conditions rule6.body rule6.offCutComplex := by
  refine cutThin_mixed fun env hcs t hF e he => ?_
  have K := PowerCalc.complexWith E
  have R := EllipticRoot.complex E
  have rd := readsDerivative_complex (by simp [rule6.heads]) hE
  have hP := hE Heads.piecewiseLinear (by simp [rule6.heads]) _ rfl
  have hA := hE Heads.above (by simp [rule6.heads]) _ rfl
  obtain rfl : e = rule6.offCutComplex.headD (.int 0) := by simpa [rule6] using he
  simp only [rule6, List.headD_cons, CondF, Expr.closed, evalF, DefinedF,
    evalArgsF, DefinedArgsF, ne_eq,
    Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT, toInt?_neg_one, Option.some.injEq, exists_eq_left',
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, evalBodies, evalFns, eval, evalArgs, Defined,
    DefinedArgs, DefinedSomewhere, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, K.pow_neg_one] at hcs hF ⊢
  obtain ⟨⟨-, c1⟩, ⟨-, c2⟩, -, c3⟩ := hcs
  obtain ⟨a, a0, hu⟩ := PiecewiseLinear.reads hP rd c1
  obtain ⟨b, b0, hv⟩ := PiecewiseLinear.reads hP rd c2
  replace hu := hu t (hF.mono fun y hy => by tauto)
  replace hv := hv t (hF.mono fun y hy => by tauto)
  have hk := PiecewiseLinear.apart (hu.mono fun y hy => hy.1) (hv.mono fun y hy => hy.1)
  have c3 := (hA _ _).1 c3
  have hD0 : b * (Interp.complex.withExt E).ext.fn "u" [t] + -1 * a * (Interp.complex.withExt E).ext.fn "v" [t] ≠ 0 := fun h => by
    obtain ⟨-, e1, u1⟩ := hu.self_of_nhds
    obtain ⟨-, e2, v1⟩ := hv.self_of_nhds
    obtain ⟨r, r0, hr⟩ := c3 t trivial (by simp only [e1]; tauto)
    simp only [e1, e2] at hr
    rw [h] at hr
    refine r0.ne' ?_
    simpa using hr.symm
  refine ⟨?_, .inl ⟨fun _ => b * a * (b * (Interp.complex.withExt E).ext.fn "u" [t] + -1 * a * (Interp.complex.withExt E).ext.fn "v" [t])⁻¹, ?_⟩⟩
  · filter_upwards [hu, hv, hk] with y h1 h2 h4
    obtain ⟨-, e1, u1⟩ := h1
    obtain ⟨-, e2, v1⟩ := h2
    rw [e1, e2, h4]
    tauto
  · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [hu, (hu.and (hv.and hk)).eventually_nhds] with y h1 h2
    refine ⟨((h1.1.const_mul b).mul_const _).congr_of_eventuallyEq ?_,
      mul_ne_zero (mul_ne_zero b0 a0) (inv_ne_zero hD0)⟩
    filter_upwards [h2] with w hw
    simp only [hw.1.2.1, hw.2.1.2.1, hw.2.2]

/-- RUBI 9.2 #6, over ℂ, off the cuts of the arctanh in the result. -/
theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex := by
  refine holdsFX_offCut_plain rfl rfl (by simp [rule6])
    (by simp [Supported, rule6.heads, Heads.derivative, Heads.piecewiseLinear, Heads.above])
    (fun E hE => rule6_thin E hE) fun E hE env hcs t hF hC => ?_
  exact rule6_near (.complexWith E) (.complex E) (readsDerivative_complex (by simp [rule6.heads]) hE)
    (hE Heads.piecewiseLinear (by simp [rule6.heads]) _ rfl) (hE Heads.above (by simp [rule6.heads]) _ rfl)
    (fun r h => ⟨rfl, Complex.ofReal_im r, by simpa using h⟩) InvCalc.complex.root env t hcs hF
    (hC.mono fun y hy z hz => arctanh_off_complex E (by rw [hz]; exact hy _ (by simp [rule6])))

theorem rule9_near (K : PowerCalc I P) (R : EllipticRoot I P) (rd : ReadsDerivative I)
    (hP : I.ext.Gives Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning)
    (hA : I.ext.Gives Heads.above.sym Heads.aboveMeaning)
    (hlt : ∀ r : ℝ, 0 < r → I.lt 0 (r : 𝕜))
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    (env : String → 𝕜) (t : 𝕜) (hcs : ∀ c ∈ rule9.conditions, CondF I P env c)
    (hF : ∀ᶠ y in 𝓝 t, DefinedF I P (Function.update env "x" y) rule9.body)
    (hg : ∀ᶠ y in 𝓝 t, ∀ (z : 𝕜) (r : ℝ), 0 < r → RootOK I (I.ext.fn "v" [y]) → 1 + -1 * z ^ 2 = (r : 𝕜) * (I.ext.fn "v" [y])⁻¹ →
        1 + -1 * z ^ 2 =
        evalF I P (Function.update env "x" y) (rule9.offCutComplex.headD (.int 0)) →
        I.fnDefined .arctanh z ∧ HasDerivAt (I.fn .arctanh) (1 + -1 * z ^ 2)⁻¹ z) :
    (∀ᶠ y in 𝓝 t, DefinedF I P (Function.update env "x" y) rule9.result) ∧
      HasDerivAt (fun y => evalF I P (Function.update env "x" y) rule9.result)
        (evalF I P (Function.update env "x" t) rule9.body) t := by
  simp only [rule9, List.headD_cons, CondF, Expr.closed, evalF, DefinedF,
    evalArgsF, DefinedArgsF, ne_eq,
    Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT, toInt?_neg_one, Option.some.injEq, exists_eq_left',
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, evalBodies, evalFns, eval, evalArgs, Defined,
    DefinedArgs, DefinedSomewhere, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, K.pow_neg_one] at hcs hF hg ⊢
  obtain ⟨⟨-, c1⟩, ⟨-, c2⟩, ⟨-, c3⟩, -, c4⟩ := hcs
  obtain ⟨a, a0, hu⟩ := PiecewiseLinear.reads hP rd c1
  obtain ⟨b, b0, hv⟩ := PiecewiseLinear.reads hP rd c2
  replace hu := hu t (hF.mono fun y hy => by tauto)
  replace hv := hv t (hF.mono fun y hy => by tauto)
  have hk := PiecewiseLinear.apart (hu.mono fun y hy => hy.1) (hv.mono fun y hy => hy.1)
  have c3 := (hA _ _).1 c3
  have c4 := (hA _ _).1 c4
  have hF0 : ∀ᶠ y in 𝓝 t, RootOK I (I.ext.fn "u" [y]) ∧ RootOK I (I.ext.fn "v" [y]) := hF.mono fun y hy => by
    have h := K.ne_of_closed_neg_one hy.2
    exact ⟨.of_ne R hy.1.1.2 (left_ne_zero_of_mul h), .of_ne R hy.1.2.2 (right_ne_zero_of_mul h)⟩
  obtain ⟨-, e1, u1⟩ := hu.self_of_nhds
  obtain ⟨-, e2, v1⟩ := hv.self_of_nhds
  obtain ⟨s, s0, hs⟩ := c3 t (by tauto) trivial
  simp only [e1, e2] at hs
  replace hs : a * b = (s : 𝕜) := by linear_combination hs
  obtain ⟨r, r0, hr⟩ := c4 t trivial (by simp only [e1]; tauto)
  simp only [e1, e2] at hr
  have hκ : ∀ᶠ y in 𝓝 t, b * I.ext.fn "u" [y] + -1 * a * I.ext.fn "v" [y] = -(a * r) := hk.mono fun y hy => by
    rw [hy]
    field_simp at hr
    linear_combination -hr
  have hD : ∀ᶠ y in 𝓝 t, b * I.ext.fn "u" [y] + -1 * a * I.ext.fn "v" [y] ≠ 0 := hκ.mono fun y hy => by
    rw [hy]
    exact neg_ne_zero.2 (mul_ne_zero a0 (by exact_mod_cast r0.ne'))
  obtain ⟨d1, n1⟩ := R.pos _ (hlt s s0)
  have q0 := R.root_ne d1 n1
  have hq := R.sq _ d1
  have hz : ∀ᶠ y in 𝓝 t, I.fnDefined .arctanh (I.root (s : 𝕜) 2 * I.root (I.ext.fn "u" [y]) 2 *
        (a * I.root (I.ext.fn "v" [y]) 2)⁻¹) ∧
      HasDerivAt (I.fn .arctanh) (1 + -1 * (I.root (s : 𝕜) 2 * I.root (I.ext.fn "u" [y]) 2 *
        (a * I.root (I.ext.fn "v" [y]) 2)⁻¹) ^ 2)⁻¹ (I.root (s : 𝕜) 2 * I.root (I.ext.fn "u" [y]) 2 *
          (a * I.root (I.ext.fn "v" [y]) 2)⁻¹) := by
    filter_upwards [hu, hv, hF0, hκ, hg] with y h1 h2 h3 h4 h5
    have v0 := h3.2.2
    have h6 : 1 + -1 * (I.root (s : 𝕜) 2 * I.root (I.ext.fn "u" [y]) 2 * (a * I.root (I.ext.fn "v" [y]) 2)⁻¹) ^ 2 =
        1 + -1 * b * I.ext.fn "u" [y] * (a * I.ext.fn "v" [y])⁻¹ := by
      rw [mul_pow, mul_pow, inv_pow, mul_pow, hq, R.sq _ h3.1.1, R.sq _ h3.2.1, ← hs]
      field_simp
    refine h5 _ r r0 h3.2 ?_ (by rw [h6, h1.2.1, h2.2.1])
    rw [h6]
    field_simp
    linear_combination -h4
  refine ⟨?_, ?_⟩
  · filter_upwards [hu, hv, hF, hF0, hz] with y h1 h2 h3 h4 h5
    obtain ⟨-, e1, u1⟩ := h1
    obtain ⟨-, e2, v1⟩ := h2
    rw [e1, e2, hs]
    have h6 := mul_ne_zero a0 (h4.2.ne R)
    tauto
  · have h := linear_roots_deriv (u := fun y => I.ext.fn "u" [y]) (v := fun y => I.ext.fn "v" [y]) (ε := -1)
      R Rt hu.self_of_nhds.1 hv.self_of_nhds.1 hF0.self_of_nhds.1 hF0.self_of_nhds.2 a0 (by norm_num) q0
      (by rw [hq, ← hs]; ring) hD.self_of_nhds hz.self_of_nhds.2
    refine (h.congr_deriv (one_mul _).symm).congr_of_eventuallyEq ?_
    filter_upwards [hu, hv] with y h1 h2
    rw [h1.2.1, h2.2.1, hs]

/-- RUBI 9.2 #9, over ℝ. -/
theorem rule9_v2fractional_real : CRule.HoldsFX rule9.heads rule9 .real := by
  refine ⟨by simp [Supported, rule9.heads, Heads.derivative, Heads.piecewiseLinear, Heads.above], fun E hE => ?_⟩
  intro env hcs t hF
  exact rule9_near (.realWith E) (.real E) (readsDerivative_real (by simp [rule9.heads]) hE)
    (hE Heads.piecewiseLinear (by simp [rule9.heads]) _ rfl) (hE Heads.above (by simp [rule9.heads]) _ rfl)
    (fun _ h => h) InvCalc.real.root env t hcs hF (.of_forall fun y z r r0 h1 h2 _ =>
      arctanh_off_real E (by rw [h2]; exact mul_pos r0 (inv_pos.2 (real_pos_of_rootOK h1))))

theorem rule9_thin (E : Ext ℂ) (hE : E.Admits HeadSem.complex rule9.heads) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
      rule9.conditions rule9.body rule9.offCutComplex := by
  refine cutThin_mixed fun env hcs t hF e he => ?_
  have K := PowerCalc.complexWith E
  have R := EllipticRoot.complex E
  have rd := readsDerivative_complex (by simp [rule9.heads]) hE
  have hP := hE Heads.piecewiseLinear (by simp [rule9.heads]) _ rfl
  have hA := hE Heads.above (by simp [rule9.heads]) _ rfl
  obtain rfl : e = rule9.offCutComplex.headD (.int 0) := by simpa [rule9] using he
  simp only [rule9, List.headD_cons, CondF, Expr.closed, evalF, DefinedF,
    evalArgsF, DefinedArgsF, ne_eq,
    Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT, toInt?_neg_one, Option.some.injEq, exists_eq_left',
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, evalBodies, evalFns, eval, evalArgs, Defined,
    DefinedArgs, DefinedSomewhere, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, K.pow_neg_one] at hcs hF ⊢
  obtain ⟨⟨-, c1⟩, ⟨-, c2⟩, -, -, c3⟩ := hcs
  obtain ⟨a, a0, hu⟩ := PiecewiseLinear.reads hP rd c1
  obtain ⟨b, b0, hv⟩ := PiecewiseLinear.reads hP rd c2
  replace hu := hu t (hF.mono fun y hy => by tauto)
  replace hv := hv t (hF.mono fun y hy => by tauto)
  have hk := PiecewiseLinear.apart (hu.mono fun y hy => hy.1) (hv.mono fun y hy => hy.1)
  have c3 := (hA _ _).1 c3
  have hD0 : b * (Interp.complex.withExt E).ext.fn "u" [t] + -1 * a * (Interp.complex.withExt E).ext.fn "v" [t] ≠ 0 := fun h => by
    obtain ⟨-, e1, u1⟩ := hu.self_of_nhds
    obtain ⟨-, e2, v1⟩ := hv.self_of_nhds
    obtain ⟨r, r0, hr⟩ := c3 t trivial (by simp only [e1]; tauto)
    simp only [e1, e2] at hr
    rw [h] at hr
    refine r0.ne' ?_
    simpa using hr.symm
  have hF0 : ∀ᶠ y in 𝓝 t, (Interp.complex.withExt E).ext.fn "v" [y] ≠ 0 := hF.mono fun y hy => by
    have h := K.ne_of_closed_neg_one hy.2
    exact (RootOK.of_ne R hy.1.2.2 (right_ne_zero_of_mul h)).2
  refine ⟨?_, .inl ⟨fun y => b * (b * (Interp.complex.withExt E).ext.fn "u" [y] + -1 * a * (Interp.complex.withExt E).ext.fn "v" [y]) *
    (a * (Interp.complex.withExt E).ext.fn "v" [y] ^ 2)⁻¹, ?_⟩⟩
  · filter_upwards [hu, hv, hF0] with y h1 h2 h4
    obtain ⟨-, e1, u1⟩ := h1
    obtain ⟨-, e2, v1⟩ := h2
    have h6 := mul_ne_zero a0 h4
    rw [e1]
    tauto
  · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [hu, hv, hk, hF0, (hu.and hv).eventually_nhds] with y h1 h2 h3 h4 h5
    refine ⟨((((h1.1.const_mul (-1 * b)).fun_mul ((h2.1.const_mul a).fun_inv (mul_ne_zero a0 h4))).const_add
      1).congr_deriv ?_).congr_of_eventuallyEq ?_, mul_ne_zero (mul_ne_zero b0 (by rw [h3]; exact hD0))
        (inv_ne_zero (mul_ne_zero a0 (pow_ne_zero 2 h4)))⟩
    · field_simp
      ring
    · filter_upwards [h5] with w hw
      simp only [hw.1.2.1, hw.2.2.1]

/-- RUBI 9.2 #9, over ℂ, off the cuts of the arctanh in the result. -/
theorem rule9_v2fractional_complex : CRule.HoldsFX rule9.heads rule9 .complex := by
  refine holdsFX_offCut_plain rfl rfl (by simp [rule9])
    (by simp [Supported, rule9.heads, Heads.derivative, Heads.piecewiseLinear, Heads.above])
    (fun E hE => rule9_thin E hE) fun E hE env hcs t hF hC => ?_
  exact rule9_near (.complexWith E) (.complex E) (readsDerivative_complex (by simp [rule9.heads]) hE)
    (hE Heads.piecewiseLinear (by simp [rule9.heads]) _ rfl) (hE Heads.above (by simp [rule9.heads]) _ rfl)
    (fun r h => ⟨rfl, Complex.ofReal_im r, by simpa using h⟩) InvCalc.complex.root env t hcs hF
    (hC.mono fun y hy z r _ _ _ hz => arctanh_off_complex E (by rw [hz]; exact hy _ (by simp [rule9])))

theorem rule10_near (K : PowerCalc I P) (R : EllipticRoot I P) (rd : ReadsDerivative I)
    (hP : I.ext.Gives Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning)
    (hA : I.ext.Gives Heads.above.sym Heads.aboveMeaning)
    (hB : I.ext.Gives Heads.apart.sym Heads.apartMeaning)
    (hlt : ∀ r : ℝ, 0 < r → I.lt 0 (r : 𝕜))
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    (env : String → 𝕜) (t : 𝕜) (hcs : ∀ c ∈ rule10.conditions, CondF I P env c)
    (hF : ∀ᶠ y in 𝓝 t, DefinedF I P (Function.update env "x" y) rule10.body)
    (hg : ∀ᶠ y in 𝓝 t, ∀ z : 𝕜, 1 + 1 * z ^ 2 =
        evalF I P (Function.update env "x" y) (rule10.offCutComplex.headD (.int 0)) →
        I.arctanDefined z ∧ HasDerivAt I.arctan (1 + 1 * z ^ 2)⁻¹ z) :
    (∀ᶠ y in 𝓝 t, DefinedF I P (Function.update env "x" y) rule10.result) ∧
      HasDerivAt (fun y => evalF I P (Function.update env "x" y) rule10.result)
        (evalF I P (Function.update env "x" t) rule10.body) t := by
  simp only [rule10, List.headD_cons, CondF, Expr.closed, evalF, DefinedF,
    evalArgsF, DefinedArgsF, ne_eq,
    Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT, toInt?_neg_one, Option.some.injEq, exists_eq_left',
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, evalBodies, evalFns, eval, evalArgs, Defined,
    DefinedArgs, DefinedSomewhere, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, K.pow_neg_one] at hcs hF hg ⊢
  obtain ⟨⟨-, c1⟩, ⟨-, c2⟩, ⟨-, c4⟩, -, c3⟩ := hcs
  obtain ⟨a, a0, hu⟩ := PiecewiseLinear.reads hP rd c1
  obtain ⟨b, b0, hv⟩ := PiecewiseLinear.reads hP rd c2
  replace hu := hu t (hF.mono fun y hy => by tauto)
  replace hv := hv t (hF.mono fun y hy => by tauto)
  have hk := PiecewiseLinear.apart (hu.mono fun y hy => hy.1) (hv.mono fun y hy => hy.1)
  have c3 := (hA _ _).1 c3
  have c4 := (hB _ _).1 c4
  have hF0 : ∀ᶠ y in 𝓝 t, RootOK I (I.ext.fn "u" [y]) ∧ RootOK I (I.ext.fn "v" [y]) := hF.mono fun y hy => by
    have h := K.ne_of_closed_neg_one hy.2
    exact ⟨.of_ne R hy.1.1.2 (left_ne_zero_of_mul h), .of_ne R hy.1.2.2 (right_ne_zero_of_mul h)⟩
  obtain ⟨-, e1, u1⟩ := hu.self_of_nhds
  obtain ⟨-, e2, v1⟩ := hv.self_of_nhds
  obtain ⟨s, s0, hs⟩ := c3 t trivial (by tauto)
  simp only [e1, e2] at hs
  replace hs : -1 * a * b = (s : 𝕜) := by linear_combination hs
  have hD0 : b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t] ≠ 0 := fun h => c4 t (by tauto) (by tauto) (by
    simp only [e1, e2]
    linear_combination h)
  have hD : ∀ᶠ y in 𝓝 t, b * I.ext.fn "u" [y] + -1 * a * I.ext.fn "v" [y] ≠ 0 := hk.mono fun y hy => by
    rw [hy]; exact hD0
  obtain ⟨d1, n1⟩ := R.pos _ (hlt s s0)
  have q0 := R.root_ne d1 n1
  have hq := R.sq _ d1
  have hz : ∀ᶠ y in 𝓝 t, I.arctanDefined (I.root (s : 𝕜) 2 * I.root (I.ext.fn "u" [y]) 2 *
        (a * I.root (I.ext.fn "v" [y]) 2)⁻¹) ∧
      HasDerivAt I.arctan (1 + 1 * (I.root (s : 𝕜) 2 * I.root (I.ext.fn "u" [y]) 2 *
        (a * I.root (I.ext.fn "v" [y]) 2)⁻¹) ^ 2)⁻¹ (I.root (s : 𝕜) 2 * I.root (I.ext.fn "u" [y]) 2 *
          (a * I.root (I.ext.fn "v" [y]) 2)⁻¹) := by
    filter_upwards [hu, hv, hF0, hD, hg] with y h1 h2 h3 h4 h5
    have v0 := h3.2.2
    have h6 : 1 + 1 * (I.root (s : 𝕜) 2 * I.root (I.ext.fn "u" [y]) 2 * (a * I.root (I.ext.fn "v" [y]) 2)⁻¹) ^ 2 =
        1 + -1 * b * I.ext.fn "u" [y] * (a * I.ext.fn "v" [y])⁻¹ := by
      rw [mul_pow, mul_pow, inv_pow, mul_pow, hq, R.sq _ h3.1.1, R.sq _ h3.2.1, ← hs]
      field_simp
    refine h5 _ (by rw [h6, h1.2.1, h2.2.1])
  refine ⟨?_, ?_⟩
  · filter_upwards [hu, hv, hF, hF0, hz] with y h1 h2 h3 h4 h5
    obtain ⟨-, e1, u1⟩ := h1
    obtain ⟨-, e2, v1⟩ := h2
    rw [e1, e2, hs]
    have h6 := mul_ne_zero a0 (h4.2.ne R)
    tauto
  · have h := linear_roots_deriv (u := fun y => I.ext.fn "u" [y]) (v := fun y => I.ext.fn "v" [y]) (ε := 1)
      R Rt hu.self_of_nhds.1 hv.self_of_nhds.1 hF0.self_of_nhds.1 hF0.self_of_nhds.2 a0 (by norm_num) q0
      (by rw [hq, ← hs]; ring) hD.self_of_nhds hz.self_of_nhds.2
    refine (h.congr_deriv (one_mul _).symm).congr_of_eventuallyEq ?_
    filter_upwards [hu, hv] with y h1 h2
    rw [h1.2.1, h2.2.1, hs]

/-- RUBI 9.2 #10, over ℝ. -/
theorem rule10_v2fractional_real : CRule.HoldsFX rule10.heads rule10 .real := by
  refine ⟨by simp [Supported, rule10.heads, Heads.derivative, Heads.piecewiseLinear, Heads.above, Heads.apart], fun E hE => ?_⟩
  intro env hcs t hF
  exact rule10_near (.realWith E) (.real E) (readsDerivative_real (by simp [rule10.heads]) hE)
    (hE Heads.piecewiseLinear (by simp [rule10.heads]) _ rfl) (hE Heads.above (by simp [rule10.heads]) _ rfl) (hE Heads.apart (by simp [rule10.heads]) _ rfl)
    (fun _ h => h) InvCalc.real.root env t hcs hF (.of_forall fun y z _ => arctan_off_real E z)

theorem rule10_thin (E : Ext ℂ) (hE : E.Admits HeadSem.complex rule10.heads) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
      rule10.conditions rule10.body rule10.offCutComplex := by
  refine cutThin_mixed fun env hcs t hF e he => ?_
  have K := PowerCalc.complexWith E
  have R := EllipticRoot.complex E
  have rd := readsDerivative_complex (by simp [rule10.heads]) hE
  have hP := hE Heads.piecewiseLinear (by simp [rule10.heads]) _ rfl
  have hA := hE Heads.apart (by simp [rule10.heads]) _ rfl
  obtain rfl : e = rule10.offCutComplex.headD (.int 0) := by simpa [rule10] using he
  simp only [rule10, List.headD_cons, CondF, Expr.closed, evalF, DefinedF,
    evalArgsF, DefinedArgsF, ne_eq,
    Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT, toInt?_neg_one, Option.some.injEq, exists_eq_left',
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, evalBodies, evalFns, eval, evalArgs, Defined,
    DefinedArgs, DefinedSomewhere, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, K.pow_neg_one] at hcs hF ⊢
  obtain ⟨⟨-, c1⟩, ⟨-, c2⟩, ⟨-, c3⟩, -⟩ := hcs
  obtain ⟨a, a0, hu⟩ := PiecewiseLinear.reads hP rd c1
  obtain ⟨b, b0, hv⟩ := PiecewiseLinear.reads hP rd c2
  replace hu := hu t (hF.mono fun y hy => by tauto)
  replace hv := hv t (hF.mono fun y hy => by tauto)
  have hk := PiecewiseLinear.apart (hu.mono fun y hy => hy.1) (hv.mono fun y hy => hy.1)
  have c3 := (hA _ _).1 c3
  have hD0 : b * (Interp.complex.withExt E).ext.fn "u" [t] + -1 * a * (Interp.complex.withExt E).ext.fn "v" [t] ≠ 0 := fun h => by
    obtain ⟨-, e1, u1⟩ := hu.self_of_nhds
    obtain ⟨-, e2, v1⟩ := hv.self_of_nhds
    refine c3 t (by tauto) (by tauto) ?_
    simp only [e1, e2]
    linear_combination h
  have hF0 : ∀ᶠ y in 𝓝 t, (Interp.complex.withExt E).ext.fn "v" [y] ≠ 0 := hF.mono fun y hy => by
    have h := K.ne_of_closed_neg_one hy.2
    exact (RootOK.of_ne R hy.1.2.2 (right_ne_zero_of_mul h)).2
  refine ⟨?_, .inl ⟨fun y => b * (b * (Interp.complex.withExt E).ext.fn "u" [y] + -1 * a * (Interp.complex.withExt E).ext.fn "v" [y]) *
    (a * (Interp.complex.withExt E).ext.fn "v" [y] ^ 2)⁻¹, ?_⟩⟩
  · filter_upwards [hu, hv, hF0] with y h1 h2 h4
    obtain ⟨-, e1, u1⟩ := h1
    obtain ⟨-, e2, v1⟩ := h2
    have h6 := mul_ne_zero a0 h4
    rw [e1]
    tauto
  · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [hu, hv, hk, hF0, (hu.and hv).eventually_nhds] with y h1 h2 h3 h4 h5
    refine ⟨((((h1.1.const_mul (-1 * b)).fun_mul ((h2.1.const_mul a).fun_inv (mul_ne_zero a0 h4))).const_add
      1).congr_deriv ?_).congr_of_eventuallyEq ?_, mul_ne_zero (mul_ne_zero b0 (by rw [h3]; exact hD0))
        (inv_ne_zero (mul_ne_zero a0 (pow_ne_zero 2 h4)))⟩
    · field_simp
      ring
    · filter_upwards [h5] with w hw
      simp only [hw.1.2.1, hw.2.2.1]

/-- RUBI 9.2 #10, over ℂ, off the cuts of the arctan in the result. -/
theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex := by
  refine holdsFX_offCut_plain rfl rfl (by simp [rule10])
    (by simp [Supported, rule10.heads, Heads.derivative, Heads.piecewiseLinear, Heads.above, Heads.apart])
    (fun E hE => rule10_thin E hE) fun E hE env hcs t hF hC => ?_
  exact rule10_near (.complexWith E) (.complex E) (readsDerivative_complex (by simp [rule10.heads]) hE)
    (hE Heads.piecewiseLinear (by simp [rule10.heads]) _ rfl) (hE Heads.above (by simp [rule10.heads]) _ rfl) (hE Heads.apart (by simp [rule10.heads]) _ rfl)
    (fun r h => ⟨rfl, Complex.ofReal_im r, by simpa using h⟩) InvCalc.complex.root env t hcs hF
    (hC.mono fun y hy z hz => arctan_off_complex E (by rw [hz]; exact hy _ (by simp [rule10])))

end

end OSR.Rubi.S9_2
