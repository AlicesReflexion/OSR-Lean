module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_5_2.Stated
public import OSR.Toolkit.BranchCutPoints
public import OSR.Toolkit.LocallyConstantPowers
public import OSR.Toolkit.ExponentialInverseHyperbolic
public import OSR.Toolkit.InverseHyperbolicSecantFunctions
public import OSR.Toolkit.LogarithmOverRoot
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionTwoIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 7.5.2: integration by parts of the exponential of the inverse hyperbolic secant -/

namespace OSR.Rubi.S7_5_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The sum of `x exp(arccosh(1/(a x)))` and `ln(x)/a` for a function `l` with the derivative `1/x`. -/
theorem exp_sech_linear (L : Laws I P) (ic : InvCalc I) (hc' : CoshCalc I) (R : ReciprocalRoots I) (S : RootConjugate I)
    (X : ExpInverse I) {a t : 𝕜} {l : 𝕜 → 𝕜} (hl : HasDerivAt l t⁻¹ t)
    (hN : ∀ᶠ v in 𝓝 t, a * v ≠ 0 ∧ I.fnDefined .arccosh (a * v)⁻¹) :
    (I.rootDefined ((1 + -(a * t)) * (1 + a * t)⁻¹) 2 ∧ a ≠ 0 ∧ t ≠ 0 ∧ 1 + -(a * t) ≠ 0 ∧ 1 + a * t ≠ 0) ∧
      HasDerivAt (fun v => v * I.exp (I.fn .arccosh (a * v)⁻¹) + l v * a⁻¹)
        (I.exp (I.fn .arccosh (a * t)⁻¹) - a⁻¹ * ((t * (1 + -(a * t)))⁻¹ * I.root ((1 + -(a * t)) * (1 + a * t)⁻¹) 2)) t := by
  obtain ⟨u0, hf⟩ := hN.self_of_nhds
  have a0 := left_ne_zero_of_mul u0
  have t0 := right_ne_zero_of_mul u0
  have hu : ∀ v, HasDerivAt (fun v => a * v) a v := fun v => by simpa using (hasDerivAt_id' v).const_mul a
  obtain ⟨h, hE, -⟩ := X.sech_deriv L.fn hc' ic R S (hu t) (hN.mono fun v hv => ⟨hv.1, hv.2, _, a0, hu v⟩)
  obtain ⟨r1, r2⟩ := X.ratio _ h.minus h.plus
  refine ⟨⟨r1.1, a0, t0, h.minus.2, h.plus.2⟩, (((hasDerivAt_id' t).fun_mul hE).fun_add (hl.mul_const a⁻¹)).congr_deriv ?_⟩
  have q0 := R.ne _ h.plus
  have q1 := R.ne _ h.minus
  have q2 := R.sq _ h.minus
  have m0 := h.minus.2
  rw [r2]
  generalize I.exp _ = Y
  rw [← q2] at m0
  rw [show (t * (1 + -(a * t)))⁻¹ = (t * I.root (1 + -(a * t)) 2 ^ 2)⁻¹ by rw [q2]]
  generalize I.root (1 + -(a * t)) 2 = p at *
  generalize I.root (1 + a * t) 2 = q at *
  field_simp
  ring

/-- Off the branch cut of `ln(x)`. -/
theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex := by
  refine holdsFX_cut_near_rec (n := "I1") ⟨rfl, rfl, rfl, rfl⟩ rfl (by simp [Supported, rule19.heads])
    (fun E => cutThin_of_moves (by decide)) fun E _ env hc t hF => ?_
  simp only [rule19, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hF ⊢
  read_rule at hF ⊢
  have sx := hF.self_of_nhds.2
  have L := Laws.complexWith E
  obtain ⟨⟨k1, k2, k3, k4, k5⟩, hA⟩ := exp_sech_linear L (InvCalc.complexWith E) (CoshCalc.complexWith E) (.complex E) (.complex E)
    (ExpInverse.complexWith E) (Complex.hasDerivAt_log sx) (hF.mono fun v hv => hv.1)
  have ht := hF.self_of_nhds.1
  have x0 := Complex.slitPlane_ne_zero sx
  have e1 : 1 + -1 * env "a" * t = 1 + -(env "a" * t) := by ring
  simp only [one_mul, e1]
  refine ⟨_, fun _ => (env "a")⁻¹, _, fun v z => rfl, hA, hasDerivAt_const _ _, ?_, ?_, by ring⟩
  all_goals
    try simp only [mul_ne_zero_iff]
    tauto

/-- `rule19` over ℝ, with `ln|x|`. -/
def rule19_real_form : CRule := {rule19 with
  id := rule19.id ++ "_real_form"
  offCutComplex := []
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "x") (.app1 .exp (.app1 .arccosh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))
    (.app2 .mul (.app1 .ln (.app1 .abs (.var "x"))) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")))}

/-- The heads `rule19_real_form` uses. -/
def rule19_real_form.heads : List OSR.HeadSem := []

theorem rule19_real_form_v2fractional_real : CRule.HoldsFX rule19_real_form.heads rule19_real_form .real := by
  refine ⟨by simp [Supported, rule19_real_form.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).rec_one fun env hc t hF => ?_
  have L := Laws.realWith E
  simp only [rule19_real_form, rule19] at hF ⊢
  read_rule at hF ⊢
  have ht := hF.self_of_nhds
  have x0 := right_ne_zero_of_mul ht.1
  have DL := (lnDefined_abs_real E t).2 x0
  have DA := absDefined_real E t
  obtain ⟨⟨k1, k2, k3, k4, k5⟩, hA⟩ := exp_sech_linear L (InvCalc.realWith E) (CoshCalc.realWith E) (.real E) (.real E)
    (ExpInverse.realWith E) ((LogOn.abs E).deriv t x0) hF
  have e1 : 1 + -1 * env "a" * t = 1 + -(env "a" * t) := by ring
  simp only [one_mul, e1]
  refine ⟨_, fun _ => (env "a")⁻¹, _, fun v z => rfl, hA, hasDerivAt_const _ _, ?_, ?_, by ring⟩
  · exact ⟨mul_ne_zero k3 k4, k5, k1⟩
  · exact ⟨⟨ht, ⟨DA, DL⟩, k2⟩, k2⟩

theorem rule20_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc' : CoshCalc I) (R : ReciprocalRoots I) (S : RootConjugate I)
    (X : ExpInverse I) :
    AntiderivRecHoldsF I P "x" rule20.conditions rule20.body rule20.result rule20.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule20] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨-, hp0⟩ := hc
  have near : ∀ v, P.powDefined v (env "p") → env "a" * P.pow v (env "p") ≠ 0 → ∃ u', u' ≠ 0 ∧
      HasDerivAt (fun v => env "a" * P.pow v (env "p")) u' v := fun v h1 h2 => by
    have v0 := L.pow.ne_zero _ _ h1
    refine ⟨_, ?_, (L.deriv_pow (hasDerivAt_id' v) (.inr h1)).const_mul (env "a")⟩
    rw [L.pow_pred_exponent h1]
    exact mul_ne_zero (left_ne_zero_of_mul h2) (mul_ne_zero (mul_ne_zero hp0 (mul_ne_zero (right_ne_zero_of_mul h2) (inv_ne_zero v0))) one_ne_zero)
  have hp : P.powDefined t (env "p") := by tauto
  have t0 := L.pow.ne_zero _ _ hp
  have u0 : env "a" * P.pow t (env "p") ≠ 0 := by tauto
  have a0 := left_ne_zero_of_mul u0
  have p0 := right_ne_zero_of_mul u0
  have hf : I.fnDefined .arccosh (env "a" * P.pow t (env "p"))⁻¹ := by tauto
  obtain ⟨h, hE, hφ⟩ := X.sech_deriv L.fn hc' ic R S ((L.deriv_pow (hasDerivAt_id' t) (.inr hp)).const_mul (env "a"))
    (hF.mono fun v hv => ⟨by tauto, by tauto, near v (by tauto) (by tauto)⟩)
  have e0 := X.sech h u0 hf
  have k1 := h.minus.1
  have k2 := h.plus.1
  have k3 := h.inv.1
  have k4 := h.plus.2
  have k6 := h.one
  have k7 := R.ne _ h.minus
  have k8 := R.ne _ h.plus
  have k9 := mul_ne_zero k8 k7
  have k10 := mul_ne_zero (mul_ne_zero p0 k8) k7
  have e1 : ∀ v, 1 + -1 * env "a" * P.pow v (env "p") = 1 + -(env "a" * P.pow v (env "p")) := fun v => by ring
  have hA := (hasDerivAt_id' t).fun_mul hE
  simp only [one_mul, e1]
  refine ⟨fun v => v * I.exp (I.fn .arccosh (env "a" * P.pow v (env "p"))⁻¹), fun _ => env "p" * (env "a")⁻¹,
    fun v => env "p" * (env "a")⁻¹ * (I.root (1 + env "a" * P.pow v (env "p")) 2 * I.root (1 + env "a" * P.pow v (env "p"))⁻¹ 2), _, fun v y z => by ring, hA, hasDerivAt_const _ _,
    (hφ.const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear hF hE hφ near
    beta_reduce
    rw [L.pow_pred_exponent hp, k6]
    generalize I.exp (I.fn .arccosh (env "a" * P.pow t (env "p"))⁻¹) = Y at *
    generalize I.root (1 + -(env "a" * P.pow t (env "p"))) 2 = s at *
    generalize I.root (1 + env "a" * P.pow t (env "p")) 2 = r at *
    generalize P.pow t (env "p") = Z at *
    field_simp
    try ring
  all_goals
    repeat' first | assumption | apply And.intro
    all_goals tauto

theorem rule24_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc' : CoshCalc I) (R : ReciprocalRoots I) (S : RootConjugate I)
    (X : ExpInverse I) :
    AntiderivRecHoldsF I P "x" rule24.conditions rule24.body rule24.result rule24.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule24] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨-, hp0⟩ := hc
  have near : ∀ v, P.powDefined v (env "p") → env "a" * P.pow v (env "p") ≠ 0 → ∃ u', u' ≠ 0 ∧
      HasDerivAt (fun v => env "a" * P.pow v (env "p")) u' v := fun v h1 h2 => by
    have v0 := L.pow.ne_zero _ _ h1
    refine ⟨_, ?_, (L.deriv_pow (hasDerivAt_id' v) (.inr h1)).const_mul (env "a")⟩
    rw [L.pow_pred_exponent h1]
    exact mul_ne_zero (left_ne_zero_of_mul h2) (mul_ne_zero (mul_ne_zero hp0 (mul_ne_zero (right_ne_zero_of_mul h2) (inv_ne_zero v0))) one_ne_zero)
  have hp : P.powDefined t (env "p") := by tauto
  have t0 := L.pow.ne_zero _ _ hp
  have u0 : env "a" * P.pow t (env "p") ≠ 0 := by tauto
  have a0 := left_ne_zero_of_mul u0
  have p0 := right_ne_zero_of_mul u0
  have hf : I.fnDefined .arccosh (env "a" * P.pow t (env "p"))⁻¹ := by tauto
  obtain ⟨h, hE, hφ⟩ := X.sech_deriv L.fn hc' ic R S ((L.deriv_pow (hasDerivAt_id' t) (.inr hp)).const_mul (env "a"))
    (hF.mono fun v hv => ⟨by tauto, by tauto, near v (by tauto) (by tauto)⟩)
  have e0 := X.sech h u0 hf
  have k1 := h.minus.1
  have k2 := h.plus.1
  have k3 := h.inv.1
  have k4 := h.plus.2
  have k6 := h.one
  have k7 := R.ne _ h.minus
  have k8 := R.ne _ h.plus
  have k9 := mul_ne_zero k8 k7
  have k10 := mul_ne_zero (mul_ne_zero p0 k8) k7
  have e1 : ∀ v, 1 + -1 * env "a" * P.pow v (env "p") = 1 + -(env "a" * P.pow v (env "p")) := fun v => by ring
  obtain ⟨j1, j2⟩ := L.pow_succ_exponent hp
  have j3 := L.pow.ne_zero _ _ j1
  have j4 := L.alg.ne_zero _ _ j1
  have hW := (((L.deriv_pow (hasDerivAt_id' t) (.inr hp)).const_mul (env "a" * env "p")).fun_inv (mul_ne_zero (mul_ne_zero a0 hp0) p0)).const_mul (-1)
  have m0 := mul_ne_zero (mul_ne_zero a0 hp0) p0
  simp only [one_mul, e1]
  refine ⟨fun v => -1 * (env "a" * env "p" * P.pow v (env "p"))⁻¹,
    fun v => (env "a")⁻¹ * (I.root (1 + env "a" * P.pow v (env "p")) 2 * I.root (1 + env "a" * P.pow v (env "p"))⁻¹ 2), _, fun v z => by ring, hW,
    (hφ.const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_⟩
  rotate_right
  · clear hF hE hφ near
    beta_reduce
    rw [L.pow_pred_exponent hp, k6, j2, e0]
    generalize I.root (1 + -(env "a" * P.pow t (env "p"))) 2 = s at *
    generalize I.root (1 + env "a" * P.pow t (env "p")) 2 = r at *
    generalize P.pow t (env "p") = Z at *
    field_simp
    try ring
  all_goals
    repeat' first | assumption | apply And.intro
    all_goals tauto

theorem rule25_by_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (hc' : CoshCalc I) (R : ReciprocalRoots I) (S : RootConjugate I)
    (X : ExpInverse I) :
    AntiderivRecHoldsF I P "x" rule25.conditions rule25.body rule25.result rule25.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule25] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨m1, -, -, hp0⟩ := hc
  replace m1 : env "m" + 1 ≠ 0 := fun h => m1 (by linear_combination h)
  have near : ∀ v, P.powDefined v (env "p") → env "a" * P.pow v (env "p") ≠ 0 → ∃ u', u' ≠ 0 ∧
      HasDerivAt (fun v => env "a" * P.pow v (env "p")) u' v := fun v h1 h2 => by
    have v0 := L.pow.ne_zero _ _ h1
    refine ⟨_, ?_, (L.deriv_pow (hasDerivAt_id' v) (.inr h1)).const_mul (env "a")⟩
    rw [L.pow_pred_exponent h1]
    exact mul_ne_zero (left_ne_zero_of_mul h2) (mul_ne_zero (mul_ne_zero hp0 (mul_ne_zero (right_ne_zero_of_mul h2) (inv_ne_zero v0))) one_ne_zero)
  have hp : P.powDefined t (env "p") := by tauto
  have t0 := L.pow.ne_zero _ _ hp
  have u0 : env "a" * P.pow t (env "p") ≠ 0 := by tauto
  have a0 := left_ne_zero_of_mul u0
  have p0 := right_ne_zero_of_mul u0
  have hf : I.fnDefined .arccosh (env "a" * P.pow t (env "p"))⁻¹ := by tauto
  obtain ⟨h, hE, hφ⟩ := X.sech_deriv L.fn hc' ic R S ((L.deriv_pow (hasDerivAt_id' t) (.inr hp)).const_mul (env "a"))
    (hF.mono fun v hv => ⟨by tauto, by tauto, near v (by tauto) (by tauto)⟩)
  have e0 := X.sech h u0 hf
  have k1 := h.minus.1
  have k2 := h.plus.1
  have k3 := h.inv.1
  have k4 := h.plus.2
  have k6 := h.one
  have k7 := R.ne _ h.minus
  have k8 := R.ne _ h.plus
  have k9 := mul_ne_zero k8 k7
  have k10 := mul_ne_zero (mul_ne_zero p0 k8) k7
  have e1 : ∀ v, 1 + -1 * env "a" * P.pow v (env "p") = 1 + -(env "a" * P.pow v (env "p")) := fun v => by ring
  have hm : P.powDefined t (env "m") := by tauto
  obtain ⟨i1, i2⟩ := L.pow_succ_exponent hm
  obtain ⟨j1, j2⟩ := PowerAlg.combo L.pow L.alg 1 (-1) 0 (env "m" + -1 * env "p") hm hp (by push_cast; ring)
  simp only [zpow_one, zpow_neg, zpow_zero, mul_one] at j2
  have m2 := mul_ne_zero a0 m1
  have hA := ((L.deriv_pow (hasDerivAt_id' t) (.inr i1)).fun_mul hE).mul_const (env "m" + 1)⁻¹
  simp only [one_mul, e1]
  refine ⟨fun v => P.pow v (env "m" + 1) * I.exp (I.fn .arccosh (env "a" * P.pow v (env "p"))⁻¹) * (env "m" + 1)⁻¹,
    fun _ => env "p" * (env "a" * (env "m" + 1))⁻¹,
    fun v => env "p" * (env "a" * (env "m" + 1))⁻¹ * (I.root (1 + env "a" * P.pow v (env "p")) 2 * I.root (1 + env "a" * P.pow v (env "p"))⁻¹ 2), _, fun v y z => by ring, hA, hasDerivAt_const _ _,
    (hφ.const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear hF hE hφ near
    beta_reduce
    rw [L.pow_pred_exponent hp, k6, j2, show env "m" + 1 + -1 = env "m" by ring, i2]
    generalize I.exp (I.fn .arccosh (env "a" * P.pow t (env "p"))⁻¹) = Y at *
    generalize I.root (1 + -(env "a" * P.pow t (env "p"))) 2 = s at *
    generalize I.root (1 + env "a" * P.pow t (env "p")) 2 = r at *
    generalize P.pow t (env "p") = Z at *
    generalize P.pow t (env "m") = M at *
    field_simp
    try ring
  all_goals
    repeat' first | assumption | apply And.intro
    all_goals tauto

theorem rule20_v2fractional_real : CRule.HoldsFX rule20.heads rule20 .real :=
  ⟨by simp [Supported, rule20.heads], fun E _ => rule20_by_parts (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E) (.real E) (.real E) (ExpInverse.realWith E)⟩

theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  ⟨by simp [Supported, rule20.heads], fun E _ => rule20_by_parts (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E) (.complex E) (.complex E) (ExpInverse.complexWith E)⟩

theorem rule24_v2fractional_real : CRule.HoldsFX rule24.heads rule24 .real :=
  ⟨by simp [Supported, rule24.heads], fun E _ => rule24_by_parts (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E) (.real E) (.real E) (ExpInverse.realWith E)⟩

theorem rule24_v2fractional_complex : CRule.HoldsFX rule24.heads rule24 .complex :=
  ⟨by simp [Supported, rule24.heads], fun E _ => rule24_by_parts (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E) (.complex E) (.complex E) (ExpInverse.complexWith E)⟩

theorem rule25_v2fractional_real : CRule.HoldsFX rule25.heads rule25 .real :=
  ⟨by simp [Supported, rule25.heads], fun E _ => rule25_by_parts (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E) (.real E) (.real E) (ExpInverse.realWith E)⟩

theorem rule25_v2fractional_complex : CRule.HoldsFX rule25.heads rule25 .complex :=
  ⟨by simp [Supported, rule25.heads], fun E _ => rule25_by_parts (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E) (.complex E) (.complex E) (ExpInverse.complexWith E)⟩

/-- `arccosh(1/(c + d x))` by parts; `c ≠ 0` is not needed. -/
theorem rule1_by_parts [CharZero 𝕜] (L : Laws I P) (hc' : CoshCalc I) (R : ReciprocalRoots I) (S : RootConjugate I)
    (X : ExpInverse I) (hz : ∀ (c d t : 𝕜), d ≠ 0 → (∀ᶠ v in 𝓝 t, c + d * v ≠ 0 ∧ I.fnDefined .arccosh (c + d * v)⁻¹) →
      -1 + (c + d * t)⁻¹ ≠ 0) :
    AntiderivRecHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  simp only [rule1] at hc hF ⊢
  read_rule at hc hF ⊢
  have d0 : env "d" ≠ 0 := by tauto
  obtain ⟨u0, hf⟩ := hF.self_of_nhds
  have hu : HasDerivAt (fun v => env "c" + env "d" * v) (env "d") t := by simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  obtain ⟨h, hW⟩ := hc'.arcsech_at R S hu u0 hf (hz _ _ _ d0 hF)
  obtain ⟨r1, r2⟩ := X.ratio _ h.minus h.plus
  have e1 : 1 + -1 * env "c" + -1 * env "d" * t = 1 + -(env "c" + env "d" * t) := by ring
  have e2 : 1 + env "c" + env "d" * t = 1 + (env "c" + env "d" * t) := by ring
  have m0 := h.minus.2
  have p0 := h.plus.2
  have r3 := r1.1
  have q0 := R.ne _ h.plus
  have q1 := R.ne _ h.minus
  have q2 := R.sq _ h.minus
  simp only [e1, e2]
  refine ⟨fun v => (env "c" + env "d" * v) * I.fn .arccosh (env "c" + env "d" * v)⁻¹ * (env "d")⁻¹, fun _ => 1, _, fun v z => by ring,
    (hu.fun_mul hW).mul_const (env "d")⁻¹, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  rotate_right
  · beta_reduce
    rw [r2]
    rw [← q2] at m0
    rw [show (1 + -(env "c" + env "d" * t))⁻¹ = (I.root (1 + -(env "c" + env "d" * t)) 2 ^ 2)⁻¹ by rw [q2]]
    generalize I.root (1 + -(env "c" + env "d" * t)) 2 = p at *
    generalize I.root (1 + (env "c" + env "d" * t)) 2 = q at *
    generalize I.fn .arccosh (env "c" + env "d" * t)⁻¹ = Y
    generalize env "c" + env "d" * t = w at *
    field_simp
    try ring
  all_goals tauto

theorem rule1_z (hc' : CoshCalc I) (c d t : 𝕜) (d0 : d ≠ 0)
    (hN : ∀ᶠ v in 𝓝 t, c + d * v ≠ 0 ∧ I.fnDefined .arccosh (c + d * v)⁻¹) : -1 + (c + d * t)⁻¹ ≠ 0 := by
  have hu : HasDerivAt (fun v => c + d * v) d t := by simpa using ((hasDerivAt_id' t).const_mul d).const_add c
  have u0 := hN.self_of_nhds.1
  exact hc'.ne _ _ t (hN.mono fun v hv => hv.2) (hu.fun_inv u0) (div_ne_zero (neg_ne_zero.2 d0) (pow_ne_zero 2 u0))

theorem rule1_v2fractional_real : CRule.HoldsFX rule1.heads rule1 .real :=
  ⟨by simp [Supported, rule1.heads], fun E _ => rule1_by_parts (.realWith E) (CoshCalc.realWith E) (.real E) (.real E) (ExpInverse.realWith E) (rule1_z (CoshCalc.realWith E))⟩

theorem rule1_v2fractional_complex : CRule.HoldsFX rule1.heads rule1 .complex :=
  ⟨by simp [Supported, rule1.heads], fun E _ => rule1_by_parts (.complexWith E) (CoshCalc.complexWith E) (.complex E) (.complex E) (ExpInverse.complexWith E) (rule1_z (CoshCalc.complexWith E))⟩

end OSR.Rubi.S7_5_2
