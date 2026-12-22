module

public import OSR.Rubi.C7.S7_3_4.Stated4
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolyLogArcs
public import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs (core v2 layout, docs/core-v2.md)

`(a + b f)^p Li_s(u)`, where `f` is `arctanh (c x)` or `arctanh (1 / (c x))` and `u` or `1 - u` is
`±(1 - 2 / (1 ± c x))`. -/

namespace OSR.Rubi.S7_3_4

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {Lis : 𝕜 → 𝕜 → 𝕜} {DLis : Set 𝕜}

/-- RUBI 7.3.1 #137, in any interpretation with these laws. -/
theorem rule129_holdsF [CharZero 𝕜] (K : PowerCalc I P) (ic : InvCalc I)
    (pl : PolyLogCalc I Lis DLis) (ha : ReadsAgree I) (hd : ReadsDifferentiable I)
    (hln : ∀ z, I.lnDefined z → 1 - z ∈ DLis) :
    AntiderivRecHoldsF I P "x" rule129.conditions rule129.body rule129.result rule129.integrals := by
  intro env hcs t hF
  simp [rule129, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, pl.head, pl.dom,
    K.pow_neg_one, K.pow_two, ha _ _, hd _, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, I.toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨-, -, he, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, hd0, -⟩ := hcs
  obtain ⟨⟨⟨hA, hp⟩, hu, hL⟩, hq⟩ := hF
  have hL' : ∀ᶠ v in 𝓝 t, 1 + -I.ext.fn "u" [v] ∈ DLis := hL.mono fun v h => by
    rw [← sub_eq_add_neg]; exact hln _ h
  have hp' := defined_near (p := p + -1) K (-1) hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := pl.arctanh_power (f := fun v => I.fn .arctanh (c * v)) (w := fun v => 1 + -I.ext.fn "u" [v])
    (s := 1) (γ := 1) K two_ne_zero hp.self_of_nhds (by norm_num) hc hd0 he
    (arctanh_mul ic hA.self_of_nhds)
    ((hdu t hu).fun_neg.const_add 1)
    (hu.mono fun v h h1 => by
      have h3 := hag v h (by simpa using h1)
      simp only [one_mul] at h3 ⊢
      linear_combination h3)
    hL'.self_of_nhds
  rw [one_add_one_eq_two, pl.one _ hL'.self_of_nhds, show 1 - (1 + -I.ext.fn "u" [t]) =
    I.ext.fn "u" [t] by ring] at H
  refine ((H.fun_sub (H1.const_mul (b * p * 2⁻¹))).congr_of_eventuallyEq
    (.of_forall fun v => by ring)).congr_deriv (by ring)

/-- RUBI 7.3.1 #137, over ℝ. -/
theorem rule129_v2fractional_real : CRule.HoldsFX rule129.heads rule129 .real :=
  ⟨by simp [Supported, rule129.heads, Heads.polyLog, Heads.agree, Heads.differentiable],
    fun E hE => rule129_holdsF (PowerCalc.realWith E) (invCalc_realWith E)
      (PolyLogCalc.real (hE.single (by simp [rule129.heads])))
      (readsAgree_real (by simp [rule129.heads]) hE) (readsDifferentiable_real (by simp [rule129.heads]) hE)
      (fun z hz => show 1 - z < 1 from by linarith [show 0 < z from hz])⟩

/-- RUBI 7.3.1 #138, in any interpretation with these laws. -/
theorem rule130_holdsF [CharZero 𝕜] (K : PowerCalc I P) (ic : InvCalc I)
    (pl : PolyLogCalc I Lis DLis) (ha : ReadsAgree I) (hd : ReadsDifferentiable I)
    (hln : ∀ z, I.lnDefined z → 1 - z ∈ DLis) :
    AntiderivRecHoldsF I P "x" rule130.conditions rule130.body rule130.result rule130.integrals := by
  intro env hcs t hF
  simp [rule130, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, pl.head, pl.dom,
    K.pow_neg_one, K.pow_two, ha _ _, hd _, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, I.toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨-, -, he, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, hd0, -⟩ := hcs
  obtain ⟨⟨⟨⟨hx, hA⟩, hp⟩, hu, hL⟩, hq⟩ := hF
  have hx0 : t ≠ 0 := hx.self_of_nhds.elim And.right fun h =>
    right_ne_zero_of_mul (K.ne_zero _ _ h)
  have hL' : ∀ᶠ v in 𝓝 t, 1 + -I.ext.fn "u" [v] ∈ DLis := hL.mono fun v h => by
    rw [← sub_eq_add_neg]; exact hln _ h
  have hp' := defined_near (p := p + -1) K (-1) hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := pl.arctanh_power (f := fun v => I.fn .arctanh (v⁻¹ * c⁻¹)) (w := fun v => 1 + -I.ext.fn "u" [v])
    (s := 1) (γ := 1) K two_ne_zero hp.self_of_nhds (by norm_num) hc hd0 he
    (by simpa [mul_inv_rev] using arctanh_inv_mul ic hc hx0 (by simpa [mul_inv_rev] using hA.self_of_nhds))
    ((hdu t hu).fun_neg.const_add 1)
    (hu.mono fun v h h1 => by
      have h3 := hag v h (by simpa using h1)
      simp only [one_mul] at h3 ⊢
      linear_combination h3)
    hL'.self_of_nhds
  rw [one_add_one_eq_two, pl.one _ hL'.self_of_nhds, show 1 - (1 + -I.ext.fn "u" [t]) =
    I.ext.fn "u" [t] by ring] at H
  refine ((H.fun_sub (H1.const_mul (b * p * 2⁻¹))).congr_of_eventuallyEq
    (.of_forall fun v => by ring)).congr_deriv (by ring)

/-- RUBI 7.3.1 #138, over ℝ. -/
theorem rule130_v2fractional_real : CRule.HoldsFX rule130.heads rule130 .real :=
  ⟨by simp [Supported, rule130.heads, Heads.polyLog, Heads.agree, Heads.differentiable],
    fun E hE => rule130_holdsF (PowerCalc.realWith E) (invCalc_realWith E)
      (PolyLogCalc.real (hE.single (by simp [rule130.heads])))
      (readsAgree_real (by simp [rule130.heads]) hE) (readsDifferentiable_real (by simp [rule130.heads]) hE)
      (fun z hz => show 1 - z < 1 from by linarith [show 0 < z from hz])⟩

/-- RUBI 7.3.1 #139, in any interpretation with these laws. -/
theorem rule131_holdsF [CharZero 𝕜] (K : PowerCalc I P) (ic : InvCalc I)
    (pl : PolyLogCalc I Lis DLis) (ha : ReadsAgree I) (hd : ReadsDifferentiable I)
    (hln : ∀ z, I.lnDefined z → 1 - z ∈ DLis) :
    AntiderivRecHoldsF I P "x" rule131.conditions rule131.body rule131.result rule131.integrals := by
  intro env hcs t hF
  simp [rule131, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, pl.head, pl.dom,
    K.pow_neg_one, K.pow_two, ha _ _, hd _, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, I.toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨-, -, he, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, hd0, -⟩ := hcs
  obtain ⟨⟨⟨hA, hp⟩, hu, hL⟩, hq⟩ := hF
  have hL' : ∀ᶠ v in 𝓝 t, 1 + -I.ext.fn "u" [v] ∈ DLis := hL.mono fun v h => by
    rw [← sub_eq_add_neg]; exact hln _ h
  have hp' := defined_near (p := p + -1) K (-1) hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := pl.arctanh_power (f := fun v => I.fn .arctanh (c * v)) (w := fun v => 1 + -I.ext.fn "u" [v])
    (s := 1) (γ := -1) K two_ne_zero hp.self_of_nhds (by norm_num) hc hd0 he
    (arctanh_mul ic hA.self_of_nhds)
    ((hdu t hu).fun_neg.const_add 1)
    (hu.mono fun v h h1 => by
      have h3 := hag v h (by simpa using h1)
      simp only [neg_mul, one_mul] at h3 ⊢
      linear_combination h3)
    hL'.self_of_nhds
  rw [one_add_one_eq_two, pl.one _ hL'.self_of_nhds, show 1 - (1 + -I.ext.fn "u" [t]) =
    I.ext.fn "u" [t] by ring] at H
  refine ((H.fun_neg.fun_add (H1.const_mul (b * p * 2⁻¹))).congr_of_eventuallyEq
    (.of_forall fun v => by ring)).congr_deriv (by ring)

/-- RUBI 7.3.1 #139, over ℝ. -/
theorem rule131_v2fractional_real : CRule.HoldsFX rule131.heads rule131 .real :=
  ⟨by simp [Supported, rule131.heads, Heads.polyLog, Heads.agree, Heads.differentiable],
    fun E hE => rule131_holdsF (PowerCalc.realWith E) (invCalc_realWith E)
      (PolyLogCalc.real (hE.single (by simp [rule131.heads])))
      (readsAgree_real (by simp [rule131.heads]) hE) (readsDifferentiable_real (by simp [rule131.heads]) hE)
      (fun z hz => show 1 - z < 1 from by linarith [show 0 < z from hz])⟩

/-- RUBI 7.3.1 #140, in any interpretation with these laws. -/
theorem rule132_holdsF [CharZero 𝕜] (K : PowerCalc I P) (ic : InvCalc I)
    (pl : PolyLogCalc I Lis DLis) (ha : ReadsAgree I) (hd : ReadsDifferentiable I)
    (hln : ∀ z, I.lnDefined z → 1 - z ∈ DLis) :
    AntiderivRecHoldsF I P "x" rule132.conditions rule132.body rule132.result rule132.integrals := by
  intro env hcs t hF
  simp [rule132, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, pl.head, pl.dom,
    K.pow_neg_one, K.pow_two, ha _ _, hd _, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, I.toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨-, -, he, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, hd0, -⟩ := hcs
  obtain ⟨⟨⟨⟨hx, hA⟩, hp⟩, hu, hL⟩, hq⟩ := hF
  have hx0 : t ≠ 0 := hx.self_of_nhds.elim And.right fun h =>
    right_ne_zero_of_mul (K.ne_zero _ _ h)
  have hL' : ∀ᶠ v in 𝓝 t, 1 + -I.ext.fn "u" [v] ∈ DLis := hL.mono fun v h => by
    rw [← sub_eq_add_neg]; exact hln _ h
  have hp' := defined_near (p := p + -1) K (-1) hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := pl.arctanh_power (f := fun v => I.fn .arctanh (v⁻¹ * c⁻¹)) (w := fun v => 1 + -I.ext.fn "u" [v])
    (s := 1) (γ := -1) K two_ne_zero hp.self_of_nhds (by norm_num) hc hd0 he
    (by simpa [mul_inv_rev] using arctanh_inv_mul ic hc hx0 (by simpa [mul_inv_rev] using hA.self_of_nhds))
    ((hdu t hu).fun_neg.const_add 1)
    (hu.mono fun v h h1 => by
      have h3 := hag v h (by simpa using h1)
      simp only [neg_mul, one_mul] at h3 ⊢
      linear_combination h3)
    hL'.self_of_nhds
  rw [one_add_one_eq_two, pl.one _ hL'.self_of_nhds, show 1 - (1 + -I.ext.fn "u" [t]) =
    I.ext.fn "u" [t] by ring] at H
  refine ((H.fun_neg.fun_add (H1.const_mul (b * p * 2⁻¹))).congr_of_eventuallyEq
    (.of_forall fun v => by ring)).congr_deriv (by ring)

/-- RUBI 7.3.1 #140, over ℝ. -/
theorem rule132_v2fractional_real : CRule.HoldsFX rule132.heads rule132 .real :=
  ⟨by simp [Supported, rule132.heads, Heads.polyLog, Heads.agree, Heads.differentiable],
    fun E hE => rule132_holdsF (PowerCalc.realWith E) (invCalc_realWith E)
      (PolyLogCalc.real (hE.single (by simp [rule132.heads])))
      (readsAgree_real (by simp [rule132.heads]) hE) (readsDifferentiable_real (by simp [rule132.heads]) hE)
      (fun z hz => show 1 - z < 1 from by linarith [show 0 < z from hz])⟩

/-- RUBI 7.3.1 #141, in any interpretation with these laws. -/
theorem rule133_holdsF [CharZero 𝕜] (K : PowerCalc I P) (ic : InvCalc I)
    (pl : PolyLogCalc I Lis DLis) (ha : ReadsAgree I) (hd : ReadsDifferentiable I) :
    AntiderivRecHoldsF I P "x" rule133.conditions rule133.body rule133.result rule133.integrals := by
  intro env hcs t hF
  simp [rule133, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, pl.head, pl.dom,
    K.pow_neg_one, K.pow_two, ha _ _, hd _, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, I.toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "k" = k at *
  obtain ⟨-, -, he, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, hd0, -⟩ := hcs
  obtain ⟨⟨⟨hA, hp⟩, hu, hL⟩, hq⟩ := hF
  have hp' := defined_near (p := p + -1) K (-1) hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := pl.arctanh_power (f := fun v => I.fn .arctanh (c * v)) (w := fun v => I.ext.fn "u" [v])
    (s := k) (γ := 1) K two_ne_zero hp.self_of_nhds (by norm_num) hc hd0 he
    (arctanh_mul ic hA.self_of_nhds)
    (hdu t hu)
    (hu.mono fun v h h1 => by
      have h3 := hag v h (by simpa using h1)
      simp only [one_mul] at h3 ⊢
      linear_combination h3)
    hL.self_of_nhds
  refine ((H.fun_neg.fun_add (H1.const_mul (b * p * 2⁻¹))).congr_of_eventuallyEq
    (.of_forall fun v => by ring)).congr_deriv (by ring)

/-- RUBI 7.3.1 #141, over ℝ. -/
theorem rule133_v2fractional_real : CRule.HoldsFX rule133.heads rule133 .real :=
  ⟨by simp [Supported, rule133.heads, Heads.polyLog, Heads.agree, Heads.differentiable],
    fun E hE => rule133_holdsF (PowerCalc.realWith E) (invCalc_realWith E)
      (PolyLogCalc.real (hE.single (by simp [rule133.heads])))
      (readsAgree_real (by simp [rule133.heads]) hE) (readsDifferentiable_real (by simp [rule133.heads]) hE)⟩

/-- RUBI 7.3.1 #141, over ℂ. -/
theorem rule133_v2fractional_complex : CRule.HoldsFX rule133.heads rule133 .complex :=
  ⟨by simp [Supported, rule133.heads, Heads.polyLog, Heads.agree, Heads.differentiable],
    fun E hE => rule133_holdsF (PowerCalc.complexWith E) (invCalc_complexWith E)
      (PolyLogCalc.complex (hE.single (by simp [rule133.heads])))
      (readsAgree_complex (by simp [rule133.heads]) hE) (readsDifferentiable_complex (by simp [rule133.heads]) hE)⟩

/-- RUBI 7.3.1 #142, in any interpretation with these laws. -/
theorem rule134_holdsF [CharZero 𝕜] (K : PowerCalc I P) (ic : InvCalc I)
    (pl : PolyLogCalc I Lis DLis) (ha : ReadsAgree I) (hd : ReadsDifferentiable I) :
    AntiderivRecHoldsF I P "x" rule134.conditions rule134.body rule134.result rule134.integrals := by
  intro env hcs t hF
  simp [rule134, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, pl.head, pl.dom,
    K.pow_neg_one, K.pow_two, ha _ _, hd _, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, I.toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "k" = k at *
  obtain ⟨-, -, he, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, hd0, -⟩ := hcs
  obtain ⟨⟨⟨⟨hx, hA⟩, hp⟩, hu, hL⟩, hq⟩ := hF
  have hx0 : t ≠ 0 := hx.self_of_nhds.elim And.right fun h =>
    right_ne_zero_of_mul (K.ne_zero _ _ h)
  have hp' := defined_near (p := p + -1) K (-1) hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := pl.arctanh_power (f := fun v => I.fn .arctanh (v⁻¹ * c⁻¹)) (w := fun v => I.ext.fn "u" [v])
    (s := k) (γ := 1) K two_ne_zero hp.self_of_nhds (by norm_num) hc hd0 he
    (by simpa [mul_inv_rev] using arctanh_inv_mul ic hc hx0 (by simpa [mul_inv_rev] using hA.self_of_nhds))
    (hdu t hu)
    (hu.mono fun v h h1 => by
      have h3 := hag v h (by simpa using h1)
      simp only [one_mul] at h3 ⊢
      linear_combination h3)
    hL.self_of_nhds
  refine ((H.fun_neg.fun_add (H1.const_mul (b * p * 2⁻¹))).congr_of_eventuallyEq
    (.of_forall fun v => by ring)).congr_deriv (by ring)

/-- RUBI 7.3.1 #142, over ℝ. -/
theorem rule134_v2fractional_real : CRule.HoldsFX rule134.heads rule134 .real :=
  ⟨by simp [Supported, rule134.heads, Heads.polyLog, Heads.agree, Heads.differentiable],
    fun E hE => rule134_holdsF (PowerCalc.realWith E) (invCalc_realWith E)
      (PolyLogCalc.real (hE.single (by simp [rule134.heads])))
      (readsAgree_real (by simp [rule134.heads]) hE) (readsDifferentiable_real (by simp [rule134.heads]) hE)⟩

/-- RUBI 7.3.1 #142, over ℂ. -/
theorem rule134_v2fractional_complex : CRule.HoldsFX rule134.heads rule134 .complex :=
  ⟨by simp [Supported, rule134.heads, Heads.polyLog, Heads.agree, Heads.differentiable],
    fun E hE => rule134_holdsF (PowerCalc.complexWith E) (invCalc_complexWith E)
      (PolyLogCalc.complex (hE.single (by simp [rule134.heads])))
      (readsAgree_complex (by simp [rule134.heads]) hE) (readsDifferentiable_complex (by simp [rule134.heads]) hE)⟩

/-- RUBI 7.3.1 #143, in any interpretation with these laws. -/
theorem rule135_holdsF [CharZero 𝕜] (K : PowerCalc I P) (ic : InvCalc I)
    (pl : PolyLogCalc I Lis DLis) (ha : ReadsAgree I) (hd : ReadsDifferentiable I) :
    AntiderivRecHoldsF I P "x" rule135.conditions rule135.body rule135.result rule135.integrals := by
  intro env hcs t hF
  simp [rule135, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, pl.head, pl.dom,
    K.pow_neg_one, K.pow_two, ha _ _, hd _, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, I.toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "k" = k at *
  obtain ⟨-, -, he, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, hd0, -⟩ := hcs
  obtain ⟨⟨⟨hA, hp⟩, hu, hL⟩, hq⟩ := hF
  have hp' := defined_near (p := p + -1) K (-1) hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := pl.arctanh_power (f := fun v => I.fn .arctanh (c * v)) (w := fun v => I.ext.fn "u" [v])
    (s := k) (γ := -1) K two_ne_zero hp.self_of_nhds (by norm_num) hc hd0 he
    (arctanh_mul ic hA.self_of_nhds)
    (hdu t hu)
    (hu.mono fun v h h1 => by
      have h3 := hag v h (by simpa using h1)
      simp only [neg_mul, one_mul] at h3 ⊢
      linear_combination h3)
    hL.self_of_nhds
  refine ((H.fun_sub (H1.const_mul (b * p * 2⁻¹))).congr_of_eventuallyEq
    (.of_forall fun v => by ring)).congr_deriv (by ring)

/-- RUBI 7.3.1 #143, over ℝ. -/
theorem rule135_v2fractional_real : CRule.HoldsFX rule135.heads rule135 .real :=
  ⟨by simp [Supported, rule135.heads, Heads.polyLog, Heads.agree, Heads.differentiable],
    fun E hE => rule135_holdsF (PowerCalc.realWith E) (invCalc_realWith E)
      (PolyLogCalc.real (hE.single (by simp [rule135.heads])))
      (readsAgree_real (by simp [rule135.heads]) hE) (readsDifferentiable_real (by simp [rule135.heads]) hE)⟩

/-- RUBI 7.3.1 #143, over ℂ. -/
theorem rule135_v2fractional_complex : CRule.HoldsFX rule135.heads rule135 .complex :=
  ⟨by simp [Supported, rule135.heads, Heads.polyLog, Heads.agree, Heads.differentiable],
    fun E hE => rule135_holdsF (PowerCalc.complexWith E) (invCalc_complexWith E)
      (PolyLogCalc.complex (hE.single (by simp [rule135.heads])))
      (readsAgree_complex (by simp [rule135.heads]) hE) (readsDifferentiable_complex (by simp [rule135.heads]) hE)⟩

/-- RUBI 7.3.1 #144, in any interpretation with these laws. -/
theorem rule136_holdsF [CharZero 𝕜] (K : PowerCalc I P) (ic : InvCalc I)
    (pl : PolyLogCalc I Lis DLis) (ha : ReadsAgree I) (hd : ReadsDifferentiable I) :
    AntiderivRecHoldsF I P "x" rule136.conditions rule136.body rule136.result rule136.integrals := by
  intro env hcs t hF
  simp [rule136, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, pl.head, pl.dom,
    K.pow_neg_one, K.pow_two, ha _ _, hd _, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, I.toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "k" = k at *
  obtain ⟨-, -, he, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, hd0, -⟩ := hcs
  obtain ⟨⟨⟨⟨hx, hA⟩, hp⟩, hu, hL⟩, hq⟩ := hF
  have hx0 : t ≠ 0 := hx.self_of_nhds.elim And.right fun h =>
    right_ne_zero_of_mul (K.ne_zero _ _ h)
  have hp' := defined_near (p := p + -1) K (-1) hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := pl.arctanh_power (f := fun v => I.fn .arctanh (v⁻¹ * c⁻¹)) (w := fun v => I.ext.fn "u" [v])
    (s := k) (γ := -1) K two_ne_zero hp.self_of_nhds (by norm_num) hc hd0 he
    (by simpa [mul_inv_rev] using arctanh_inv_mul ic hc hx0 (by simpa [mul_inv_rev] using hA.self_of_nhds))
    (hdu t hu)
    (hu.mono fun v h h1 => by
      have h3 := hag v h (by simpa using h1)
      simp only [neg_mul, one_mul] at h3 ⊢
      linear_combination h3)
    hL.self_of_nhds
  refine ((H.fun_sub (H1.const_mul (b * p * 2⁻¹))).congr_of_eventuallyEq
    (.of_forall fun v => by ring)).congr_deriv (by ring)

/-- RUBI 7.3.1 #144, over ℝ. -/
theorem rule136_v2fractional_real : CRule.HoldsFX rule136.heads rule136 .real :=
  ⟨by simp [Supported, rule136.heads, Heads.polyLog, Heads.agree, Heads.differentiable],
    fun E hE => rule136_holdsF (PowerCalc.realWith E) (invCalc_realWith E)
      (PolyLogCalc.real (hE.single (by simp [rule136.heads])))
      (readsAgree_real (by simp [rule136.heads]) hE) (readsDifferentiable_real (by simp [rule136.heads]) hE)⟩

/-- RUBI 7.3.1 #144, over ℂ. -/
theorem rule136_v2fractional_complex : CRule.HoldsFX rule136.heads rule136 .complex :=
  ⟨by simp [Supported, rule136.heads, Heads.polyLog, Heads.agree, Heads.differentiable],
    fun E hE => rule136_holdsF (PowerCalc.complexWith E) (invCalc_complexWith E)
      (PolyLogCalc.complex (hE.single (by simp [rule136.heads])))
      (readsAgree_complex (by simp [rule136.heads]) hE) (readsDifferentiable_complex (by simp [rule136.heads]) hE)⟩

end

end OSR.Rubi.S7_3_4
