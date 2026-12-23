module

public import OSR.Rubi.C5.S5_3_4.Stated4
public import OSR.Toolkit.ArctanPolyLog
public import OSR.Toolkit.ErrorIntegrals
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: proofs (core v2 layout, docs/core-v2.md)

`(a + b f)^p Li_s(u)` over ℂ off the branch cuts, where `f` is `arctan(c x)` or `arctan(1/(c x))`. -/

namespace OSR.Rubi.S5_3_4

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- RUBI 5.3.4 #117 off the branch cuts. -/
theorem rule129_offLog {E : Ext ℂ} (hE : E.Admits HeadSem.complex rule129.heads) :
    AntiderivRecHoldsF (offLog E) (offLogPower E) "x" rule129.conditions rule129.body rule129.result
      rule129.integrals := by
  have K := (Laws.offLog E).pow
  have A := ArctanCalc.offLog E
  have pl := PolyLogCalc.offLog (hE.single (by simp [rule129.heads]))
  have ha := (readsAgree_complex (by simp [rule129.heads]) hE).offLog
  have hd := (readsDifferentiable_complex (by simp [rule129.heads]) hE).offLog
  have hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
    (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := imaginaryUnit_complex (by simp [rule129.heads]) hE
  intro env hcs t hF
  simp [rule129, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, pl.head, pl.dom, hi.1, hi.2,
    K.pow_neg_one, K.pow_two, ha _ _, hd _, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, (offLog E).toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨-, -, he, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, hd0, -⟩ := hcs
  obtain ⟨⟨⟨hA, hp⟩, hu, hL⟩, hq⟩ := hF
  have hL' : ∀ᶠ v in 𝓝 t, 1 + -(offLog E).ext.fn "u" [v] ∈ Heads.polyLogPlane := hL.mono fun v h => by
    rw [← sub_eq_add_neg]; exact one_sub_mem_polyLogPlane _ h
  have hp' := defined_near (p := p + -1) K (-1) hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := pl.arctan_power (f := fun v => (offLog E).arctan (c * v)) (w := fun v => 1 + -(offLog E).ext.fn "u" [v])
    (b := b) (s := 1) (γ := -1) K hp.self_of_nhds (by norm_num) hc hd0 he
    (arctan_mul_deriv A hA.self_of_nhds)
    ((hdu t hu).fun_neg.const_add 1)
    (hu.mono fun v h h1 => by
      have h2 : Complex.I + (c * v) ≠ 0 := fun h3 => h1 (by
        linear_combination -Complex.I * h3 + Complex.I_sq)
      have h3 := hag v h h2
      rw [mul_assoc 2, I_mul_I_add_inv] at h3
      rw [show 1 + -1 * (Complex.I * c) * v = 1 + -(Complex.I * (c * v)) by ring]
      linear_combination h3)
    hL'.self_of_nhds
  rw [one_add_one_eq_two, pl.one _ hL'.self_of_nhds, show 1 - (1 + -(offLog E).ext.fn "u" [t]) =
    (offLog E).ext.fn "u" [t] by ring] at H
  refine (((H.const_mul 1).fun_add (H1.const_mul (-(b * p * Complex.I * 2⁻¹)))).congr_of_eventuallyEq
    (.of_forall fun v => by ring)).congr_deriv (by ring)

/-- RUBI 5.3.4 #117, over ℂ off the branch cuts of the arctangent and of `ln(u)`. -/
theorem rule129_v2fractional_complex : CRule.HoldsFX rule129.heads rule129 .complex :=
  holdsFX_offCut (by decide)
    (by simp [Supported, rule129.heads, Heads.imaginaryUnit, Heads.polyLog, Heads.agree,
      Heads.differentiable])
    (fun E hE => by
      have K := PowerCalc.complexWith E
      have ha := readsAgree_complex (by simp [rule129.heads]) hE
      have hd := readsDifferentiable_complex (by simp [rule129.heads]) hE
      have hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
        (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] :=
        imaginaryUnit_complex (by simp [rule129.heads]) hE
      refine cutThin_of_varies (x := "x") fun env hcs t hF e he => ?_
      simp [rule129, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, K.pow_neg_one, K.pow_two, ha _ _,
        hd _, hi.1, hi.2, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, -not_or]
        at hcs hF he
      obtain ⟨-, -, he0, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, -, -⟩ := hcs
      obtain ⟨⟨⟨-, -⟩, hu, -⟩, hq⟩ := hF
      rcases he with rfl | rfl
      · exact ⟨.of_forall fun v => by simp [DefinedF, evalF],
        (varies_one_add_mul_sq hc).congr fun v => by simp [evalF, K.pow_two]⟩
      refine ⟨hu.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
        (Varies.of_sq_eq (k := -(Complex.I * env "c")) (neg_ne_zero.2 (mul_ne_zero Complex.I_ne_zero hc)) (hu.eventually_nhds.mono fun v h => hdu v h) ?_ ?_).congr
          fun v => by simp [evalF, evalArgsF]⟩
      · refine hq.mono fun v hv h => hv.elim id (K.ne_zero _ _) ?_
        linear_combination v ^ 2 * he0 + env "d" * (1 + Complex.I * env "c" * v) * h +
          env "d" * env "c" ^ 2 * v ^ 2 * Complex.I_sq
      · refine hu.mp (hq.mono fun v hv h => ?_)
        have h2 : Complex.I + (env "c" * v) ≠ 0 := fun h3 => hv.elim id (K.ne_zero _ _) (by
          linear_combination v ^ 2 * he0 + env "d" * (env "c" * v - Complex.I) * h3 +
            env "d" * Complex.I_sq)
        have h3 := hag v h h2
        rw [mul_assoc 2, I_mul_I_add_inv] at h3
        rw [show 1 + -(Complex.I * env "c") * v = 1 + -(Complex.I * (env "c" * v)) by ring]
        linear_combination h3)
    fun E hE => rule129_offLog hE

/-- RUBI 5.3.4 #118 off the branch cuts. -/
theorem rule130_offLog {E : Ext ℂ} (hE : E.Admits HeadSem.complex rule130.heads) :
    AntiderivRecHoldsF (offLog E) (offLogPower E) "x" rule130.conditions rule130.body rule130.result
      rule130.integrals := by
  have K := (Laws.offLog E).pow
  have A := ArctanCalc.offLog E
  have pl := PolyLogCalc.offLog (hE.single (by simp [rule130.heads]))
  have ha := (readsAgree_complex (by simp [rule130.heads]) hE).offLog
  have hd := (readsDifferentiable_complex (by simp [rule130.heads]) hE).offLog
  have hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
    (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := imaginaryUnit_complex (by simp [rule130.heads]) hE
  intro env hcs t hF
  simp [rule130, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, pl.head, pl.dom, hi.1, hi.2,
    K.pow_neg_one, K.pow_two, ha _ _, hd _, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, (offLog E).toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨-, -, he, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, hd0, -⟩ := hcs
  obtain ⟨⟨⟨⟨hx, hA⟩, hp⟩, hu, hL⟩, hq⟩ := hF
  have hx0 : t ≠ 0 := hx.self_of_nhds.elim And.right fun h =>
    right_ne_zero_of_mul (K.ne_zero _ _ h)
  have hL' : ∀ᶠ v in 𝓝 t, 1 + -(offLog E).ext.fn "u" [v] ∈ Heads.polyLogPlane := hL.mono fun v h => by
    rw [← sub_eq_add_neg]; exact one_sub_mem_polyLogPlane _ h
  have hp' := defined_near (p := p + -1) K (-1) hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := pl.arctan_power (f := fun v => -(offLog E).arctan (v⁻¹ * c⁻¹)) (w := fun v => 1 + -(offLog E).ext.fn "u" [v])
    (b := -b) (s := 1) (γ := -1) K (by simpa using hp.self_of_nhds) (by norm_num) hc hd0 he
    ((arctan_inv_mul_deriv A hc hx0 hA.self_of_nhds).imp_right fun h =>
      h.fun_neg.congr_deriv (neg_neg _))
    ((hdu t hu).fun_neg.const_add 1)
    (hu.mono fun v h h1 => by
      have h2 : Complex.I + (c * v) ≠ 0 := fun h3 => h1 (by
        linear_combination -Complex.I * h3 + Complex.I_sq)
      have h3 := hag v h h2
      rw [mul_assoc 2, I_mul_I_add_inv] at h3
      rw [show 1 + -1 * (Complex.I * c) * v = 1 + -(Complex.I * (c * v)) by ring]
      linear_combination h3)
    hL'.self_of_nhds
  simp only [neg_mul_neg] at H
  rw [one_add_one_eq_two, pl.one _ hL'.self_of_nhds, show 1 - (1 + -(offLog E).ext.fn "u" [t]) =
    (offLog E).ext.fn "u" [t] by ring] at H
  refine (((H.const_mul 1).fun_add (H1.const_mul ((b * p * Complex.I * 2⁻¹)))).congr_of_eventuallyEq
    (.of_forall fun v => by ring)).congr_deriv (by ring)

/-- RUBI 5.3.4 #118, over ℂ off the branch cuts of the arctangent and of `ln(u)`. -/
theorem rule130_v2fractional_complex : CRule.HoldsFX rule130.heads rule130 .complex :=
  holdsFX_offCut (by decide)
    (by simp [Supported, rule130.heads, Heads.imaginaryUnit, Heads.polyLog, Heads.agree,
      Heads.differentiable])
    (fun E hE => by
      have K := PowerCalc.complexWith E
      have ha := readsAgree_complex (by simp [rule130.heads]) hE
      have hd := readsDifferentiable_complex (by simp [rule130.heads]) hE
      have hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
        (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] :=
        imaginaryUnit_complex (by simp [rule130.heads]) hE
      refine cutThin_of_varies (x := "x") fun env hcs t hF e he => ?_
      simp [rule130, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, K.pow_neg_one, K.pow_two, ha _ _,
        hd _, hi.1, hi.2, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, -not_or]
        at hcs hF he
      obtain ⟨-, -, he0, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, -, -⟩ := hcs
      obtain ⟨⟨⟨⟨hx, -⟩, -⟩, hu, -⟩, hq⟩ := hF
      rcases he with rfl | rfl
      · exact ⟨hx.mono fun v h => by simpa [DefinedF, evalF] using h,
        (varies_one_add_mul_inv_sq hc (hx.mono fun v h => by
          rcases h with h | h
          · exact fun q => h (mul_eq_zero.1 q)
          · exact K.ne_zero _ _ h)).congr fun v => by simp [evalF, K.pow_neg_one, K.pow_two]⟩
      refine ⟨hu.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
        (Varies.of_sq_eq (k := -(Complex.I * env "c")) (neg_ne_zero.2 (mul_ne_zero Complex.I_ne_zero hc)) (hu.eventually_nhds.mono fun v h => hdu v h) ?_ ?_).congr
          fun v => by simp [evalF, evalArgsF]⟩
      · refine hq.mono fun v hv h => hv.elim id (K.ne_zero _ _) ?_
        linear_combination v ^ 2 * he0 + env "d" * (1 + Complex.I * env "c" * v) * h +
          env "d" * env "c" ^ 2 * v ^ 2 * Complex.I_sq
      · refine hu.mp (hq.mono fun v hv h => ?_)
        have h2 : Complex.I + (env "c" * v) ≠ 0 := fun h3 => hv.elim id (K.ne_zero _ _) (by
          linear_combination v ^ 2 * he0 + env "d" * (env "c" * v - Complex.I) * h3 +
            env "d" * Complex.I_sq)
        have h3 := hag v h h2
        rw [mul_assoc 2, I_mul_I_add_inv] at h3
        rw [show 1 + -(Complex.I * env "c") * v = 1 + -(Complex.I * (env "c" * v)) by ring]
        linear_combination h3)
    fun E hE => rule130_offLog hE

/-- RUBI 5.3.4 #119 off the branch cuts. -/
theorem rule131_offLog {E : Ext ℂ} (hE : E.Admits HeadSem.complex rule131.heads) :
    AntiderivRecHoldsF (offLog E) (offLogPower E) "x" rule131.conditions rule131.body rule131.result
      rule131.integrals := by
  have K := (Laws.offLog E).pow
  have A := ArctanCalc.offLog E
  have pl := PolyLogCalc.offLog (hE.single (by simp [rule131.heads]))
  have ha := (readsAgree_complex (by simp [rule131.heads]) hE).offLog
  have hd := (readsDifferentiable_complex (by simp [rule131.heads]) hE).offLog
  have hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
    (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := imaginaryUnit_complex (by simp [rule131.heads]) hE
  intro env hcs t hF
  simp [rule131, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, pl.head, pl.dom, hi.1, hi.2,
    K.pow_neg_one, K.pow_two, ha _ _, hd _, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, (offLog E).toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨-, -, he, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, hd0, -⟩ := hcs
  obtain ⟨⟨⟨hA, hp⟩, hu, hL⟩, hq⟩ := hF
  have hL' : ∀ᶠ v in 𝓝 t, 1 + -(offLog E).ext.fn "u" [v] ∈ Heads.polyLogPlane := hL.mono fun v h => by
    rw [← sub_eq_add_neg]; exact one_sub_mem_polyLogPlane _ h
  have hp' := defined_near (p := p + -1) K (-1) hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := pl.arctan_power (f := fun v => (offLog E).arctan (c * v)) (w := fun v => 1 + -(offLog E).ext.fn "u" [v])
    (b := b) (s := 1) (γ := 1) K hp.self_of_nhds (by norm_num) hc hd0 he
    (arctan_mul_deriv A hA.self_of_nhds)
    ((hdu t hu).fun_neg.const_add 1)
    (hu.mono fun v h h1 => by
      have h2 : Complex.I + -(c * v) ≠ 0 := fun h3 => h1 (by
        linear_combination -Complex.I * h3 + Complex.I_sq)
      have h3 := hag v h h2
      rw [mul_assoc 2, I_mul_I_add_inv] at h3
      rw [show 1 + 1 * (Complex.I * c) * v = 1 + -(Complex.I * -(c * v)) by ring]
      linear_combination h3)
    hL'.self_of_nhds
  rw [one_add_one_eq_two, pl.one _ hL'.self_of_nhds, show 1 - (1 + -(offLog E).ext.fn "u" [t]) =
    (offLog E).ext.fn "u" [t] by ring] at H
  refine (((H.const_mul (-1)).fun_add (H1.const_mul ((b * p * Complex.I * 2⁻¹)))).congr_of_eventuallyEq
    (.of_forall fun v => by ring)).congr_deriv (by ring)

/-- RUBI 5.3.4 #119, over ℂ off the branch cuts of the arctangent and of `ln(u)`. -/
theorem rule131_v2fractional_complex : CRule.HoldsFX rule131.heads rule131 .complex :=
  holdsFX_offCut (by decide)
    (by simp [Supported, rule131.heads, Heads.imaginaryUnit, Heads.polyLog, Heads.agree,
      Heads.differentiable])
    (fun E hE => by
      have K := PowerCalc.complexWith E
      have ha := readsAgree_complex (by simp [rule131.heads]) hE
      have hd := readsDifferentiable_complex (by simp [rule131.heads]) hE
      have hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
        (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] :=
        imaginaryUnit_complex (by simp [rule131.heads]) hE
      refine cutThin_of_varies (x := "x") fun env hcs t hF e he => ?_
      simp [rule131, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, K.pow_neg_one, K.pow_two, ha _ _,
        hd _, hi.1, hi.2, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, -not_or]
        at hcs hF he
      obtain ⟨-, -, he0, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, -, -⟩ := hcs
      obtain ⟨⟨⟨-, -⟩, hu, -⟩, hq⟩ := hF
      rcases he with rfl | rfl
      · exact ⟨.of_forall fun v => by simp [DefinedF, evalF],
        (varies_one_add_mul_sq hc).congr fun v => by simp [evalF, K.pow_two]⟩
      refine ⟨hu.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
        (Varies.of_sq_eq (k := (Complex.I * env "c")) (mul_ne_zero Complex.I_ne_zero hc) (hu.eventually_nhds.mono fun v h => hdu v h) ?_ ?_).congr
          fun v => by simp [evalF, evalArgsF]⟩
      · refine hq.mono fun v hv h => hv.elim id (K.ne_zero _ _) ?_
        linear_combination v ^ 2 * he0 + env "d" * (1 - Complex.I * env "c" * v) * h +
          env "d" * env "c" ^ 2 * v ^ 2 * Complex.I_sq
      · refine hu.mp (hq.mono fun v hv h => ?_)
        have h2 : Complex.I + -(env "c" * v) ≠ 0 := fun h3 => hv.elim id (K.ne_zero _ _) (by
          linear_combination v ^ 2 * he0 - env "d" * (env "c" * v + Complex.I) * h3 +
            env "d" * Complex.I_sq)
        have h3 := hag v h h2
        rw [mul_assoc 2, I_mul_I_add_inv] at h3
        rw [show 1 + (Complex.I * env "c") * v = 1 + -(Complex.I * -(env "c" * v)) by ring]
        linear_combination h3)
    fun E hE => rule131_offLog hE

/-- RUBI 5.3.4 #120 off the branch cuts. -/
theorem rule132_offLog {E : Ext ℂ} (hE : E.Admits HeadSem.complex rule132.heads) :
    AntiderivRecHoldsF (offLog E) (offLogPower E) "x" rule132.conditions rule132.body rule132.result
      rule132.integrals := by
  have K := (Laws.offLog E).pow
  have A := ArctanCalc.offLog E
  have pl := PolyLogCalc.offLog (hE.single (by simp [rule132.heads]))
  have ha := (readsAgree_complex (by simp [rule132.heads]) hE).offLog
  have hd := (readsDifferentiable_complex (by simp [rule132.heads]) hE).offLog
  have hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
    (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := imaginaryUnit_complex (by simp [rule132.heads]) hE
  intro env hcs t hF
  simp [rule132, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, pl.head, pl.dom, hi.1, hi.2,
    K.pow_neg_one, K.pow_two, ha _ _, hd _, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, (offLog E).toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨-, -, he, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, hd0, -⟩ := hcs
  obtain ⟨⟨⟨⟨hx, hA⟩, hp⟩, hu, hL⟩, hq⟩ := hF
  have hx0 : t ≠ 0 := hx.self_of_nhds.elim And.right fun h =>
    right_ne_zero_of_mul (K.ne_zero _ _ h)
  have hL' : ∀ᶠ v in 𝓝 t, 1 + -(offLog E).ext.fn "u" [v] ∈ Heads.polyLogPlane := hL.mono fun v h => by
    rw [← sub_eq_add_neg]; exact one_sub_mem_polyLogPlane _ h
  have hp' := defined_near (p := p + -1) K (-1) hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := pl.arctan_power (f := fun v => -(offLog E).arctan (v⁻¹ * c⁻¹)) (w := fun v => 1 + -(offLog E).ext.fn "u" [v])
    (b := -b) (s := 1) (γ := 1) K (by simpa using hp.self_of_nhds) (by norm_num) hc hd0 he
    ((arctan_inv_mul_deriv A hc hx0 hA.self_of_nhds).imp_right fun h =>
      h.fun_neg.congr_deriv (neg_neg _))
    ((hdu t hu).fun_neg.const_add 1)
    (hu.mono fun v h h1 => by
      have h2 : Complex.I + -(c * v) ≠ 0 := fun h3 => h1 (by
        linear_combination -Complex.I * h3 + Complex.I_sq)
      have h3 := hag v h h2
      rw [mul_assoc 2, I_mul_I_add_inv] at h3
      rw [show 1 + 1 * (Complex.I * c) * v = 1 + -(Complex.I * -(c * v)) by ring]
      linear_combination h3)
    hL'.self_of_nhds
  simp only [neg_mul_neg] at H
  rw [one_add_one_eq_two, pl.one _ hL'.self_of_nhds, show 1 - (1 + -(offLog E).ext.fn "u" [t]) =
    (offLog E).ext.fn "u" [t] by ring] at H
  refine (((H.const_mul (-1)).fun_add (H1.const_mul (-(b * p * Complex.I * 2⁻¹)))).congr_of_eventuallyEq
    (.of_forall fun v => by ring)).congr_deriv (by ring)

/-- RUBI 5.3.4 #120, over ℂ off the branch cuts of the arctangent and of `ln(u)`. -/
theorem rule132_v2fractional_complex : CRule.HoldsFX rule132.heads rule132 .complex :=
  holdsFX_offCut (by decide)
    (by simp [Supported, rule132.heads, Heads.imaginaryUnit, Heads.polyLog, Heads.agree,
      Heads.differentiable])
    (fun E hE => by
      have K := PowerCalc.complexWith E
      have ha := readsAgree_complex (by simp [rule132.heads]) hE
      have hd := readsDifferentiable_complex (by simp [rule132.heads]) hE
      have hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
        (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] :=
        imaginaryUnit_complex (by simp [rule132.heads]) hE
      refine cutThin_of_varies (x := "x") fun env hcs t hF e he => ?_
      simp [rule132, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, K.pow_neg_one, K.pow_two, ha _ _,
        hd _, hi.1, hi.2, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, -not_or]
        at hcs hF he
      obtain ⟨-, -, he0, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, -, -⟩ := hcs
      obtain ⟨⟨⟨⟨hx, -⟩, -⟩, hu, -⟩, hq⟩ := hF
      rcases he with rfl | rfl
      · exact ⟨hx.mono fun v h => by simpa [DefinedF, evalF] using h,
        (varies_one_add_mul_inv_sq hc (hx.mono fun v h => by
          rcases h with h | h
          · exact fun q => h (mul_eq_zero.1 q)
          · exact K.ne_zero _ _ h)).congr fun v => by simp [evalF, K.pow_neg_one, K.pow_two]⟩
      refine ⟨hu.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
        (Varies.of_sq_eq (k := (Complex.I * env "c")) (mul_ne_zero Complex.I_ne_zero hc) (hu.eventually_nhds.mono fun v h => hdu v h) ?_ ?_).congr
          fun v => by simp [evalF, evalArgsF]⟩
      · refine hq.mono fun v hv h => hv.elim id (K.ne_zero _ _) ?_
        linear_combination v ^ 2 * he0 + env "d" * (1 - Complex.I * env "c" * v) * h +
          env "d" * env "c" ^ 2 * v ^ 2 * Complex.I_sq
      · refine hu.mp (hq.mono fun v hv h => ?_)
        have h2 : Complex.I + -(env "c" * v) ≠ 0 := fun h3 => hv.elim id (K.ne_zero _ _) (by
          linear_combination v ^ 2 * he0 - env "d" * (env "c" * v + Complex.I) * h3 +
            env "d" * Complex.I_sq)
        have h3 := hag v h h2
        rw [mul_assoc 2, I_mul_I_add_inv] at h3
        rw [show 1 + (Complex.I * env "c") * v = 1 + -(Complex.I * -(env "c" * v)) by ring]
        linear_combination h3)
    fun E hE => rule132_offLog hE

/-- RUBI 5.3.4 #121 off the branch cuts. -/
theorem rule133_offLog {E : Ext ℂ} (hE : E.Admits HeadSem.complex rule133.heads) :
    AntiderivRecHoldsF (offLog E) (offLogPower E) "x" rule133.conditions rule133.body rule133.result
      rule133.integrals := by
  have K := (Laws.offLog E).pow
  have A := ArctanCalc.offLog E
  have pl := PolyLogCalc.offLog (hE.single (by simp [rule133.heads]))
  have ha := (readsAgree_complex (by simp [rule133.heads]) hE).offLog
  have hd := (readsDifferentiable_complex (by simp [rule133.heads]) hE).offLog
  have hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
    (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := imaginaryUnit_complex (by simp [rule133.heads]) hE
  intro env hcs t hF
  simp [rule133, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, pl.head, pl.dom, hi.1, hi.2,
    K.pow_neg_one, K.pow_two, ha _ _, hd _, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, (offLog E).toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "k" = k at *
  obtain ⟨-, -, he, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, hd0, -⟩ := hcs
  obtain ⟨⟨⟨hA, hp⟩, hu, hL⟩, hq⟩ := hF
  have hp' := defined_near (p := p + -1) K (-1) hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := pl.arctan_power (f := fun v => (offLog E).arctan (c * v)) (w := fun v => (offLog E).ext.fn "u" [v])
    (b := b) (s := k) (γ := -1) K hp.self_of_nhds (by norm_num) hc hd0 he
    (arctan_mul_deriv A hA.self_of_nhds)
    (hdu t hu)
    (hu.mono fun v h h1 => by
      have h2 : Complex.I + (c * v) ≠ 0 := fun h3 => h1 (by
        linear_combination -Complex.I * h3 + Complex.I_sq)
      have h3 := hag v h h2
      rw [mul_assoc 2, I_mul_I_add_inv] at h3
      rw [show 1 + -1 * (Complex.I * c) * v = 1 + -(Complex.I * (c * v)) by ring]
      linear_combination h3)
    hL.self_of_nhds
  refine (((H.const_mul (-1)).fun_add (H1.const_mul ((b * p * Complex.I * 2⁻¹)))).congr_of_eventuallyEq
    (.of_forall fun v => by ring)).congr_deriv (by ring)

/-- RUBI 5.3.4 #121, over ℂ off the branch cut of the arctangent. -/
theorem rule133_v2fractional_complex : CRule.HoldsFX rule133.heads rule133 .complex :=
  holdsFX_offCut (by decide)
    (by simp [Supported, rule133.heads, Heads.imaginaryUnit, Heads.polyLog, Heads.agree,
      Heads.differentiable])
    (fun E hE => by
      have K := PowerCalc.complexWith E
      have ha := readsAgree_complex (by simp [rule133.heads]) hE
      have hd := readsDifferentiable_complex (by simp [rule133.heads]) hE
      have hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
        (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] :=
        imaginaryUnit_complex (by simp [rule133.heads]) hE
      refine cutThin_of_varies (x := "x") fun env hcs t hF e he => ?_
      simp [rule133, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, K.pow_neg_one, K.pow_two, ha _ _,
        hd _, hi.1, hi.2, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, -not_or]
        at hcs hF he
      obtain ⟨-, -, -, -, -, -, hc, -, -⟩ := hcs
      
      subst he
      exact ⟨.of_forall fun v => by simp [DefinedF, evalF],
        (varies_one_add_mul_sq hc).congr fun v => by simp [evalF, K.pow_two]⟩)
    fun E hE => rule133_offLog hE

/-- RUBI 5.3.4 #122 off the branch cuts. -/
theorem rule134_offLog {E : Ext ℂ} (hE : E.Admits HeadSem.complex rule134.heads) :
    AntiderivRecHoldsF (offLog E) (offLogPower E) "x" rule134.conditions rule134.body rule134.result
      rule134.integrals := by
  have K := (Laws.offLog E).pow
  have A := ArctanCalc.offLog E
  have pl := PolyLogCalc.offLog (hE.single (by simp [rule134.heads]))
  have ha := (readsAgree_complex (by simp [rule134.heads]) hE).offLog
  have hd := (readsDifferentiable_complex (by simp [rule134.heads]) hE).offLog
  have hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
    (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := imaginaryUnit_complex (by simp [rule134.heads]) hE
  intro env hcs t hF
  simp [rule134, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, pl.head, pl.dom, hi.1, hi.2,
    K.pow_neg_one, K.pow_two, ha _ _, hd _, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, (offLog E).toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "k" = k at *
  obtain ⟨-, -, he, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, hd0, -⟩ := hcs
  obtain ⟨⟨⟨⟨hx, hA⟩, hp⟩, hu, hL⟩, hq⟩ := hF
  have hx0 : t ≠ 0 := hx.self_of_nhds.elim And.right fun h =>
    right_ne_zero_of_mul (K.ne_zero _ _ h)
  have hp' := defined_near (p := p + -1) K (-1) hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := pl.arctan_power (f := fun v => -(offLog E).arctan (v⁻¹ * c⁻¹)) (w := fun v => (offLog E).ext.fn "u" [v])
    (b := -b) (s := k) (γ := -1) K (by simpa using hp.self_of_nhds) (by norm_num) hc hd0 he
    ((arctan_inv_mul_deriv A hc hx0 hA.self_of_nhds).imp_right fun h =>
      h.fun_neg.congr_deriv (neg_neg _))
    (hdu t hu)
    (hu.mono fun v h h1 => by
      have h2 : Complex.I + (c * v) ≠ 0 := fun h3 => h1 (by
        linear_combination -Complex.I * h3 + Complex.I_sq)
      have h3 := hag v h h2
      rw [mul_assoc 2, I_mul_I_add_inv] at h3
      rw [show 1 + -1 * (Complex.I * c) * v = 1 + -(Complex.I * (c * v)) by ring]
      linear_combination h3)
    hL.self_of_nhds
  simp only [neg_mul_neg] at H
  refine (((H.const_mul (-1)).fun_add (H1.const_mul (-(b * p * Complex.I * 2⁻¹)))).congr_of_eventuallyEq
    (.of_forall fun v => by ring)).congr_deriv (by ring)

/-- RUBI 5.3.4 #122, over ℂ off the branch cut of the arctangent. -/
theorem rule134_v2fractional_complex : CRule.HoldsFX rule134.heads rule134 .complex :=
  holdsFX_offCut (by decide)
    (by simp [Supported, rule134.heads, Heads.imaginaryUnit, Heads.polyLog, Heads.agree,
      Heads.differentiable])
    (fun E hE => by
      have K := PowerCalc.complexWith E
      have ha := readsAgree_complex (by simp [rule134.heads]) hE
      have hd := readsDifferentiable_complex (by simp [rule134.heads]) hE
      have hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
        (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] :=
        imaginaryUnit_complex (by simp [rule134.heads]) hE
      refine cutThin_of_varies (x := "x") fun env hcs t hF e he => ?_
      simp [rule134, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, K.pow_neg_one, K.pow_two, ha _ _,
        hd _, hi.1, hi.2, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, -not_or]
        at hcs hF he
      obtain ⟨-, -, -, -, -, -, hc, -, -⟩ := hcs
      obtain ⟨⟨⟨⟨hx, -⟩, -⟩, -⟩, -⟩ := hF
      subst he
      exact ⟨hx.mono fun v h => by simpa [DefinedF, evalF] using h,
        (varies_one_add_mul_inv_sq hc (hx.mono fun v h => by
          rcases h with h | h
          · exact fun q => h (mul_eq_zero.1 q)
          · exact K.ne_zero _ _ h)).congr fun v => by simp [evalF, K.pow_neg_one, K.pow_two]⟩)
    fun E hE => rule134_offLog hE

/-- RUBI 5.3.4 #123 off the branch cuts. -/
theorem rule135_offLog {E : Ext ℂ} (hE : E.Admits HeadSem.complex rule135.heads) :
    AntiderivRecHoldsF (offLog E) (offLogPower E) "x" rule135.conditions rule135.body rule135.result
      rule135.integrals := by
  have K := (Laws.offLog E).pow
  have A := ArctanCalc.offLog E
  have pl := PolyLogCalc.offLog (hE.single (by simp [rule135.heads]))
  have ha := (readsAgree_complex (by simp [rule135.heads]) hE).offLog
  have hd := (readsDifferentiable_complex (by simp [rule135.heads]) hE).offLog
  have hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
    (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := imaginaryUnit_complex (by simp [rule135.heads]) hE
  intro env hcs t hF
  simp [rule135, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, pl.head, pl.dom, hi.1, hi.2,
    K.pow_neg_one, K.pow_two, ha _ _, hd _, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, (offLog E).toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "k" = k at *
  obtain ⟨-, -, he, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, hd0, -⟩ := hcs
  obtain ⟨⟨⟨hA, hp⟩, hu, hL⟩, hq⟩ := hF
  have hp' := defined_near (p := p + -1) K (-1) hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := pl.arctan_power (f := fun v => (offLog E).arctan (c * v)) (w := fun v => (offLog E).ext.fn "u" [v])
    (b := b) (s := k) (γ := 1) K hp.self_of_nhds (by norm_num) hc hd0 he
    (arctan_mul_deriv A hA.self_of_nhds)
    (hdu t hu)
    (hu.mono fun v h h1 => by
      have h2 : Complex.I + -(c * v) ≠ 0 := fun h3 => h1 (by
        linear_combination -Complex.I * h3 + Complex.I_sq)
      have h3 := hag v h h2
      rw [mul_assoc 2, I_mul_I_add_inv] at h3
      rw [show 1 + 1 * (Complex.I * c) * v = 1 + -(Complex.I * -(c * v)) by ring]
      linear_combination h3)
    hL.self_of_nhds
  refine (((H.const_mul 1).fun_add (H1.const_mul (-(b * p * Complex.I * 2⁻¹)))).congr_of_eventuallyEq
    (.of_forall fun v => by ring)).congr_deriv (by ring)

/-- RUBI 5.3.4 #123, over ℂ off the branch cut of the arctangent. -/
theorem rule135_v2fractional_complex : CRule.HoldsFX rule135.heads rule135 .complex :=
  holdsFX_offCut (by decide)
    (by simp [Supported, rule135.heads, Heads.imaginaryUnit, Heads.polyLog, Heads.agree,
      Heads.differentiable])
    (fun E hE => by
      have K := PowerCalc.complexWith E
      have ha := readsAgree_complex (by simp [rule135.heads]) hE
      have hd := readsDifferentiable_complex (by simp [rule135.heads]) hE
      have hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
        (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] :=
        imaginaryUnit_complex (by simp [rule135.heads]) hE
      refine cutThin_of_varies (x := "x") fun env hcs t hF e he => ?_
      simp [rule135, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, K.pow_neg_one, K.pow_two, ha _ _,
        hd _, hi.1, hi.2, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, -not_or]
        at hcs hF he
      obtain ⟨-, -, -, -, -, -, hc, -, -⟩ := hcs
      
      subst he
      exact ⟨.of_forall fun v => by simp [DefinedF, evalF],
        (varies_one_add_mul_sq hc).congr fun v => by simp [evalF, K.pow_two]⟩)
    fun E hE => rule135_offLog hE

/-- RUBI 5.3.4 #124 off the branch cuts. -/
theorem rule136_offLog {E : Ext ℂ} (hE : E.Admits HeadSem.complex rule136.heads) :
    AntiderivRecHoldsF (offLog E) (offLogPower E) "x" rule136.conditions rule136.body rule136.result
      rule136.integrals := by
  have K := (Laws.offLog E).pow
  have A := ArctanCalc.offLog E
  have pl := PolyLogCalc.offLog (hE.single (by simp [rule136.heads]))
  have ha := (readsAgree_complex (by simp [rule136.heads]) hE).offLog
  have hd := (readsDifferentiable_complex (by simp [rule136.heads]) hE).offLog
  have hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
    (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := imaginaryUnit_complex (by simp [rule136.heads]) hE
  intro env hcs t hF
  simp [rule136, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, pl.head, pl.dom, hi.1, hi.2,
    K.pow_neg_one, K.pow_two, ha _ _, hd _, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, (offLog E).toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "k" = k at *
  obtain ⟨-, -, he, ⟨-, hag⟩, ⟨-, hdu⟩, -, hc, hd0, -⟩ := hcs
  obtain ⟨⟨⟨⟨hx, hA⟩, hp⟩, hu, hL⟩, hq⟩ := hF
  have hx0 : t ≠ 0 := hx.self_of_nhds.elim And.right fun h =>
    right_ne_zero_of_mul (K.ne_zero _ _ h)
  have hp' := defined_near (p := p + -1) K (-1) hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := pl.arctan_power (f := fun v => -(offLog E).arctan (v⁻¹ * c⁻¹)) (w := fun v => (offLog E).ext.fn "u" [v])
    (b := -b) (s := k) (γ := 1) K (by simpa using hp.self_of_nhds) (by norm_num) hc hd0 he
    ((arctan_inv_mul_deriv A hc hx0 hA.self_of_nhds).imp_right fun h =>
      h.fun_neg.congr_deriv (neg_neg _))
    (hdu t hu)
    (hu.mono fun v h h1 => by
      have h2 : Complex.I + -(c * v) ≠ 0 := fun h3 => h1 (by
        linear_combination -Complex.I * h3 + Complex.I_sq)
      have h3 := hag v h h2
      rw [mul_assoc 2, I_mul_I_add_inv] at h3
      rw [show 1 + 1 * (Complex.I * c) * v = 1 + -(Complex.I * -(c * v)) by ring]
      linear_combination h3)
    hL.self_of_nhds
  simp only [neg_mul_neg] at H
  refine (((H.const_mul 1).fun_add (H1.const_mul ((b * p * Complex.I * 2⁻¹)))).congr_of_eventuallyEq
    (.of_forall fun v => by ring)).congr_deriv (by ring)

/-- RUBI 5.3.4 #124, over ℂ off the branch cut of the arctangent. -/
theorem rule136_v2fractional_complex : CRule.HoldsFX rule136.heads rule136 .complex :=
  holdsFX_offCut (by decide)
    (by simp [Supported, rule136.heads, Heads.imaginaryUnit, Heads.polyLog, Heads.agree,
      Heads.differentiable])
    (fun E hE => by
      have K := PowerCalc.complexWith E
      have ha := readsAgree_complex (by simp [rule136.heads]) hE
      have hd := readsDifferentiable_complex (by simp [rule136.heads]) hE
      have hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
        (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] :=
        imaginaryUnit_complex (by simp [rule136.heads]) hE
      refine cutThin_of_varies (x := "x") fun env hcs t hF e he => ?_
      simp [rule136, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, K.pow_neg_one, K.pow_two, ha _ _,
        hd _, hi.1, hi.2, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, -not_or]
        at hcs hF he
      obtain ⟨-, -, -, -, -, -, hc, -, -⟩ := hcs
      obtain ⟨⟨⟨⟨hx, -⟩, -⟩, -⟩, -⟩ := hF
      subst he
      exact ⟨hx.mono fun v h => by simpa [DefinedF, evalF] using h,
        (varies_one_add_mul_inv_sq hc (hx.mono fun v h => by
          rcases h with h | h
          · exact fun q => h (mul_eq_zero.1 q)
          · exact K.ne_zero _ _ h)).congr fun v => by simp [evalF, K.pow_neg_one, K.pow_two]⟩)
    fun E hE => rule136_offLog hE

end

end OSR.Rubi.S5_3_4
