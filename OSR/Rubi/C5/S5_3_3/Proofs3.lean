module

public import OSR.Rubi.C5.S5_3_3.Stated3
public import OSR.Toolkit.ArctanLinear
public import OSR.Toolkit.BranchCutResult
public import OSR.Toolkit.ErrorIntegrals
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PowerSubstitution
public import OSR.Toolkit.BranchCutPolyLog
public import OSR.Toolkit.ArctanPolyLog

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.3: proofs (core v2 layout, docs/core-v2.md)

`(a + b f)^n/(d + e x)` over ℂ off the branch cuts, where `f` is `arctan(c x)` or `arctan(1/(c x))`. -/

namespace OSR.Rubi.S5_3_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- RUBI 5.3.3 #5 off the branch cuts. -/
theorem rule5_offLog {E : Ext ℂ} (hE : E.Admits HeadSem.complex rule5.heads) (env : String → ℂ)
    (hcs : ∀ c ∈ rule5.conditions, CondF (offLog E) (offLogPower E) env c) (t : ℂ)
    (hF : ∀ᶠ v in 𝓝 t, DefinedF (offLog E) (offLogPower E) (Function.update env "x" v) rule5.body)
    (hcut : ∀ᶠ v in 𝓝 t, ∀ e ∈ rule5.offCutComplex,
      evalF (offLog E) (offLogPower E) (Function.update env "x" v) e ∈ Complex.slitPlane) :
    (∀ᶠ v in 𝓝 t, DefinedF (offLog E) (offLogPower E) (Function.update env "x" v) rule5.result) ∧
      HasDerivAt (fun v => evalF (offLog E) (offLogPower E) (Function.update env "x" v) rule5.result)
        (evalF (offLog E) (offLogPower E) (Function.update env "x" t) rule5.body) t := by
  have K := (Laws.offLog E).pow
  have A := ArctanCalc.offLog E
  have pl := PolyLogCalc.offLog (hE.single (by simp [rule5.heads]))
  have hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
    (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := imaginaryUnit_complex (by simp [rule5.heads]) hE
  simp [rule5, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, pl.head, pl.dom, hi.1, hi.2,
    K.pow_neg_one, K.pow_two, K.pow_ofNat] at hcs hF hcut ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hcd, -, hc, -, he⟩ := hcs
  obtain ⟨hA, hq⟩ := hF
  have W2 := hcut.2
  have D := hA.mono fun v h => (arctan_mul_deriv A h).1
  have hk : c * d + Complex.I * e ≠ 0 := fun h => hcd (by
    linear_combination (c * d - Complex.I * e) * h + e ^ 2 * Complex.I_sq)
  have h0 := D.mono fun v h => (one_add_I_mul_ne h).1
  have hq0 : d + e * t ≠ 0 := hq.self_of_nhds.elim id (K.ne_zero _ _)
  have W1 : ∀ᶠ v in 𝓝 t, 2 * (1 + -(Complex.I * c * v))⁻¹ ∈ Complex.slitPlane := (hA.and D).mono fun v h => by
    have h1 := two_div_mem_slitPlane h.1 (by simpa only [mul_assoc] using (one_add_I_mul_ne h.2).1)
    simpa only [mul_assoc] using h1
  have P1 := W1.mono fun v h => by
    have h1 := one_sub_mem_polyLogPlane (E := E) _ h
    rwa [sub_eq_add_neg] at h1
  have P2 := W2.mono fun v h => by
    have h1 := one_sub_mem_polyLogPlane (E := E) _ h
    rwa [sub_eq_add_neg] at h1
  have hf := (arctan_mul_deriv A hA.self_of_nhds).2
  have w1 := arctan_w1 D.self_of_nhds h0.self_of_nhds
  have w2 := arctan_w2 (d := d) (e := e) D.self_of_nhds h0.self_of_nhds hk
  have n2 := arctan_w2_ne (d := d) (e := e) D.self_of_nhds hcd
  have hl := arctan_ln_sub (d := d) (e := e) D.self_of_nhds hk hc hq0
  simp only [mul_inv_rev (c * d + Complex.I * e)] at w2 n2 hl
  have H1 := pl.arctan_sq (a := a) (b := b) hf w1 (arctan_w1_ne D.self_of_nhds) P1.self_of_nhds
    (((LogCalc.offLog E).ln _ W1.self_of_nhds).comp t w1)
  have H2 := pl.arctan_sq (a := a) (b := b) hf w2 n2 P2.self_of_nhds
    (((LogCalc.offLog E).ln _ W2.self_of_nhds).comp t w2)
  have H := (H2.fun_sub H1).mul_const e⁻¹
  rw [← mul_sub, hl] at H
  refine ⟨?_, (H.congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv ?_⟩
  · have h1 := h0.mono fun v h => Or.inl (b := (offLogPower E).powDefined (1 + -(Complex.I * c * v)) (-1)) h
    have h2 := h0.mono fun v h => Or.inl (b := (offLogPower E).powDefined
      ((c * d + Complex.I * e) * (1 + -(Complex.I * c * v))) (-1)) (And.intro hk h)
    have h3 : ∀ x, ¬e = 0 ∨ x := fun _ => .inl he
    simp only [h3, and_true]
    from_hyps
  · ring
  · field_simp

/-- RUBI 5.3.3 #5, over ℂ off the branch cuts of the arctangent and of the logarithms in the result. -/
theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  holdsFX_offCut_result (by decide) (by simp [Supported, rule5.heads, Heads.imaginaryUnit, Heads.polyLog])
    (fun E hE => by
      have K := PowerCalc.complexWith E
      have hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
        (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] :=
        imaginaryUnit_complex (by simp [rule5.heads]) hE
      refine cutThin_of_varies (x := "x") fun env hcs t hF e he => ?_
      simp [rule5, CondF, DefinedF, evalF, K.pow_neg_one, K.pow_two] at hcs hF he
      obtain ⟨hcd, -, hc, -, -⟩ := hcs
      obtain ⟨hA, -⟩ := hF
      have D : ∀ᶠ v in 𝓝 t, 1 + env "c" ^ 2 * v ^ 2 ≠ 0 := hA.mono fun v h h1 =>
        one_add_sq_ne h (by linear_combination h1)
      have h0 := D.mono fun v h => (one_add_I_mul_ne h).1
      have hk : env "c" * env "d" + Complex.I * env "e" ≠ 0 := fun h => hcd (by
        linear_combination (env "c" * env "d" - Complex.I * env "e") * h + env "e" ^ 2 * Complex.I_sq)
      have hk' : env "c" * env "d" - Complex.I * env "e" ≠ 0 := fun h => hcd (by
        linear_combination (env "c" * env "d" + Complex.I * env "e") * h + env "e" ^ 2 * Complex.I_sq)
      rcases he with rfl | rfl
      · exact ⟨.of_forall fun v => by simp [DefinedF, evalF],
        (varies_one_add_mul_sq hc).congr fun v => by simp [evalF, K.pow_two]⟩
      refine ⟨h0.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, hi.1, hi.2, h, hk],
        (Varies.moebius (a := 2 * env "c" * env "d") (b := 2 * env "c" * env "e")
          (c := env "c" * env "d" + Complex.I * env "e")
          (d := (env "c" * env "d" + Complex.I * env "e") * -(Complex.I * env "c")) (fun h => ?_)
          (h0.mono fun v h h1 => mul_ne_zero hk h (by linear_combination h1))).congr fun v => ?_⟩
      · have h1 : 2 * env "c" * (env "c" * env "d" + Complex.I * env "e") *
            (Complex.I * (env "c" * env "d" - Complex.I * env "e")) = 0 := by
          linear_combination h - 2 * env "c" * (env "c" * env "d" + Complex.I * env "e") * env "e" *
            Complex.I_sq
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) hk)
          (mul_ne_zero Complex.I_ne_zero hk') h1
      · simp only [evalF, evalArgsF, hi.1, K.pow_neg_one, Function.update_self, ne_eq,
          not_false_eq_true, Function.update_of_ne, reduceCtorEq, String.reduceEq, Int.cast_ofNat,
          Int.cast_one, Int.cast_neg]
        ring_nf)
    fun _ hE env hcs t hF hcut => rule5_offLog hE env hcs t hF hcut

/-- RUBI 5.3.3 #6 off the branch cuts. -/
theorem rule6_offLog {E : Ext ℂ} (hE : E.Admits HeadSem.complex rule6.heads) (env : String → ℂ)
    (hcs : ∀ c ∈ rule6.conditions, CondF (offLog E) (offLogPower E) env c) (t : ℂ)
    (hF : ∀ᶠ v in 𝓝 t, DefinedF (offLog E) (offLogPower E) (Function.update env "x" v) rule6.body)
    (hcut : ∀ᶠ v in 𝓝 t, ∀ e ∈ rule6.offCutComplex,
      evalF (offLog E) (offLogPower E) (Function.update env "x" v) e ∈ Complex.slitPlane) :
    (∀ᶠ v in 𝓝 t, DefinedF (offLog E) (offLogPower E) (Function.update env "x" v) rule6.result) ∧
      HasDerivAt (fun v => evalF (offLog E) (offLogPower E) (Function.update env "x" v) rule6.result)
        (evalF (offLog E) (offLogPower E) (Function.update env "x" t) rule6.body) t := by
  have K := (Laws.offLog E).pow
  have A := ArctanCalc.offLog E
  have pl := PolyLogCalc.offLog (hE.single (by simp [rule6.heads]))
  have hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
    (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := imaginaryUnit_complex (by simp [rule6.heads]) hE
  simp [rule6, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, pl.head, pl.dom, hi.1, hi.2,
    K.pow_neg_one, K.pow_two, K.pow_ofNat] at hcs hF hcut ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hcd, -, hc, -, he⟩ := hcs
  obtain ⟨⟨hx, hA⟩, hq⟩ := hF
  obtain ⟨-, W1, W2⟩ : _ ∧ _ ∧ _ := by simpa only [eventually_and] using hcut
  have hx0 : ∀ᶠ v in 𝓝 t, v ≠ 0 := hx.mono fun v h => h.elim And.right fun h =>
    right_ne_zero_of_mul (K.ne_zero _ _ h)
  have D := (hx0.and hA).mono fun v h => (arctan_inv_mul_deriv A hc h.1 h.2).1
  have hk : c * d + Complex.I * e ≠ 0 := fun h => hcd (by
    linear_combination (c * d - Complex.I * e) * h + e ^ 2 * Complex.I_sq)
  have h0 := D.mono fun v h => (one_add_I_mul_ne h).1
  have hq0 : d + e * t ≠ 0 := hq.self_of_nhds.elim id (K.ne_zero _ _)
  have P1 := W1.mono fun v h => by
    have h1 := one_sub_mem_polyLogPlane (E := E) _ h
    rwa [sub_eq_add_neg] at h1
  have P2 := W2.mono fun v h => by
    have h1 := one_sub_mem_polyLogPlane (E := E) _ h
    rwa [sub_eq_add_neg] at h1
  have hf : HasDerivAt (fun v => -(offLog E).arctan (v⁻¹ * c⁻¹)) (c * (1 + c ^ 2 * t ^ 2)⁻¹) t :=
    (arctan_inv_mul_deriv A hc hx0.self_of_nhds hA.self_of_nhds).2.fun_neg.congr_deriv (neg_neg _)
  have w1 := arctan_w1 D.self_of_nhds h0.self_of_nhds
  have w2 := arctan_w2 (d := d) (e := e) D.self_of_nhds h0.self_of_nhds hk
  have n2 := arctan_w2_ne (d := d) (e := e) D.self_of_nhds hcd
  have hl := arctan_ln_sub (d := d) (e := e) D.self_of_nhds hk hc hq0
  simp only [mul_inv_rev (c * d + Complex.I * e)] at w2 n2 hl
  have H1 := pl.arctan_sq (a := a) (b := -b) hf w1 (arctan_w1_ne D.self_of_nhds) P1.self_of_nhds
    (((LogCalc.offLog E).ln _ W1.self_of_nhds).comp t w1)
  have H2 := pl.arctan_sq (a := a) (b := -b) hf w2 n2 P2.self_of_nhds
    (((LogCalc.offLog E).ln _ W2.self_of_nhds).comp t w2)
  have H := (H2.fun_sub H1).mul_const e⁻¹
  rw [← mul_sub, hl] at H
  simp only [neg_mul_neg] at H
  refine ⟨?_, (H.congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv ?_⟩
  · have h1 := h0.mono fun v h => Or.inl (b := (offLogPower E).powDefined (1 + -(Complex.I * c * v)) (-1)) h
    have h2 := h0.mono fun v h => Or.inl (b := (offLogPower E).powDefined
      ((c * d + Complex.I * e) * (1 + -(Complex.I * c * v))) (-1)) (And.intro hk h)
    have h3 : ∀ x, ¬e = 0 ∨ x := fun _ => .inl he
    simp only [h3, and_true]
    from_hyps
  · ring
  · field_simp

/-- RUBI 5.3.3 #6, over ℂ off the branch cuts of the arctangent and of the logarithms in the result. -/
theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex :=
  holdsFX_offCut_result (by decide) (by simp [Supported, rule6.heads, Heads.imaginaryUnit, Heads.polyLog])
    (fun E hE => by
      have K := PowerCalc.complexWith E
      have hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
        (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] :=
        imaginaryUnit_complex (by simp [rule6.heads]) hE
      refine cutThin_of_varies (x := "x") fun env hcs t hF e he => ?_
      simp [rule6, CondF, DefinedF, evalF, K.pow_neg_one, K.pow_two] at hcs hF he
      obtain ⟨hcd, -, hc, -, -⟩ := hcs
      obtain ⟨⟨hx, hA⟩, -⟩ := hF
      have hx0 : ∀ᶠ v in 𝓝 t, v ≠ 0 := hx.mono fun v h => h.elim And.right fun h =>
        right_ne_zero_of_mul (K.ne_zero _ _ h)
      have D : ∀ᶠ v in 𝓝 t, 1 + env "c" ^ 2 * v ^ 2 ≠ 0 := (hx0.and hA).mono fun v h h1 =>
        one_add_sq_ne h.2 (by have := h.1; field_simp; linear_combination h1)
      have h0 := D.mono fun v h => (one_add_I_mul_ne h).1
      have hk : env "c" * env "d" + Complex.I * env "e" ≠ 0 := fun h => hcd (by
        linear_combination (env "c" * env "d" - Complex.I * env "e") * h + env "e" ^ 2 * Complex.I_sq)
      have hk' : env "c" * env "d" - Complex.I * env "e" ≠ 0 := fun h => hcd (by
        linear_combination (env "c" * env "d" + Complex.I * env "e") * h + env "e" ^ 2 * Complex.I_sq)
      rcases he with rfl | rfl | rfl
      · exact ⟨hx.mono fun v h => by simpa [DefinedF, evalF] using h,
        (varies_one_add_mul_inv_sq hc (hx0.mono fun v h => mul_ne_zero hc h)).congr fun v => by
          simp [evalF, K.pow_neg_one, K.pow_two]⟩
      · exact ⟨h0.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, hi.1, hi.2, h],
        (Varies.moebius (a := 2) (b := 0) (c := 1) (d := -(Complex.I * env "c")) (by simp [hc])
          (h0.mono fun v h => by simpa only [neg_mul] using h)).congr fun v => by
            simp [evalF, evalArgsF, hi.1, K.pow_neg_one]⟩
      refine ⟨h0.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, hi.1, hi.2, h, hk],
        (Varies.moebius (a := 2 * env "c" * env "d") (b := 2 * env "c" * env "e")
          (c := env "c" * env "d" + Complex.I * env "e")
          (d := (env "c" * env "d" + Complex.I * env "e") * -(Complex.I * env "c")) (fun h => ?_)
          (h0.mono fun v h h1 => mul_ne_zero hk h (by linear_combination h1))).congr fun v => ?_⟩
      · have h1 : 2 * env "c" * (env "c" * env "d" + Complex.I * env "e") *
            (Complex.I * (env "c" * env "d" - Complex.I * env "e")) = 0 := by
          linear_combination h - 2 * env "c" * (env "c" * env "d" + Complex.I * env "e") * env "e" *
            Complex.I_sq
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) hk)
          (mul_ne_zero Complex.I_ne_zero hk') h1
      · simp only [evalF, evalArgsF, hi.1, K.pow_neg_one, Function.update_self, ne_eq,
          not_false_eq_true, Function.update_of_ne, reduceCtorEq, String.reduceEq, Int.cast_ofNat,
          Int.cast_one, Int.cast_neg]
        ring_nf)
    fun _ hE env hcs t hF hcut => rule6_offLog hE env hcs t hF hcut

/-- RUBI 5.3.3 #7 off the branch cuts. -/
theorem rule7_offLog {E : Ext ℂ} (hE : E.Admits HeadSem.complex rule7.heads) (env : String → ℂ)
    (hcs : ∀ c ∈ rule7.conditions, CondF (offLog E) (offLogPower E) env c) (t : ℂ)
    (hF : ∀ᶠ v in 𝓝 t, DefinedF (offLog E) (offLogPower E) (Function.update env "x" v) rule7.body)
    (hcut : ∀ᶠ v in 𝓝 t, ∀ e ∈ rule7.offCutComplex,
      evalF (offLog E) (offLogPower E) (Function.update env "x" v) e ∈ Complex.slitPlane) :
    (∀ᶠ v in 𝓝 t, DefinedF (offLog E) (offLogPower E) (Function.update env "x" v) rule7.result) ∧
      HasDerivAt (fun v => evalF (offLog E) (offLogPower E) (Function.update env "x" v) rule7.result)
        (evalF (offLog E) (offLogPower E) (Function.update env "x" t) rule7.body) t := by
  have K := (Laws.offLog E).pow
  have A := ArctanCalc.offLog E
  have pl := PolyLogCalc.offLog (hE.single (by simp [rule7.heads]))
  have hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
    (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := imaginaryUnit_complex (by simp [rule7.heads]) hE
  simp [rule7, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, pl.head, pl.dom, hi.1, hi.2,
    K.pow_neg_one, K.pow_two, K.pow_ofNat] at hcs hF hcut ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hcd, -, hc, -, he⟩ := hcs
  obtain ⟨hA, hq⟩ := hF
  have W2 := hcut.2
  have D := hA.mono fun v h => (arctan_mul_deriv A h).1
  have hk : c * d + Complex.I * e ≠ 0 := fun h => hcd (by
    linear_combination (c * d - Complex.I * e) * h + e ^ 2 * Complex.I_sq)
  have h0 := D.mono fun v h => (one_add_I_mul_ne h).1
  have hq0 : d + e * t ≠ 0 := hq.self_of_nhds.elim id (K.ne_zero _ _)
  have W1 : ∀ᶠ v in 𝓝 t, 2 * (1 + -(Complex.I * c * v))⁻¹ ∈ Complex.slitPlane := (hA.and D).mono fun v h => by
    have h1 := two_div_mem_slitPlane h.1 (by simpa only [mul_assoc] using (one_add_I_mul_ne h.2).1)
    simpa only [mul_assoc] using h1
  have P1 := W1.mono fun v h => by
    have h1 := one_sub_mem_polyLogPlane (E := E) _ h
    rwa [sub_eq_add_neg] at h1
  have P2 := W2.mono fun v h => by
    have h1 := one_sub_mem_polyLogPlane (E := E) _ h
    rwa [sub_eq_add_neg] at h1
  have hf := (arctan_mul_deriv A hA.self_of_nhds).2
  have w1 := arctan_w1 D.self_of_nhds h0.self_of_nhds
  have w2 := arctan_w2 (d := d) (e := e) D.self_of_nhds h0.self_of_nhds hk
  have n2 := arctan_w2_ne (d := d) (e := e) D.self_of_nhds hcd
  have hl := arctan_ln_sub (d := d) (e := e) D.self_of_nhds hk hc hq0
  simp only [mul_inv_rev (c * d + Complex.I * e)] at w2 n2 hl
  have H1 := pl.arctan_cube (a := a) (b := b) hf w1 (arctan_w1_ne D.self_of_nhds) P1.self_of_nhds
    (((LogCalc.offLog E).ln _ W1.self_of_nhds).comp t w1)
  have H2 := pl.arctan_cube (a := a) (b := b) hf w2 n2 P2.self_of_nhds
    (((LogCalc.offLog E).ln _ W2.self_of_nhds).comp t w2)
  have H := (H2.fun_sub H1).mul_const e⁻¹
  rw [← mul_sub, hl] at H
  refine ⟨?_, (H.congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv ?_⟩
  · have h1 := h0.mono fun v h => Or.inl (b := (offLogPower E).powDefined (1 + -(Complex.I * c * v)) (-1)) h
    have h2 := h0.mono fun v h => Or.inl (b := (offLogPower E).powDefined
      ((c * d + Complex.I * e) * (1 + -(Complex.I * c * v))) (-1)) (And.intro hk h)
    have h3 : ∀ x, ¬e = 0 ∨ x := fun _ => .inl he
    simp only [h3, and_true]
    from_hyps
  · ring
  · field_simp

/-- RUBI 5.3.3 #7, over ℂ off the branch cuts of the arctangent and of the logarithms in the result. -/
theorem rule7_v2fractional_complex : CRule.HoldsFX rule7.heads rule7 .complex :=
  holdsFX_offCut_result (by decide) (by simp [Supported, rule7.heads, Heads.imaginaryUnit, Heads.polyLog])
    (fun E hE => by
      have K := PowerCalc.complexWith E
      have hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
        (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] :=
        imaginaryUnit_complex (by simp [rule7.heads]) hE
      refine cutThin_of_varies (x := "x") fun env hcs t hF e he => ?_
      simp [rule7, CondF, DefinedF, evalF, K.pow_neg_one, K.pow_two] at hcs hF he
      obtain ⟨hcd, -, hc, -, -⟩ := hcs
      obtain ⟨hA, -⟩ := hF
      have D : ∀ᶠ v in 𝓝 t, 1 + env "c" ^ 2 * v ^ 2 ≠ 0 := hA.mono fun v h h1 =>
        one_add_sq_ne h (by linear_combination h1)
      have h0 := D.mono fun v h => (one_add_I_mul_ne h).1
      have hk : env "c" * env "d" + Complex.I * env "e" ≠ 0 := fun h => hcd (by
        linear_combination (env "c" * env "d" - Complex.I * env "e") * h + env "e" ^ 2 * Complex.I_sq)
      have hk' : env "c" * env "d" - Complex.I * env "e" ≠ 0 := fun h => hcd (by
        linear_combination (env "c" * env "d" + Complex.I * env "e") * h + env "e" ^ 2 * Complex.I_sq)
      rcases he with rfl | rfl
      · exact ⟨.of_forall fun v => by simp [DefinedF, evalF],
        (varies_one_add_mul_sq hc).congr fun v => by simp [evalF, K.pow_two]⟩
      refine ⟨h0.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, hi.1, hi.2, h, hk],
        (Varies.moebius (a := 2 * env "c" * env "d") (b := 2 * env "c" * env "e")
          (c := env "c" * env "d" + Complex.I * env "e")
          (d := (env "c" * env "d" + Complex.I * env "e") * -(Complex.I * env "c")) (fun h => ?_)
          (h0.mono fun v h h1 => mul_ne_zero hk h (by linear_combination h1))).congr fun v => ?_⟩
      · have h1 : 2 * env "c" * (env "c" * env "d" + Complex.I * env "e") *
            (Complex.I * (env "c" * env "d" - Complex.I * env "e")) = 0 := by
          linear_combination h - 2 * env "c" * (env "c" * env "d" + Complex.I * env "e") * env "e" *
            Complex.I_sq
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) hk)
          (mul_ne_zero Complex.I_ne_zero hk') h1
      · simp only [evalF, evalArgsF, hi.1, K.pow_neg_one, Function.update_self, ne_eq,
          not_false_eq_true, Function.update_of_ne, reduceCtorEq, String.reduceEq, Int.cast_ofNat,
          Int.cast_one, Int.cast_neg]
        ring_nf)
    fun _ hE env hcs t hF hcut => rule7_offLog hE env hcs t hF hcut

/-- RUBI 5.3.3 #8 off the branch cuts. -/
theorem rule8_offLog {E : Ext ℂ} (hE : E.Admits HeadSem.complex rule8.heads) (env : String → ℂ)
    (hcs : ∀ c ∈ rule8.conditions, CondF (offLog E) (offLogPower E) env c) (t : ℂ)
    (hF : ∀ᶠ v in 𝓝 t, DefinedF (offLog E) (offLogPower E) (Function.update env "x" v) rule8.body)
    (hcut : ∀ᶠ v in 𝓝 t, ∀ e ∈ rule8.offCutComplex,
      evalF (offLog E) (offLogPower E) (Function.update env "x" v) e ∈ Complex.slitPlane) :
    (∀ᶠ v in 𝓝 t, DefinedF (offLog E) (offLogPower E) (Function.update env "x" v) rule8.result) ∧
      HasDerivAt (fun v => evalF (offLog E) (offLogPower E) (Function.update env "x" v) rule8.result)
        (evalF (offLog E) (offLogPower E) (Function.update env "x" t) rule8.body) t := by
  have K := (Laws.offLog E).pow
  have A := ArctanCalc.offLog E
  have pl := PolyLogCalc.offLog (hE.single (by simp [rule8.heads]))
  have hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
    (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := imaginaryUnit_complex (by simp [rule8.heads]) hE
  simp [rule8, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, pl.head, pl.dom, hi.1, hi.2,
    K.pow_neg_one, K.pow_two, K.pow_ofNat] at hcs hF hcut ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hcd, -, hc, -, he⟩ := hcs
  obtain ⟨⟨hx, hA⟩, hq⟩ := hF
  obtain ⟨-, W1, W2⟩ : _ ∧ _ ∧ _ := by simpa only [eventually_and] using hcut
  have hx0 : ∀ᶠ v in 𝓝 t, v ≠ 0 := hx.mono fun v h => h.elim And.right fun h =>
    right_ne_zero_of_mul (K.ne_zero _ _ h)
  have D := (hx0.and hA).mono fun v h => (arctan_inv_mul_deriv A hc h.1 h.2).1
  have hk : c * d + Complex.I * e ≠ 0 := fun h => hcd (by
    linear_combination (c * d - Complex.I * e) * h + e ^ 2 * Complex.I_sq)
  have h0 := D.mono fun v h => (one_add_I_mul_ne h).1
  have hq0 : d + e * t ≠ 0 := hq.self_of_nhds.elim id (K.ne_zero _ _)
  have P1 := W1.mono fun v h => by
    have h1 := one_sub_mem_polyLogPlane (E := E) _ h
    rwa [sub_eq_add_neg] at h1
  have P2 := W2.mono fun v h => by
    have h1 := one_sub_mem_polyLogPlane (E := E) _ h
    rwa [sub_eq_add_neg] at h1
  have hf : HasDerivAt (fun v => -(offLog E).arctan (v⁻¹ * c⁻¹)) (c * (1 + c ^ 2 * t ^ 2)⁻¹) t :=
    (arctan_inv_mul_deriv A hc hx0.self_of_nhds hA.self_of_nhds).2.fun_neg.congr_deriv (neg_neg _)
  have w1 := arctan_w1 D.self_of_nhds h0.self_of_nhds
  have w2 := arctan_w2 (d := d) (e := e) D.self_of_nhds h0.self_of_nhds hk
  have n2 := arctan_w2_ne (d := d) (e := e) D.self_of_nhds hcd
  have hl := arctan_ln_sub (d := d) (e := e) D.self_of_nhds hk hc hq0
  simp only [mul_inv_rev (c * d + Complex.I * e)] at w2 n2 hl
  have H1 := pl.arctan_cube (a := a) (b := -b) hf w1 (arctan_w1_ne D.self_of_nhds) P1.self_of_nhds
    (((LogCalc.offLog E).ln _ W1.self_of_nhds).comp t w1)
  have H2 := pl.arctan_cube (a := a) (b := -b) hf w2 n2 P2.self_of_nhds
    (((LogCalc.offLog E).ln _ W2.self_of_nhds).comp t w2)
  have H := (H2.fun_sub H1).mul_const e⁻¹
  rw [← mul_sub, hl] at H
  simp only [neg_mul_neg] at H
  refine ⟨?_, (H.congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv ?_⟩
  · have h1 := h0.mono fun v h => Or.inl (b := (offLogPower E).powDefined (1 + -(Complex.I * c * v)) (-1)) h
    have h2 := h0.mono fun v h => Or.inl (b := (offLogPower E).powDefined
      ((c * d + Complex.I * e) * (1 + -(Complex.I * c * v))) (-1)) (And.intro hk h)
    have h3 : ∀ x, ¬e = 0 ∨ x := fun _ => .inl he
    simp only [h3, and_true]
    from_hyps
  · ring
  · field_simp

/-- RUBI 5.3.3 #8, over ℂ off the branch cuts of the arctangent and of the logarithms in the result. -/
theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex :=
  holdsFX_offCut_result (by decide) (by simp [Supported, rule8.heads, Heads.imaginaryUnit, Heads.polyLog])
    (fun E hE => by
      have K := PowerCalc.complexWith E
      have hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
        (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] :=
        imaginaryUnit_complex (by simp [rule8.heads]) hE
      refine cutThin_of_varies (x := "x") fun env hcs t hF e he => ?_
      simp [rule8, CondF, DefinedF, evalF, K.pow_neg_one, K.pow_two] at hcs hF he
      obtain ⟨hcd, -, hc, -, -⟩ := hcs
      obtain ⟨⟨hx, hA⟩, -⟩ := hF
      have hx0 : ∀ᶠ v in 𝓝 t, v ≠ 0 := hx.mono fun v h => h.elim And.right fun h =>
        right_ne_zero_of_mul (K.ne_zero _ _ h)
      have D : ∀ᶠ v in 𝓝 t, 1 + env "c" ^ 2 * v ^ 2 ≠ 0 := (hx0.and hA).mono fun v h h1 =>
        one_add_sq_ne h.2 (by have := h.1; field_simp; linear_combination h1)
      have h0 := D.mono fun v h => (one_add_I_mul_ne h).1
      have hk : env "c" * env "d" + Complex.I * env "e" ≠ 0 := fun h => hcd (by
        linear_combination (env "c" * env "d" - Complex.I * env "e") * h + env "e" ^ 2 * Complex.I_sq)
      have hk' : env "c" * env "d" - Complex.I * env "e" ≠ 0 := fun h => hcd (by
        linear_combination (env "c" * env "d" + Complex.I * env "e") * h + env "e" ^ 2 * Complex.I_sq)
      rcases he with rfl | rfl | rfl
      · exact ⟨hx.mono fun v h => by simpa [DefinedF, evalF] using h,
        (varies_one_add_mul_inv_sq hc (hx0.mono fun v h => mul_ne_zero hc h)).congr fun v => by
          simp [evalF, K.pow_neg_one, K.pow_two]⟩
      · exact ⟨h0.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, hi.1, hi.2, h],
        (Varies.moebius (a := 2) (b := 0) (c := 1) (d := -(Complex.I * env "c")) (by simp [hc])
          (h0.mono fun v h => by simpa only [neg_mul] using h)).congr fun v => by
            simp [evalF, evalArgsF, hi.1, K.pow_neg_one]⟩
      refine ⟨h0.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, hi.1, hi.2, h, hk],
        (Varies.moebius (a := 2 * env "c" * env "d") (b := 2 * env "c" * env "e")
          (c := env "c" * env "d" + Complex.I * env "e")
          (d := (env "c" * env "d" + Complex.I * env "e") * -(Complex.I * env "c")) (fun h => ?_)
          (h0.mono fun v h h1 => mul_ne_zero hk h (by linear_combination h1))).congr fun v => ?_⟩
      · have h1 : 2 * env "c" * (env "c" * env "d" + Complex.I * env "e") *
            (Complex.I * (env "c" * env "d" - Complex.I * env "e")) = 0 := by
          linear_combination h - 2 * env "c" * (env "c" * env "d" + Complex.I * env "e") * env "e" *
            Complex.I_sq
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) hk)
          (mul_ne_zero Complex.I_ne_zero hk') h1
      · simp only [evalF, evalArgsF, hi.1, K.pow_neg_one, Function.update_self, ne_eq,
          not_false_eq_true, Function.update_of_ne, reduceCtorEq, String.reduceEq, Int.cast_ofNat,
          Int.cast_one, Int.cast_neg]
        ring_nf)
    fun _ hE env hcs t hF hcut => rule8_offLog hE env hcs t hF hcut

end

end OSR.Rubi.S5_3_3
