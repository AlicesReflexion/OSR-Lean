module

public import OSR.Rubi.C5.S5_3_4.Stated3
public import OSR.Toolkit.ArctanPolyLog
public import OSR.Toolkit.BranchCutResult
public import OSR.Toolkit.ErrorIntegrals
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PowerSubstitution
public import OSR.Toolkit.SqrtRatioCut

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: proofs (core v2 layout, docs/core-v2.md)

The inverse tangent over `√(d + e x²)`, over ℂ off the branch cuts. -/

namespace OSR.Rubi.S5_3_4

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- RUBI 5.3.4 #18 off the branch cut of the arctangent. -/
theorem rule24_offLog {E : Ext ℂ} (hE : E.Admits HeadSem.complex rule24.heads) :
    AntiderivHoldsUnderF (offLog E) (offLogPower E) "x" rule24.conditions rule24.body rule24.result := by
  have K := (Laws.offLog E).pow
  have ic := invCalc_offLog E
  have pl := PolyLogCalc.offLog (hE.single (by simp [rule24.heads]))
  have R := SqrtRatioCalc.offLog E pl
  have A := ArctanCalc.offLog E
  have hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
    (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := imaginaryUnit_complex (by simp [rule24.heads]) hE
  intro env hcs t hF
  simp [rule24, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, pl.head, pl.dom, hi.1, hi.2, K.pow_neg_one,
    K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨he, hd, -, hc, -⟩ := hcs
  obtain ⟨⟨hx, hA⟩, hr, hq⟩ := hF
  have hx0 : ∀ᶠ v in 𝓝 t, v ≠ 0 := hx.mono fun v h =>
    h.elim And.right fun h => right_ne_zero_of_mul (K.ne_zero _ _ h)
  obtain ⟨⟨r1, r2⟩, ho, e1⟩ := R.near (κ := Complex.I * c) K hd (by linear_combination he + c ^ 2 * d * Complex.I_sq) hr hq
  have key : ∀ v, (offLog E).root (1 + Complex.I * c * v) 2 *
      ((offLog E).root (1 + -(Complex.I * c * v)) 2)⁻¹ = sqrtRatio (offLog E) (Complex.I * c * v) :=
    fun v => rfl
  have h1 := ho.mono fun _ h => h.1.1
  have h2 := ho.mono fun _ h => h.2.1
  have h3 := ho.mono fun v h => Or.inl (b := (offLogPower E).powDefined
    ((offLog E).root (1 + -(Complex.I * c * v)) 2) (-1)) h.2.2
  have key' : ∀ v, Complex.I * (offLog E).root (1 + Complex.I * c * v) 2 *
      ((offLog E).root (1 + -(Complex.I * c * v)) 2)⁻¹ =
        Complex.I * sqrtRatio (offLog E) (Complex.I * c * v) := fun v => by rw [mul_assoc, key]
  simp only [key, key'] at *
  have h4 := ho.mono fun _ h => (R.arctan _ h).1
  have h5 := ho.mono fun _ h => (R.arctan _ h).2.2.1
  have h6 := ho.mono fun _ h => (R.arctan _ h).2.2.2.1
  have hk : ¬c = 0 ∧ ¬(offLog E).root d 2 = 0 ∨
    (offLogPower E).powDefined (c * (offLog E).root d 2) (-1) := .inl ⟨hc, r2⟩
  obtain ⟨H1, H2⟩ := R.arctan_deriv pl ic two_ne_zero ho.self_of_nhds
  have H3 := (arctan_inv_mul_deriv A hc hx0.self_of_nhds hA.self_of_nhds).2.congr_deriv
    (g' := -(c * (1 - (Complex.I * c * t) ^ 2)⁻¹)) (by
      rw [show 1 - (Complex.I * c * t) ^ 2 = 1 + c ^ 2 * t ^ 2 by
        linear_combination -(c ^ 2 * t ^ 2) * Complex.I_sq])
  refine ⟨by repeat' first | assumption | apply And.intro, ?_⟩
  refine (((((H3.const_mul b).const_add a).fun_mul H1).const_mul
    (-(2 * Complex.I * (((offLog E).root d 2)⁻¹ * c⁻¹)))).fun_add
    (H2.const_mul (-(Complex.I * b * (((offLog E).root d 2)⁻¹ * c⁻¹))))).congr_deriv ?_
      |>.congr_of_eventuallyEq (.of_forall fun v => ?_)
  swap
  · ring
  rw [e1, mul_inv ((offLog E).root d 2)]
  generalize (1 - (Complex.I * c * t) ^ 2)⁻¹ = W
  generalize ((offLog E).root (1 + Complex.I * c * t) 2 *
    (offLog E).root (1 + -(Complex.I * c * t)) 2)⁻¹ = V
  have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
  linear_combination (-(Complex.I ^ 2 * (a + b * (offLog E).arctan (t⁻¹ * c⁻¹)) *
      ((offLog E).root d 2)⁻¹ * V) + 2 * Complex.I * ((offLog E).root d 2)⁻¹ * b * W *
        (offLog E).arctan (sqrtRatio (offLog E) (Complex.I * c * t)) * (1 + Complex.I ^ 2)) * hcc +
    (2 * Complex.I * ((offLog E).root d 2)⁻¹ * b * W *
        (offLog E).arctan (sqrtRatio (offLog E) (Complex.I * c * t)) -
      (a + b * (offLog E).arctan (t⁻¹ * c⁻¹)) * ((offLog E).root d 2)⁻¹ * V) * Complex.I_sq

/-- RUBI 5.3.4 #18, over ℂ off the branch cut of the arctangent. -/
theorem rule24_v2fractional_complex : CRule.HoldsFX rule24.heads rule24 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule24.heads, Heads.imaginaryUnit, Heads.polyLog])
    (fun E hE => by
      have K := PowerCalc.complexWith E
      refine cutThin_of_varies (x := "x") fun env hcs t hF e he => ?_
      simp [rule24, CondF, DefinedF, evalF, K.pow_neg_one, K.pow_two] at hcs hF he
      obtain ⟨-, -, -, hc, -⟩ := hcs
      obtain ⟨⟨hx, -⟩, -⟩ := hF
      have hx0 : ∀ᶠ v in 𝓝 t, v ≠ 0 := hx.mono fun v h =>
        h.elim And.right fun h => right_ne_zero_of_mul (K.ne_zero _ _ h)
      subst he
      exact ⟨hx0.mono fun v h => by simp [DefinedF, evalF, hc, h],
        (varies_one_add_mul_inv_sq hc (hx0.mono fun v h => mul_ne_zero hc h)).congr fun v => by
          simp [evalF, K.pow_neg_one, K.pow_two]⟩)
    fun _ hE => rule24_offLog hE

/-- RUBI 5.3.4 #84 off the branch cut of the arctangent. -/
theorem rule92_offLog {E : Ext ℂ} (hE : E.Admits HeadSem.complex rule92.heads) :
    AntiderivHoldsUnderF (offLog E) (offLogPower E) "x" rule92.conditions rule92.body rule92.result := by
  have K := (Laws.offLog E).pow
  have ic := invCalc_offLog E
  have pl := PolyLogCalc.offLog (hE.single (by simp [rule92.heads]))
  have R := SqrtRatioCalc.offLog E pl
  have A := ArctanCalc.offLog E
  have hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
    (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := imaginaryUnit_complex (by simp [rule92.heads]) hE
  intro env hcs t hF
  simp [rule92, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, pl.head, pl.dom, hi.1, hi.2, K.pow_neg_one,
    K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨he, hd, -, hc, -⟩ := hcs
  obtain ⟨⟨hx, hA⟩, hr, hq0⟩ := hF
  have hx0 : ∀ᶠ v in 𝓝 t, v ≠ 0 := hx.mono fun v h =>
    h.elim And.right fun h => right_ne_zero_of_mul (K.ne_zero _ _ h)
  have hq : ∀ᶠ v in 𝓝 t, ¬(offLog E).root (d + e * v ^ 2) 2 = 0 ∨
      (offLogPower E).powDefined ((offLog E).root (d + e * v ^ 2) 2) (-1) :=
    hq0.mono fun v h => .inl (h.elim And.right fun h => right_ne_zero_of_mul (K.ne_zero _ _ h))
  obtain ⟨⟨r1, r2⟩, ho, e1⟩ := R.near (κ := Complex.I * c) K hd (by linear_combination he + c ^ 2 * d * Complex.I_sq) hr hq
  have key : ∀ v, (offLog E).root (1 + Complex.I * c * v) 2 *
      ((offLog E).root (1 + -(Complex.I * c * v)) 2)⁻¹ = sqrtRatio (offLog E) (Complex.I * c * v) :=
    fun v => rfl
  have h1 := ho.mono fun _ h => h.1.1
  have h2 := ho.mono fun _ h => h.2.1
  have h3 := ho.mono fun v h => Or.inl (b := (offLogPower E).powDefined
    ((offLog E).root (1 + -(Complex.I * c * v)) 2) (-1)) h.2.2
  simp only [key] at *
  have h7 : ∀ᶠ v in 𝓝 t, RatioArctanh (offLog E) Heads.complexPolyLog Heads.polyLogPlane (Complex.I * c * v) := by
    filter_upwards [ho, hA, hx0] with v g1 g2 g3
    refine ratioArctanh_offLog pl g1 ?_ (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hc) g3)
    have h := one_add_I_mul_inv_mem (z := v⁻¹ * c⁻¹) g2
    rwa [show (-(Complex.I * c * v))⁻¹ = Complex.I * (v⁻¹ * c⁻¹) by
      rw [← neg_mul, ← neg_mul, mul_inv, mul_inv, inv_neg, Complex.inv_I]; ring]
  have h4 := h7.mono fun _ h => h.1
  have h5 := h7.mono fun _ h => h.2.1
  have h6 := h7.mono fun _ h => h.2.2.1
  have hk : ¬(offLog E).root d 2 = 0 ∨ (offLogPower E).powDefined ((offLog E).root d 2) (-1) := .inl r2
  obtain ⟨H1, H2⟩ := RatioArctanh.deriv pl ic two_ne_zero ho.self_of_nhds h7.self_of_nhds
    (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hc) hx0.self_of_nhds)
  have H3 := (arctan_inv_mul_deriv A hc hx0.self_of_nhds hA.self_of_nhds).2.congr_deriv
    (g' := -(c * (1 - (Complex.I * c * t) ^ 2)⁻¹)) (by
      rw [show 1 - (Complex.I * c * t) ^ 2 = 1 + c ^ 2 * t ^ 2 by
        linear_combination -(c ^ 2 * t ^ 2) * Complex.I_sq])
  refine ⟨by repeat' first | assumption | apply And.intro, ?_⟩
  refine (((((H3.const_mul b).const_add a).fun_mul H1).const_mul (-(2 * ((offLog E).root d 2)⁻¹))).fun_add
    (H2.const_mul (-(Complex.I * b * ((offLog E).root d 2)⁻¹)))).congr_deriv ?_ |>.congr_of_eventuallyEq
      (.of_forall fun v => ?_)
  swap
  · ring
  rw [e1, mul_inv ((offLog E).root d 2)]
  generalize (1 - (Complex.I * c * t) ^ 2)⁻¹ = W
  linear_combination 2 * b * c * W * ((offLog E).root d 2)⁻¹ *
    (offLog E).fn .arctanh (sqrtRatio (offLog E) (Complex.I * c * t)) * Complex.I_sq

/-- RUBI 5.3.4 #84, over ℂ off the branch cut of the arctangent. -/
theorem rule92_v2fractional_complex : CRule.HoldsFX rule92.heads rule92 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule92.heads, Heads.imaginaryUnit, Heads.polyLog])
    (fun E hE => by
      have K := PowerCalc.complexWith E
      refine cutThin_of_varies (x := "x") fun env hcs t hF e he => ?_
      simp [rule92, CondF, DefinedF, evalF, K.pow_neg_one, K.pow_two] at hcs hF he
      obtain ⟨-, -, -, hc, -⟩ := hcs
      obtain ⟨⟨hx, -⟩, -⟩ := hF
      have hx0 : ∀ᶠ v in 𝓝 t, v ≠ 0 := hx.mono fun v h =>
        h.elim And.right fun h => right_ne_zero_of_mul (K.ne_zero _ _ h)
      subst he
      exact ⟨hx0.mono fun v h => by simp [DefinedF, evalF, hc, h],
        (varies_one_add_mul_inv_sq hc (hx0.mono fun v h => mul_ne_zero hc h)).congr fun v => by
          simp [evalF, K.pow_neg_one, K.pow_two]⟩)
    fun _ hE => rule92_offLog hE

/-- RUBI 5.3.4 #83 off the branch cut of the arctangent and off the segment where `PolyLog[2, y]` has no value. -/
theorem rule91_offLog {E : Ext ℂ} (hE : E.Admits HeadSem.complex rule91.heads) (env : String → ℂ)
    (hcs : ∀ c ∈ rule91.conditions, CondF (offLog E) (offLogPower E) env c) (t : ℂ)
    (hF : ∀ᶠ v in 𝓝 t, DefinedF (offLog E) (offLogPower E) (Function.update env "x" v) rule91.body)
    (hcut : ∀ᶠ v in 𝓝 t, ∀ e ∈ rule91.offCutComplex,
      evalF (offLog E) (offLogPower E) (Function.update env "x" v) e ∈ Complex.slitPlane) :
    (∀ᶠ v in 𝓝 t, DefinedF (offLog E) (offLogPower E) (Function.update env "x" v) rule91.result) ∧
      HasDerivAt (fun v => evalF (offLog E) (offLogPower E) (Function.update env "x" v) rule91.result)
        (evalF (offLog E) (offLogPower E) (Function.update env "x" t) rule91.body) t := by
  have K := (Laws.offLog E).pow
  have ic := invCalc_offLog E
  have pl := PolyLogCalc.offLog (hE.single (by simp [rule91.heads]))
  have R := SqrtRatioCalc.offLog E pl
  have A := ArctanCalc.offLog E
  have hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
    (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := imaginaryUnit_complex (by simp [rule91.heads]) hE
  simp [rule91, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, pl.head, pl.dom, hi.1, hi.2, K.pow_neg_one,
    K.pow_two] at hcs hF hcut ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨he, hd, -, hc, -⟩ := hcs
  obtain ⟨hA, hr, hq0⟩ := hF
  have hx0 : ∀ᶠ v in 𝓝 t, v ≠ 0 := hq0.mono fun v h =>
    h.elim And.left fun h => left_ne_zero_of_mul (K.ne_zero _ _ h)
  have hq : ∀ᶠ v in 𝓝 t, ¬(offLog E).root (d + e * v ^ 2) 2 = 0 ∨
      (offLogPower E).powDefined ((offLog E).root (d + e * v ^ 2) 2) (-1) :=
    hq0.mono fun v h => .inl (h.elim And.right fun h => right_ne_zero_of_mul (K.ne_zero _ _ h))
  obtain ⟨⟨r1, r2⟩, ho, e1⟩ := R.near (κ := Complex.I * c) K hd (by linear_combination he + c ^ 2 * d * Complex.I_sq) hr hq
  have key : ∀ v, (offLog E).root (1 + Complex.I * c * v) 2 *
      ((offLog E).root (1 + -(Complex.I * c * v)) 2)⁻¹ = sqrtRatio (offLog E) (Complex.I * c * v) :=
    fun v => rfl
  have h1 := ho.mono fun _ h => h.1.1
  have h2 := ho.mono fun _ h => h.2.1
  have h3 := ho.mono fun v h => Or.inl (b := (offLogPower E).powDefined
    ((offLog E).root (1 + -(Complex.I * c * v)) 2) (-1)) h.2.2
  simp only [key] at *
  have h7 : ∀ᶠ v in 𝓝 t, RatioArctanh (offLog E) Heads.complexPolyLog Heads.polyLogPlane (Complex.I * c * v) := by
    filter_upwards [ho, hcut.2, hx0] with v g1 g2 g3
    refine ratioArctanh_offLog pl g1 ?_ (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hc) g3)
    rw [show (-(Complex.I * c * v))⁻¹ = Complex.I * (v⁻¹ * c⁻¹) by
      rw [← neg_mul, ← neg_mul, mul_inv, mul_inv, inv_neg, Complex.inv_I]; ring]
    exact g2
  have h4 := h7.mono fun _ h => h.1
  have h5 := h7.mono fun _ h => h.2.1
  have h6 := h7.mono fun _ h => h.2.2.1
  have hk : ¬(offLog E).root d 2 = 0 ∨ (offLogPower E).powDefined ((offLog E).root d 2) (-1) := .inl r2
  obtain ⟨H1, H2⟩ := RatioArctanh.deriv pl ic two_ne_zero ho.self_of_nhds h7.self_of_nhds
    (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hc) hx0.self_of_nhds)
  have H3 := (arctan_mul_deriv A hA.self_of_nhds).2.congr_deriv
    (g' := c * (1 - (Complex.I * c * t) ^ 2)⁻¹) (by
      rw [show 1 - (Complex.I * c * t) ^ 2 = 1 + c ^ 2 * t ^ 2 by
        linear_combination -(c ^ 2 * t ^ 2) * Complex.I_sq])
  refine ⟨by repeat' first | assumption | apply And.intro, ?_⟩
  refine (((((H3.const_mul b).const_add a).fun_mul H1).const_mul (-(2 * ((offLog E).root d 2)⁻¹))).fun_add
    (H2.const_mul (Complex.I * b * ((offLog E).root d 2)⁻¹))).congr_deriv ?_ |>.congr_of_eventuallyEq
      (.of_forall fun v => ?_)
  swap
  · ring
  rw [e1, mul_inv ((offLog E).root d 2)]
  generalize (1 - (Complex.I * c * t) ^ 2)⁻¹ = W
  linear_combination -(2 * b * c * W * ((offLog E).root d 2)⁻¹ *
    (offLog E).fn .arctanh (sqrtRatio (offLog E) (Complex.I * c * t))) * Complex.I_sq

/-- RUBI 5.3.4 #83, over ℂ off the branch cut of the arctangent and off the segment where `PolyLog[2, y]` has no value. -/
theorem rule91_v2fractional_complex : CRule.HoldsFX rule91.heads rule91 .complex :=
  holdsFX_offCut_result (by decide) (by simp [Supported, rule91.heads, Heads.imaginaryUnit, Heads.polyLog])
    (fun E hE => by
      have K := PowerCalc.complexWith E
      have hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
        (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] :=
        imaginaryUnit_complex (by simp [rule91.heads]) hE
      refine cutThin_of_varies (x := "x") fun env hcs t hF e he => ?_
      simp [rule91, CondF, DefinedF, evalF, K.pow_neg_one, K.pow_two] at hcs hF he
      obtain ⟨-, -, -, hc, -⟩ := hcs
      obtain ⟨-, -, hq0⟩ := hF
      have hx0 : ∀ᶠ v in 𝓝 t, v ≠ 0 := hq0.mono fun v h =>
        h.elim And.left fun h => left_ne_zero_of_mul (K.ne_zero _ _ h)
      rcases he with rfl | rfl
      · exact ⟨.of_forall fun v => by simp [DefinedF, evalF],
        (varies_one_add_mul_sq hc).congr fun v => by simp [evalF, K.pow_two]⟩
      exact ⟨hx0.mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, hi.1, hi.2, hc, h],
        (varies_one_add_mul_inv Complex.I_ne_zero hc hx0).congr fun v => by
          simp [evalF, evalArgsF, hi.1, hi.2, K.pow_neg_one]⟩)
    fun _ hE env hcs t hF hcut => rule91_offLog hE env hcs t hF hcut

end

end OSR.Rubi.S5_3_4
