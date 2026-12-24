module

public import OSR.FractionalPower.ComplexArccosh
public import OSR.Toolkit.InverseSecantSubstitution
public import OSR.Toolkit.OffLogLaws

@[expose] public section

/-! # Substitution by `arccosh(1/u(x))` and `arcsinh(1/u(x))`

For `y = arccosh(1/u)`: `sech y = u`, `tanh y = u s`, and `y' = -u' / (u² s)` with `s = √(-1 + 1/u) √(1 + 1/u)`, so
`sech y tanh y y' = -u'`. In the same way `csch y coth y y' = -u'` for `y = arcsinh(1/u)` and `s = √(1 + 1/u²)`. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem _root_.OSR.FractionalPower.CoshValues.realWith (E : Ext ℝ) : CoshValues (Interp.real.withExt E) :=
  let V := CoshValues.real
  ⟨V.cosh_arccosh, V.sinh_arccosh⟩

theorem _root_.OSR.FractionalPower.CoshValues.complexWith (E : Ext ℂ) : CoshValues (Interp.complex.withExt E) :=
  let V := CoshValues.complex
  ⟨V.cosh_arccosh, V.sinh_arccosh⟩

theorem _root_.OSR.FractionalPower.CoshCalc.arccosh_inverse (hc : CoshCalc I) (ic : InvCalc I) {u : 𝕜 → 𝕜} {u' t : 𝕜}
    (hu : HasDerivAt u u' t) (h' : u' ≠ 0) (h0 : u t ≠ 0) (hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (u v)⁻¹) :
    ArcInv I .arccosh (-1) u u' (I.root (-1 + (u t)⁻¹) 2 * I.root (1 + (u t)⁻¹) 2) t := by
  have hd := hu.fun_inv h0
  have z0 := hc.ne _ _ t hN hd (div_ne_zero (neg_ne_zero.2 h') (pow_ne_zero 2 h0))
  have hf := hN.self_of_nhds
  obtain ⟨h1, h2, a0⟩ := hc.root _ hf
  refine ⟨mul_ne_zero (ic.root_ne h1 z0) (ic.root_ne h2 a0), ((hc.arccosh _ hf z0).comp t hd).congr_deriv ?_⟩
  have r1 := ic.root_ne h1 z0
  have r2 := ic.root_ne h2 a0
  generalize I.root (-1 + (u t)⁻¹) 2 = s at *
  generalize I.root (1 + (u t)⁻¹) 2 = r at *
  field_simp

theorem _root_.OSR.FractionalPower.InvCalc.arcsinh_inverse (ic : InvCalc I) {u : 𝕜 → 𝕜} {u' t : 𝕜}
    (hu : HasDerivAt u u' t) (h0 : u t ≠ 0) (hf : I.fnDefined .arcsinh (u t)⁻¹) :
    ArcInv I .arcsinh (-1) u u' (I.root (1 + (u t)⁻¹ ^ 2) 2) t := by
  have hd := hu.fun_inv h0
  obtain ⟨h1, z0⟩ := ic.arcsinh_root _ hf
  have r0 := ic.root_ne h1 z0
  refine ⟨r0, ((ic.arcsinh _ hf).comp t hd).congr_deriv ?_⟩
  generalize I.root _ 2 = s at *
  field_simp

/-- The functions at `y = arccosh(1/u)`. -/
theorem _root_.OSR.FractionalPower.CoshValues.sech_arccosh (V : CoshValues I) (F : FunCalc I) {u : 𝕜} (h0 : u ≠ 0)
    (h : I.fnDefined .arccosh u⁻¹) :
    I.fnDefined .sech (I.fn .arccosh u⁻¹) ∧ I.fnDefined .tanh (I.fn .arccosh u⁻¹) ∧ I.fn .sech (I.fn .arccosh u⁻¹) = u ∧
      I.fn .tanh (I.fn .arccosh u⁻¹) = I.root (-1 + u⁻¹) 2 * I.root (1 + u⁻¹) 2 * u := by
  have c0 : I.fn .cosh (I.fn .arccosh u⁻¹) ≠ 0 := by rw [V.cosh_arccosh _ h]; exact inv_ne_zero h0
  exact ⟨F.sech_of _ c0, F.tanh_of _ c0, by rw [F.sech_eq, V.cosh_arccosh _ h, inv_inv],
    by rw [F.tanh_eq, V.cosh_arccosh _ h, V.sinh_arccosh _ h, inv_inv]⟩

/-- The functions at `y = arcsinh(1/u)`. -/
theorem _root_.OSR.FractionalPower.InvValues.csch_arcsinh (V : InvValues I) (F : FunCalc I) {u : 𝕜} (h0 : u ≠ 0)
    (h : I.fnDefined .arcsinh u⁻¹) :
    I.fnDefined .csch (I.fn .arcsinh u⁻¹) ∧ I.fnDefined .coth (I.fn .arcsinh u⁻¹) ∧ I.fn .csch (I.fn .arcsinh u⁻¹) = u ∧
      I.fn .coth (I.fn .arcsinh u⁻¹) = I.root (1 + u⁻¹ ^ 2) 2 * u := by
  have c0 : I.fn .sinh (I.fn .arcsinh u⁻¹) ≠ 0 := by rw [V.sinh_arcsinh _ h]; exact inv_ne_zero h0
  exact ⟨F.csch_of _ c0, F.coth_of _ c0, by rw [F.csch_eq, V.sinh_arcsinh _ h, inv_inv],
    by rw [F.coth_eq, V.sinh_arcsinh _ h, V.cosh_arcsinh _ h, inv_inv]⟩

end OSR.Toolkit
