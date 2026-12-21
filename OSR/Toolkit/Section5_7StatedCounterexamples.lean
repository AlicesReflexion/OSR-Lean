module

public import OSR.Expr
public import OSR.FractionalPower.RealCounterexample
public import OSR.Interp
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

theorem int_one : ∃ n, Interp.real.toInt? 1 = some n :=
  ⟨1, (Interp.real.toInt?_eq _ _).2 (by norm_num)⟩

theorem arccosh_one : Interp.real.fnDefined .arccosh 1 ∧
    Interp.real.fn .arccosh 1 = 0 := ⟨show (1 : ℝ) ≤ 1 from le_rfl, show Real.arcosh 1 = 0 by simp
      [Real.arcosh]⟩

theorem arcsinh_one : Interp.real.fnDefined .arcsinh 1 ∧
    0 < Interp.real.fn .arcsinh 1 := ⟨trivial, Real.arsinh_pos_iff.2 one_pos⟩

theorem arc_one : Interp.real.fnDefined .arccos 1 ∧ Interp.real.fnDefined .arcsin 1 ∧
    Interp.real.fn .arccos 1 = 0 ∧ 0 < Interp.real.fn .arcsin 1 := by
  refine ⟨show (-1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 by norm_num, show (-1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 by norm_num,
    Real.arccos_one, ?_⟩
  change 0 < Real.arcsin 1
  rw [Real.arcsin_one]
  positivity

theorem arc_def {v : ℝ} (h : 1 / 2 < v) : Interp.real.fnDefined .arccos (v⁻¹ * (1 / 2)) ∧
    Interp.real.fnDefined .arcsin (v⁻¹ * (1 / 2)) := by
  have e : v⁻¹ * (1 / 2) = (2 * v)⁻¹ := by
    rw [mul_inv]
    ring
  rw [e]
  have h1 : 0 < (2 * v)⁻¹ := inv_pos.2 (by linarith)
  have h2 : (2 * v)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  exact ⟨⟨by linarith, h2⟩, ⟨by linarith, h2⟩⟩

theorem arcsinh_def (v : ℝ) : Interp.real.fnDefined .arcsinh v := trivial

end

end OSR.Toolkit
