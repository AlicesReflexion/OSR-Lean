module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rubi.C4.S4_1_2_1.Stated
public import OSR.Rubi.C4.S4_1_2_2.Stated
public import OSR.Rubi.C4.S4_1_2_3.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.Sine

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_2

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

noncomputable def prodRad (env : String → ℝ) (w : ℝ) :=
  Real.sqrt (env "a" + env "b"*Real.sin (Toolkit.lp37TrigSineChart_phase env w)) *
  Real.sqrt (env "c" + env "d"*Real.sin (Toolkit.lp37TrigSineChart_phase env w))

theorem point {a b c d si co u v : ℝ} (ab : a^2 + -(b^2) = 0)
    (ad : b*c + a*d = 0) (circle : si^2+co^2=1)
    (hu : u^2=a+b*si) (hv : v^2=c+d*si) (hn : u*v ≠ 0) :
    co ≠ 0 ∧ (co*(u*v)⁻¹)^2 = (a*c)⁻¹ := by
  have ha : a ≠ 0 := by
    intro hz
    subst a
    have hb : b=0 := by nlinarith only [ab]
    rw [hb] at hu
    have hz : u=0 := by nlinarith only [hu]
    simp [hz] at hn
  have ac : a*c + b*d = 0 := by
    apply (mul_eq_zero.mp (show a*(a*c+b*d) = 0 by grobner)).resolve_left ha
  have key : (u*v)^2 = (a*c)*co^2 := by rw [mul_pow,hu,hv]; grobner
  have nz := pow_ne_zero 2 hn
  rw [key] at nz
  have nc : co ≠ 0 := by intro h; simp [h] at nz
  have hc : c ≠ 0 := by intro h; simp [h] at nz
  refine ⟨nc,?_⟩
  rw [mul_pow, inv_pow, key, mul_inv_rev]
  field_simp [ha,hc,nc]

end

end OSR.Rubi.S4_1_2
