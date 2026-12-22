module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.RecLin
public import OSR.Rewrite
public import OSR.Rubi.C4.S4_5_10.Stated
public import OSR.Rubi.C4.S4_5_11.Stated
public import OSR.Rubi.C4.S4_5_1_1.Stated
public import OSR.Rubi.C4.S4_5_1_2.Stated
public import OSR.Rubi.C4.S4_5_1_3.Stated
public import OSR.Rubi.C4.S4_5_1_4.Stated
public import OSR.Rubi.C4.S4_5_2_1.Stated
public import OSR.Rubi.C4.S4_5_2_2.Stated
public import OSR.Rubi.C4.S4_5_3_1.Stated
public import OSR.Rubi.C4.S4_5_4_1.Stated
public import OSR.Rubi.C4.S4_5_4_2.Stated
public import OSR.Rubi.C4.S4_5_7.Stated
public import OSR.Rubi.C4.S4_5_9.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Rubi section 4.5: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_5

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

noncomputable def sample (s : String) : ℝ :=
  if s = "e" then Real.pi / 6 else if s = "a" then -2
  else if s = "b" ∨ s = "c" ∨ s = "d" then 1 else 0

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 500000

def _root_.OSR.Handoff.Lp37TrigRepairs.Helpers.extra : Cond :=
  .or (.ne (.var "f") (.int 0))
    (.ne (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.var "e"))) (.var "b")) (.int 0))

end

section
open OSR OSR.Calculus Filter Topology

/-- At a zero of a nonnegative radicand with a nonconstant phase, the first derivative
would vanish. A horizontal tangent and a zero force the excluded equality of squares. -/
theorem radical_pos {a b e f t : ℝ} (distinct : a ^ 2 + -(b ^ 2) ≠ 0)
    (guard : f ≠ 0 ∨ a * Real.sin e + b ≠ 0)
    (sn : Real.sin (e+f*t) ≠ 0)
    (rad : ∀ᶠ w in 𝓝 t, 0 ≤ a + b * (Real.sin (e+f*w))⁻¹) :
    0 < a + b * (Real.sin (e+f*t))⁻¹ := by
  apply lt_of_le_of_ne rad.self_of_nhds
  intro zero
  have hz := zero.symm
  have hz' := hz
  field_simp [sn] at hz'
  by_cases hf : f = 0
  · subst f
    simp at guard hz'
    exact guard (by linarith)
  have hmin : IsLocalMin (fun w : ℝ => a + b * (Real.sin (e+f*w))⁻¹) t := by
    filter_upwards [rad] with w hw
    simpa only [hz] using hw
  have affine : HasDerivAt (fun w : ℝ => e + f*w) f t := by
    simpa using ((hasDerivAt_id t).const_mul f).const_add e
  have grad := hmin.hasDerivAt_eq_zero (((((affine.sin).inv sn).const_mul b).const_add a))
  have nhb : b ≠ 0 := by
    intro hb
    subst b
    simp at hz
    simp [hz] at distinct
  have cosZero : Real.cos (e+f*t) = 0 := by
    by_contra hn
    simp [sn, hf, nhb, hn] at grad
  have circle := Real.sin_sq_add_cos_sq (e+f*t)
  rw [cosZero] at circle
  apply distinct
  linear_combination (a * Real.sin (e + f * t) - b) * hz' - a^2 * circle

end

end OSR.Rubi.S4_5
