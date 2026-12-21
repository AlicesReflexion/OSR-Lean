module

public import OSR.Calculus
public import OSR.Export
public import OSR.FractionalPower.InverseFunctions
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.LocalSimp.Lp41ElementaryAngle
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.4: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_7_4

section
attribute [local simp] _root_.OSR.Toolkit.lp41ElementaryAngle_iZeroreal _root_.OSR.Toolkit.lp41ElementaryAngle_iZerocomplex _root_.OSR.Toolkit.lp41ElementaryAngle_iTworeal _root_.OSR.Toolkit.lp41ElementaryAngle_iTwocomplex _root_.OSR.Toolkit.lp41ElementaryAngle_iOnereal _root_.OSR.Toolkit.lp41ElementaryAngle_iOnecomplex _root_.OSR.Toolkit.lp41ElementaryAngle_iNegreal _root_.OSR.Toolkit.lp41ElementaryAngle_iNegcomplex _root_.OSR.Toolkit.lp41ElementaryAngle_iNegThreereal _root_.OSR.Toolkit.lp41ElementaryAngle_iNegThreecomplex
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem phase {a b c d t : ℝ} (hb : b ≠ 0) (h1 : b*c + -(a*d) = 0)
    (h2 : d*b⁻¹ = 2) : c+d*t=2*(a+b*t) := by
  field_simp [hb] at h2
  have hc : c = 2*a := by
    apply mul_left_cancel₀ hb
    linear_combination h1 + a*h2
  rw [hc]
  linear_combination t*h2

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem ivm1R : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem ivm1C : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem real_ord : (∀ a, Interp.real.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
    ∀ a, Interp.real.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0 := by
  refine ⟨fun a (h : 1 < a) => ⟨?_, ?_, ?_⟩, fun a (h : a < -1) => ⟨?_, ?_, ?_⟩⟩ <;> intro h0 <;>
    linarith

theorem complex_ord :
    (∀ a, Interp.complex.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, Interp.complex.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0 := by
  constructor <;> intro a h <;> simp only [Interp.complex] at h <;>
    refine ⟨?_, ?_, ?_⟩ <;> intro h' <;> have h1 := congrArg Complex.re h' <;>
    simp at h1 h <;> linarith [h.1]

end

end OSR.Rubi.S4_7_4
