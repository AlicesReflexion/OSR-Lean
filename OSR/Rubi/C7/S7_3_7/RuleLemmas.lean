module

public import OSR.Toolkit.InverseHyperbolicTangent
public import OSR.Toolkit.MiscellaneousHyperbolic
public import OSR.Rubi.C7.S7_3_7.Stated

@[expose] public section
noncomputable section

/-! # Section 7.3.7: lemmas about its own rules

The subject: the derivative that rule 20 needs, and the corrected forms of rules 48 and 50.
Lemmas that other sections can use go in `OSR/Toolkit`, stated without a rule. -/

namespace OSR.Toolkit

section
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology

theorem ordinary (ρ : String → ℝ) (t:ℝ)
    (gs : ∀ g ∈ Rubi.S7_3_7.rule20.conditions, g.Holds Interp.real ρ)
    (h : Defined Interp.real (Function.update ρ "x" t) Rubi.S7_3_7.rule20.body) :
    let U := fun w => Real.artanh (Real.sqrt (ρ "a"+ρ "b"*w^2)*(w⁻¹*(ρ "c")⁻¹))
    U t ≠ 0 ∧ HasDerivAt U (ρ "c"*(Real.sqrt (ρ "a"+ρ "b"*t^2))⁻¹) t ∧
      ρ "c" ≠ 0 ∧ Real.sqrt (ρ "a"+ρ "b"*t^2) ≠ 0 := by
  dsimp only
  have hb := gs _ (show Rubi.S7_3_7.rule20.conditions[0]! ∈ Rubi.S7_3_7.rule20.conditions by simp [Rubi.S7_3_7.rule20])
  norm_num [Rubi.S7_3_7.rule20,Cond.Holds,Defined,eval,Interp.real] at h hb
  have pos : 0 < ρ "a"+ρ "b"*t^2 := by by_contra! hh; grind [Real.sqrt_eq_zero_of_nonpos]
  have ct : ρ "c"*t ≠ 0 := by simp; tauto
  have lo : -1 < ratio (ρ "a") (ρ "b") (ρ "c") t := by simp [ratio,rad,div_eq_mul_inv]; tauto
  have hi : ratio (ρ "a") (ρ "b") (ρ "c") t < 1 := by simp [ratio,rad,div_eq_mul_inv]; tauto
  have angle := lp42HyperAngles_coth_deriv (ρ "a") (ρ "b") (ρ "c") t hb pos ct lo hi
  simp only [ratio,rad,div_eq_mul_inv,mul_inv_rev] at angle
  refine ⟨?_,angle,(mul_ne_zero_iff.mp ct).1,(Real.sqrt_pos.mpr pos).ne'⟩
  tauto

end

section
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open OSR OSR.Calculus

def weightedCothTanNondeg := lp41HyperRules_corrected Rubi.S7_3_7.rule48

def weightedCothCotNondeg := lp41HyperRules_corrected Rubi.S7_3_7.rule50

end

end OSR.Toolkit
