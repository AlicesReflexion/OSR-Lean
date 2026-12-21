module

public import OSR.Calculus
public import OSR.Interp
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem lp50HyperRefutations_iN2 : intValue? (-2:ℝ)=some (-2) := (intValue?_eq _ _).2 (by norm_num)

theorem lp50HyperRefutations_iN1 : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem lp50HyperRefutations_i0 : intValue? (0:ℝ)=some (0) := (intValue?_eq _ _).2 (by norm_num)

theorem lp50HyperRefutations_i1 : intValue? (1:ℝ)=some (1) := (intValue?_eq _ _).2 (by norm_num)

theorem lp50HyperRefutations_i2 : intValue? (2:ℝ)=some (2) := (intValue?_eq _ _).2 (by norm_num)

theorem notHalf : intValue? (2:ℝ)⁻¹=none := by
  cases h:intValue? (2:ℝ)⁻¹ with
  | none => rfl
  | some j =>
    have e := (intValue?_eq _ _).1 h
    have hz : (2:ℝ)*(j:ℝ)=1 := by linarith
    have hi : (2:ℤ)*j=1 := by exact_mod_cast hz
    omega

theorem notNegHalf : intValue? (-(2:ℝ)⁻¹)=none := by
  cases h:intValue? (-(2:ℝ)⁻¹) with
  | none => rfl
  | some j =>
    have e := (intValue?_eq _ _).1 h
    have hi : (2:ℤ)*j = -1 := by exact_mod_cast (show (2:ℝ)*(j:ℝ)= -1 by linarith)
    omega

theorem notHalfDiv : intValue? (1/2:ℝ)=none := by simpa only [one_div] using notHalf

theorem notNegHalfDiv : intValue? (-(1/2:ℝ))=none := by simpa only [one_div] using notNegHalf

end

end OSR.Toolkit
