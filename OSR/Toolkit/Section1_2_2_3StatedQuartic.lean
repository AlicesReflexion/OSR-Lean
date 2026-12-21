module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Two factors with a positive product and a positive sum are positive. -/
theorem section1_2_2_3StatedQuartic_both_pos {p n : ℝ} (h : 0 < p * n) (hs : 0 < p + n) : 0 < p ∧ 0 < n := by
  rcases mul_pos_iff.1 h with h | h
  · exact h
  · linarith [h.1, h.2]

end

end OSR.Toolkit
