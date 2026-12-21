module

public import OSR.Calculus
public import OSR.Interp
public import OSR.Rubi.C7.S7_3_6.Stated
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem lp56Coth_readNeg : intValue? (-1:ℝ) = some (-1) := (intValue?_eq ..).2 (by norm_num)

theorem coth_domains_disjoint (env : String → ℝ) (x : ℝ)
    (h : Defined .real (Function.update env "x" x) Rubi.S7_3_6.rule47.body) :
    ¬ Defined .real (Function.update env "x" x) Rubi.S7_3_6.rule47.integrals[0]!.2 := by
  intro hr
  simp [Rubi.S7_3_6.rule47,Defined,eval,Interp.real,lp56Coth_readNeg] at h hr
  let z := env "a"*x
  have hn : z ≠ 0 := mul_ne_zero h.1.1 h.1.2
  have hl : -1 < z⁻¹ := by simpa [z] using h.2.1
  have hu : z⁻¹ < 1 := by simpa [z] using h.2.2
  obtain ⟨hl',hu'⟩ := hr
  rcases lt_or_gt_of_ne hn with hneg|hpos
  · have hh := (lt_div_iff_of_neg hneg).mp (show -1 < 1/z by simpa using hl)
    change -1 < z at hl'
    linarith
  · have hh := (div_lt_iff₀ hpos).mp (show 1/z < 1 by simpa using hu)
    change z < 1 at hu'
    linarith

end

end OSR.Toolkit
