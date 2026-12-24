module

public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.General

@[expose] public section
noncomputable section

/-! The logarithm of a function that maps neighborhoods onto neighborhoods jumps where the function meets the branch cut. -/

namespace OSR.Rubi.S1_1_1_1

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

/-- A nonzero strict derivative takes neighbourhoods onto neighbourhoods. -/
theorem cut_of_open_argument {f : ℂ → ℂ} {f' t : ℂ} (h : HasStrictDerivAt f f' t)
    (nz : f' ≠ 0) (neg : (f t).re < 0) (real : (f t).im = 0) :
    ¬ ContinuousAt (fun z => Complex.log (f z)) t := by
  intro hc
  apply CalculusAudit.log_cut_discontinuous neg real
  change Tendsto Complex.log (𝓝 (f t)) _
  rw [← h.map_nhds_eq nz]
  exact (Filter.tendsto_map'_iff).2 hc

end

end OSR.Rubi.S1_1_1_1
