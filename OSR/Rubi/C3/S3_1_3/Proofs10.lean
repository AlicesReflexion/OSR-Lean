module

public import OSR.Rubi.C3.S3_1_3.Proofs7
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.Nonconstant

@[expose] public section

/-!
# Rules by parts, off the branch cuts over ℂ
-/

noncomputable section

namespace OSR.Rubi.S3_1_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Off the branch cuts, over ℂ. -/
theorem listRule18_v2fractional_complex : CRule.HoldsFX listRule18.heads listRule18 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, listRule18.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => listRule18_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem listRule20_v2fractional_complex : CRule.HoldsFX listRule20.heads listRule20 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, listRule20.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => listRule20_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule14.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule14_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule19.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule19_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem rule1_v2fractional_complex : CRule.HoldsFX rule1.heads rule1 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule1.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule1_by_parts (.offLog E) (LogCalc.offLog E)

end OSR.Rubi.S3_1_3
