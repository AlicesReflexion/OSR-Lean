module

public import OSR.Rubi.C3.S3_1_4.Proofs6
public import OSR.Rubi.C3.S3_1_4.Proofs7
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.Nonconstant

@[expose] public section

/-!
# Rules by parts, off the branch cuts over ℂ
-/

noncomputable section

namespace OSR.Rubi.S3_1_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Off the branch cuts, over ℂ. -/
theorem listRule24_v2fractional_complex : CRule.HoldsFX listRule24.heads listRule24 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, listRule24.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => listRule24_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem listRule25_v2fractional_complex : CRule.HoldsFX listRule25.heads listRule25 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, listRule25.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => listRule25_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem listRule26_v2fractional_complex : CRule.HoldsFX listRule26.heads listRule26 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, listRule26.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => listRule26_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem listRule27_v2fractional_complex : CRule.HoldsFX listRule27.heads listRule27 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, listRule27.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => listRule27_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem rule16_v2fractional_complex : CRule.HoldsFX rule16.heads rule16 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule16.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule16_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem rule24_v2fractional_complex : CRule.HoldsFX rule24.heads rule24 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule24.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule24_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem rule26_v2fractional_complex : CRule.HoldsFX rule26.heads rule26 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule26.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule26_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem rule2_v2fractional_complex : CRule.HoldsFX rule2.heads rule2 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule2.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule2_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule3.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule3_by_parts (.offLog E) (LogCalc.offLog E)

end OSR.Rubi.S3_1_4
