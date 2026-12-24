module

public import OSR.Rubi.C3.S3_3.Proofs12
public import OSR.Rubi.C3.S3_3.Proofs13
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.Nonconstant

@[expose] public section

/-!
# Rules by parts, off the branch cuts over ℂ
-/

noncomputable section

namespace OSR.Rubi.S3_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Off the branch cuts, over ℂ. -/
theorem listRule55_v2fractional_complex : CRule.HoldsFX listRule55.heads listRule55 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, listRule55.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => listRule55_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem listRule59_v2fractional_complex : CRule.HoldsFX listRule59.heads listRule59 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, listRule59.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => listRule59_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem listRule60_v2fractional_complex : CRule.HoldsFX listRule60.heads listRule60 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, listRule60.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => listRule60_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem listRule61_v2fractional_complex : CRule.HoldsFX listRule61.heads listRule61 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, listRule61.heads, Heads.polyQ])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => listRule61_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem rule16_v2fractional_complex : CRule.HoldsFX rule16.heads rule16 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule16.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule16_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem rule26_v2fractional_complex : CRule.HoldsFX rule26.heads rule26 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule26.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule26_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem rule35_v2fractional_complex : CRule.HoldsFX rule35.heads rule35 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule35.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule35_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem rule40_v2fractional_complex : CRule.HoldsFX rule40.heads rule40 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule40.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule40_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem rule59_v2fractional_complex : CRule.HoldsFX rule59.heads rule59 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule59.heads, Heads.polyQ])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule59_by_parts (.offLog E) (LogCalc.offLog E)

end OSR.Rubi.S3_3
