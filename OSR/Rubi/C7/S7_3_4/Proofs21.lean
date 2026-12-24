module

public import OSR.Rubi.C7.S7_3_4.Proofs13
public import OSR.Rubi.C7.S7_3_4.Proofs14
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.Nonconstant

@[expose] public section

/-!
# Rules by parts, off the branch cuts over ℂ
-/

noncomputable section

namespace OSR.Rubi.S7_3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Off the branch cuts, over ℂ. -/
theorem listRule160_v2fractional_complex : CRule.HoldsFX listRule160.heads listRule160 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, listRule160.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => listRule160_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem listRule161_v2fractional_complex : CRule.HoldsFX listRule161.heads listRule161 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, listRule161.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => listRule161_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem rule158_v2fractional_complex : CRule.HoldsFX rule158.heads rule158 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule158.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule158_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem rule159_v2fractional_complex : CRule.HoldsFX rule159.heads rule159 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule159.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule159_by_parts (.offLog E) (LogCalc.offLog E)

end OSR.Rubi.S7_3_4
