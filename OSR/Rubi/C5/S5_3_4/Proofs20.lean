module

public import OSR.Rubi.C5.S5_3_4.Proofs15
public import OSR.Rubi.C5.S5_3_4.Proofs16
public import OSR.Rubi.C5.S5_3_4.Proofs17
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.Nonconstant

@[expose] public section

/-!
# Rules by parts, off the branch cuts over ℂ
-/

noncomputable section

namespace OSR.Rubi.S5_3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Off the branch cuts, over ℂ. -/
theorem listRule148_v2fractional_complex : CRule.HoldsFX listRule148.heads listRule148 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, listRule148.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => listRule148_by_parts (.offLog E) (ArctanCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem listRule149_v2fractional_complex : CRule.HoldsFX listRule149.heads listRule149 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, listRule149.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => listRule149_by_parts (.offLog E) (ArctanCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem listRule152_v2fractional_complex : CRule.HoldsFX listRule152.heads listRule152 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, listRule152.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => listRule152_by_parts (.offLog E) (ArctanCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem listRule153_v2fractional_complex : CRule.HoldsFX listRule153.heads listRule153 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, listRule153.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => listRule153_by_parts (.offLog E) (ArctanCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem listRule158_v2fractional_complex : CRule.HoldsFX listRule158.heads listRule158 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, listRule158.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => listRule158_by_parts (.offLog E) (ArctanCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem listRule159_v2fractional_complex : CRule.HoldsFX listRule159.heads listRule159 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, listRule159.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => listRule159_by_parts (.offLog E) (ArctanCalc.offLog E)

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
theorem rule156_v2fractional_complex : CRule.HoldsFX rule156.heads rule156 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule156.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule156_by_parts (.offLog E) (ArctanCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem rule157_v2fractional_complex : CRule.HoldsFX rule157.heads rule157 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule157.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule157_by_parts (.offLog E) (ArctanCalc.offLog E)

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

/-- Off the branch cuts, over ℂ. -/
theorem rule49_v2fractional_complex : CRule.HoldsFX rule49.heads rule49 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule49.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule49_by_parts (.offLog E) (ArctanCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem rule50_v2fractional_complex : CRule.HoldsFX rule50.heads rule50 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule50.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule50_by_parts (.offLog E) (ArctanCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem rule7_v2fractional_complex : CRule.HoldsFX rule7.heads rule7 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule7.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule7_by_parts (.offLog E) (ArctanCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule8.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule8_by_parts (.offLog E) (ArctanCalc.offLog E)

end OSR.Rubi.S5_3_4
