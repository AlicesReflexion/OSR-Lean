module

public import OSR.Rubi.C3.S3_1_5.Proofs10
public import OSR.Rubi.C3.S3_1_5.Proofs11
public import OSR.Rubi.C3.S3_1_5.Proofs9
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.Nonconstant

@[expose] public section

/-!
# Rules by parts, off the branch cuts over ℂ
-/

noncomputable section

namespace OSR.Rubi.S3_1_5

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Off the branch cuts, over ℂ. -/
theorem listRule42_v2fractional_complex : CRule.HoldsFX listRule42.heads listRule42 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, listRule42.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => listRule42_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem listRule50_v2fractional_complex : CRule.HoldsFX listRule50.heads listRule50 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, listRule50.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => listRule50_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem listRule51_v2fractional_complex : CRule.HoldsFX listRule51.heads listRule51 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, listRule51.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => listRule51_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem listRule53_v2fractional_complex : CRule.HoldsFX listRule53.heads listRule53 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, listRule53.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => listRule53_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem listRule54_v2fractional_complex : CRule.HoldsFX listRule54.heads listRule54 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, listRule54.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => listRule54_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem listRule55_v2fractional_complex : CRule.HoldsFX listRule55.heads listRule55 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, listRule55.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => listRule55_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem listRule56_v2fractional_complex : CRule.HoldsFX listRule56.heads listRule56 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, listRule56.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => listRule56_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem listRule57_v2fractional_complex : CRule.HoldsFX listRule57.heads listRule57 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, listRule57.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => listRule57_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem listRule58_v2fractional_complex : CRule.HoldsFX listRule58.heads listRule58 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, listRule58.heads, Heads.polyQ])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => listRule58_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem listRule59_v2fractional_complex : CRule.HoldsFX listRule59.heads listRule59 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, listRule59.heads, Heads.polyQ])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => listRule59_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem rule33_v2fractional_complex : CRule.HoldsFX rule33.heads rule33 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule33.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule33_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem rule38_v2fractional_complex : CRule.HoldsFX rule38.heads rule38 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule38.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule38_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule3.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule3_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem rule42_v2fractional_complex : CRule.HoldsFX rule42.heads rule42 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule42.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule42_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem rule43_v2fractional_complex : CRule.HoldsFX rule43.heads rule43 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule43.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule43_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem rule48_v2fractional_complex : CRule.HoldsFX rule48.heads rule48 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule48.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule48_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem rule49_v2fractional_complex : CRule.HoldsFX rule49.heads rule49 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule49.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule49_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule4.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule4_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem rule50_v2fractional_complex : CRule.HoldsFX rule50.heads rule50 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule50.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule50_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem rule59_v2fractional_complex : CRule.HoldsFX rule59.heads rule59 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule59.heads, Heads.polyQ])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule59_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem rule60_v2fractional_complex : CRule.HoldsFX rule60.heads rule60 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule60.heads, Heads.polyQ])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule60_by_parts (.offLog E) (LogCalc.offLog E)

end OSR.Rubi.S3_1_5
