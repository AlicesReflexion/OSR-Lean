module

public import OSR.Rubi.C3.S3_4.Proofs27
public import OSR.Toolkit.BranchCutConstants
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.Nonconstant

@[expose] public section

/-!
# Rules by parts, off the branch cuts over ℂ
-/

noncomputable section

namespace OSR.Rubi.S3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Off the branch cuts, over ℂ. -/
theorem listRule39_v2fractional_complex : CRule.HoldsFX listRule39.heads listRule39 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, listRule39.heads])
    (fun _ _ => cutThin_of_implied (cs' := .ne (.var "n") (.int 0) :: listRule39.conditions)
      (fun env h => List.forall_mem_cons.2 ⟨by
        have h1 := h (.gt (.var "n") (.int 1)) (by simp [listRule39])
        simp only [CondF, DefinedF, evalF, Int.cast_one, Int.cast_zero, true_and] at h1 ⊢
        exact (complex_ne_of_one_lt_or_lt_neg_one.1 _ h1).1, h⟩)
      (cutThin_of_moves (by decide)))
    fun E _ => listRule39_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem rule25_v2fractional_complex : CRule.HoldsFX rule25.heads rule25 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule25.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule25_by_parts (.offLog E) (LogCalc.offLog E)

/-- Off the branch cuts, over ℂ. -/
theorem rule38_v2fractional_complex : CRule.HoldsFX rule38.heads rule38 .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule38.heads])
    (fun _ _ => cutThin_of_implied (cs' := .ne (.var "n") (.int 0) :: rule38.conditions)
      (fun env h => List.forall_mem_cons.2 ⟨by
        have h1 := h (.gt (.var "n") (.int 1)) (by simp [rule38])
        simp only [CondF, DefinedF, evalF, Int.cast_one, Int.cast_zero, true_and] at h1 ⊢
        exact (complex_ne_of_one_lt_or_lt_neg_one.1 _ h1).1, h⟩)
      (cutThin_of_moves (by decide)))
    fun E _ => rule38_by_parts (.offLog E) (LogCalc.offLog E)

end OSR.Rubi.S3_4
