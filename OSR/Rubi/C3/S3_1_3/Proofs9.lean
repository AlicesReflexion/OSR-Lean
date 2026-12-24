module

public import OSR.Rubi.C3.S3_1_3.Proofs8
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.OffCutWeights
public import OSR.Toolkit.OffLogLaws

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.3: proofs over ℂ off the branch cuts -/

namespace OSR.Rubi.S3_1_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- 3.1.3 #8 over `ℂ` where `c x^n` is not on the branch cut of the logarithm. -/
def rule11_off_cut : CRule := {rule11 with
  id := rule11.id ++ "_off_cut"
  conditions := rule11.conditions ++ [.ne (.var "c") (.int 0), .ne (.var "n") (.int 0)]
  offCutComplex := [.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))]}

def rule11_off_cut.heads : List OSR.HeadSem := []

theorem rule11_off_cut_v2fractional_complex :
    CRule.HoldsFX rule11_off_cut.heads rule11_off_cut .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule11_off_cut.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => fun env hc =>
      rule11_reduction (Laws.offLog E) (.offLog E) (LogCalc.offLog E) env fun c h =>
        hc c (List.mem_append_left _ h)

end OSR.Rubi.S3_1_3
