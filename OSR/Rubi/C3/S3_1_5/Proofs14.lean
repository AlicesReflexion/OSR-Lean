module

public import OSR.Rubi.C3.S3_1_5.Proofs13
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.OffCutWeights
public import OSR.Toolkit.OffLogLaws

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.5: proofs over ℂ off the branch cuts -/

namespace OSR.Rubi.S3_1_5

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- 3.1.5 #24 over `ℂ` where `c x^n` and `f x^r` are not on the branch cut of the logarithms. -/
def rule34_off_cut : CRule := {rule34 with
  id := rule34.id ++ "_off_cut"
  conditions := rule34.conditions ++ [.ne (.var "c") (.int 0), .ne (.var "n") (.int 0), .ne (.var "f") (.int 0), .ne (.var "r") (.int 0)]
  offCutComplex := [.app2 .mul (.var "c") (.pow (.var "x") (.var "n")),
    .app2 .mul (.var "f") (.pow (.var "x") (.var "r"))]}

def rule34_off_cut.heads : List OSR.HeadSem := []

theorem rule34_off_cut_v2fractional_complex :
    CRule.HoldsFX rule34_off_cut.heads rule34_off_cut .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule34_off_cut.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => fun env hc =>
      rule34_reduction (Laws.offLog E) (LogCalc.offLog E) env fun c h =>
        hc c (List.mem_append_left _ h)

end OSR.Rubi.S3_1_5
