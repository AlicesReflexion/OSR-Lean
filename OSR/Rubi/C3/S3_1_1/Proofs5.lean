module

public import OSR.Rubi.C3.S3_1_1.Proofs4
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.OffCutWeights
public import OSR.Toolkit.OffLogLaws

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.1: proofs over ℂ off the branch cuts -/

namespace OSR.Rubi.S3_1_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- 3.1.1 #1 over `ℂ` where `c x^n` is not on the branch cut of the logarithm. -/
def rule1_off_cut : CRule := {rule1 with
  id := rule1.id ++ "_off_cut"
  conditions := rule1.conditions ++ [.ne (.var "c") (.int 0), .ne (.var "n") (.int 0)]
  offCutComplex := [.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))]}

def rule1_off_cut.heads : List OSR.HeadSem := []

theorem rule1_off_cut_v2fractional_complex :
    CRule.HoldsFX rule1_off_cut.heads rule1_off_cut .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule1_off_cut.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => AntiderivRecHoldsF.plain
      (rule1_reduction (Laws.offLog E) (LogCalc.offLog E)) fun _ h => List.mem_append_left _ h

/-- 3.1.1 #2 over `ℂ` where `c x^n` is not on the branch cut of the logarithm. -/
def rule2_off_cut : CRule := {rule2 with
  id := rule2.id ++ "_off_cut"
  conditions := rule2.conditions ++ [.ne (.var "c") (.int 0), .ne (.var "n") (.int 0)]
  offCutComplex := [.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))]}

def rule2_off_cut.heads : List OSR.HeadSem := []

theorem rule2_off_cut_v2fractional_complex :
    CRule.HoldsFX rule2_off_cut.heads rule2_off_cut .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule2_off_cut.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => fun env hc =>
      rule2_reduction (Laws.offLog E) (LogCalc.offLog E) env fun c h =>
        hc c (List.mem_append_left _ h)

end OSR.Rubi.S3_1_1
