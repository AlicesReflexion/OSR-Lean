module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Rubi.C5.S5_3_7.Stated
public import OSR.Rubi.C7.S7_3_7.Stated
public import OSR.Rule
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus

def lp41HyperRules_positiveIntegerFinding := "independence: Rubi IGtQ[m,0] requires the evaluated m to be a positive integer, independent of x."

def slopeGuard : Cond := .ne (.var "f") (.int 0)

def lp41HyperRules_corrected (r:CRule) : CRule := {r with id:=r.id++"_nondegenerate",conditions:=r.conditions++[slopeGuard]}

def weightedCotTanhNondeg := lp41HyperRules_corrected Rubi.S5_3_7.rule50

def weightedCotCothNondeg := lp41HyperRules_corrected Rubi.S5_3_7.rule52

def weightedCothTanNondeg := lp41HyperRules_corrected Rubi.S7_3_7.rule48

def weightedCothCotNondeg := lp41HyperRules_corrected Rubi.S7_3_7.rule50

end

end OSR.Toolkit
