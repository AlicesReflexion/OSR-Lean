module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Rubi.C3.S3_2_3.Stated
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Statements.Lp48LogProportional

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus

abbrev domainCondition := Cond.or (.ne (Statements.lp48LogProportional_v "d") (.int 0)) (.eq (Statements.lp48LogProportional_v "p") (.int 0))

def lp48LogProportional_repaired : CRule := {Rubi.S3_2_3.rule1 with id := Rubi.S3_2_3.rule1.id ++ "_nondegenerate",conditions := Rubi.S3_2_3.rule1.conditions ++ [domainCondition]}

end

end OSR.Toolkit
