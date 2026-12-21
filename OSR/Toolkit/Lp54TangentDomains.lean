module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Interp
public import OSR.Rule
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus

def nonproportional : Cond := .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0))

def isotropic : Cond := .eq (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (0))

theorem impossible (env : String → ℝ)
    (det : nonproportional.Holds .real env) (sq : isotropic.Holds .real env) : False := by
  have two : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).mpr (by norm_num)
  simp [nonproportional,isotropic,Cond.Holds,Defined,eval,Interp.real,two] at det sq
  have ha : env "a"=0 := by nlinarith [sq_nonneg (env "b")]
  have hb : env "b"=0 := by nlinarith [sq_nonneg (env "a")]
  simp [ha,hb] at det

end

end OSR.Toolkit
