module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Handoff.Lp47AlgebraWeighted
public import OSR.Rule
public import OSR.Toolkit.Lp49HyperProducts
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus

abbrev lp50HyperProducts_v := Expr.var

abbrev lp50HyperProducts_pow := Expr.pow

abbrev lp50HyperProducts_mul := Expr.app2 .mul

abbrev lp50HyperProducts_add := Expr.app2 .add

abbrev funAt (op : Op1) := Expr.app1 op (lp50HyperProducts_v "v")

abbrev combo (f g : Op1) := lp50HyperProducts_add (lp50HyperProducts_mul (lp50HyperProducts_v "a") (funAt f)) (lp50HyperProducts_mul (lp50HyperProducts_v "b") (funAt g))

abbrev fractions (f g : Op1) := lp50HyperProducts_mul (lp50HyperProducts_pow (funAt f) (lp50HyperProducts_v "m")) (lp50HyperProducts_pow (lp50HyperProducts_add (lp50HyperProducts_v "a") (lp50HyperProducts_mul (lp50HyperProducts_v "b") (funAt g))) (lp50HyperProducts_v "n"))

abbrev guards : List Cond :=
  [.int (lp50HyperProducts_mul (lp50HyperProducts_add (lp50HyperProducts_v "m") (lp50HyperProducts_mul (.int (-1)) (.int 1))) (lp50HyperProducts_pow (.int 2) (.int (-1)))),
   .eq (lp50HyperProducts_add (lp50HyperProducts_v "m") (lp50HyperProducts_v "n")) (.int 0)]

def sechReduce := mkRule 84 (fractions .sech .tanh) (lp50HyperProducts_pow (combo .cosh .sinh) (lp50HyperProducts_v "n"))
  (lp50HyperProducts_v "I1") ["a","b","m","n","v"] guards

def cschReduce := mkRule 85 (fractions .csch .coth)
  (lp50HyperProducts_pow (lp50HyperProducts_add (lp50HyperProducts_mul (lp50HyperProducts_v "b") (funAt .cosh)) (lp50HyperProducts_mul (lp50HyperProducts_v "a") (funAt .sinh))) (lp50HyperProducts_v "n"))
  (lp50HyperProducts_v "I1") ["a","b","m","n","v"] guards

abbrev lp50HyperProducts_residual := lp50HyperProducts_mul (lp50HyperProducts_v "u") (lp50HyperProducts_pow (lp50HyperProducts_mul (lp50HyperProducts_v "a") (.app1 .exp (lp50HyperProducts_mul (lp50HyperProducts_mul (lp50HyperProducts_v "a") (lp50HyperProducts_pow (lp50HyperProducts_v "b") (.int (-1)))) (lp50HyperProducts_v "v")))) (lp50HyperProducts_v "n"))

abbrev sameSquare := Cond.eq (lp50HyperProducts_add (lp50HyperProducts_pow (lp50HyperProducts_v "a") (.int 2)) (lp50HyperProducts_mul (.int (-1)) (lp50HyperProducts_pow (lp50HyperProducts_v "b") (.int 2)))) (.int 0)

def expReduce := mkRule 92 (lp50HyperProducts_mul (lp50HyperProducts_v "u") (lp50HyperProducts_pow (combo .cosh .sinh) (lp50HyperProducts_v "n")))
  lp50HyperProducts_residual (lp50HyperProducts_v "I1") ["a","b","n","u","v"] [sameSquare]

def lp50HyperProducts_repaired := {expReduce with id:=expReduce.id++"_nondegenerate",conditions:=expReduce.conditions++[Cond.ne (lp50HyperProducts_v "b") (.int 0)]}

end

end OSR.Toolkit
