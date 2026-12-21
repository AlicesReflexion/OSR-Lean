module

public import OSR.Calculus
public import OSR.Expr

@[expose] public section
noncomputable section

namespace OSR.Toolkit.Statements

section
open OSR OSR.Calculus Filter Topology

abbrev _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.X : Expr := .var "x"

abbrev _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.v (s : String) : Expr := .var s

abbrev _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.z (n : ℤ) : Expr := .int n

abbrev _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.mul (a b : Expr) := Expr.app2 .mul a b

abbrev _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.add (a b : Expr) := Expr.app2 .add a b

abbrev _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.inv (a : Expr) := Expr.pow a (_root_.OSR.Handoff.Lp39QuarticSubst.Helpers.z (-1))

abbrev _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.radicand := _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.add (_root_.OSR.Handoff.Lp39QuarticSubst.Helpers.mul (_root_.OSR.Handoff.Lp39QuarticSubst.Helpers.v "b") (.pow _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.X (_root_.OSR.Handoff.Lp39QuarticSubst.Helpers.z 2))) (_root_.OSR.Handoff.Lp39QuarticSubst.Helpers.mul (_root_.OSR.Handoff.Lp39QuarticSubst.Helpers.v "c") (.pow _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.X (_root_.OSR.Handoff.Lp39QuarticSubst.Helpers.z 4)))

abbrev _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.root := Expr.app2 .root _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.radicand (_root_.OSR.Handoff.Lp39QuarticSubst.Helpers.z 2)

abbrev _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.residual := _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.mul (_root_.OSR.Handoff.Lp39QuarticSubst.Helpers.z 1) (_root_.OSR.Handoff.Lp39QuarticSubst.Helpers.inv (_root_.OSR.Handoff.Lp39QuarticSubst.Helpers.add (_root_.OSR.Handoff.Lp39QuarticSubst.Helpers.z 1) (_root_.OSR.Handoff.Lp39QuarticSubst.Helpers.mul (_root_.OSR.Handoff.Lp39QuarticSubst.Helpers.mul (_root_.OSR.Handoff.Lp39QuarticSubst.Helpers.z (-1)) (_root_.OSR.Handoff.Lp39QuarticSubst.Helpers.v "b")) (.pow _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.X (_root_.OSR.Handoff.Lp39QuarticSubst.Helpers.z 2)))))

end

end OSR.Toolkit.Statements
