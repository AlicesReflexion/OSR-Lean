module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Interp
public import OSR.Toolkit.Lp40HyperBase
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Statements.Lp40HyperRules

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] (I : Interp K) (E : String → K)

abbrev _root_.OSR.Handoff.Lp54AngleProofs.Helpers.inv (u : Expr) := Statements.lp40HyperRules_pow u (.int (-1))

abbrev _root_.OSR.Handoff.Lp54AngleProofs.Helpers.leftArg (X : Expr) := _root_.OSR.Handoff.Lp54AngleProofs.Helpers.inv (Statements.lp40HyperRules_mul (.var "c") (_root_.OSR.Handoff.Lp54AngleProofs.Helpers.inv (Statements.lp40HyperRules_add (.var "a") (Statements.lp40HyperRules_mul (.var "b") X))))

abbrev _root_.OSR.Handoff.Lp54AngleProofs.Helpers.rightArg (X : Expr) := Statements.lp40HyperRules_add (Statements.lp40HyperRules_mul (.var "a") (_root_.OSR.Handoff.Lp54AngleProofs.Helpers.inv (.var "c"))) (Statements.lp40HyperRules_mul (Statements.lp40HyperRules_mul (.var "b") X) (_root_.OSR.Handoff.Lp54AngleProofs.Helpers.inv (.var "c")))

theorem affineReciprocal (X : Expr) : Rel I E (_root_.OSR.Handoff.Lp54AngleProofs.Helpers.leftArg X) (_root_.OSR.Handoff.Lp54AngleProofs.Helpers.rightArg X) := by
  have neg : I.toInt? (-1:K)=some (-1) := by simpa using I.toInt?_cast (-1)
  intro source
  simp [Defined, eval, neg] at source ⊢
  exact ⟨⟨source.2.1,source.1.1,source.2.1⟩,by ring⟩

theorem unary {L R : Expr} (op : Op1) (h : Rel I E L R) :
    Rel I E (.app1 op L) (.app1 op R) := by
  intro src
  cases op <;> simp only [Defined,eval] at src ⊢ <;> first
    | (obtain ⟨hd,he⟩ := h src; exact ⟨hd,congrArg _ he⟩)
    | (obtain ⟨hd,he⟩ := h src.1; exact ⟨⟨hd, he ▸ src.2⟩,congrArg _ he⟩)

abbrev _root_.OSR.Handoff.Lp54AngleProofs.Helpers.x := Expr.var "x"

abbrev _root_.OSR.Handoff.Lp54AngleProofs.Helpers.xn := Statements.lp40HyperRules_pow _root_.OSR.Handoff.Lp54AngleProofs.Helpers.x (.var "n")

/-- Both transformations lift to an arbitrary expression in x as a common weight. -/
theorem weightedExp (U : Expr) (op : Op1) : Rel I E
    (Statements.lp40HyperRules_mul U (.app1 .exp (Statements.lp40HyperRules_mul (.var "n") (.app1 op (_root_.OSR.Handoff.Lp54AngleProofs.Helpers.leftArg _root_.OSR.Handoff.Lp54AngleProofs.Helpers.x)))))
    (Statements.lp40HyperRules_mul U (.app1 .exp (Statements.lp40HyperRules_mul (.var "n") (.app1 op (_root_.OSR.Handoff.Lp54AngleProofs.Helpers.rightArg _root_.OSR.Handoff.Lp54AngleProofs.Helpers.x))))) :=
  mulRel I E _ (unary I E _ (mulRel I E _ (unary I E _ (affineReciprocal I E _))))

theorem weightedPower (U : Expr) (op : Op1) : Rel I E
    (Statements.lp40HyperRules_mul U (Statements.lp40HyperRules_pow (.app1 op (_root_.OSR.Handoff.Lp54AngleProofs.Helpers.leftArg _root_.OSR.Handoff.Lp54AngleProofs.Helpers.xn)) (.var "m")))
    (Statements.lp40HyperRules_mul U (Statements.lp40HyperRules_pow (.app1 op (_root_.OSR.Handoff.Lp54AngleProofs.Helpers.rightArg _root_.OSR.Handoff.Lp54AngleProofs.Helpers.xn)) (.var "m"))) :=
  mulRel I E _ (powRel I E _ (unary I E _ (affineReciprocal I E _)))

theorem expRule (op : Op1) (U : Expr) :
    AntiderivRecHolds I "x" [] (Statements.lp40HyperRules_mul U (.app1 .exp (Statements.lp40HyperRules_mul (.var "n") (.app1 op (_root_.OSR.Handoff.Lp54AngleProofs.Helpers.leftArg _root_.OSR.Handoff.Lp54AngleProofs.Helpers.x)))))
      (.var "I1") [("I1",Statements.lp40HyperRules_mul U (.app1 .exp (Statements.lp40HyperRules_mul (.var "n") (.app1 op (_root_.OSR.Handoff.Lp54AngleProofs.Helpers.rightArg _root_.OSR.Handoff.Lp54AngleProofs.Helpers.x)))))] :=
  recursive I fun _ _ _ => weightedExp I _ U op

theorem powerRule (op : Op1) (U : Expr) :
    AntiderivRecHolds I "x" [] (Statements.lp40HyperRules_mul U (Statements.lp40HyperRules_pow (.app1 op (_root_.OSR.Handoff.Lp54AngleProofs.Helpers.leftArg _root_.OSR.Handoff.Lp54AngleProofs.Helpers.xn)) (.var "m")))
      (.var "I1") [("I1",Statements.lp40HyperRules_mul U (Statements.lp40HyperRules_pow (.app1 op (_root_.OSR.Handoff.Lp54AngleProofs.Helpers.rightArg _root_.OSR.Handoff.Lp54AngleProofs.Helpers.xn)) (.var "m")))] :=
  recursive I fun _ _ _ => weightedPower I _ U op

end

end OSR.Toolkit
