module

public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C2.S2_3.Stated4
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S2_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule32_v2fractional_real : CRule.HoldsFX rule32.heads rule32 .real :=
  ⟨by simp [Supported, rule32.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule32_v2fractional_complex : CRule.HoldsFX rule32.heads rule32 .complex :=
  ⟨by simp [Supported, rule32.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem listRule28_v2fractional_real : CRule.HoldsFX listRule28.heads listRule28 .real :=
  ⟨by simp [Supported, listRule28.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem listRule28_v2fractional_complex : CRule.HoldsFX listRule28.heads listRule28 .complex :=
  ⟨by simp [Supported, listRule28.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

end OSR.Rubi.S2_3

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S2_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule105_linear [CharZero 𝕜] (L : LnNeLaws I P) :
    AntiderivRecHoldsF I P "x" rule105.conditions rule105.body rule105.result rule105.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule105, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.cast_one] at hc hF ⊢
  generalize env "F" = F, env "G" = G at *
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hF
  have hF1 := L.ln_defined _ (L.pow.ne_zero _ _ h3)
  have hG1 := L.ln_defined _ (L.pow.ne_zero _ _ h5)
  rw [L.pow_exp _ _ h3 hF1, L.pow_exp _ _ h5 hG1, L.fn.exp_add]
  exact ⟨⟨h1, ⟨h2, hF1⟩, h4, hG1⟩, by ring⟩

theorem rule105_v2fractional_complex : CRule.HoldsFX rule105.heads rule105 .complex :=
  ⟨by simp [Supported, rule105.heads], fun E _ => rule105_linear (LnNeLaws.complexWith E)⟩

/-- RUBI 2.3 #104, with F > 0, G > 0. -/
def rule105_nondegenerate : CRule where
  id := "integration.rubi_2_3_r104_nondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:104"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "F") (.fn "v" (.args [(.var "x")])))) (.pow (.var "G") (.fn "w" (.args [(.var "x")]))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .exp (.app2 .add (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app1 .ln (.var "F"))) (.app2 .mul (.fn "w" (.args [(.var "x")])) (.app1 .ln (.var "G")))))))]
  independent := ["F", "G"]
  conditions := [.ne (.var "F") (.int 1),
    .ne (.var "G") (.int 1),
    .gt (.var "F") (.int 0),
    .gt (.var "G") (.int 0)]
  priority := 203412
  description := "RUBI 2.3 #104"
  provenance := migratedList "rubi:2 Exponentials/2.3 Miscellaneous exponentials:104" "2 Exponentials/2.3 Miscellaneous exponentials.m#104"

/-- The heads `rule105_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule105_nondegenerate.heads : List OSR.HeadSem := rule105.heads

theorem rule105_nondegenerate_linear [CharZero 𝕜] (L : FunLaws I P) :
    AntiderivRecHoldsF I P "x" rule105_nondegenerate.conditions rule105_nondegenerate.body rule105_nondegenerate.result rule105_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule105_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "F" = F, env "G" = G at *
  obtain ⟨-, -, hF0, hG0⟩ := hc
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hF
  have hF1 := L.ln_of_pos _ hF0
  have hG1 := L.ln_of_pos _ hG0
  rw [L.pow_exp _ _ h3 hF1, L.pow_exp _ _ h5 hG1, L.fn.exp_add]
  exact ⟨⟨h1, ⟨h2, hF1⟩, h4, hG1⟩, by ring⟩


theorem rule105_nondegenerate_v2fractional_real : CRule.HoldsFX rule105_nondegenerate.heads rule105_nondegenerate .real :=
  ⟨by simp [Supported, rule105_nondegenerate.heads, rule105.heads],
      fun E _ => rule105_nondegenerate_linear (FunLaws.realWith E)⟩

theorem rule105_nondegenerate_v2fractional_complex : CRule.HoldsFX rule105_nondegenerate.heads rule105_nondegenerate .complex :=
  ⟨by simp [Supported, rule105_nondegenerate.heads, rule105.heads],
      fun E _ => rule105_nondegenerate_linear (FunLaws.complexWith E)⟩

end

end OSR.Rubi.S2_3
