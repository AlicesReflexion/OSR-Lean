module

public import OSR.HeadSemantics
public import OSR.Heads.PolyLog
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 7.3.2 (d x)^m (a+b arctanh(c x^n))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S7_3_2

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 7.3.1 #3 -/
def rule1 : CRule where
  id := "integration.rubi_7_3_1_u_r3"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:3"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.app1 .ln (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.int 2) (.int (-1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))])))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.var "x"))]))))
  independent := ["a", "b", "c"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutReal := [(.var "x")]
  offCutComplex := [(.var "x")]
  priority := 207289
  description := "RUBI 7.3.1 #3"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:3" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#3"

/-- The heads `rule1` uses, with their registered meanings. -/
noncomputable def rule1.heads : List OSR.HeadSem := [OSR.Heads.polyLog]

/-- `rule1` for `a = 0`, where the result has no logarithm and no point need be left out over ℂ.
With `rule1` this is the exact range: for `a ≠ 0` the result jumps by `2 π i a` on the cut (an argument
by hand, not proved in Lean). -/
def rule1_zero_constant : CRule where
  id := "integration.rubi_7_3_1_u_r3_zero_constant"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:3"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.app1 .ln (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.int 2) (.int (-1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))])))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.var "x"))]))))
  independent := ["a", "b", "c"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .eq (.var "a") (.int 0)]
  priority := 207289
  description := "RUBI 7.3.1 #3 for a = 0"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:3" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#3"

/-- The heads `rule1_zero_constant` uses, with their registered meanings. -/
noncomputable def rule1_zero_constant.heads : List OSR.HeadSem := [OSR.Heads.polyLog]

/-- RUBI 7.3.1 #4 -/
def rule2 : CRule where
  id := "integration.rubi_7_3_1_u_r4"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:4"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.app1 .ln (.var "x"))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))])))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.int 2) (.int (-1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))]))))
  independent := ["a", "b", "c"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutReal := [(.var "x")]
  offCutComplex := [(.var "x")]
  priority := 207290
  description := "RUBI 7.3.1 #4"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:4" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#4"

/-- The heads `rule2` uses, with their registered meanings. -/
noncomputable def rule2.heads : List OSR.HeadSem := [OSR.Heads.polyLog]

/-- `rule2` for `a = 0`, where the result has no logarithm and no point need be left out over ℂ.
With `rule2` this is the exact range: for `a ≠ 0` the result jumps by `2 π i a` on the cut (an argument
by hand, not proved in Lean). -/
def rule2_zero_constant : CRule where
  id := "integration.rubi_7_3_1_u_r4_zero_constant"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:4"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.app1 .ln (.var "x"))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))])))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.int 2) (.int (-1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))]))))
  independent := ["a", "b", "c"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .eq (.var "a") (.int 0)]
  priority := 207290
  description := "RUBI 7.3.1 #4 for a = 0"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:4" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#4"

/-- The heads `rule2_zero_constant` uses, with their registered meanings. -/
noncomputable def rule2_zero_constant.heads : List OSR.HeadSem := [OSR.Heads.polyLog]

end

end OSR.Rubi.S7_3_2
