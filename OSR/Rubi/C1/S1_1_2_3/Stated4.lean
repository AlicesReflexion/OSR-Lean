module

public import OSR.Rubi.C1.S1_1_2_3.Stated3

@[expose] public section

/-! # Rubi section 1.1.2.3: variants of the elliptic rules (core v2 layout, docs/core-v2.md)

The conditions added here keep the elliptic parameter at most `1` (below `1` for `EllipticF` and
`EllipticPi`), so that the results are real at every amplitude. -/

namespace OSR.Rubi.S1_1_2_3

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.3 #42 with the condition a > 0, under which the result is real at every amplitude -/
def rule46_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_3_r42_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:42"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.var "c") (.int 2)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (.int 2))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.var "d") (.int (-1))))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arccos (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (.int 2)) (.var "x"))), (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))])))
  independent := ["a", "b", "c", "d"]
  conditions := [.gt (.int 0) (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))),
    .gt (.var "c") (.int 0),
    .gt (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.var "d") (.int (-1))))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .gt (.var "a") (.int 0)]
  priority := 200503
  description := "RUBI 1.1.3.3 #42"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:42" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#42"

/-- The heads `rule46_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule46_nondegenerate.heads : List OSR.HeadSem := rule46.heads

/-- RUBI 1.1.3.3 #47 with the condition a ≥ 0, under which the result is real at every amplitude -/
def rule52_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_3_r47_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:47"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.var "d") (.int (-1))))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.var "c") (.int 2)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app1 .arccos (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (.int 2)) (.var "x"))), (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))])))
  independent := ["a", "b", "c", "d"]
  conditions := [.gt (.int 0) (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))),
    .gt (.var "c") (.int 0),
    .gt (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.var "d") (.int (-1))))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ge (.var "a") (.int 0)]
  priority := 200509
  description := "RUBI 1.1.3.3 #47"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:47" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#47"

/-- The heads `rule52_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule52_nondegenerate.heads : List OSR.HeadSem := rule52.heads

end

end OSR.Rubi.S1_1_2_3
