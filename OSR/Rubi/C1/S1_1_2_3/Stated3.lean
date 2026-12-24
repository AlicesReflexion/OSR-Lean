module

public import OSR.HeadSemantics
public import OSR.Heads.EllipticE
public import OSR.Heads.EllipticF
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.2.3 (a+b x^2)^p (c+d x^2)^q: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_1_2_3

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.2.3 #25 -/
def rule8 : CRule where
  id := "integration.rubi_1_1_2_3_r25"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:25"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d")) (.int 2)) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int 2) (.var "d")) (.int 2)) (.var "x")) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))), (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))])))
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .gt (.var "a") (.int 0),
    .ne (.app2 .root (.var "d") (.int 2)) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.pow (.var "c") (.int (-1))))]
  priority := 200468
  description := "RUBI 1.1.2.3 #25"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:25" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q.m#25"

/-- The heads `rule8` uses, with their registered meanings. -/
noncomputable def rule8.heads : List OSR.HeadSem := [OSR.Heads.ellipticF]

/-- RUBI 1.1.2.3 #25 for `c > 0` over ℝ and `c ≠ 0` over ℂ. -/
def rule8_nondegenerate : CRule where
  id := "integration.rubi_1_1_2_3_r25_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:25"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d")) (.int 2)) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int 2) (.var "d")) (.int 2)) (.var "x")) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))), (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))])))
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .gt (.var "a") (.int 0),
    .ne (.app2 .root (.var "d") (.int 2)) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .defined (.app1 .ln (.var "c"))]
  offCutComplex := [(.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.pow (.var "c") (.int (-1))))]
  priority := 200468
  description := "RUBI 1.1.2.3 #25"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:25" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q.m#25"

/-- The heads `rule8_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule8_nondegenerate.heads : List OSR.HeadSem := rule8.heads

/-- RUBI 1.1.3.3 #33 -/
def rule35 : CRule where
  id := "integration.rubi_1_1_3_3_r33"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:33"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .root (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 2))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.var "a") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app1 .arctan (.app2 .mul (.app2 .root (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 2)) (.var "x"))), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.app2 .mul (.var "a") (.var "d")) (.int (-1)))))])))
  independent := ["a", "b", "c", "d"]
  conditions := [.gt (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 0),
    .gt (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 200494
  description := "RUBI 1.1.3.3 #33"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:33" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#33"

/-- The heads `rule35` uses, with their registered meanings. -/
noncomputable def rule35.heads : List OSR.HeadSem := [OSR.Heads.ellipticE]

/-- RUBI 1.1.3.3 #40 -/
def rule43 : CRule where
  id := "integration.rubi_1_1_3_3_r40"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:40"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.app2 .root (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 2))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.var "a") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arctan (.app2 .mul (.app2 .root (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 2)) (.var "x"))), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.app2 .mul (.var "a") (.var "d")) (.int (-1)))))])))
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .root (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 2)) (.int 0),
    .defined (.app1 .ln (.var "a")),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.var "a") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.int (-1)))), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.var "x") (.int 2))))]
  priority := 200501
  description := "RUBI 1.1.3.3 #40"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:40" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#40"

/-- The heads `rule43` uses, with their registered meanings. -/
noncomputable def rule43.heads : List OSR.HeadSem := [OSR.Heads.ellipticF]

/-- RUBI 1.1.3.3 #41 -/
def rule45 : CRule where
  id := "integration.rubi_1_1_3_3_r41"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:41"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.var "a") (.int 2)) (.app2 .root (.var "c") (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (.int 2)) (.var "x"))), (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.app2 .mul (.var "a") (.var "d")) (.int (-1))))])))
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (.int 2)) (.int 0),
    .gt (.var "c") (.int 0),
    .gt (.var "a") (.int 0)]
  priority := 200502
  description := "RUBI 1.1.3.3 #41"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:41" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#41"

/-- The heads `rule45` uses, with their registered meanings. -/
noncomputable def rule45.heads : List OSR.HeadSem := [OSR.Heads.ellipticF]

/-- RUBI 1.1.3.3 #42 -/
def rule46 : CRule where
  id := "integration.rubi_1_1_3_3_r42"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:42"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.var "c") (.int 2)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (.int 2))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.var "d") (.int (-1))))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arccos (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (.int 2)) (.var "x"))), (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))])))
  independent := ["a", "b", "c", "d"]
  conditions := [.gt (.int 0) (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))),
    .gt (.var "c") (.int 0),
    .gt (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.var "d") (.int (-1))))) (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 200503
  description := "RUBI 1.1.3.3 #42"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:42" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#42"

/-- The heads `rule46` uses, with their registered meanings. -/
noncomputable def rule46.heads : List OSR.HeadSem := [OSR.Heads.ellipticF]

/-- RUBI 1.1.2.3 #61 -/
def rule49 : CRule where
  id := "integration.rubi_1_1_2_3_r61"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:61"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int (-2)) (.var "a")) (.int 2)) (.var "x")) (.pow (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2)) (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .mul (.int 2) (.var "c")) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))), (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))]))))
  independent := ["a", "b", "c", "d"]
  conditions := [.gt (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .gt (.int 0) (.var "a"),
    .gt (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 200506
  description := "RUBI 1.1.2.3 #61"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:61" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q.m#61"

/-- The heads `rule49` uses, with their registered meanings. -/
noncomputable def rule49.heads : List OSR.HeadSem := [OSR.Heads.ellipticE]

/-- RUBI 1.1.3.3 #46 -/
def rule51 : CRule where
  id := "integration.rubi_1_1_3_3_r46"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:46"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.var "a") (.int 2)) (.pow (.app2 .mul (.app2 .root (.var "c") (.int 2)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (.int 2)) (.var "x"))), (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.app2 .mul (.var "a") (.var "d")) (.int (-1))))])))
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (.int 2)) (.int 0),
    .gt (.var "c") (.int 0),
    .gt (.var "a") (.int 0)]
  priority := 200508
  description := "RUBI 1.1.3.3 #46"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:46" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#46"

/-- The heads `rule51` uses, with their registered meanings. -/
noncomputable def rule51.heads : List OSR.HeadSem := [OSR.Heads.ellipticE]

/-- RUBI 1.1.3.3 #47 -/
def rule52 : CRule where
  id := "integration.rubi_1_1_3_3_r47"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:47"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.var "d") (.int (-1))))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.var "c") (.int 2)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app1 .arccos (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (.int 2)) (.var "x"))), (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))])))
  independent := ["a", "b", "c", "d"]
  conditions := [.gt (.int 0) (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))),
    .gt (.var "c") (.int 0),
    .gt (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.var "d") (.int (-1))))) (.int 0)]
  priority := 200509
  description := "RUBI 1.1.3.3 #47"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:47" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#47"

/-- The heads `rule52` uses, with their registered meanings. -/
noncomputable def rule52.heads : List OSR.HeadSem := [OSR.Heads.ellipticE]

end

end OSR.Rubi.S1_1_2_3
