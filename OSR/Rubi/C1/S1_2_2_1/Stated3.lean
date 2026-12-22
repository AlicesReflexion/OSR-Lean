module

public import OSR.HeadSemantics
public import OSR.Heads.EllipticE
public import OSR.Heads.EllipticF
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.2.2.1 (a+b x^2+c x^4)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_2_2_1

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 1.2.2.1 #14 -/
def rule14 : CRule where
  id := "integration.release4173_1_2_2_1_r14"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m:14"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "x") (.pow (.app2 .mul (.var "d") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1)))) (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1)))) (.pow (.var "x") (.int 2)))) (.int 2))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .root (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1)))) (.int 2))) (.var "x")) (.pow (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1)))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))), (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.var "d")) (.app2 .root (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1)))) (.int 2))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1)))) (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1)))) (.pow (.var "x") (.int 2)))) (.int 2))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .root (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1)))) (.int 2))) (.var "x")) (.pow (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1)))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))), (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.var "d")) (.app2 .root (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1)))) (.int 2))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))))
  independent := ["d", "e", "a", "c"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int 0) (.var "a"),
    .gt (.var "c") (.int 0),
    .gt (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1)))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 202186
  description := "Rubi 4.17.3.0 1.2.2.1 #14"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m#14"

/-- The heads `rule14` uses, with their registered meanings. -/
noncomputable def rule14.heads : List OSR.HeadSem := [OSR.Heads.ellipticF, OSR.Heads.ellipticE]

/-- Rubi 4.17.3.0 1.2.2.1 #16 -/
def rule16 : CRule where
  id := "integration.release4173_1_2_2_1_r16"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m:16"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "x") (.pow (.app2 .mul (.var "d") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .root (.app2 .mul (.int (-2)) (.var "a")) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int (-2)) (.var "a")) (.int 2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))), (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))]))))
  independent := ["d", "e", "a", "c"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int 0) (.var "a"),
    .gt (.var "c") (.int 0),
    .gt (.int 0) (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1)))),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 202187
  description := "Rubi 4.17.3.0 1.2.2.1 #16"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m#16"

/-- The heads `rule16` uses, with their registered meanings. -/
noncomputable def rule16.heads : List OSR.HeadSem := [OSR.Heads.ellipticE]

/-- Rubi 4.17.3.0 1.2.2.1 #17 -/
def rule17 : CRule where
  id := "integration.release4173_1_2_2_1_r17"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m:17"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .mul (.var "e") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1)))) (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1)))) (.pow (.var "x") (.int 2)))) (.int 2))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .root (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1)))) (.int 2))) (.var "x")) (.pow (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1)))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))), (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.var "e")) (.app2 .root (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1)))) (.int 2))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))))
  independent := ["d", "e", "a", "c"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int 0) (.var "a"),
    .gt (.var "c") (.int 0),
    .gt (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1)))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 202188
  description := "Rubi 4.17.3.0 1.2.2.1 #17"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m#17"

/-- The heads `rule17` uses, with their registered meanings. -/
noncomputable def rule17.heads : List OSR.HeadSem := [OSR.Heads.ellipticE]

/-- Rubi 4.17.3.0 1.2.2.1 #18 -/
def rule18 : CRule where
  id := "integration.release4173_1_2_2_1_r18"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m:18"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .mul (.var "e") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .mul (.app2 .mul (.var "e") (.app2 .root (.app2 .mul (.int (-2)) (.var "a")) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int (-2)) (.var "a")) (.int 2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))), (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))])))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .mul (.app2 .mul (.var "e") (.app2 .root (.app2 .mul (.int (-2)) (.var "a")) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int (-2)) (.var "a")) (.int 2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))), (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))]))))
  independent := ["d", "e", "a", "c"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int 0) (.var "a"),
    .gt (.var "c") (.int 0),
    .gt (.int 0) (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1)))),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 202189
  description := "Rubi 4.17.3.0 1.2.2.1 #18"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m#18"

/-- The heads `rule18` uses, with their registered meanings. -/
noncomputable def rule18.heads : List OSR.HeadSem := [OSR.Heads.ellipticF, OSR.Heads.ellipticE]

/-- RUBI 1.2.2.1 #9 -/
def rule34 : CRule where
  id := "integration.rubi_1_2_2_1_r9"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:9"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.pow (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1))))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app2 .mul (.int 2) (.app1 .arctan (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x")))), (.app2 .add (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1)))))])))
  independent := ["a", "b", "c"]
  conditions := [.gt (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 0),
    .gt (.int 0) (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 202204
  description := "RUBI 1.2.2.1 #9"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:9" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m#9"

/-- The heads `rule34` uses, with their registered meanings. -/
noncomputable def rule34.heads : List OSR.HeadSem := [OSR.Heads.ellipticF]

/-- RUBI 1.2.2.1 #10 -/
def rule35 : CRule where
  id := "integration.rubi_1_2_2_1_r10"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:10"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.app2 .mul (.int (-2)) (.var "a")) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))))) (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.var "x") (.pow (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int (-1)))) (.int 2)) (.int (-1))))), (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int (-1))))])))
  independent := ["a", "b", "c"]
  conditions := [.gt (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.int 0) (.var "a"),
    .gt (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .int (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))]
  priority := 202205
  description := "RUBI 1.2.2.1 #10"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:10" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m#10"

/-- The heads `rule35` uses, with their registered meanings. -/
noncomputable def rule35.heads : List OSR.HeadSem := [OSR.Heads.ellipticF]

/-- RUBI 1.2.2.1 #11 -/
def rule36 : CRule where
  id := "integration.rubi_1_2_2_1_r11"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:11"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.app2 .root (.app2 .mul (.var "a") (.pow (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.var "x") (.pow (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int (-1)))) (.int 2)) (.int (-1))))), (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int (-1))))])))
  independent := ["a", "b", "c"]
  conditions := [.gt (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.int 0) (.var "a"),
    .gt (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 202206
  description := "RUBI 1.2.2.1 #11"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:11" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m#11"

/-- The heads `rule36` uses, with their registered meanings. -/
noncomputable def rule36.heads : List OSR.HeadSem := [OSR.Heads.ellipticF]

/-- RUBI 1.2.2.1 #12 -/
def rule37 : CRule where
  id := "integration.rubi_1_2_2_1_r12"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:12"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .root (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.int 2))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arctan (.app2 .mul (.app2 .root (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.int 2)) (.var "x"))), (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int (-1))))])))
  independent := ["a", "b", "c"]
  conditions := [.gt (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .gt (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.var "a") (.int (-1)))) (.int 0)]
  priority := 202207
  description := "RUBI 1.2.2.1 #12"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:12" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m#12"

/-- The heads `rule37` uses, with their registered meanings. -/
noncomputable def rule37.heads : List OSR.HeadSem := [OSR.Heads.ellipticF]

/-- RUBI 1.2.2.1 #13 -/
def rule38 : CRule where
  id := "integration.rubi_1_2_2_1_r13"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:13"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .root (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.int 2))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arctan (.app2 .mul (.app2 .root (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.int 2)) (.var "x"))), (.app2 .mul (.app2 .mul (.int (-2)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.int (-1))))])))
  independent := ["a", "b", "c"]
  conditions := [.gt (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .gt (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.pow (.var "a") (.int (-1)))) (.int 0)]
  priority := 202208
  description := "RUBI 1.2.2.1 #13"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:13" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m#13"

/-- The heads `rule38` uses, with their registered meanings. -/
noncomputable def rule38.heads : List OSR.HeadSem := [OSR.Heads.ellipticF]

/-- RUBI 1.2.2.1 #13 for `a > 0`. -/
def rule38_nondegenerate : CRule where
  id := "integration.rubi_1_2_2_1_r13_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:13"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .root (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.int 2))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arctan (.app2 .mul (.app2 .root (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.int 2)) (.var "x"))), (.app2 .mul (.app2 .mul (.int (-2)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.int (-1))))])))
  independent := ["a", "b", "c"]
  conditions := [.gt (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .gt (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.pow (.var "a") (.int (-1)))) (.int 0),
    .gt (.var "a") (.int 0)]
  priority := 202208
  description := "RUBI 1.2.2.1 #13"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:13" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m#13"

/-- The heads `rule38_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule38_nondegenerate.heads : List OSR.HeadSem := rule38.heads

/-- RUBI 1.2.2.1 #14 -/
def rule39 : CRule where
  id := "integration.rubi_1_2_2_1_r14"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:14"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.var "x") (.int 2))) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1))))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.pow (.var "x") (.int 2))) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1))))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.int 2)) (.var "x"))), (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.pow (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int (-1))))])))
  independent := ["a", "b", "c"]
  conditions := [.gt (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .gt (.int 0) (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.var "a") (.int (-1))))]
  priority := 202209
  description := "RUBI 1.2.2.1 #14"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:14" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m#14"

/-- The heads `rule39` uses, with their registered meanings. -/
noncomputable def rule39.heads : List OSR.HeadSem := [OSR.Heads.ellipticF]

/-- RUBI 1.2.2.1 #15 -/
def rule40 : CRule where
  id := "integration.rubi_1_2_2_1_r15"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:15"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.pow (.var "x") (.int 2))) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1))))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.var "x") (.int 2))) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1))))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))))) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))))) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.int 2)) (.var "x"))), (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.int (-1))))])))
  independent := ["a", "b", "c"]
  conditions := [.gt (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .gt (.int 0) (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.pow (.var "a") (.int (-1))))]
  priority := 202210
  description := "RUBI 1.2.2.1 #15"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:15" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m#15"

/-- The heads `rule40` uses, with their registered meanings. -/
noncomputable def rule40.heads : List OSR.HeadSem := [OSR.Heads.ellipticF]

/-- RUBI 1.2.2.1 #15 for `a > 0` and `c < 0`. -/
def rule40_nondegenerate : CRule where
  id := "integration.rubi_1_2_2_1_r15_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:15"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.pow (.var "x") (.int 2))) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1))))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.var "x") (.int 2))) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1))))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))))) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))))) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.int 2)) (.var "x"))), (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.int (-1))))])))
  independent := ["a", "b", "c"]
  conditions := [.gt (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .gt (.int 0) (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.pow (.var "a") (.int (-1)))),
    .gt (.var "a") (.int 0),
    .gt (.int 0) (.var "c")]
  priority := 202210
  description := "RUBI 1.2.2.1 #15"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:15" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m#15"

/-- The heads `rule40_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule40_nondegenerate.heads : List OSR.HeadSem := rule40.heads

/-- RUBI 1.2.2.1 #16 -/
def rule41 : CRule where
  id := "integration.rubi_1_2_2_1_r16"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:16"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.pow (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1))))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app2 .mul (.int 2) (.app1 .arctan (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x")))), (.app2 .add (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1)))))])))
  independent := ["a", "b", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 202211
  description := "RUBI 1.2.2.1 #16"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:16" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m#16"

/-- The heads `rule41` uses, with their registered meanings. -/
noncomputable def rule41.heads : List OSR.HeadSem := [OSR.Heads.ellipticF]

/-- RUBI 1.2.2.1 #16 for `b² < 4 a c` or `b/a > 0`. -/
def rule41_nondegenerate : CRule where
  id := "integration.rubi_1_2_2_1_r16_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:16"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.pow (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1))))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app2 .mul (.int 2) (.app1 .arctan (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x")))), (.app2 .add (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1)))))])))
  independent := ["a", "b", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .or (.gt (.int 0) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.gt (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 0))]
  priority := 202211
  description := "RUBI 1.2.2.1 #16"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:16" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m#16"

/-- The heads `rule41_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule41_nondegenerate.heads : List OSR.HeadSem := rule41.heads

end

end OSR.Rubi.S1_2_2_1
