module

public import OSR.HeadSemantics
public import OSR.Heads.Derivative
public import OSR.Heads.ImaginaryUnit
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 7.3.7 Miscellaneous inverse hyperbolic tangent: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S7_3_7

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 7.3.4 #49 -/
def rule51 : CRule where
  id := "integration.rubi_7_3_4_misc_r49"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:49"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d"))) (.app2 .mul (.var "c") (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.eq (.pow (.app2 .add (.var "c") (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d"))) (.int 2)) (.int 1),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207675
  description := "RUBI 7.3.4 #49"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:49" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#49"

/-- The heads `rule51` uses, with their registered meanings. -/
noncomputable def rule51.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 7.3.4 #50 -/
def rule52 : CRule where
  id := "integration.rubi_7_3_4_misc_r50"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:50"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d"))) (.app2 .mul (.var "c") (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.eq (.pow (.app2 .add (.var "c") (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d"))) (.int 2)) (.int 1),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207676
  description := "RUBI 7.3.4 #50"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:50" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#50"

/-- The heads `rule52` uses, with their registered meanings. -/
noncomputable def rule52.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 7.3.4 #51 -/
def rule53 : CRule where
  id := "integration.rubi_7_3_4_r51"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:51"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.eq (.pow (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d"))) (.int 2)) (.int 1),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207677
  description := "RUBI 7.3.4 #51"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:51" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#51"

/-- The heads `rule53` uses, with their registered meanings. -/
noncomputable def rule53.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 7.3.4 #52 -/
def rule54 : CRule where
  id := "integration.rubi_7_3_4_r52"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:52"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.eq (.pow (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d"))) (.int 2)) (.int 1),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207678
  description := "RUBI 7.3.4 #52"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:52" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#52"

/-- The heads `rule54` uses, with their registered meanings. -/
noncomputable def rule54.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 7.3.4 #53 -/
def rule55 : CRule where
  id := "integration.rubi_7_3_4_misc_r53"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:53"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "x") (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d")))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.app2 .add (.app2 .add (.int 1) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d"))) (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d"))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.var "c")) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d"))) (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d"))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.ne (.pow (.app2 .add (.var "c") (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d"))) (.int 2)) (.int 1),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207679
  description := "RUBI 7.3.4 #53"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:53" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#53"

/-- The heads `rule55` uses, with their registered meanings. -/
noncomputable def rule55.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 7.3.4 #54 -/
def rule56 : CRule where
  id := "integration.rubi_7_3_4_misc_r54"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:54"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "x") (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d")))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.app2 .add (.app2 .add (.int 1) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d"))) (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d"))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.var "c")) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d"))) (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d"))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.ne (.pow (.app2 .add (.var "c") (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d"))) (.int 2)) (.int 1),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207680
  description := "RUBI 7.3.4 #54"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:54" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#54"

/-- The heads `rule56` uses, with their registered meanings. -/
noncomputable def rule56.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 7.3.4 #55 -/
def rule57 : CRule where
  id := "integration.rubi_7_3_4_misc_r55"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:55"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "x") (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.app2 .add (.app2 .add (.int 1) (.var "c")) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d")))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.int 1) (.var "c")) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d")))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.ne (.pow (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d"))) (.int 2)) (.int 1),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207681
  description := "RUBI 7.3.4 #55"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:55" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#55"

/-- The heads `rule57` uses, with their registered meanings. -/
noncomputable def rule57.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 7.3.4 #56 -/
def rule58 : CRule where
  id := "integration.rubi_7_3_4_r56"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:56"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "x") (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.app2 .add (.app2 .add (.int 1) (.var "c")) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d")))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "x") (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.int 1) (.var "c")) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d")))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.ne (.pow (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d"))) (.int 2)) (.int 1),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207682
  description := "RUBI 7.3.4 #56"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:56" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#56"

/-- The heads `rule58` uses, with their registered meanings. -/
noncomputable def rule58.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 7.3.4 #57 -/
def rule59 : CRule where
  id := "integration.rubi_7_3_4_r57"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:57"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d"))) (.app2 .mul (.var "c") (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .eq (.pow (.app2 .add (.var "c") (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d"))) (.int 2)) (.int 1),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207683
  description := "RUBI 7.3.4 #57"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:57" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#57"

/-- The heads `rule59` uses, with their registered meanings. -/
noncomputable def rule59.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 7.3.4 #58 -/
def rule60 : CRule where
  id := "integration.rubi_7_3_4_r58"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:58"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d"))) (.app2 .mul (.var "c") (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .eq (.pow (.app2 .add (.var "c") (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d"))) (.int 2)) (.int 1),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207684
  description := "RUBI 7.3.4 #58"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:58" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#58"

/-- The heads `rule60` uses, with their registered meanings. -/
noncomputable def rule60.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 7.3.4 #59 -/
def rule61 : CRule where
  id := "integration.rubi_7_3_4_misc_r59"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:59"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .eq (.pow (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d"))) (.int 2)) (.int 1),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207685
  description := "RUBI 7.3.4 #59"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:59" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#59"

/-- The heads `rule61` uses, with their registered meanings. -/
noncomputable def rule61.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 7.3.4 #60 -/
def rule62 : CRule where
  id := "integration.rubi_7_3_4_misc_r60"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:60"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .eq (.pow (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d"))) (.int 2)) (.int 1),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207686
  description := "RUBI 7.3.4 #60"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:60" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#60"

/-- The heads `rule62` uses, with their registered meanings. -/
noncomputable def rule62.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 7.3.4 #61 -/
def rule63 : CRule where
  id := "integration.rubi_7_3_4_misc_r61"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:61"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d")))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.app2 .add (.app2 .add (.int 1) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d"))) (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d"))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.var "c")) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d"))) (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d"))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.pow (.app2 .add (.var "c") (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d"))) (.int 2)) (.int 1),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207687
  description := "RUBI 7.3.4 #61"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:61" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#61"

/-- The heads `rule63` uses, with their registered meanings. -/
noncomputable def rule63.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 7.3.4 #62 -/
def rule64 : CRule where
  id := "integration.rubi_7_3_4_misc_r62"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:62"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1)))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d")))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.app2 .add (.app2 .add (.int 1) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d"))) (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d"))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.var "c")) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d"))) (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d"))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.pow (.app2 .add (.var "c") (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d"))) (.int 2)) (.int 1),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207688
  description := "RUBI 7.3.4 #62"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:62" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#62"

/-- The heads `rule64` uses, with their registered meanings. -/
noncomputable def rule64.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 7.3.4 #63 -/
def rule65 : CRule where
  id := "integration.rubi_7_3_4_misc_r63"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:63"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.app2 .add (.app2 .add (.int 1) (.var "c")) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d")))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.int 1) (.var "c")) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d")))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.pow (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d"))) (.int 2)) (.int 1),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207689
  description := "RUBI 7.3.4 #63"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:63" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#63"

/-- The heads `rule65` uses, with their registered meanings. -/
noncomputable def rule65.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 7.3.4 #64 -/
def rule66 : CRule where
  id := "integration.rubi_7_3_4_r64"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:64"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1)))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.int (-1))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.app2 .add (.app2 .add (.int 1) (.var "c")) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d")))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "c"))) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.int 1) (.var "c")) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d")))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")))))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "a", "b"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.pow (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d"))) (.int 2)) (.int 1),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207690
  description := "RUBI 7.3.4 #64"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:64" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#64"

/-- The heads `rule66` uses, with their registered meanings. -/
noncomputable def rule66.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 7.3.4 #65 -/
def rule67 : CRule where
  id := "integration.rubi_7_3_4_misc_r65"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:65"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctanh (.fn "u" (.args [(.var "x")])))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctanh (.fn "u" (.args [(.var "x")])))) (.app2 .mul (.int (-1)) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int (-1)))))]
  priority := 207691
  description := "RUBI 7.3.4 #65"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:65" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#65"

/-- The heads `rule67` uses, with their registered meanings. -/
noncomputable def rule67.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 7.3.4 #66 -/
def rule68 : CRule where
  id := "integration.rubi_7_3_4_misc_r66"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:66"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arctanh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arctanh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))) (.app2 .mul (.int (-1)) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int (-1)))))]
  priority := 207692
  description := "RUBI 7.3.4 #66"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:66" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#66"

/-- The heads `rule68` uses, with their registered meanings. -/
noncomputable def rule68.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- Rubi 4.17.3.0 7.3.7 #71 -/
def rule71 : CRule where
  id := "integration.release4173_7_3_7_r71"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:71"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.fn "u" (.args [(.var "x")]))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.fn "u" (.args [(.var "x")]))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "I2"))))
  integrals := [("I1", (.fn "v" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207695
  description := "Rubi 4.17.3.0 7.3.7 #71"
  provenance := release "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#71"

/-- The heads `rule71` uses, with their registered meanings. -/
noncomputable def rule71.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- Rubi 4.17.3.0 7.3.7 #72 -/
def rule72 : CRule where
  id := "integration.release4173_7_3_7_r72"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m:72"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "I2"))))
  integrals := [("I1", (.fn "v" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207696
  description := "Rubi 4.17.3.0 7.3.7 #72"
  provenance := release "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#72"

/-- The heads `rule72` uses, with their registered meanings. -/
noncomputable def rule72.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 7.3.7 #71 -/
def listRule71 : CRule where
  id := "integration.rubi_7_3_7_r71"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:71"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.fn "u" (.args [(.var "x")]))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.fn "u" (.args [(.var "x")]))))) (.var "I1")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "I2")))
  integrals := [("I1", (.fn "v" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207697
  description := "RUBI 7.3.7 #71"
  provenance := migratedList "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:71" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#71"

/-- The heads `listRule71` uses, with their registered meanings. -/
noncomputable def listRule71.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 7.3.7 #72 -/
def listRule72 : CRule where
  id := "integration.rubi_7_3_7_r72"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:72"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "I2")))
  integrals := [("I1", (.fn "v" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207698
  description := "RUBI 7.3.7 #72"
  provenance := migratedList "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:72" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#72"

/-- The heads `listRule72` uses, with their registered meanings. -/
noncomputable def listRule72.heads : List OSR.HeadSem := [OSR.Heads.derivative]

end

end OSR.Rubi.S7_3_7
