module

public import OSR.HeadSemantics
public import OSR.Rubi.C3.S3_5.Stated
public import OSR.Rubi.C3.S3_5.Stated2
public import OSR.Rubi.C3.S3_5.Stated4
public import OSR.Rubi.C3.S3_5.Stated5
public import OSR.Toolkit.Nonconstant

@[expose] public section
noncomputable section

/-! # Rubi section 3.5: variants

Over ℝ, the logarithms in the results are taken of absolute values, so that they have a real value wherever the
integrand has one. Over ℂ, the rules with an arbitrary function in a logarithm hold off the branch cut for functions that
are not constant. -/

namespace OSR.Rubi.S3_5

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 3.5 #2 with the logarithm of an absolute value. -/
def rule4_real_form : CRule where
  id := "integration.log_log_over_x_real_form"; legacyId := some s!"{Helpers.integration_logMisc}:2"; shape := .antideriv
  x := "x"
  body := Toolkit.Statements.Helpers.integration_mul Helpers.logLogLinear (Toolkit.Statements.Helpers.integration_inv Toolkit.Statements.Helpers.integration_x)
  result := Toolkit.Statements.Helpers.integration_add (Toolkit.Statements.Helpers.integration_mul (Toolkit.Statements.Helpers.integration_mul Toolkit.Statements.Helpers.integration_logDxn Helpers.logLogLinear) (Toolkit.Statements.Helpers.integration_inv (Toolkit.Statements.Helpers.integration_v "n")))
    (Toolkit.Statements.Helpers.integration_mul (Toolkit.Statements.Helpers.integration_mul (Toolkit.Statements.Helpers.integration_mul (.int (-1)) (Toolkit.Statements.Helpers.integration_v "b")) (Toolkit.Statements.Helpers.integration_v "p")) (Toolkit.Statements.Helpers.integration_ln (.app1 .abs Toolkit.Statements.Helpers.integration_x)))
  conditions := [.ne (.var "n") (.int 0)]
  independent := ["a", "b", "c", "d", "n", "p"]; priority := 40
  description := "Antiderivative of (a + b log(c log(d x^n)^p))/x"
  provenance := Toolkit.Statements.Helpers.integration_migrated s!"{Helpers.integration_logMisc}:2" "3 Logarithms/3.5 Miscellaneous logarithms.m#2"

/-- The heads `rule4_real_form` uses, with their registered meanings. -/
noncomputable def rule4_real_form.heads : List OSR.HeadSem := []

/-- RUBI 3.5 #8 with the logarithm of an absolute value. -/
def rule15_real_form : CRule where
  id := "integration.rubi_3_5_r8_real_form"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.app1 .ln (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .ln (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))))) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1)))) (.pow (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))))))) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 1))) (.int (-1))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1)))) (.pow (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))))))))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "g", "n", "m"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "g") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 5620
  description := "RUBI 3.5 #8"
  provenance := Toolkit.Statements.Helpers.integrationRec29_migrated "rubi:3 Logarithms/3.5 Miscellaneous logarithms:8" "3 Logarithms/3.5 Miscellaneous logarithms.m#8"

/-- The heads `rule15_real_form` uses, with their registered meanings. -/
noncomputable def rule15_real_form.heads : List OSR.HeadSem := []

/-- RUBI 3.5 #14 with the logarithm of an absolute value. -/
def rule21_real_form : CRule where
  id := "integration.rubi_3_5_r14_real_form"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "r")) (.pow (.app2 .mul (.var "x") (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q"))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.int (-1)))))]
  independent := ["a", "b", "c", "m", "n", "q", "r"]
  conditions := [.eq (.var "r") (.app2 .add (.var "q") (.int (-1))),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 3830
  description := "RUBI 3.5 #14"
  provenance := Toolkit.Statements.Helpers.integrationRec14_migrated "rubi:3 Logarithms/3.5 Miscellaneous logarithms:14" "3 Logarithms/3.5 Miscellaneous logarithms.m#14"

/-- The heads `rule21_real_form` uses, with their registered meanings. -/
noncomputable def rule21_real_form.heads : List OSR.HeadSem := []

/-- RUBI 3.5 #17 with the logarithm of an absolute value. -/
def rule24_real_form : CRule where
  id := "integration.rubi_3_5_r17_real_form"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:17"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "e") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "r")))) (.pow (.app2 .mul (.var "x") (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q"))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.var "e") (.app1 .ln (.app1 .abs (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q"))))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "m", "n", "q", "r"]
  conditions := [.eq (.var "r") (.app2 .add (.var "q") (.int (-1))),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "q"))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 3850
  description := "RUBI 3.5 #17"
  provenance := Toolkit.Statements.Helpers.integrationRec14_migrated "rubi:3 Logarithms/3.5 Miscellaneous logarithms:17" "3 Logarithms/3.5 Miscellaneous logarithms.m#17"

/-- The heads `rule24_real_form` uses, with their registered meanings. -/
noncomputable def rule24_real_form.heads : List OSR.HeadSem := []

/-- RUBI 3.5 #18 with the logarithm of an absolute value. -/
def rule25_real_form : CRule where
  id := "integration.rubi_3_5_r18_real_form"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.app2 .add (.var "u") (.app2 .mul (.var "d") (.pow (.var "x") (.var "m")))) (.app2 .mul (.var "e") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "r")))) (.pow (.app2 .mul (.var "x") (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q"))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app1 .ln (.app1 .abs (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q"))))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "x") (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q"))))) (.int (-1)))))]
  independent := ["u", "d", "m", "e", "c", "n", "r", "a", "b", "q"]
  conditions := [.eq (.var "r") (.app2 .add (.var "q") (.int (-1))),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "q"))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 203743
  description := "RUBI 3.5 #18"
  provenance := migrated "rubi:3 Logarithms/3.5 Miscellaneous logarithms:18" "3 Logarithms/3.5 Miscellaneous logarithms.m#18"

/-- The heads `rule25_real_form` uses, with their registered meanings. -/
noncomputable def rule25_real_form.heads : List OSR.HeadSem := []

/-- RUBI 3.5 #19 with the logarithm of an absolute value. -/
def rule26_real_form : CRule where
  id := "integration.rubi_3_5_r19_real_form"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "e") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "r")))) (.pow (.app2 .mul (.var "x") (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q"))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app1 .ln (.app1 .abs (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q"))))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "q")))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "q", "r"]
  conditions := [.eq (.var "r") (.app2 .add (.var "q") (.int (-1))),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 3860
  description := "RUBI 3.5 #19"
  provenance := Toolkit.Statements.Helpers.integrationRec14_migrated "rubi:3 Logarithms/3.5 Miscellaneous logarithms:19" "3 Logarithms/3.5 Miscellaneous logarithms.m#19"

/-- The heads `rule26_real_form` uses, with their registered meanings. -/
noncomputable def rule26_real_form.heads : List OSR.HeadSem := []

/-- RUBI 3.5 #26 with the logarithm of an absolute value. -/
def rule33_real_form : CRule where
  id := "integration.rubi_3_5_r26_real_form"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .ln (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app1 .ln (.fn "u" (.args [(.var "x")])))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0)]
  priority := 203751
  description := "RUBI 3.5 #26"
  provenance := migrated "rubi:3 Logarithms/3.5 Miscellaneous logarithms:26" "3 Logarithms/3.5 Miscellaneous logarithms.m#26"

/-- The heads `rule33_real_form` uses, with their registered meanings. -/
noncomputable def rule33_real_form.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.differentiable]

/-- RUBI 3.5 #5 with the logarithm of an absolute value. -/
def rule7_real_form : CRule where
  id := "integration.rubi_3_5_r5_real_form"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.var "p")))))) (.var "n")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.var "p")))))) (.var "n"))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "p")) (.pow (.var "e") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.var "p")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1))))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "n", "d", "e"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args []),
    .ne (.var "e") (.int 0)]
  priority := 203725
  description := "RUBI 3.5 #5"
  provenance := migrated "rubi:3 Logarithms/3.5 Miscellaneous logarithms:5" "3 Logarithms/3.5 Miscellaneous logarithms.m#5"

/-- The heads `rule7_real_form` uses, with their registered meanings. -/
noncomputable def rule7_real_form.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.derivative]

end

section
open OSR OSR.Calculus OSR.Toolkit

/-- `rule35` over ℂ, off the branch cut, where the inner function is differentiable and not constant. -/
def rule35_nonconstant : CRule := {rule35 with
  id := rule35.id ++ "_nonconstant"
  conditions := rule35.conditions ++ onFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), (.pow (.app2 .mul (.fn "u" (.args [.var "x"])) (.app2 .add (.app2 .add (.var "Qx0") (.app2 .mul (.var "Qx1") (.var "x"))) (.app2 .mul (.var "Qx2") (.pow (.var "x") (.int 2))))) (.int (-1))))]
  offCutComplex := [(.fn "u" (.args [.var "x"]))]}

/-- The heads `rule35_nonconstant` uses, with their registered meanings. -/
noncomputable def rule35_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

/-- `rule37` over ℂ, off the branch cut, where the inner function is differentiable and not constant. -/
def rule37_nonconstant : CRule := {rule37 with
  id := rule37.id ++ "_nonconstant"
  conditions := rule37.conditions ++ onFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), (.app2 .add (.fn "v" (.args [.var "x"])) (.pow (.fn "u" (.args [.var "x"])) (.int (-1)))))]
  offCutComplex := [(.fn "u" (.args [.var "x"]))]}

/-- The heads `rule37_nonconstant` uses, with their registered meanings. -/
noncomputable def rule37_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

/-- `rule38` over ℂ, off the branch cut, where the inner function is not constant. -/
def rule38_nonconstant : CRule := {rule38 with
  id := rule38.id ++ "_nonconstant"
  conditions := rule38.conditions ++ onFunctions [Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), (.app2 .add (.fn "v" (.args [.var "x"])) (.pow (.fn "u" (.args [.var "x"])) (.int (-1)))))]
  offCutComplex := [(.fn "u" (.args [.var "x"]))]}

/-- The heads `rule38_nonconstant` uses, with their registered meanings. -/
noncomputable def rule38_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

/-- `listRule41` over ℂ, off the branch cut, where the inner function is differentiable and not constant. -/
def listRule41_nonconstant : CRule := {listRule41 with
  id := listRule41.id ++ "_nonconstant"
  conditions := listRule41.conditions ++ onFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), (.app2 .add (.fn "v" (.args [.var "x"])) (.pow (.fn "u" (.args [.var "x"])) (.int (-1)))))]
  offCutComplex := [(.fn "u" (.args [.var "x"]))]}

/-- The heads `listRule41_nonconstant` uses, with their registered meanings. -/
noncomputable def listRule41_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

/-- `listRule42` over ℂ, off the branch cut, where the inner function is not constant. -/
def listRule42_nonconstant : CRule := {listRule42 with
  id := listRule42.id ++ "_nonconstant"
  conditions := listRule42.conditions ++ onFunctions [Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), (.app2 .add (.fn "v" (.args [.var "x"])) (.pow (.fn "u" (.args [.var "x"])) (.int (-1)))))]
  offCutComplex := [(.fn "u" (.args [.var "x"]))]}

/-- The heads `listRule42_nonconstant` uses, with their registered meanings. -/
noncomputable def listRule42_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

/-- `rule40` over ℂ, off the branch cuts, where the inner functions are differentiable and not constant. -/
def rule40_nonconstant : CRule := {rule40 with
  id := rule40.id ++ "_nonconstant"
  conditions := rule40.conditions ++ onFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "v" (.args [.var "x"])), (.app2 .add (.fn "u" (.args [.var "x"])) (.pow (.app2 .mul (.fn "v" (.args [.var "x"])) (.fn "w" (.args [.var "x"]))) (.int (-1))))),
      ((.fn "w" (.args [.var "x"])), (.app2 .add (.fn "u" (.args [.var "x"])) (.pow (.app2 .mul (.fn "v" (.args [.var "x"])) (.fn "w" (.args [.var "x"]))) (.int (-1)))))]
  offCutComplex := [(.fn "v" (.args [.var "x"])), (.fn "w" (.args [.var "x"]))]}

/-- The heads `rule40_nonconstant` uses, with their registered meanings. -/
noncomputable def rule40_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

/-- `listRule43` over ℂ, off the branch cuts, where the inner functions are differentiable and not constant. -/
def listRule43_nonconstant : CRule := {listRule43 with
  id := listRule43.id ++ "_nonconstant"
  conditions := listRule43.conditions ++ onFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "v" (.args [.var "x"])), (.app2 .add (.fn "u" (.args [.var "x"])) (.pow (.app2 .mul (.fn "v" (.args [.var "x"])) (.fn "w" (.args [.var "x"]))) (.int (-1))))),
      ((.fn "w" (.args [.var "x"])), (.app2 .add (.fn "u" (.args [.var "x"])) (.pow (.app2 .mul (.fn "v" (.args [.var "x"])) (.fn "w" (.args [.var "x"]))) (.int (-1)))))]
  offCutComplex := [(.fn "v" (.args [.var "x"])), (.fn "w" (.args [.var "x"]))]}

/-- The heads `listRule43_nonconstant` uses, with their registered meanings. -/
noncomputable def listRule43_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

/-- `rule6` over ℂ, off the branch cut, where `P/Q` is not constant. -/
def rule6_nonconstant : CRule := {rule6 with
  id := rule6.id ++ "_nonconstant"
  conditions := rule6.conditions ++ (.ne (.var "p") (.int 0) :: onFunctions [Heads.nonconstantSymbol]
    [((.app2 .mul (.fn "P" (.args [.var "x"])) (.pow (.fn "Q" (.args [.var "x"])) (.int (-1)))),
      (.pow (.app2 .mul (.fn "P" (.args [.var "x"])) (.pow (.fn "Q" (.args [.var "x"])) (.int (-1)))) (.int (-1))))])
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [.var "x"])) (.pow (.fn "Q" (.args [.var "x"])) (.int (-1)))) (.var "p")))]}

/-- The heads `rule6_nonconstant` uses, with their registered meanings. -/
noncomputable def rule6_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.derivative,
    OSR.Heads.nonconstant]

/-- `rule7` over ℂ, off the branch cuts, where `P/Q` is not constant. -/
def rule7_nonconstant : CRule := {rule7 with
  id := rule7.id ++ "_nonconstant"
  conditions := rule7.conditions ++ (.ne (.var "p") (.int 0) :: onFunctions [Heads.nonconstantSymbol]
    [((.app2 .mul (.fn "P" (.args [.var "x"])) (.pow (.fn "Q" (.args [.var "x"])) (.int (-1)))),
      (.pow (.app2 .mul (.fn "P" (.args [.var "x"])) (.pow (.fn "Q" (.args [.var "x"])) (.int (-1)))) (.int (-1))))])
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [.var "x"])) (.pow (.fn "Q" (.args [.var "x"])) (.int (-1)))) (.var "p"))), (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))]}

/-- The heads `rule7_nonconstant` uses, with their registered meanings. -/
noncomputable def rule7_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.derivative,
    OSR.Heads.nonconstant]

/-- `rule8` over ℂ, off the branch cut, where `P/Q` is not constant. -/
def rule8_nonconstant : CRule := {rule8 with
  id := rule8.id ++ "_nonconstant"
  conditions := rule8.conditions ++ (.ne (.var "p") (.int 0) :: onFunctions [Heads.nonconstantSymbol]
    [((.app2 .mul (.fn "P" (.args [.var "x"])) (.pow (.fn "Q" (.args [.var "x"])) (.int (-1)))),
      (.pow (.app2 .mul (.fn "P" (.args [.var "x"])) (.pow (.fn "Q" (.args [.var "x"])) (.int (-1)))) (.int (-1))))])
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [.var "x"])) (.pow (.fn "Q" (.args [.var "x"])) (.int (-1)))) (.var "p")))]}

/-- The heads `rule8_nonconstant` uses, with their registered meanings. -/
noncomputable def rule8_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.derivative,
    OSR.Heads.nonconstant]

/-- `rule9` over ℂ, off the branch cut, where `P/Q` is not constant. -/
def rule9_nonconstant : CRule := {rule9 with
  id := rule9.id ++ "_nonconstant"
  conditions := rule9.conditions ++ (.ne (.var "n") (.int 0) :: onFunctions [Heads.nonconstantSymbol]
    [((.app2 .mul (.fn "P" (.args [.var "x"])) (.pow (.fn "Q" (.args [.var "x"])) (.int (-1)))),
      (.pow (.app2 .mul (.fn "P" (.args [.var "x"])) (.pow (.fn "Q" (.args [.var "x"])) (.int (-1)))) (.int (-1))))])
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .mul (.fn "P" (.args [.var "x"])) (.pow (.fn "Q" (.args [.var "x"])) (.int (-1)))) (.var "n")))]}

/-- The heads `rule9_nonconstant` uses, with their registered meanings. -/
noncomputable def rule9_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.derivative,
    OSR.Heads.nonconstant]

/-- `rule44` over ℝ, where `v` is positive. -/
def rule44_positive : CRule := {rule44 with
  id := rule44.id ++ "_positive"
  conditions := [.pred ⟨"osr1", "above"⟩ "x" (.args [(.fn "v" (.args [.var "x"])), .int 0]) (.args [])]}

/-- The heads `rule44_positive` uses, with their registered meanings. -/
noncomputable def rule44_positive.heads : List OSR.HeadSem := [OSR.Heads.gamma, OSR.Heads.logGamma,
    OSR.Heads.above]

/-- `rule10` over ℂ, off the branch cut, where `Px` is not constant. -/
def rule10_nonconstant : CRule := {rule10 with
  id := rule10.id ++ "_nonconstant"
  conditions := [.ne (.var "n") (.int 0), .or (.ne (.var "Px1") (.int 0)) (.ne (.var "Px2") (.int 0))]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.app2 .add (.var "Px0") (.app2 .mul (.var "Px1") (.var "x"))) (.app2 .mul (.var "Px2") (.pow (.var "x") (.int 2)))) (.var "n")))]}

/-- The heads `rule10_nonconstant` uses, with their registered meanings. -/
noncomputable def rule10_nonconstant.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S3_5
