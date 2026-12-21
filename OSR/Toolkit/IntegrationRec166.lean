module

public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Statements.IntegrationRec166

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 3.5 #2 -/
def rubi35r2 : CRule where
  id := "integration.rubi_3_5_r2"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:2"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app1 .ln (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app1 .ln (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "p"))))))) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "p")) (.app1 .ln (.var "x"))))
  independent := ["a", "b", "c", "d", "n", "p"]
  priority := 11957
  description := "RUBI 3.5 #2"
  provenance := Statements.Helpers.integrationRec166_migrated "rubi:3 Logarithms/3.5 Miscellaneous logarithms:2" "3 Logarithms/3.5 Miscellaneous logarithms.m#2"

end

end OSR.Toolkit
