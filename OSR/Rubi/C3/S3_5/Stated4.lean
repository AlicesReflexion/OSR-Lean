module

public import OSR.HeadSemantics
public import OSR.Heads.Gamma
public import OSR.Heads.LogGamma
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 3.5 Miscellaneous logarithms: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S3_5

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 3.5 #31 -/
def rule44 : CRule where
  id := "integration.rubi_3_5_r31"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .ln (.head ⟨"hypergeo0", "gamma"⟩ (.args [(.fn "v" (.args [(.var "x")]))]))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.app1 .ln (.head ⟨"hypergeo0", "gamma"⟩ (.args [(.fn "v" (.args [(.var "x")]))]))) (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "LogGamma"⟩ (.args [(.fn "v" (.args [(.var "x")]))])))) (.var "I1")) (.var "I2"))
  integrals := [("I1", (.fn "u" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.head ⟨"rubi1", "LogGamma"⟩ (.args [(.fn "v" (.args [(.var "x")]))]))))]
  priority := 203761
  description := "RUBI 3.5 #31"
  provenance := migrated "rubi:3 Logarithms/3.5 Miscellaneous logarithms:31" "3 Logarithms/3.5 Miscellaneous logarithms.m#31"

/-- The heads `rule44` uses, with their registered meanings. -/
noncomputable def rule44.heads : List OSR.HeadSem := [OSR.Heads.gamma, OSR.Heads.logGamma]

end

end OSR.Rubi.S3_5
