module

public import OSR.Rule
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! Source records of the rules that the proof modules state themselves. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open OSR Filter Topology

def Helpers.integrationRec37_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec37_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec37_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec37_repo, locator := legacy, revision := some Helpers.integrationRec37_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec38_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec38_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec39_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec39_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec40_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec40_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec41_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec41_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec42_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec42_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec42_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec42_repo, locator := legacy, revision := some Helpers.integrationRec42_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec43_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec43_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec44_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec44_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec45_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec45_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec46_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec46_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec47_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec47_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec48_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec48_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec100_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec100_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec101_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec101_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec101_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec101_repo, locator := legacy, revision := some Helpers.integrationRec101_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec102_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec102_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec103_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec103_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec104_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec104_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec105_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec105_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec106_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec106_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec107_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec107_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec108_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec108_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec109_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec109_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec110_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec110_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec111_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec111_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec112_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec112_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec113_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec113_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec114_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec114_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec115_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec115_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec116_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec116_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec117_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec117_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec92_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec92_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec93_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec93_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec94_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec94_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec95_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec95_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec95_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec95_repo, locator := legacy, revision := some Helpers.integrationRec95_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec96_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec96_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec97_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec97_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec98_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec98_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec99_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec99_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def lp53RefR1_repo : String := "OpenSymbolicRules/Integration"

def lp53RefR1_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def lp53RefR2_repo : String := "OpenSymbolicRules/Integration"

def lp53RefR2_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def lp53RefR3_repo : String := "OpenSymbolicRules/Integration"

def lp53RefR3_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def lp53RefR5_repo : String := "OpenSymbolicRules/Integration"

def lp53RefR5_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def lp53RefR6_repo : String := "OpenSymbolicRules/Integration"

def lp53RefR6_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def lp53RefR7_repo : String := "OpenSymbolicRules/Integration"

def lp53RefR7_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def lp53RefR8_repo : String := "OpenSymbolicRules/Integration"

def lp53RefR8_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

end

end OSR.Toolkit
