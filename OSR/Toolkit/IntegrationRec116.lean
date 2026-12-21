module

public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Helpers.integrationRec116_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec116_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem integrationRec116_toInt?_neg_one (I : Interp 𝕜) : I.toInt? (-1 : 𝕜) = some (-1) :=
  (I.toInt?_eq _ _).2 (by simp)

theorem integrationRec116_toInt?_two (I : Interp 𝕜) : I.toInt? (2 : 𝕜) = some 2 :=
  (I.toInt?_eq _ _).2 (by simp)

theorem toInt?_three (I : Interp 𝕜) : I.toInt? (3 : 𝕜) = some 3 :=
  (I.toInt?_eq _ _).2 (by simp)

theorem zpow_two_mul (A : 𝕜) (q : ℤ) : A ^ (2 * q) = (A ^ 2) ^ q := by
  rw [zpow_mul]; norm_cast

theorem zpow_three_mul (A : 𝕜) (q : ℤ) : A ^ (3 * q) = (A ^ 3) ^ q := by
  rw [zpow_mul]; norm_cast

end

end OSR.Toolkit
