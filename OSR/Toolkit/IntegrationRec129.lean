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
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem integrationRec129_ti0 (I : Interp ℝ) : I.toInt? (0 : ℝ) = some (0) :=
  (I.toInt?_eq _ _).2 (by simp)

theorem integrationRec129_ti1 (I : Interp ℝ) : I.toInt? (1 : ℝ) = some (1) :=
  (I.toInt?_eq _ _).2 (by simp)

theorem integrationRec129_ti2 (I : Interp ℝ) : I.toInt? (2 : ℝ) = some (2) :=
  (I.toInt?_eq _ _).2 (by simp)

theorem integrationRec129_ti3 (I : Interp ℝ) : I.toInt? (3 : ℝ) = some (3) :=
  (I.toInt?_eq _ _).2 (by simp)

theorem integrationRec129_ti4 (I : Interp ℝ) : I.toInt? (4 : ℝ) = some (4) :=
  (I.toInt?_eq _ _).2 (by simp)

theorem integrationRec129_tim1 (I : Interp ℝ) : I.toInt? (-1 : ℝ) = some (-1) :=
  (I.toInt?_eq _ _).2 (by simp)

theorem integrationRec129_tim2 (I : Interp ℝ) : I.toInt? (-2 : ℝ) = some (-2) :=
  (I.toInt?_eq _ _).2 (by simp)

theorem integrationRec129_tim3 (I : Interp ℝ) : I.toInt? (-3 : ℝ) = some (-3) :=
  (I.toInt?_eq _ _).2 (by simp)

theorem integrationRec129_tim4 (I : Interp ℝ) : I.toInt? (-4 : ℝ) = some (-4) :=
  (I.toInt?_eq _ _).2 (by simp)

end

end OSR.Toolkit
