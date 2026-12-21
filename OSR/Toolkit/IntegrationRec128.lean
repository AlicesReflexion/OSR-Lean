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

theorem integrationRec128_ti0 (I : Interp 𝕜) : I.toInt? (0 : 𝕜) = some (0) :=
  (I.toInt?_eq _ _).2 (by simp)

theorem integrationRec128_ti1 (I : Interp 𝕜) : I.toInt? (1 : 𝕜) = some (1) :=
  (I.toInt?_eq _ _).2 (by simp)

theorem integrationRec128_ti2 (I : Interp 𝕜) : I.toInt? (2 : 𝕜) = some (2) :=
  (I.toInt?_eq _ _).2 (by simp)

theorem integrationRec128_ti3 (I : Interp 𝕜) : I.toInt? (3 : 𝕜) = some (3) :=
  (I.toInt?_eq _ _).2 (by simp)

theorem integrationRec128_ti4 (I : Interp 𝕜) : I.toInt? (4 : 𝕜) = some (4) :=
  (I.toInt?_eq _ _).2 (by simp)

theorem integrationRec128_tim1 (I : Interp 𝕜) : I.toInt? (-1 : 𝕜) = some (-1) :=
  (I.toInt?_eq _ _).2 (by simp)

theorem integrationRec128_tim2 (I : Interp 𝕜) : I.toInt? (-2 : 𝕜) = some (-2) :=
  (I.toInt?_eq _ _).2 (by simp)

theorem integrationRec128_tim3 (I : Interp 𝕜) : I.toInt? (-3 : 𝕜) = some (-3) :=
  (I.toInt?_eq _ _).2 (by simp)

theorem integrationRec128_tim4 (I : Interp 𝕜) : I.toInt? (-4 : 𝕜) = some (-4) :=
  (I.toInt?_eq _ _).2 (by simp)

end

end OSR.Toolkit
