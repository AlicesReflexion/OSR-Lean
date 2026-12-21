module

public import OSR.Calculus
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.Lp41ShiftedPower
public import OSR.Interp
public import OSR.Rubi.C1.S1_1_2_7.Stated
public import OSR.Rubi.C1.S1_1_2_9.Stated
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S1_1_2_7.rule10 _root_.OSR.Rubi.S1_1_2_9.rule6 _root_.OSR.Rubi.S1_1_2_9.rule26
  _root_.OSR.Rubi.S1_1_2_9.rule29
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- An even quadratic base `a + c v^2`. -/
theorem section1_1_2_Linear_hasDerivAt_even {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    {a c t p : 𝕜} (h : P.powDefined (a + c * t ^ 2) p) :
    HasDerivAt (fun v => P.pow (a + c * v ^ 2) p)
      (p * P.pow (a + c * t ^ 2) p * (c * (2 * t)) / (a + c * t ^ 2)) t := by
  refine K.hasDerivAt_comp' (f := fun v => a + c * v ^ 2) h ?_
  simpa using ((hasDerivAt_pow 2 t).const_mul c).const_add a

end

end OSR.Toolkit
