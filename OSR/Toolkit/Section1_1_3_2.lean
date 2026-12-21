module

public import OSR.Calculus
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ScaleReduction
public import OSR.Toolkit.ScaleSplit
public import OSR.Toolkit.Statements.LogSquare

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.rubi1132r83Lower
  _root_.OSR.Toolkit.scaleReduction_product _root_.OSR.Toolkit.reduced _root_.OSR.Toolkit.leading
  _root_.OSR.Toolkit.scaleReduction_coeff _root_.OSR.Toolkit.weight _root_.OSR.Toolkit.scaleSplit_shifted _root_.OSR.Toolkit.Statements.halfLog
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem hasDerivAt_scaled {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    {a b c n p t : 𝕜} (hn : P.powDefined (c * t) n)
    (hp : P.powDefined (a + b * P.pow (c * t) n) p) :
    HasDerivAt (fun v => P.pow (a + b * P.pow (c * v) n) p) (p * P.pow (a + b * P.pow (c * t) n) p *
      (b * (n * c * P.pow (c * t) n / (c * t))) / (a + b * P.pow (c * t) n)) t :=
  K.hasDerivAt_comp' (f := fun v => a + b * P.pow (c * v) n) hp
    (((K.hasDerivAt_scale hn).const_mul b).const_add a)

end

end OSR.Toolkit
