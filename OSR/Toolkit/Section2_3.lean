module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import OSR.Calculus
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.Lp47AlgebraWeighted
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rubi.C2.S2_3.Stated
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S2_3.rule36 _root_.OSR.Rubi.S2_3.rule37
  _root_.OSR.Rubi.S2_3.rule12_listRule11
  _root_.OSR.Rubi.S2_3.rule27_listRule23 _root_.OSR.Rubi.S2_3.rule28_listRule24 _root_.OSR.Rubi.S2_3.rule30
  _root_.OSR.Rubi.S2_3.rule39 _root_.OSR.Rubi.S2_3.rule41 _root_.OSR.Rubi.S2_3.rule65
  _root_.OSR.Rubi.S2_3.rule83
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The derivative of `F^(g v)`. -/
theorem hasDerivAt_expo {I : Interp 𝕜} {P : PowerExt I} {F L g' t : 𝕜} {g : 𝕜 → 𝕜}
    (h : ∀ p, P.powDefined F p ∧ HasDerivAt (fun q => P.pow F q) (P.pow F p * L) p)
    (hg : HasDerivAt g g' t) : HasDerivAt (fun v => P.pow F (g v)) (P.pow F (g t) * L * g') t :=
  (h (g t)).2.comp t hg

/-- A linear function. -/
theorem hasDerivAt_linear (a b t : 𝕜) : HasDerivAt (fun v => a + b * v) b t :=
  (((hasDerivAt_id' t).const_mul b).const_add a).congr_deriv (mul_one b)

theorem hasDerivAt_square (c d t : 𝕜) :
    HasDerivAt (fun v => (c + d * v) ^ 2) (2 * (c + d * t) * d) t :=
  ((hasDerivAt_linear c d t).pow 2).congr_deriv (by norm_num)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S2_3.rule36 _root_.OSR.Rubi.S2_3.rule37
  _root_.OSR.Rubi.S2_3.rule12_listRule11
  _root_.OSR.Rubi.S2_3.rule27_listRule23 _root_.OSR.Rubi.S2_3.rule28_listRule24 _root_.OSR.Rubi.S2_3.rule30
  _root_.OSR.Rubi.S2_3.rule39 _root_.OSR.Rubi.S2_3.rule41 _root_.OSR.Rubi.S2_3.rule65
  _root_.OSR.Rubi.S2_3.rule83
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- `a + b v + c v^2` is not constant near a point unless `c = 0`. -/
theorem quadratic_rigid {a b c t s : 𝕜}
    (h : ∀ᶠ v in 𝓝 t, a + b * v + c * v ^ 2 = s) : c = 0 := by
  have h1 : ∀ᶠ v in 𝓝 t, b + 2 * c * v = 0 := h.eventually_nhds.mono fun v hv =>
    ((((hasDerivAt_linear a b v).add ((hasDerivAt_pow 2 v).const_mul c)).congr_deriv
      (by norm_num; ring)).unique ((hasDerivAt_const v s).congr_of_eventuallyEq hv))
  have h2 := (hasDerivAt_linear b (2 * c) t).unique ((hasDerivAt_const t 0).congr_of_eventuallyEq
    h1)
  simpa using h2

end

end OSR.Toolkit
