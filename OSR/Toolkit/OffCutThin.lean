module

public import OSR.HeadSemantics

@[expose] public section

/-! # Exclusions over ℝ that contain no interval

`CRule.HoldsFX` over ℝ asks only that some interval is left (`CutCovers`), because a branch cut is an
interval there.  Some rules leave out less.  For `arcsin(u)` with a differentiable `u` that is constant
near no point, the points left out are those with `u = 1` or `u = -1`, and they contain no interval.
They need not be isolated: `u = 1 - x^4 sin(1/x)^2` takes the value `1` at points that accumulate at `0`.
So `CRule.excluded` cannot leave them out.  `CRule.OffCutThinReal` says over ℝ what `CRule.HoldsFX` says
over ℂ, where such a rule counts as proved.

The exporter looks for the theorem `<rule>_offCutThin_real` (`OSRExport/Discovery.lean`) and then writes
the exclusion as `osr1#off_cut_real_thin` instead of `osr1#off_cut_real`. -/

namespace OSR.Calculus

open OSR.FractionalPower Filter Topology

/-- Over ℝ the points that `CRule.offCutReal` leaves out contain no interval: near every point where
the integrand is defined there are covered points as close as one likes. -/
def CRule.OffCutThinReal (hs : List HeadSem) (r : CRule) : Prop :=
  ∀ E : Ext ℝ, E.Admits HeadSem.real hs → CutThin (Interp.real.withExt E) (PowerExt.realWith E)
    r.x r.conditions r.body r.offCutReal

/-- What contains no interval leaves an interval. -/
theorem CutThin.covers {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    {x : String} {cs : List Cond} {F : Expr} {es : List Expr} (h : CutThin I P x cs F es) :
    CutCovers I P x cs F es :=
  fun env hc ⟨t, ht⟩ => (h env hc t ht).exists

end OSR.Calculus
