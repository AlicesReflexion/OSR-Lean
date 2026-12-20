module

public import OSR.FractionalPower.Semantics

@[expose] public section

/-!
# Rules whose result is the residual integral of their integrand

RUBI's last rule for a form is often `Int[u, x] → Unintegrable[u, x]`: no rule
applies, and the integral is left as it is.  Stated in OSR, such a rule has the
result `h`, a hole for `int(λx. F)(x)`, where `F` is the integrand itself.  It
holds in every interpretation and under any conditions, since every
antiderivative of `F` is an antiderivative of `F`; the lemmas here prove it
once, for v1 (`CRule.Holds`) and for the extension `fractional_powers/1`
(`CRule.HoldsF`), over ℝ and over ℂ.
-/

namespace OSR.Rubi.Residual

open OSR OSR.Calculus OSR.FractionalPower

section Generic

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

omit [NontriviallyNormedField 𝕜] in
theorem recEnv_self (env : String → 𝕜) (Φ : String → 𝕜 → 𝕜) {x h : String} (hx : h ≠ x)
    (v : 𝕜) : recEnv env [h] Φ x v h = Φ h v := by
  simp [recEnv, Function.update_of_ne hx]

/-- `int(λx. F) = λx. int(λx. F)(x)`, in v1. -/
theorem antiderivRecHolds_self (I : Interp 𝕜) {x h : String} (hx : h ≠ x) (cs : List Cond)
    (F : Expr) : AntiderivRecHolds I x cs F (.var h) [(h, F)] := by
  intro env _ t hF
  refine ⟨by simpa using hF, fun Φ hΦ => ⟨Filter.Eventually.of_forall fun _ => trivial, ?_⟩⟩
  have hd := hΦ (h, F) (by simp)
  simp only [List.map_cons, List.map_nil, eval, recEnv_self env Φ hx]
  exact hd

/-- `int(λx. F) = λx. int(λx. F)(x)`, in the extension. -/
theorem antiderivRecHoldsF_self (I : Interp 𝕜) (P : PowerExt I) {x h : String} (hx : h ≠ x)
    (cs : List Cond) (F : Expr) : AntiderivRecHoldsF I P x cs F (.var h) [(h, F)] := by
  intro env _ t hF
  refine ⟨by simpa using hF, fun Φ hΦ => ⟨Filter.Eventually.of_forall fun _ => trivial, ?_⟩⟩
  have hd := hΦ (h, F) (by simp)
  simp only [List.map_cons, List.map_nil, evalF, recEnv_self env Φ hx]
  exact hd

end Generic

/-- A rule whose result is the hole `h` of the single residual integral of its own
integrand. -/
structure SelfResidual (r : CRule) (h : String) : Prop where
  shape : r.shape = .antiderivRec
  result : r.result = .var h
  integrals : r.integrals = [(h, r.body)]
  fresh : h ≠ r.x

theorem SelfResidual.real {r : CRule} {h : String} (s : SelfResidual r h) : r.Holds .real := by
  simp only [CRule.Holds, s.shape, s.result, s.integrals]
  exact antiderivRecHolds_self _ s.fresh _ _

theorem SelfResidual.complex {r : CRule} {h : String} (s : SelfResidual r h) :
    r.Holds .complex := by
  simp only [CRule.Holds, s.shape, s.result, s.integrals]
  exact antiderivRecHolds_self _ s.fresh _ _

theorem SelfResidual.realF {r : CRule} {h : String} (s : SelfResidual r h) : r.HoldsF .real := by
  simp only [CRule.HoldsF, s.shape, s.result, s.integrals]
  exact antiderivRecHoldsF_self _ _ s.fresh _ _

theorem SelfResidual.complexF {r : CRule} {h : String} (s : SelfResidual r h) :
    r.HoldsF .complex := by
  simp only [CRule.HoldsF, s.shape, s.result, s.integrals]
  exact antiderivRecHoldsF_self _ _ s.fresh _ _

end OSR.Rubi.Residual
