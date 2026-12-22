module

public import OSR.Toolkit.ExcludedPoints

meta import OSR.HeadSemantics

@[expose] public section

/-!
# Excluded points: a worked rule and must-fail tests

`∫ u dx = ∫ u²/u dx` with `u = c + d x`: the residual integrand has no value where `u = 0`.

1. With no excluded points the statement is the ordinary one, by definition.
2. The rule is false as it stands: at `u = 0` its residual integrand is not defined.
3. With `excluded := [c + d x]` and the condition `d ≠ 0` it is proved over ℝ and ℂ.
4. Must fail: a result that is wrong away from the excluded point is refuted.
5. Must fail: an exclusion that can hide everything is refuted, whether by a parameter
   (`c + d x` without `d ≠ 0`), or outright (`x - x`).
6. Must fail: well-formedness refuses an exclusion without the bound variable, with an unknown
   variable, or in a derivative rule; and a rule with excluded points is not v1, so the exporter
   refuses its v1 statement, which ignores them.
-/

namespace OSRTest.ExcludedPoints

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

abbrev x : Expr := .var "x"
/-- `c + d x`. -/
abbrev u : Expr := .app2 .add (.var "c") (.app2 .mul (.var "d") x)
/-- `u²/u`. -/
abbrev H : Expr := .app2 .div (.app2 .mul u u) u

/-- `∫ body dx = result`, with `I1 = ∫ H dx`. -/
@[simp] def rule (result : Expr) (cs : List Cond) (es : List Expr) : CRule where
  id := "excluded-points-test"
  shape := .antiderivRec
  x := "x"
  body := u
  result := result
  conditions := cs
  integrals := [("I1", H)]
  independent := ["c", "d"]
  excluded := es
  priority := 0
  description := "excluded points test"
  provenance := Helpers.migrated "excluded-points-test"

abbrev dNe : Cond := .ne (.var "d") (.int 0)

/-! ## 1. No excluded points -/

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

example (I : Interp 𝕜) (P : PowerExt I) (G : Expr) (cs : List Cond) :
    (rule G cs []).HoldsShapeF I P = AntiderivRecHoldsF I P "x" cs u G [("I1", H)] := rfl

example (I : Interp 𝕜) (G : Expr) (cs : List Cond) :
    (rule G cs []).HoldsShape I = AntiderivRecHolds I "x" cs u G [("I1", H)] := rfl

/-! ## 2 and 3. The exclusion is needed and enough -/

/-- `d = 1`, the other variables `0`. -/
def env1 : String → 𝕜 := fun n => if n = "d" then 1 else 0

theorem without_refuted (I : Interp 𝕜) (P : PowerExt I) :
    ¬ (rule (.var "I1") [dNe] []).HoldsShapeF I P := by
  intro h
  have h1 := ((h env1 (by simp [CondF, DefinedF, evalF, env1]) 0
    (.of_forall fun v => by simp [DefinedF])).1 ("I1", H) (by simp)).self_of_nhds
  simp [DefinedF, evalF, env1] at h1

theorem isolated (I : Interp 𝕜) (P : PowerExt I) (F : Expr) :
    ExcludedIsolatedF I P "x" [dNe] F [u] := by
  intro env hc t _ e he
  obtain rfl := List.mem_singleton.1 he
  have hd : env "d" ≠ 0 := by simpa [CondF, DefinedF, evalF] using hc dNe (by simp)
  simpa [DefinedF, evalF] using eventually_ne_zero_linear (env "c") hd t

theorem with_holds (I : Interp 𝕜) (P : PowerExt I) :
    (rule (.var "I1") [dNe] [u]).HoldsShapeF I P := by
  refine ⟨isolated I P u, antiderivRecHoldsF_away.2 fun env _ t hF => ⟨fun i hi => ?_, ?_⟩⟩
  · obtain rfl := List.mem_singleton.1 hi
    exact hF.mono fun v hv => ⟨⟨hv.1, hv.1⟩, hv.2 u (by simp)⟩
  · intro Φ hΦ
    refine ⟨.of_forall fun v => trivial, ?_⟩
    have hu : evalF I P (Function.update env "x" t) u ≠ 0 :=
      (hF.self_of_nhds.2 u (by simp)).2
    have hv : evalF I P (Function.update env "x" t) H =
        evalF I P (Function.update env "x" t) u := mul_div_cancel_right₀ _ hu
    have h := hΦ ("I1", H) (by simp)
    rw [show (rule (.var "I1") [dNe] [u]).x = "x" from rfl, hv] at h
    exact h.congr_of_eventuallyEq (.of_forall fun v => by simp [evalF, recEnv])

theorem with_real : (rule (.var "I1") [dNe] [u]).HoldsFX [] .real :=
  ⟨by simp [Supported], fun _ _ => with_holds _ _⟩

theorem with_complex : (rule (.var "I1") [dNe] [u]).HoldsFX [] .complex :=
  ⟨by simp [Supported], fun _ _ => with_holds _ _⟩

/-! ## 4. Must fail: wrong away from the excluded point -/

theorem wrong_refuted :
    ¬ (rule (.app2 .mul (.int 2) (.var "I1")) [dNe] [u]).HoldsFX [] .real := by
  rintro ⟨-, h⟩
  have h := antiderivRecHoldsF_away.1 (h Ext.none (by simp [Ext.Admits])).2
  have hne : ∀ᶠ v : ℝ in 𝓝 1, v ≠ 0 := eventually_ne_nhds one_ne_zero
  have h1 := (h env1 (by simp [rule, CondF, DefinedF, evalF, env1]) (1 : ℝ)
    (hne.mono fun v hv => by simpa [rule, DefinedF, evalF, env1] using hv)).2
    (fun _ v => v) (by
      intro i hi
      obtain rfl := List.mem_singleton.1 hi
      simpa [rule, evalF, env1] using hasDerivAt_id' (1 : ℝ))
  have h2 : HasDerivAt (fun v : ℝ => 2 * v) 1 1 := by
    simpa [rule, evalF, recEnv, env1] using h1.2
  have := h2.unique (by simpa using (hasDerivAt_id' (1 : ℝ)).const_mul 2)
  norm_num at this

/-! ## 5. Must fail: an exclusion that hides a region -/

/-- Without `d ≠ 0`, `c = d = 0` would exclude every point. -/
theorem interior_refuted (I : Interp 𝕜) (P : PowerExt I) (G : Expr) :
    ¬ (rule G [] [u]).HoldsShapeF I P := by
  rintro ⟨h, -⟩
  obtain ⟨v, hv⟩ := (h (fun _ => 0) (by simp [rule]) 0
    (.of_forall fun v => by simp [rule, DefinedF]) u (by simp)).exists
  simp [rule, evalF] at hv

/-- Excluding everything proves nothing, whatever the result. -/
theorem everything_refuted (I : Interp 𝕜) (P : PowerExt I) (G : Expr) (cs : List Cond)
    (env : String → 𝕜) (hc : ∀ c ∈ cs, CondF I P env c) :
    ¬ (rule G cs [.app2 .sub x x]).HoldsShapeF I P := by
  rintro ⟨h, -⟩
  obtain ⟨v, hv⟩ := (h env hc 0
    (.of_forall fun v => by simp [rule, DefinedF]) (.app2 .sub x x) (by simp)).exists
  simp [evalF] at hv

/-! ## 6. Must fail: well-formedness -/

#guard (rule (.var "I1") [dNe] [u]).excludedOk
#guard (rule (.var "I1") [dNe] []).excludedOk
#guard !(rule (.var "I1") [dNe] [.var "c"]).excludedOk
#guard !(rule (.var "I1") [dNe] [.app2 .add (.var "q") x]).excludedOk
#guard !{ rule (.var "I1") [dNe] [u] with shape := .deriv }.excludedOk
#guard (rule (.var "I1") [dNe] []).isV1
#guard !(rule (.var "I1") [dNe] [u]).isV1

end OSRTest.ExcludedPoints
