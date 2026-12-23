module

public import OSR.Toolkit.BranchCuts

meta import OSR.HeadSemantics
meta import OSR.Decide

@[expose] public section

/-!
# Branch cuts: a worked rule and must-fail tests

`∫ x⁻¹ dx = ln(x)`: the integrand has a value for `x < 0`.  There `ln(x)` has no value over ℝ, and
over ℂ no derivative on its branch cut.

1. With no branch cut the statement is the ordinary one, by definition.
2. The rule is false over ℝ as it stands.
3. With `offCutReal := [x]` and `offCutComplex := [x]` it is proved over ℝ and over ℂ.
4. Must fail: a result that is wrong off the cut is refuted.
5. Must fail: an exclusion that covers everything, in either domain.
6. Must fail: over ℂ an exclusion that covers an open region, whether for one choice of the
   parameters (`c + d x` without `d ≠ 0`), or for part of the plane (`|x| - 1`).
7. Must fail: well-formedness refuses a branch cut without the bound variable, with an unknown
   variable, or in a derivative rule; and a rule with branch cuts is not v1.
8. `Cond.defined a` says that `a` has a value, and is not `true`: it fails for `1/0`, and it is
   exported with a symbol of its own.
-/

namespace OSRTest.BranchCuts

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

abbrev x : Expr := .var "x"
/-- `c + d x`. -/
abbrev u : Expr := .app2 .add (.var "c") (.app2 .mul (.var "d") x)
/-- `1/x`. -/
abbrev F : Expr := .app2 .div (.int 1) x

/-- `∫ 1/x dx = result`. -/
@[simp] def rule (result : Expr) (cs : List Cond) (es : List Expr) : CRule where
  id := "branch-cuts-test"
  shape := .antideriv
  x := "x"
  body := F
  result := result
  conditions := cs
  independent := ["c", "d"]
  offCutReal := es
  offCutComplex := es
  priority := 0
  description := "branch cuts test"
  provenance := Helpers.migrated "branch-cuts-test"

/-! ## 1. No branch cut -/

example (E : Ext ℝ) (G : Expr) (cs : List Cond) :
    (rule G cs []).HoldsOffCutF (Interp.real.withExt E) (PowerExt.realWith E)
      (CutCovers _ (PowerExt.realWith E)) (rule G cs []).offCutReal =
    AntiderivHoldsUnderF (Interp.real.withExt E) (PowerExt.realWith E) "x" cs F G := rfl

/-! ## 2 and 3. The exclusion is needed and enough -/

theorem without_refuted : ¬ (rule (.app1 .ln x) [] []).HoldsFX [] .real := by
  rintro ⟨-, h⟩
  have h1 := ((h Ext.none (by simp [Ext.Admits])) (fun _ => 0) (by simp [rule]) (-1 : ℝ)
    ((eventually_ne_nhds (by norm_num)).mono fun v (hv : v ≠ 0) => by
      simpa [rule, DefinedF, evalF] using hv)).1.self_of_nhds
  have h2 : (0 : ℝ) < -1 := by simpa [rule, DefinedF, evalF, Interp.withExt, Interp.real] using h1
  norm_num at h2

theorem with_real : (rule (.app1 .ln x) [] [x]).HoldsFX [] .real := by
  refine ⟨by simp [Supported], fun E _ => ⟨fun env _ _ => ⟨1, ?_⟩, fun env _ t ht => ?_⟩⟩
  · filter_upwards [lt_mem_nhds (zero_lt_one (α := ℝ))] with v hv
    exact (definedF_cutAway_real _ _).2 ⟨by simpa [DefinedF, evalF] using hv.ne',
      by simpa [DefinedF, evalF] using hv⟩
  · have hp : ∀ᶠ v in 𝓝 t, 0 < v := ht.mono fun v hv => by
      simpa [DefinedF, evalF, CRule.offCut] using ((definedF_cutAway_real _ _).1 hv).2 x (by simp)
    refine ⟨hp.mono fun v hv => ⟨trivial, by
      simpa [evalF, CRule.offCut, Interp.withExt, Interp.real] using hv⟩, ?_⟩
    simp only [CRule.offCut, evalF_cutAway]
    simpa [evalF, Interp.withExt, Interp.real] using Real.hasDerivAt_log hp.self_of_nhds.ne'

theorem with_complex : (rule (.app1 .ln x) [] [x]).HoldsFX [] .complex := by
  refine ⟨by simp [Supported], fun E _ => ⟨cutThin_of_varies fun env _ t _ e he => ?_,
    fun env _ t ht => ?_⟩⟩
  · obtain rfl := List.mem_singleton.1 he
    exact ⟨.of_forall fun v => trivial, (Varies.var t).congr fun v => by simp [evalF]⟩
  · have hp : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := ht.mono fun v hv => by
      simpa [DefinedF, evalF, CRule.offCut] using ((definedF_cutAway_complex _ _).1 hv).2 x (by simp)
    refine ⟨hp.mono fun v hv => ⟨trivial, by
      simpa [evalF, CRule.offCut, Interp.withExt, Interp.complex] using
        Complex.slitPlane_ne_zero hv⟩, ?_⟩
    simp only [CRule.offCut, evalF_cutAway]
    simpa [evalF, Interp.withExt, Interp.complex] using Complex.hasDerivAt_log hp.self_of_nhds

/-! ## 4. Must fail: wrong off the cut -/

theorem wrong_refuted :
    ¬ (rule (.app2 .mul (.int 2) (.app1 .ln x)) [] [x]).HoldsFX [] .real := by
  rintro ⟨-, h⟩
  have h1 := ((h Ext.none (by simp [Ext.Admits])).2 (fun _ => 0) (by simp [rule, CRule.offCut])
    (1 : ℝ) (by
      filter_upwards [lt_mem_nhds (zero_lt_one (α := ℝ))] with v hv
      exact (definedF_cutAway_real _ _).2 ⟨by
          simpa [DefinedF, evalF, CRule.offCut] using hv.ne',
        by simpa [DefinedF, evalF, CRule.offCut] using hv⟩)).2
  simp only [CRule.offCut, evalF_cutAway] at h1
  have h2 : HasDerivAt (fun v : ℝ => 2 * Real.log v) 1 1 := by
    simpa [evalF, Interp.withExt, Interp.real] using h1
  have := h2.unique (((Real.hasDerivAt_log one_ne_zero)).const_mul 2)
  norm_num at this

/-! ## 5. Must fail: an exclusion that covers everything -/

theorem everything_real (G : Expr) : ¬ (rule G [] [.app2 .sub x x]).HoldsFX [] .real := by
  rintro ⟨-, h⟩
  obtain ⟨s, hs⟩ := (h Ext.none (by simp [Ext.Admits])).1 (fun _ => 0) (by simp [rule])
    ⟨1, (eventually_ne_nhds one_ne_zero).mono fun v (hv : v ≠ 0) => by
      simpa [rule, DefinedF, evalF] using hv⟩
  have := ((definedF_cutAway_real _ _).1 hs.self_of_nhds).2 (.app2 .sub x x) (by simp)
  simp [evalF] at this

/-- A `CutThin` that leaves nothing near `t` fails. -/
theorem region_refuted {G : Expr} {cs : List Cond} {e : Expr} {env : String → ℂ} {t : ℂ}
    (hc : ∀ c ∈ cs, CondF (Interp.complex.withExt Ext.none) (PowerExt.complexWith Ext.none) env c)
    (ht : t ≠ 0) (he : ∀ᶠ v in 𝓝 t, evalF (Interp.complex.withExt Ext.none)
      (PowerExt.complexWith Ext.none) (Function.update env "x" v) e ∉ Complex.slitPlane) :
    ¬ (rule G cs [e]).HoldsFX [] .complex := by
  rintro ⟨-, h⟩
  obtain ⟨s, hs, hs'⟩ := ((h Ext.none (by simp [Ext.Admits])).1 env hc t
    ((eventually_ne_nhds ht).mono fun v (hv : v ≠ 0) => by
      simpa [rule, DefinedF, evalF] using hv)).and_eventually he |>.exists
  exact hs' (((definedF_cutAway_complex _ _).1 hs.self_of_nhds).2 e (by simp)).2

theorem everything_complex (G : Expr) : ¬ (rule G [] [.app2 .sub x x]).HoldsFX [] .complex :=
  region_refuted (env := fun _ => 0) (by simp) one_ne_zero (.of_forall fun v => by simp [evalF])

/-! ## 6. Must fail: an exclusion that covers an open region over ℂ -/

/-- Without `d ≠ 0`, `c = d = 0` would exclude every point. -/
theorem parameters_refuted (G : Expr) : ¬ (rule G [] [u]).HoldsFX [] .complex :=
  region_refuted (env := fun _ => 0) (by simp) one_ne_zero (.of_forall fun v => by simp [evalF])

/-- `|x| - 1` is `0` or a negative real number in the unit disk. -/
theorem disk_refuted (G : Expr) :
    ¬ (rule G [] [.app2 .sub (.app1 .abs x) (.int 1)]).HoldsFX [] .complex := by
  refine region_refuted (env := fun _ => 0) (t := 1 / 2) (by simp) (by norm_num) ?_
  have h : ∀ᶠ v : ℂ in 𝓝 (1 / 2), ‖v‖ < 1 :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const (by norm_num)
  filter_upwards [h] with v hv
  simp only [evalF, Function.update_self, Interp.withExt, Interp.complex]
  rintro (h | h)
  · simp at h; linarith
  · simp at h

/-! ## 7. Must fail: well-formedness -/

#guard (rule (.app1 .ln x) [] [x]).offCutOk
#guard (rule (.app1 .ln x) [] []).offCutOk
#guard !(rule (.app1 .ln x) [] [.var "c"]).offCutOk
#guard !(rule (.app1 .ln x) [] [.app2 .add (.var "q") x]).offCutOk
#guard !{ rule (.app1 .ln x) [] [x] with shape := .deriv }.offCutOk
#guard (rule (.app1 .ln x) [] []).isV1
#guard !(rule (.app1 .ln x) [] [x]).isV1

/-! ## 8. `Cond.defined` -/

/-- `1/a`. -/
abbrev inv : Expr := .app2 .div (.int 1) (.var "a")

theorem defined_iff (E : Ext ℝ) (env : String → ℝ) :
    CondF (Interp.real.withExt E) (PowerExt.realWith E) env (.defined inv) ↔ env "a" ≠ 0 := by
  simp [CondF, DefinedF, evalF]

#guard (Cond.defined (.app2 .div (.int 1) (.int 2))).decide? == some true
#guard (Cond.defined (.app2 .div (.int 1) (.int 0))).decide? == none
#guard (Cond.defined inv).symbols.contains ⟨"osr1", "defined"⟩
#guard !(Cond.defined inv).isV1

end OSRTest.BranchCuts
