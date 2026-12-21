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

def Helpers.integrationRec117_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec117_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem integrationRec117_toInt?_neg_one (I : Interp 𝕜) : I.toInt? (-1 : 𝕜) = some (-1) :=
  (I.toInt?_eq _ _).2 (by simp)

theorem integrationRec117_toInt?_two (I : Interp 𝕜) : I.toInt? (2 : 𝕜) = some 2 :=
  (I.toInt?_eq _ _).2 (by simp)

/-- An integer-valued function continuous at `t` is constant near `t`, in a field whose
nonzero integers have norm at least one. -/
theorem eventually_eq_of_int (hint : ∀ n : ℤ, n ≠ 0 → 1 ≤ ‖(n : 𝕜)‖) {g : 𝕜 → 𝕜} {t : 𝕜}
    (hg : ContinuousAt g t) (hI : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, g w = n) : ∀ᶠ w in 𝓝 t, g w = g t := by
  obtain ⟨n0, hn0⟩ := hI.self_of_nhds
  have hc : ∀ᶠ w in 𝓝 t, ‖g w - g t‖ < 1 := by
    filter_upwards [hg (Metric.ball_mem_nhds (g t) one_pos)] with w hw
    simpa [dist_eq_norm] using hw
  filter_upwards [hI, hc] with w hw hwc
  obtain ⟨n, hn⟩ := hw
  rw [hn, hn0] at hwc ⊢
  by_contra hne
  have h1 : n - n0 ≠ 0 := sub_ne_zero.2 (fun h => hne (by rw [h]))
  have h2 := hint _ h1
  push_cast at h2
  linarith

/-- A function constant near `t` has derivative zero there. -/
theorem deriv_eq_zero_of_eventually {g : 𝕜 → 𝕜} {g' t : 𝕜} (hd : HasDerivAt g g' t)
    (he : ∀ᶠ w in 𝓝 t, g w = g t) : g' = 0 :=
  hd.unique ((hasDerivAt_const t (g t)).congr_of_eventuallyEq he)

/-- A function with derivatives near `t` that is integer-valued near `t` has zero
derivative near `t`. -/
theorem eventually_deriv_zero (hint : ∀ n : ℤ, n ≠ 0 → 1 ≤ ‖(n : 𝕜)‖) {g g' : 𝕜 → 𝕜} {t : 𝕜}
    (hd : ∀ᶠ w in 𝓝 t, HasDerivAt g (g' w) w) (hI : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, g w = n) :
    ∀ᶠ w in 𝓝 t, g' w = 0 := by
  filter_upwards [hd, hI.eventually_nhds] with w hdw hIw
  exact deriv_eq_zero_of_eventually hdw (eventually_eq_of_int hint hdw.continuousAt hIw)

theorem exists_ne_of_eventually {p : 𝕜 → Prop} {t : 𝕜} (h : ∀ᶠ w in 𝓝 t, p w) :
    ∃ w, w ≠ t ∧ p w := by
  obtain ⟨w, hw, hw'⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : {t}ᶜ ∈ 𝓝[≠] t)).exists
  exact ⟨w, hw', hw⟩

end

end OSR.Toolkit
