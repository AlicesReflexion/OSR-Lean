module

public import OSR.Heads.DomainConditions
public import OSRTest.Readings

@[expose] public section

/-!
# `osr1#defined_near` and `osr1#open_domain`: worked and must-fail tests

The must-fail tests use a function `u` that is defined for `y ≥ 0` only: `u(x^2)` is defined for every
`x`, but `u` is not defined near `0`.
-/

namespace OSRTest.DomainConditions

open OSR OSR.Heads OSRTest.Readings Filter Topology

/-- `√y`, defined for `y ≥ 0`. -/
noncomputable def root : PFun ℝ := ⟨fun y => √y, fun y => 0 ≤ y⟩

/-- `1 / y`, defined for `y ≠ 0`. -/
noncomputable def reciprocal : PFun ℝ := ⟨fun y => y⁻¹, fun y => y ≠ 0⟩

theorem defined_near_root_shift : Says definedNearMeaning [root, total fun x => x] := by
  intro t h
  exact h.mono fun _ hv => hv.2

/-- Must fail: `√(x^2)` at `x = 0`. -/
theorem not_defined_near_root_square : ¬ Says definedNearMeaning [root, total fun x => x ^ 2] := by
  intro h
  have h1 : ∀ᶠ y : ℝ in 𝓝 0, 0 ≤ y := by
    simpa [total, root] using h 0 (.of_forall fun v => ⟨trivial, sq_nonneg v⟩)
  obtain ⟨e, he, h2⟩ := Metric.eventually_nhds_iff.1 h1
  have := h2 (show dist (-(e / 2)) 0 < e by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]; linarith)
  linarith

theorem open_domain_reciprocal : Says openDomainMeaning [reciprocal] := by
  intro t ht
  exact isOpen_ne.mem_nhds ht

/-- Must fail: `√y` is defined at `0`, but not near `0`. -/
theorem not_open_domain_root : ¬ Says openDomainMeaning [root] := by
  intro h
  obtain ⟨e, he, h2⟩ := Metric.eventually_nhds_iff.1 (h 0 le_rfl)
  have : (0 : ℝ) ≤ -(e / 2) :=
    h2 (show dist (-(e / 2)) 0 < e by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]; linarith)
  linarith

end OSRTest.DomainConditions
