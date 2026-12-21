module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rubi.Stated.Common
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.4List: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_1_4List

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology

theorem affineRootPos {f g d e t : ℝ}
    (hne : e*f + -d*g ≠ 0) (hh : ∀ᶠ x in 𝓝 t, 0 ≤ f+g*x) : 0 < f+g*t := by
  by_contra! hn
  have hz := le_antisymm hn hh.self_of_nhds
  have hmin : IsLocalMin (fun x : ℝ => f+g*x) t := by
    change ∀ᶠ x in 𝓝 t, f+g*t ≤ f+g*x
    simpa [hz] using hh
  have hder : HasDerivAt (fun x : ℝ => f+g*x) g t := by
    simpa using ((hasDerivAt_id t).const_mul g).const_add f
  have hg := hmin.hasDerivAt_eq_zero hder
  simp [hg] at hz
  simp [hg, hz] at hne

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem section1_2_1_4StatedHalf_pow4 (u : ℝ) : PowerExt.real.pow u 4 = u ^ 4 := by
  change u ^ (4 : ℝ) = u ^ 4
  exact_mod_cast Real.rpow_natCast u 4

theorem section1_2_1_4StatedHalf_def_r (u p : ℝ) :
    PowerExt.real.powDefined u p ↔ 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k := Iff.rfl

theorem section1_2_1_4StatedHalf_root_r (u : ℝ) : Interp.real.root u 2 = Real.sqrt u := rfl

theorem section1_2_1_4StatedHalf_rootDef_r (u : ℝ) : Interp.real.rootDefined u 2 ↔ 0 ≤ u := by
  simp [Interp.real, intValue?_eq]

/-- A nonzero base of the power `-1`. -/
theorem section1_2_1_4StatedHalf_ne_of {u : ℝ} {q : Prop} (hq : q → u ≠ 0)
    (h : q ∨ (0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k)) : u ≠ 0 :=
  h.elim hq fun h => h.elim (fun h => h.ne') fun h => h.1

/-- A power with a half-integer exponent has a positive base. -/
theorem pos_of_half {u p : ℝ} (hp : ∃ k : ℤ, Interp.real.toInt? (p + 2⁻¹) = some k)
    (h : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k) : 0 < u := by
  rcases h with h | ⟨-, k, hk⟩
  · exact h
  · obtain ⟨j, hj⟩ := hp
    have hj := (Interp.real.toInt?_eq _ _).1 hj
    rw [hk] at hj
    have h1 : 2 * k + 1 = 2 * j := by
      have h2 : (2 * k + 1 : ℝ) = 2 * j := by
        have hj' : (k : ℝ) + 2⁻¹ = j := hj
        linarith
      exact_mod_cast h2
    omega

theorem half_up {u : ℝ} (p : ℝ) (h : 0 < u) :
    PowerExt.real.pow u (p + 2⁻¹) = PowerExt.real.pow u p * √u := by
  change u ^ (p + 2⁻¹) = u ^ p * √u
  rw [Real.rpow_add h, Real.sqrt_eq_rpow, one_div]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem section1_2_1_4StatedRecurrence_def_r (u p : ℝ) :
    PowerExt.real.powDefined u p ↔ 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k := Iff.rfl

theorem section1_2_1_4StatedRecurrence_lt_r (u v : ℝ) : Interp.real.lt u v ↔ u < v := Iff.rfl

end

end OSR.Rubi.S1_2_1_4List
