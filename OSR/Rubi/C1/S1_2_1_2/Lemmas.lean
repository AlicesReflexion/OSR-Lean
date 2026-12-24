module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.QuadraticToolkit
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rewrite
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.Provenance
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrinomialProducts

@[expose] public section
noncomputable section

/-! # Section 1.2.1.2: raising the power of a quadratic, splitting its root, and order conditions -/

namespace OSR.Rubi.S1_2_1_2

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Helpers.integrationRec47_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.Helpers.integrationRec47_repo, locator := legacy, revision := some Toolkit.Helpers.integrationRec47_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- With `c < 0`, a positive `b x + c x²` has `b x > 0`, and splits as `b x (1 + c x / b)`. -/
theorem split_q {b c x : ℝ} (hc : c < 0) (hQ : 0 < b * x + c * x ^ 2) :
    b ≠ 0 ∧ 0 < b * x ∧ 0 < 1 + c * b⁻¹ * x ∧ b * x + c * x ^ 2 = b * x * (1 + c * b⁻¹ * x) := by
  have h1 : c * x ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc.le (sq_nonneg x)
  have hbx : 0 < b * x := by linarith
  have hb : b ≠ 0 := by rintro rfl; simp at hbx
  have e : b * x + c * x ^ 2 = b * x * (1 + c * b⁻¹ * x) := by field_simp
  refine ⟨hb, hbx, pos_of_mul_pos_right (e ▸ hQ) hbx.le, e⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

theorem rootPower_real : Toolkit.RootPower Interp.real PowerExt.real := by
  intro u h
  have hu : 0 < u := by
    rcases h with ⟨n, hn, -⟩ | h | ⟨-, n, hn⟩
    · exact absurd ((Interp.real.toInt?_eq _ _).1 hn) (Toolkit.three_halves_not_int n)
    · exact h
    · exact absurd hn (Toolkit.three_halves_not_int n)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  refine ⟨Or.inl hu, ⟨h2, hu.le⟩, (Real.rpow_pos_of_pos hu _).ne', fun v => ?_⟩
  change Real.sqrt v = v ^ (2⁻¹ : ℝ)
  rw [Real.sqrt_eq_rpow, one_div]

theorem rootPower_complex : Toolkit.RootPower Interp.complex PowerExt.complex := by
  intro u h
  have hu : u ∈ Complex.slitPlane := by
    rcases h with ⟨n, hn, -⟩ | h | ⟨-, n, hn⟩
    · exact absurd ((Interp.complex.toInt?_eq _ _).1 hn) (Toolkit.three_halves_not_int n)
    · exact h
    · exact absurd hn (Toolkit.three_halves_not_int n)
  have h2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  refine ⟨Or.inl hu, ⟨h2, Or.inl hu⟩, ?_, fun v => rfl⟩
  change u ^ (2⁻¹ : ℂ) ≠ 0
  simp [Complex.cpow_eq_zero_iff, Complex.slitPlane_ne_zero hu]

theorem order_real : ∀ m p : ℝ, Interp.real.lt 0 p → Interp.real.lt (-1) m ∨ m = -1 →
    m + 2 * p + 1 ≠ 0 := by
  intro m p hp hm h
  replace hp : 0 < p := hp
  rcases hm with hm | rfl
  · replace hm : -1 < m := hm
    linarith
  · linarith

theorem order_complex : ∀ m p : ℂ, Interp.complex.lt 0 p →
    Interp.complex.lt (-1) m ∨ m = -1 → m + 2 * p + 1 ≠ 0 := by
  intro m p hp hm h
  have hp' : 0 < p.re := by simpa using hp.2.2
  have h' := congrArg Complex.re h
  simp at h'
  rcases hm with hm | rfl
  · have hm' : -1 < m.re := by simpa using hm.2.2
    linarith
  · simp at h'
    linarith

end

end OSR.Rubi.S1_2_1_2
