module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Basic.Real.Sign
public import OSR.Calculus
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rubi.C1.S1_2_1_2.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Provenance
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrinomialProducts

@[expose] public section
noncomputable section

/-! # Rubi section 1.2: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.FractionalPower.CondF _root_.OSR.FractionalPower.DefinedF _root_.OSR.FractionalPower.evalF _root_.OSR.FractionalPower.PowerExt.real _root_.OSR.FractionalPower.PowerExt.complex _root_.OSR.Interp.real
  _root_.OSR.Interp.complex Function.update _root_.OSR.Toolkit.Statements.trinomialWeight_coeff _root_.OSR.Toolkit.Statements.trinomialWeight_weight
  _root_.OSR.Toolkit.Statements.trinomial _root_.OSR.Toolkit.Statements.xn _root_.OSR.Toolkit.Statements.total _root_.OSR.Rubi.S1_2_1_2.rule1

theorem real_neg : ∀ᶠ x in 𝓝 (-1 : ℝ), x < 0 := gt_mem_nhds (by norm_num)

theorem complex_neg : ∀ᶠ x in 𝓝 (-1 : ℂ), -x ∈ Complex.slitPlane :=
  continuous_neg.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Helpers.migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.Helpers.integrationRec99_repo, locator := legacy, revision := some Toolkit.Helpers.integrationRec99_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- Powers of two factors with positive intercepts and opposite slopes multiply. -/
theorem real_conjugate (d e f g m z : ℝ) (_hd : Interp.real.lt 0 d)
    (_hf : Interp.real.lt 0 f) (_hrel : e * f + d * g = 0) (hi : ¬∃ j : ℤ, m = j)
    (h₁ : PowerExt.real.powDefined (d + e * z) m) (h₂ : PowerExt.real.powDefined (f + g * z) m) :
    PowerExt.real.powDefined ((d + e * z) * (f + g * z)) m ∧
    PowerExt.real.pow ((d + e * z) * (f + g * z)) m =
      PowerExt.real.pow (d + e * z) m * PowerExt.real.pow (f + g * z) m := by
  have hx := h₁.resolve_right (fun h => hi h.2)
  have hy := h₂.resolve_right (fun h => hi h.2)
  exact ⟨Or.inl (mul_pos hx hy), Real.mul_rpow hx.le hy.le⟩

/-- Powers of two factors with positive intercepts and opposite slopes multiply: their
arguments have opposite signs. -/
theorem complex_conjugate (d e f g m z : ℂ) (hd : Interp.complex.lt 0 d)
    (hf : Interp.complex.lt 0 f) (hrel : e * f + d * g = 0) (hi : ¬∃ j : ℤ, m = j)
    (h₁ : PowerExt.complex.powDefined (d + e * z) m) (h₂ : PowerExt.complex.powDefined (f + g * z) m) :
    PowerExt.complex.powDefined ((d + e * z) * (f + g * z)) m ∧
    PowerExt.complex.pow ((d + e * z) * (f + g * z)) m =
      PowerExt.complex.pow (d + e * z) m * PowerExt.complex.pow (f + g * z) m := by
  have hx := h₁.resolve_right (fun h => hi h.2)
  have hy := h₂.resolve_right (fun h => hi h.2)
  change (0 : ℂ).im = 0 ∧ d.im = 0 ∧ (0 : ℂ).re < d.re at hd
  change (0 : ℂ).im = 0 ∧ f.im = 0 ∧ (0 : ℂ).re < f.re at hf
  obtain ⟨-, hdi, hdr⟩ := hd
  obtain ⟨-, hfi, hfr⟩ := hf
  -- A positive real weighted sum forces the two imaginary parts to have opposite signs.
  have hreal : f * (d + e * z) + d * (f + g * z) = 2 * d * f := by
    linear_combination z * hrel
  have rhs : (2 * d * f).im = 0 := by simp [Complex.mul_im, Complex.mul_re, hdi, hfi]
  have him : f.re * (d + e * z).im + d.re * (f + g * z).im = 0 := by
    have heq := congrArg Complex.im hreal
    rw [rhs, Complex.add_im, Complex.mul_im f, Complex.mul_im d, hdi, hfi,
      zero_mul, zero_mul, add_zero, add_zero] at heq
    exact heq
  have hsign : (d + e * z).im * (f + g * z).im ≤ 0 := by
    have h : 0 < d.re := hdr
    have h' : 0 < f.re := hfr
    have heq : d.re * ((d + e * z).im * (f + g * z).im) = -f.re * (d + e * z).im ^ 2 := by
      linear_combination (d + e * z).im * him
    exact nonpos_of_mul_nonpos_right (by rw [heq, neg_mul]; exact neg_nonpos.mpr (by positivity)) h
  have harg := Toolkit.opposite_args _ _ hx hy hsign
  have harg' : (d + e * z).arg + (f + g * z).arg ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨harg.1, harg.2.le⟩
  refine ⟨Or.inl (Complex.mem_slitPlane_iff_arg.mpr ⟨?_, mul_ne_zero
    (Complex.mem_slitPlane_iff_arg.mp hx).2 (Complex.mem_slitPlane_iff_arg.mp hy).2⟩),
    Complex.mul_cpow harg' _⟩
  rw [(Complex.arg_mul_eq_add_arg_iff (Complex.mem_slitPlane_iff_arg.mp hx).2
    (Complex.mem_slitPlane_iff_arg.mp hy).2).2 harg']
  exact harg.2.ne

end

end OSR.Rubi.S1_2
