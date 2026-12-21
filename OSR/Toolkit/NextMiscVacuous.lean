module

public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Toolkit.IntegrationRec117
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Syntax.NextMiscVacuous

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open Lean.Parser.Tactic
macro_rules
| `(tactic| miscSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem int_sep_real (n : ℤ) (hn : n ≠ 0) : 1 ≤ ‖(n : ℝ)‖ := by
  rw [Int.norm_cast_real, Int.norm_eq_abs]
  exact_mod_cast Int.one_le_abs hn

theorem int_sep_complex (n : ℤ) (hn : n ≠ 0) : 1 ≤ ‖(n : ℂ)‖ := by
  rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, Complex.norm_real]
  exact int_sep_real n hn

end

section
open Lean.Parser.Tactic
macro_rules
| `(tactic| miscSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {K : Type} [RCLike K]

theorem affine_flat (sep : ∀ n : ℤ, n ≠ 0 → 1 ≤ ‖(n : K)‖) {a b c t : K}
    (hi : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, c*(a+b*w) = n) : c*b = 0 := by
  have hd : HasDerivAt (fun w : K => c*(a+b*w)) (c*b) t := by
    simpa using (((hasDerivAt_id t).const_mul b).const_add a).const_mul c
  exact deriv_eq_zero_of_eventually hd
    (eventually_eq_of_int sep hd.continuousAt hi)

end

end OSR.Toolkit
