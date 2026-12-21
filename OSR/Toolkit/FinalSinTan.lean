module

public import OSR.Handoff.FinalSubst
public import OSR.IntegrationNum1.Provenance
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem anglePower {K : Type} [Field K] {S C : K} {m n j : ℤ} 
    (sm : m<0 → S≠0) (sn : n<0 → S/C≠0) (parity : m+n=2*j+1) :
    (j<0 → S ≠ 0) ∧ S^m*(S/C)^n = ((S^2)^j*(C^n)⁻¹)*S := by
  by_cases hS : S=0
  · subst S
    have hm : 0 ≤ m := by by_contra! h; exact sm h rfl
    have hn : 0 ≤ n := by by_contra! h; exact sn h (by simp)
    constructor
    · omega
    · by_cases mz : m=0
      · have nn : n≠0 := by omega
        simp [mz, zero_zpow n nn]
      · simp [zero_zpow m mz]
  · refine ⟨fun _ => hS, ?_⟩
    rw [div_zpow, div_eq_mul_inv]
    have hs : S^m*S^n=(S^2)^j*S := by
      rw [←zpow_add₀ hS,parity,zpow_add_one₀ hS, zpow_mul]
      norm_num
    linear_combination (C^n)⁻¹*hs

end

end OSR.Toolkit
