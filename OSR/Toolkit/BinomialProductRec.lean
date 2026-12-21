module

public import OSR.Handoff.BinomialOpen
public import OSR.Handoff.BinomialPrimitive
public import OSR.IntegrationNum1.Provenance
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology

theorem binomialProductRec_shiftOne {x : ℝ} {m : ℤ} (h : m < 0 → x ≠ 0) :
    x ^ (m + 1) = x ^ m * x := by
  by_cases hx : x = 0
  · have hm : 0 ≤ m := by by_contra! hn; exact h hn hx
    lift m to ℕ using hm
    rw [show (m : ℤ) + 1 = ((m+1 : ℕ) : ℤ) by omega, zpow_natCast, zpow_natCast, pow_succ]
  · exact zpow_add_one₀ hx m

end

end OSR.Toolkit
