module

public import OSR.IntegrationNum1.Provenance
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.4: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_1_4

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology

theorem quadraticRootPos {a b c t : ℝ}
    (hne : b^2 + -(4*a)*c ≠ 0) (hh : ∀ᶠ x in 𝓝 t, 0 ≤ a+b*x+c*x^2) :
    0 < a+b*t+c*t^2 := by
  by_contra! hn
  have hz := le_antisymm hn hh.self_of_nhds
  have hmin : IsLocalMin (fun x : ℝ => a+b*x+c*x^2) t := by
    change ∀ᶠ x in 𝓝 t, a+b*t+c*t^2 ≤ a+b*x+c*x^2
    simpa [hz] using hh
  have hd := hmin.hasDerivAt_eq_zero
    ((((hasDerivAt_id t).const_mul b).const_add a).add (((hasDerivAt_id t).pow 2).const_mul c))
  apply hne
  simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at hd
  linear_combination (b + 2*c*t) * hd - 4*c*hz

end

end OSR.Rubi.S1_2_1_4
