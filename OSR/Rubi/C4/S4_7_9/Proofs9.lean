module

public import OSR.Rubi.C4.S4_7_9.Proofs3
public import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.9: proofs for every exponent -/

namespace OSR.Rubi.S4_7_9

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule70_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule70.conditions rule70.body rule70.result rule70.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp [rule70, Doms, Dom, val, withHoles, Expr.closed] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
      env "m" = m, env "n" = n at *
  have e1 : a + b * I.sin (2 * c + 2 * d * x) * 2⁻¹ = a + b * I.sin (c + d * x) * I.cos
      (c + d * x) := by
    rw [show 2 * c + 2 * d * x = 2 * (c + d * x) by ring, L.fn.sin_two]; ring
  rw [e1]
  tauto

theorem rule70_fractional_real : rule70.HoldsF .real := rule70_linear Laws.real

theorem rule70_fractional_complex : rule70.HoldsF .complex := rule70_linear Laws.complex

end OSR.Rubi.S4_7_9
