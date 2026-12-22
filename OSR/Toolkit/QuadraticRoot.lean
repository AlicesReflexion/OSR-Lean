module

public import OSR.Toolkit.GeneralRoot

@[expose] public section

/-!
# A root of `a + b x + c x ^ 2` over ℝ

`y = (a + b x + c x ^ 2) ^ (1/k)` with the factor `√((b + 2 c x) ^ 2) / (b + 2 c x)`, the sign of
`b + 2 c x`.  The rule leaves out the zero of `b + 2 c x`.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

/-- `|u| / u` has the derivative `0` where `u ≠ 0`. -/
theorem hasDerivAt_sign {u : ℝ → ℝ} {v : ℝ} (hc : ContinuousAt u v) (h : u v ≠ 0) (C : ℝ) :
    HasDerivAt (fun w => C * (|u w| * (u w)⁻¹)) 0 v := by
  rcases h.lt_or_gt with h | h
  · refine (hasDerivAt_const v (C * (-1))).congr_of_eventuallyEq ((hc.eventually_lt_const h).mono
      fun w hw => ?_)
    dsimp only
    rw [abs_of_neg hw, neg_mul, mul_inv_cancel₀ hw.ne]
  · refine (hasDerivAt_const v (C * 1)).congr_of_eventuallyEq ((hc.eventually_const_lt h).mono
      fun w hw => ?_)
    dsimp only
    rw [abs_of_pos hw, mul_inv_cancel₀ hw.ne']

/-- `a + b x + c x ^ 2` -/
abbrev quadratic : Expr := .app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))
  (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))

/-- `b + 2 c x` -/
abbrev slope : Expr :=
  .app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))

end OSR.FractionalPower
