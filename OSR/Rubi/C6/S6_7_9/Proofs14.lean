module

public import OSR.Rubi.C6.S6_7_9.Stated
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi 6.7.9 #6 without the root `√(a^2 - b^2)`, which has no real value for `a^2 < b^2`

The two integrals of RUBI's result have the denominators `a - r + b E` and `a + r + b E`, `r^2 = a^2 - b^2`,
`E = e^(c + d x)`. Their sum is the single integral with `2 (a + b E)/(b (b + 2 a E + b E^2))`. -/

namespace OSR.Rubi.S6_7_9

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- RUBI 6.7.9 #6 with its two integrals written as one: no root of `a^2 - b^2`. -/
def rule6_combined : CRule where
  id := "integration.rubi_6_7_9_r6_combined"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.var "b") (.pow (.app1 .exp (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2)))) (.int (-1)))))]
  independent := ["e", "f", "m", "c", "d", "a", "b"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 206898
  description := "RUBI 6.7.9 #6"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:6" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#6"

theorem rule6_combined_reduction (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule6_combined.conditions rule6_combined.body rule6_combined.result
      rule6_combined.integrals := by
  refine L.reduction (derivative% rule6_combined) rfl (by decide) fun env hc x hF => ?_
  simp only [rule6_combined, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_false, ite_true, Bool.false_and, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨hm, hf, hb⟩ := hc
  obtain ⟨⟨Hm, -⟩, -, h0⟩ := hF
  have hm' : m + 1 ≠ 0 := fun h => hm (eq_neg_of_add_eq_zero_left h)
  have h1 := L.shift (e := m + 1) (r := P.pow (e + f * x) m * (e + f * x)) 1 1 Hm rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have E0 := L.fn.exp_ne (c + d * x)
  rw [L.fn.cosh_exp] at h0 ⊢
  rw [L.fn.sinh_exp, show m + 1 + -1 = m by ring]
  generalize I.exp (c + d * x) = E at *
  generalize P.pow (e + f * x) m = M at *
  have h2 : b + 2 * a * E + b * E ^ 2 = 2 * E * (a + b * ((E + E⁻¹) * 2⁻¹)) := by
    field_simp
    ring
  have h3 : b + 2 * a * E + b * E ^ 2 ≠ 0 := h2 ▸ mul_ne_zero (mul_ne_zero two_ne_zero E0) h0
  have h4 : (a + b * ((E + E⁻¹) * 2⁻¹))⁻¹ = 2 * E * (b + 2 * a * E + b * E ^ 2)⁻¹ := by
    rw [h2]
    field_simp
  refine ⟨⟨Hm, h3⟩, ⟨⟨h1.1, mul_ne_zero (mul_ne_zero hb hf) hm'⟩, hb⟩, ?_⟩
  rw [h4]
  generalize hD : b + 2 * a * E + b * E ^ 2 = D at *
  field_simp
  linear_combination M * hD

theorem rule6_combined_fractional_real : rule6_combined.HoldsF .real := rule6_combined_reduction .real

theorem rule6_combined_fractional_complex : rule6_combined.HoldsF .complex := rule6_combined_reduction .complex

end

end OSR.Rubi.S6_7_9
