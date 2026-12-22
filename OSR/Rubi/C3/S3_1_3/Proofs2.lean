module

public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C3.S3_1_3.Stated2
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S3_1_3

end OSR.Rubi.S3_1_3

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S3_1_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule20_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule20.conditions rule20.body rule20.result rule20.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule20, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.cast_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "r" = r, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, -, -, -, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, ⟨H11, H12⟩, H13⟩ := hF
  have hn1 : P.pow x r * e + d ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp1 := L.int_pow (v := d + e * P.pow x r) (e := (k1 : 𝕜)) (r := (P.pow x r
      * e + d) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show d + e * P.pow x r = (P.pow x r * e + d) by ring, ])
  simp only [hp1.2]
  refine ⟨⟨⟨⟨H11, H12⟩, H13⟩, H9, hp1.1⟩, ?_⟩
  ring

theorem rule20_v2fractional_real : CRule.HoldsFX rule20.heads rule20 .real :=
  ⟨by simp [Supported, rule20.heads], fun E _ => rule20_linear (Laws.realWith E)⟩

theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  ⟨by simp [Supported, rule20.heads], fun E _ => rule20_linear (Laws.complexWith E)⟩

end

end OSR.Rubi.S3_1_3
