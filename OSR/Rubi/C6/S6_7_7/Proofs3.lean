module

public import OSR.Calculus
public import OSR.Expr
public import OSR.HeadSemantics
public import OSR.Registry
public import OSR.Rubi.C6.S6_7_7.Stated2
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S6_7_7

end OSR.Rubi.S6_7_7

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S6_7_7

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule43_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule43.conditions rule43.body rule43.result rule43.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule43, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e,
      env "m" = m, env "f" = f, env "g" = g, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.int_pow (v := I.fn .sinh (d + e * x)) (e := (k1 : 𝕜)) (r := I.fn .sinh (d + e
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := I.fn .cosh (f + g * x)) (e := (k2 : 𝕜)) (r := I.fn .cosh (f + g
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2]
  refine ⟨⟨H6, ⟨L.sinh_defined _, hp1.1⟩, L.cosh_defined _, hp2.1⟩, ?_⟩
  ring

theorem rule43_v2fractional_real : CRule.HoldsFX rule43.heads rule43 .real :=
  ⟨by simp [Supported, rule43.heads], fun E _ => rule43_linear (Laws.realWith E)⟩

theorem rule43_v2fractional_complex : CRule.HoldsFX rule43.heads rule43 .complex :=
  ⟨by simp [Supported, rule43.heads], fun E _ => rule43_linear (Laws.complexWith E)⟩

theorem rule44_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule44.conditions rule44.body rule44.result rule44.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule44, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "p" = p, env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d,
      env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, ⟨k3, rfl⟩, Hg3, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨⟨H6, H7⟩, H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k3 : 𝕜)) (r := x ^ k3) k3 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := I.fn .sinh (d + e * x)) (e := (k1 : 𝕜)) (r := I.fn .sinh (d + e
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hp3 := L.int_pow (v := I.fn .cosh (f + g * x)) (e := (k2 : 𝕜)) (r := I.fn .cosh (f + g
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨⟨hp1.1, H7⟩, ⟨L.sinh_defined _, hp2.1⟩, L.cosh_defined _, hp3.1⟩, ?_⟩
  ring

theorem rule44_v2fractional_real : CRule.HoldsFX rule44.heads rule44 .real :=
  ⟨by simp [Supported, rule44.heads], fun E _ => rule44_linear (Laws.realWith E)⟩

theorem rule44_v2fractional_complex : CRule.HoldsFX rule44.heads rule44 .complex :=
  ⟨by simp [Supported, rule44.heads], fun E _ => rule44_linear (Laws.complexWith E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule37_v2fractional_real : CRule.HoldsFX rule37.heads rule37 .real :=
  ⟨by simp [Supported, rule37.heads], fun E _ =>
    shared_by_parts (PowerCalc.realWith E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_multiple fun env Φ v => (shared_term "f" (by decide) env Φ v).2⟩

theorem rule37_v2fractional_complex : CRule.HoldsFX rule37.heads rule37 .complex :=
  ⟨by simp [Supported, rule37.heads], fun E _ =>
    shared_by_parts (PowerCalc.complexWith E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_multiple fun env Φ v => (shared_term "f" (by decide) env Φ v).2⟩

theorem rule38_v2fractional_real : CRule.HoldsFX rule38.heads rule38 .real :=
  ⟨by simp [Supported, rule38.heads], fun E _ =>
    shared_by_parts (PowerCalc.realWith E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_multiple fun env Φ v => (shared_term "f" (by decide) env Φ v).2⟩

theorem rule38_v2fractional_complex : CRule.HoldsFX rule38.heads rule38 .complex :=
  ⟨by simp [Supported, rule38.heads], fun E _ =>
    shared_by_parts (PowerCalc.complexWith E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_multiple fun env Φ v => (shared_term "f" (by decide) env Φ v).2⟩

theorem listRule43_v2fractional_real : CRule.HoldsFX listRule43.heads listRule43 .real :=
  ⟨by simp [Supported, listRule43.heads], fun E _ =>
    shared_by_parts (PowerCalc.realWith E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_multiple fun env Φ v => (shared_term "f" (by decide) env Φ v).1⟩

theorem listRule43_v2fractional_complex : CRule.HoldsFX listRule43.heads listRule43 .complex :=
  ⟨by simp [Supported, listRule43.heads], fun E _ =>
    shared_by_parts (PowerCalc.complexWith E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_multiple fun env Φ v => (shared_term "f" (by decide) env Φ v).1⟩

theorem listRule44_v2fractional_real : CRule.HoldsFX listRule44.heads listRule44 .real :=
  ⟨by simp [Supported, listRule44.heads], fun E _ =>
    shared_by_parts (PowerCalc.realWith E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_multiple fun env Φ v => (shared_term "f" (by decide) env Φ v).1⟩

theorem listRule44_v2fractional_complex : CRule.HoldsFX listRule44.heads listRule44 .complex :=
  ⟨by simp [Supported, listRule44.heads], fun E _ =>
    shared_by_parts (PowerCalc.complexWith E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_multiple fun env Φ v => (shared_term "f" (by decide) env Φ v).1⟩

end

end OSR.Rubi.S6_7_7
