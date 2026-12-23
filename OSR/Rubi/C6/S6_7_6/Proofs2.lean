module

public import OSR.Calculus
public import OSR.Expr
public import OSR.HeadSemantics
public import OSR.Registry
public import OSR.Rubi.C6.S6_7_6.Stated2
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S6_7_6

end OSR.Rubi.S6_7_6

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S6_7_6

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule3_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule3.conditions rule3.body rule3.result rule3.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule3, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.cast_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n,
      env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5, H6⟩, H7, H8⟩ := hF
  have hp1 := L.int_pow (v := I.fn .sinh (a + b * x)) (e := (k1 : 𝕜)) (r := I.fn .sinh (a + b
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := I.fn .cosh (a + b * x)) (e := (k2 : 𝕜)) (r := I.fn .cosh (a + b
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2]
  refine ⟨⟨H4, ⟨L.sinh_defined _, hp1.1⟩, L.cosh_defined _, hp2.1⟩, ?_⟩
  ring

theorem rule3_v2fractional_real : CRule.HoldsFX rule3.heads rule3 .real :=
  ⟨by simp [Supported, rule3.heads], fun E _ => rule3_linear (Laws.realWith E)⟩

theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  ⟨by simp [Supported, rule3.heads], fun E _ => rule3_linear (Laws.complexWith E)⟩

theorem rule25_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule25.conditions rule25.body rule25.result rule25.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule25, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, ⟨k3, rfl⟩, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.int_pow (v := e + f * x) (e := (k3 : 𝕜)) (r := (e + f
      * x) ^ k3) k3 (L.pow.ne_zero _ _ H5)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := I.fn .sinh (a + b * x)) (e := (k1 : 𝕜)) (r := I.fn .sinh (a + b
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp3 := L.int_pow (v := I.fn .sinh (c + d * x)) (e := (k2 : 𝕜)) (r := I.fn .sinh (c + d
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨hp1.1, ⟨L.sinh_defined _, hp2.1⟩, L.sinh_defined _, hp3.1⟩, ?_⟩
  ring

theorem rule25_v2fractional_real : CRule.HoldsFX rule25.heads rule25 .real :=
  ⟨by simp [Supported, rule25.heads], fun E _ => rule25_linear (Laws.realWith E)⟩

theorem rule25_v2fractional_complex : CRule.HoldsFX rule25.heads rule25 .complex :=
  ⟨by simp [Supported, rule25.heads], fun E _ => rule25_linear (Laws.complexWith E)⟩

theorem rule26_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule26.conditions rule26.body rule26.result rule26.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule26, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, ⟨k3, rfl⟩, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.int_pow (v := e + f * x) (e := (k3 : 𝕜)) (r := (e + f
      * x) ^ k3) k3 (L.pow.ne_zero _ _ H5)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := I.fn .cosh (a + b * x)) (e := (k1 : 𝕜)) (r := I.fn .cosh (a + b
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp3 := L.int_pow (v := I.fn .cosh (c + d * x)) (e := (k2 : 𝕜)) (r := I.fn .cosh (c + d
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨hp1.1, ⟨L.cosh_defined _, hp2.1⟩, L.cosh_defined _, hp3.1⟩, ?_⟩
  ring

theorem rule26_v2fractional_real : CRule.HoldsFX rule26.heads rule26 .real :=
  ⟨by simp [Supported, rule26.heads], fun E _ => rule26_linear (Laws.realWith E)⟩

theorem rule26_v2fractional_complex : CRule.HoldsFX rule26.heads rule26 .complex :=
  ⟨by simp [Supported, rule26.heads], fun E _ => rule26_linear (Laws.complexWith E)⟩

theorem rule27_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule27.conditions rule27.body rule27.result rule27.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule27, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.int_pow (v := I.fn .sinh (a + b * x)) (e := (k1 : 𝕜)) (r := I.fn .sinh (a + b
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := I.fn .cosh (c + d * x)) (e := (k2 : 𝕜)) (r := I.fn .cosh (c + d
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2]
  refine ⟨⟨H5, ⟨L.sinh_defined _, hp1.1⟩, L.cosh_defined _, hp2.1⟩, ?_⟩
  ring

theorem rule27_v2fractional_real : CRule.HoldsFX rule27.heads rule27 .real :=
  ⟨by simp [Supported, rule27.heads], fun E _ => rule27_linear (Laws.realWith E)⟩

theorem rule27_v2fractional_complex : CRule.HoldsFX rule27.heads rule27 .complex :=
  ⟨by simp [Supported, rule27.heads], fun E _ => rule27_linear (Laws.complexWith E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule14_v2fractional_real : CRule.HoldsFX rule14.heads rule14 .real :=
  ⟨by simp [Supported, rule14.heads], fun E _ =>
    shared_by_parts (PowerCalc.realWith E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_linear_factor fun env Φ v => (shared_term "d" (by decide) env Φ v).2⟩

theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex :=
  ⟨by simp [Supported, rule14.heads], fun E _ =>
    shared_by_parts (PowerCalc.complexWith E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_linear_factor fun env Φ v => (shared_term "d" (by decide) env Φ v).2⟩

theorem rule15_v2fractional_real : CRule.HoldsFX rule15.heads rule15 .real :=
  ⟨by simp [Supported, rule15.heads], fun E _ =>
    shared_by_parts (PowerCalc.realWith E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_linear_factor fun env Φ v => (shared_term "d" (by decide) env Φ v).2⟩

theorem rule15_v2fractional_complex : CRule.HoldsFX rule15.heads rule15 .complex :=
  ⟨by simp [Supported, rule15.heads], fun E _ =>
    shared_by_parts (PowerCalc.complexWith E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_linear_factor fun env Φ v => (shared_term "d" (by decide) env Φ v).2⟩

theorem rule17_v2fractional_real : CRule.HoldsFX rule17.heads rule17 .real :=
  ⟨by simp [Supported, rule17.heads], fun E _ =>
    shared_by_parts (PowerCalc.realWith E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_linear_factor fun env Φ v => (shared_term "d" (by decide) env Φ v).2⟩

theorem rule17_v2fractional_complex : CRule.HoldsFX rule17.heads rule17 .complex :=
  ⟨by simp [Supported, rule17.heads], fun E _ =>
    shared_by_parts (PowerCalc.complexWith E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_linear_factor fun env Φ v => (shared_term "d" (by decide) env Φ v).2⟩

theorem listRule26_v2fractional_real : CRule.HoldsFX listRule26.heads listRule26 .real :=
  ⟨by simp [Supported, listRule26.heads], fun E _ =>
    shared_by_parts (PowerCalc.realWith E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_linear_factor fun env Φ v => (shared_term "d" (by decide) env Φ v).1⟩

theorem listRule26_v2fractional_complex : CRule.HoldsFX listRule26.heads listRule26 .complex :=
  ⟨by simp [Supported, listRule26.heads], fun E _ =>
    shared_by_parts (PowerCalc.complexWith E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_linear_factor fun env Φ v => (shared_term "d" (by decide) env Φ v).1⟩

theorem listRule27_v2fractional_real : CRule.HoldsFX listRule27.heads listRule27 .real :=
  ⟨by simp [Supported, listRule27.heads], fun E _ =>
    shared_by_parts (PowerCalc.realWith E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_linear_factor fun env Φ v => (shared_term "d" (by decide) env Φ v).1⟩

theorem listRule27_v2fractional_complex : CRule.HoldsFX listRule27.heads listRule27 .complex :=
  ⟨by simp [Supported, listRule27.heads], fun E _ =>
    shared_by_parts (PowerCalc.complexWith E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_linear_factor fun env Φ v => (shared_term "d" (by decide) env Φ v).1⟩

theorem listRule28_v2fractional_real : CRule.HoldsFX listRule28.heads listRule28 .real :=
  ⟨by simp [Supported, listRule28.heads], fun E _ =>
    shared_by_parts (PowerCalc.realWith E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_linear_factor fun env Φ v => (shared_term "d" (by decide) env Φ v).1⟩

theorem listRule28_v2fractional_complex : CRule.HoldsFX listRule28.heads listRule28 .complex :=
  ⟨by simp [Supported, listRule28.heads], fun E _ =>
    shared_by_parts (PowerCalc.complexWith E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_linear_factor fun env Φ v => (shared_term "d" (by decide) env Φ v).1⟩

end

end OSR.Rubi.S6_7_6
