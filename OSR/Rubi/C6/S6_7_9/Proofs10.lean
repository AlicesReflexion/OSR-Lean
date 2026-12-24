module

public import OSR.Rubi.C6.S6_7_9.Stated
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.9: quotients by `a + b sinh` and `a + b cosh` as linear combinations, for all exponents -/

namespace OSR.Rubi.S6_7_9

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule11_listRule11_linear (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule11_listRule11.conditions rule11_listRule11.body rule11_listRule11.result rule11_listRule11.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule11_listRule11, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨⟨Hm, Dtanh, Hn⟩, -, H0⟩ := hF
  have zN := L.pow.ne_zero _ _ Hn
  have hN := L.shift (e := n + -1 * 1) (r := P.pow (I.fn .tanh (c + d * x)) n * (I.fn .tanh (c + d * x))⁻¹) 1 (-1) Hn rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have nC := L.fn.tanh_ne _ Dtanh
  have dC := L.fn.sech_of _ nC
  have dc := L.cosh_defined (c + d * x)
  have ds := L.sinh_defined (c + d * x)
  simp only [hN.2]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (I.fn .tanh (c + d * x)) n = N at *
  simp only [L.fn.sech_eq, L.fn.tanh_eq] at *
  generalize I.fn .sinh (c + d * x) = S at *
  generalize I.fn .cosh (c + d * x) = C at *
  generalize P.pow (e + f * x) m = M at *
  have n0 := left_ne_zero_of_mul zN
  field_simp
  ring

theorem rule11_listRule11_fractional_real : rule11_listRule11.HoldsF .real := rule11_listRule11_linear .real

theorem rule11_listRule11_fractional_complex : rule11_listRule11.HoldsF .complex := rule11_listRule11_linear .complex

theorem rule12_listRule12_linear (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule12_listRule12.conditions rule12_listRule12.body rule12_listRule12.result rule12_listRule12.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule12_listRule12, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨⟨Hm, Dcoth, Hn⟩, -, H0⟩ := hF
  have zN := L.pow.ne_zero _ _ Hn
  have hN := L.shift (e := n + -1 * 1) (r := P.pow (I.fn .coth (c + d * x)) n * (I.fn .coth (c + d * x))⁻¹) 1 (-1) Hn rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have nS := L.fn.coth_ne _ Dcoth
  have dS := L.fn.csch_of _ nS
  have dc := L.cosh_defined (c + d * x)
  have ds := L.sinh_defined (c + d * x)
  simp only [hN.2]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (I.fn .coth (c + d * x)) n = N at *
  simp only [L.fn.coth_eq, L.fn.csch_eq] at *
  generalize I.fn .sinh (c + d * x) = S at *
  generalize I.fn .cosh (c + d * x) = C at *
  generalize P.pow (e + f * x) m = M at *
  have n0 := left_ne_zero_of_mul zN
  field_simp
  ring

theorem rule12_listRule12_fractional_real : rule12_listRule12.HoldsF .real := rule12_listRule12_linear .real

theorem rule12_listRule12_fractional_complex : rule12_listRule12.HoldsF .complex := rule12_listRule12_linear .complex

theorem rule13_linear (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule13.conditions rule13.body rule13.result rule13.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule13, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨⟨Hm, Dcoth, Hn⟩, -, H0⟩ := hF
  have zN := L.pow.ne_zero _ _ Hn
  have hN := L.shift (e := n + -1 * 1) (r := P.pow (I.fn .coth (c + d * x)) n * (I.fn .coth (c + d * x))⁻¹) 1 (-1) Hn rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have nS := L.fn.coth_ne _ Dcoth
  have dS := L.fn.csch_of _ nS
  have dc := L.cosh_defined (c + d * x)
  have ds := L.sinh_defined (c + d * x)
  simp only [hN.2]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (I.fn .coth (c + d * x)) n = N at *
  simp only [L.fn.coth_eq] at *
  generalize I.fn .sinh (c + d * x) = S at *
  generalize I.fn .cosh (c + d * x) = C at *
  generalize P.pow (e + f * x) m = M at *
  have n0 := left_ne_zero_of_mul zN
  field_simp
  ring

theorem rule13_fractional_real : rule13.HoldsF .real := rule13_linear .real

theorem rule13_fractional_complex : rule13.HoldsF .complex := rule13_linear .complex

theorem rule17_linear (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule17.conditions rule17.body rule17.result rule17.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule17, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨⟨Hm, Dsech, Hn⟩, -, H0⟩ := hF
  have zN := L.pow.ne_zero _ _ Hn
  have hN := L.shift (e := n + -1 * 2) (r := P.pow (I.fn .sech (c + d * x)) n * (I.fn .sech (c + d * x) ^ 2)⁻¹) 1 (-2) Hn rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have nC := L.fn.sech_ne _ Dsech
  have dC := L.fn.sech_of _ nC
  have dc := L.cosh_defined (c + d * x)
  have ds := L.sinh_defined (c + d * x)
  simp only [hN.2]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (I.fn .sech (c + d * x)) n = N at *
  simp only [L.fn.sech_eq] at *
  have hr := L.fn.hsq (c + d * x)
  have hq := hc.2
  generalize I.fn .sinh (c + d * x) = S at *
  generalize I.fn .cosh (c + d * x) = C at *
  generalize P.pow (e + f * x) m = M at *
  field_simp
  ring_nf
  simp only [hr]
  ring

theorem rule17_fractional_real : rule17.HoldsF .real := rule17_linear .real

theorem rule17_fractional_complex : rule17.HoldsF .complex := rule17_linear .complex

theorem rule18_linear (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule18.conditions rule18.body rule18.result rule18.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule18, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨⟨Hm, Dcsch, Hn⟩, -, H0⟩ := hF
  have zN := L.pow.ne_zero _ _ Hn
  have hN := L.shift (e := n + -1 * 2) (r := P.pow (I.fn .csch (c + d * x)) n * (I.fn .csch (c + d * x) ^ 2)⁻¹) 1 (-2) Hn rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have nS := L.fn.csch_ne _ Dcsch
  have dS := L.fn.csch_of _ nS
  have dc := L.cosh_defined (c + d * x)
  have ds := L.sinh_defined (c + d * x)
  simp only [hN.2]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (I.fn .csch (c + d * x)) n = N at *
  simp only [L.fn.csch_eq] at *
  have hr := L.fn.hsq (c + d * x)
  have hq : a ^ 2 - b ^ 2 ≠ 0 := fun h => hc.2 (by linear_combination h)
  rw [show a ^ 2 + -1 * b ^ 2 = a ^ 2 - b ^ 2 by ring]
  generalize I.fn .sinh (c + d * x) = S at *
  generalize I.fn .cosh (c + d * x) = C at *
  generalize P.pow (e + f * x) m = M at *
  field_simp
  ring_nf
  simp only [hr]
  ring

theorem rule18_fractional_real : rule18.HoldsF .real := rule18_linear .real

theorem rule18_fractional_complex : rule18.HoldsF .complex := rule18_linear .complex

theorem rule19_listRule19_linear (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule19_listRule19.conditions rule19_listRule19.body rule19_listRule19.result rule19_listRule19.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule19_listRule19, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨⟨Hm, Dcsch, Hn⟩, -, H0⟩ := hF
  have zN := L.pow.ne_zero _ _ Hn
  have hN := L.shift (e := n + -1 * 1) (r := P.pow (I.fn .csch (c + d * x)) n * (I.fn .csch (c + d * x))⁻¹) 1 (-1) Hn rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have nS := L.fn.csch_ne _ Dcsch
  have dS := L.fn.csch_of _ nS
  have dc := L.cosh_defined (c + d * x)
  have ds := L.sinh_defined (c + d * x)
  simp only [hN.2]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (I.fn .csch (c + d * x)) n = N at *
  simp only [L.fn.csch_eq] at *
  generalize I.fn .sinh (c + d * x) = S at *
  generalize I.fn .cosh (c + d * x) = C at *
  generalize P.pow (e + f * x) m = M at *
  field_simp
  ring

theorem rule19_listRule19_fractional_real : rule19_listRule19.HoldsF .real := rule19_listRule19_linear .real

theorem rule19_listRule19_fractional_complex : rule19_listRule19.HoldsF .complex := rule19_listRule19_linear .complex

theorem rule20_listRule20_linear (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule20_listRule20.conditions rule20_listRule20.body rule20_listRule20.result rule20_listRule20.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule20_listRule20, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨⟨Hm, Dsech, Hn⟩, -, H0⟩ := hF
  have zN := L.pow.ne_zero _ _ Hn
  have hN := L.shift (e := n + -1 * 1) (r := P.pow (I.fn .sech (c + d * x)) n * (I.fn .sech (c + d * x))⁻¹) 1 (-1) Hn rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have nC := L.fn.sech_ne _ Dsech
  have dC := L.fn.sech_of _ nC
  have dc := L.cosh_defined (c + d * x)
  have ds := L.sinh_defined (c + d * x)
  simp only [hN.2]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (I.fn .sech (c + d * x)) n = N at *
  simp only [L.fn.sech_eq] at *
  generalize I.fn .sinh (c + d * x) = S at *
  generalize I.fn .cosh (c + d * x) = C at *
  generalize P.pow (e + f * x) m = M at *
  field_simp
  ring

theorem rule20_listRule20_fractional_real : rule20_listRule20.HoldsF .real := rule20_listRule20_linear .real

theorem rule20_listRule20_fractional_complex : rule20_listRule20.HoldsF .complex := rule20_listRule20_linear .complex

theorem rule26_listRule26_linear (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule26_listRule26.conditions rule26_listRule26.body rule26_listRule26.result rule26_listRule26.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule26_listRule26, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨⟨Hm, -, Hp⟩, Dcoth, Hn⟩, -, H0⟩ := hF
  have zZ := L.pow.ne_zero _ _ Hp
  have hZ := L.shift (e := p + -1 * 1) (r := P.pow (I.fn .cosh (c + d * x)) p * (I.fn .cosh (c + d * x))⁻¹) 1 (-1) Hp rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have zN := L.pow.ne_zero _ _ Hn
  have nS := L.fn.coth_ne _ Dcoth
  have dS := L.fn.csch_of _ nS
  have dc := L.cosh_defined (c + d * x)
  have ds := L.sinh_defined (c + d * x)
  simp only [hZ.2]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (I.fn .cosh (c + d * x)) p = Z at *
  generalize P.pow (I.fn .coth (c + d * x)) n = N at *
  simp only [L.fn.coth_eq] at *
  generalize I.fn .sinh (c + d * x) = S at *
  generalize I.fn .cosh (c + d * x) = C at *
  generalize P.pow (e + f * x) m = M at *
  have n0 := left_ne_zero_of_mul zN
  field_simp
  ring

theorem rule26_listRule26_fractional_real : rule26_listRule26.HoldsF .real := rule26_listRule26_linear .real

theorem rule26_listRule26_fractional_complex : rule26_listRule26.HoldsF .complex := rule26_listRule26_linear .complex

theorem rule27_listRule27_linear (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule27_listRule27.conditions rule27_listRule27.body rule27_listRule27.result rule27_listRule27.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule27_listRule27, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨⟨Hm, Dsech, Hp⟩, Dtanh, Hn⟩, -, H0⟩ := hF
  have zZ := L.pow.ne_zero _ _ Hp
  have hZ := L.shift (e := p + 1) (r := P.pow (I.fn .sech (c + d * x)) p * I.fn .sech (c + d * x)) 1 (1) Hp rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have zN := L.pow.ne_zero _ _ Hn
  have hN := L.shift (e := n + -1 * 1) (r := P.pow (I.fn .tanh (c + d * x)) n * (I.fn .tanh (c + d * x))⁻¹) 1 (-1) Hn rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have nC := L.fn.sech_ne _ Dsech
  have dC := L.fn.sech_of _ nC
  have dc := L.cosh_defined (c + d * x)
  have ds := L.sinh_defined (c + d * x)
  simp only [hZ.2, hN.2]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (I.fn .sech (c + d * x)) p = Z at *
  generalize P.pow (I.fn .tanh (c + d * x)) n = N at *
  simp only [L.fn.sech_eq, L.fn.tanh_eq] at *
  generalize I.fn .sinh (c + d * x) = S at *
  generalize I.fn .cosh (c + d * x) = C at *
  generalize P.pow (e + f * x) m = M at *
  have n0 := left_ne_zero_of_mul zN
  field_simp
  ring

theorem rule27_listRule27_fractional_real : rule27_listRule27.HoldsF .real := rule27_listRule27_linear .real

theorem rule27_listRule27_fractional_complex : rule27_listRule27.HoldsF .complex := rule27_listRule27_linear .complex

theorem rule28_listRule28_linear (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule28_listRule28.conditions rule28_listRule28.body rule28_listRule28.result rule28_listRule28.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule28_listRule28, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨⟨Hm, Dcsch, Hp⟩, Dcoth, Hn⟩, -, H0⟩ := hF
  have zZ := L.pow.ne_zero _ _ Hp
  have hZ := L.shift (e := p + 1) (r := P.pow (I.fn .csch (c + d * x)) p * I.fn .csch (c + d * x)) 1 (1) Hp rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have zN := L.pow.ne_zero _ _ Hn
  have hN := L.shift (e := n + -1 * 1) (r := P.pow (I.fn .coth (c + d * x)) n * (I.fn .coth (c + d * x))⁻¹) 1 (-1) Hn rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have nS := L.fn.coth_ne _ Dcoth
  have dS := L.fn.csch_of _ nS
  have dc := L.cosh_defined (c + d * x)
  have ds := L.sinh_defined (c + d * x)
  simp only [hZ.2, hN.2]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (I.fn .csch (c + d * x)) p = Z at *
  generalize P.pow (I.fn .coth (c + d * x)) n = N at *
  simp only [L.fn.coth_eq, L.fn.csch_eq] at *
  generalize I.fn .sinh (c + d * x) = S at *
  generalize I.fn .cosh (c + d * x) = C at *
  generalize P.pow (e + f * x) m = M at *
  have n0 := left_ne_zero_of_mul zN
  field_simp
  ring

theorem rule28_listRule28_fractional_real : rule28_listRule28.HoldsF .real := rule28_listRule28_linear .real

theorem rule28_listRule28_fractional_complex : rule28_listRule28.HoldsF .complex := rule28_listRule28_linear .complex

theorem rule29_listRule29_linear (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule29_listRule29.conditions rule29_listRule29.body rule29_listRule29.result rule29_listRule29.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule29_listRule29, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨⟨Hm, -, Hp⟩, Dcoth, Hn⟩, -, H0⟩ := hF
  have zZ := L.pow.ne_zero _ _ Hp
  have hZ := L.shift (e := p + 1) (r := P.pow (I.fn .cosh (c + d * x)) p * I.fn .cosh (c + d * x)) 1 (1) Hp rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have zN := L.pow.ne_zero _ _ Hn
  have hN := L.shift (e := n + -1 * 1) (r := P.pow (I.fn .coth (c + d * x)) n * (I.fn .coth (c + d * x))⁻¹) 1 (-1) Hn rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have nS := L.fn.coth_ne _ Dcoth
  have dS := L.fn.csch_of _ nS
  have dc := L.cosh_defined (c + d * x)
  have ds := L.sinh_defined (c + d * x)
  simp only [hZ.2, hN.2]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (I.fn .cosh (c + d * x)) p = Z at *
  generalize P.pow (I.fn .coth (c + d * x)) n = N at *
  simp only [L.fn.coth_eq] at *
  generalize I.fn .sinh (c + d * x) = S at *
  generalize I.fn .cosh (c + d * x) = C at *
  generalize P.pow (e + f * x) m = M at *
  have n0 := left_ne_zero_of_mul zN
  field_simp
  ring

theorem rule29_listRule29_fractional_real : rule29_listRule29.HoldsF .real := rule29_listRule29_linear .real

theorem rule29_listRule29_fractional_complex : rule29_listRule29.HoldsF .complex := rule29_listRule29_linear .complex

theorem rule31_linear (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule31.conditions rule31.body rule31.result rule31.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule31, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨⟨Hm, Dcsch, Hp⟩, Dcoth, Hn⟩, -, H0⟩ := hF
  have zZ := L.pow.ne_zero _ _ Hp
  have hZ := L.shift (e := p + -1 * 1) (r := P.pow (I.fn .csch (c + d * x)) p * (I.fn .csch (c + d * x))⁻¹) 1 (-1) Hp rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have zN := L.pow.ne_zero _ _ Hn
  have nS := L.fn.coth_ne _ Dcoth
  have dS := L.fn.csch_of _ nS
  have dc := L.cosh_defined (c + d * x)
  have ds := L.sinh_defined (c + d * x)
  simp only [hZ.2]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (I.fn .csch (c + d * x)) p = Z at *
  generalize P.pow (I.fn .coth (c + d * x)) n = N at *
  simp only [L.fn.coth_eq, L.fn.csch_eq] at *
  generalize I.fn .sinh (c + d * x) = S at *
  generalize I.fn .cosh (c + d * x) = C at *
  generalize P.pow (e + f * x) m = M at *
  have n0 := left_ne_zero_of_mul zN
  field_simp
  ring

theorem rule31_fractional_real : rule31.HoldsF .real := rule31_linear .real

theorem rule31_fractional_complex : rule31.HoldsF .complex := rule31_linear .complex

theorem rule32_listRule32_linear (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule32_listRule32.conditions rule32_listRule32.body rule32_listRule32.result rule32_listRule32.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule32_listRule32, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨⟨Hm, Dsech, Hp⟩, Dtanh, Hn⟩, -, H0⟩ := hF
  have zZ := L.pow.ne_zero _ _ Hp
  have hZ := L.shift (e := p + -1 * 1) (r := P.pow (I.fn .sech (c + d * x)) p * (I.fn .sech (c + d * x))⁻¹) 1 (-1) Hp rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have zN := L.pow.ne_zero _ _ Hn
  have nC := L.fn.sech_ne _ Dsech
  have dC := L.fn.sech_of _ nC
  have dc := L.cosh_defined (c + d * x)
  have ds := L.sinh_defined (c + d * x)
  simp only [hZ.2]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (I.fn .sech (c + d * x)) p = Z at *
  generalize P.pow (I.fn .tanh (c + d * x)) n = N at *
  simp only [L.fn.sech_eq, L.fn.tanh_eq] at *
  generalize I.fn .sinh (c + d * x) = S at *
  generalize I.fn .cosh (c + d * x) = C at *
  generalize P.pow (e + f * x) m = M at *
  have n0 := left_ne_zero_of_mul zN
  field_simp
  ring

theorem rule32_listRule32_fractional_real : rule32_listRule32.HoldsF .real := rule32_listRule32_linear .real

theorem rule32_listRule32_fractional_complex : rule32_listRule32.HoldsF .complex := rule32_listRule32_linear .complex

theorem rule33_listRule33_linear (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule33_listRule33.conditions rule33_listRule33.body rule33_listRule33.result rule33_listRule33.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule33_listRule33, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨⟨Hm, Dsech, Hp⟩, Dcsch, Hn⟩, -, H0⟩ := hF
  have zZ := L.pow.ne_zero _ _ Hp
  have zN := L.pow.ne_zero _ _ Hn
  have hN := L.shift (e := n + -1 * 1) (r := P.pow (I.fn .csch (c + d * x)) n * (I.fn .csch (c + d * x))⁻¹) 1 (-1) Hn rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have nS := L.fn.csch_ne _ Dcsch
  have nC := L.fn.sech_ne _ Dsech
  have dC := L.fn.sech_of _ nC
  have dS := L.fn.csch_of _ nS
  have dc := L.cosh_defined (c + d * x)
  have ds := L.sinh_defined (c + d * x)
  simp only [hN.2]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (I.fn .sech (c + d * x)) p = Z at *
  generalize P.pow (I.fn .csch (c + d * x)) n = N at *
  simp only [L.fn.csch_eq, L.fn.sech_eq] at *
  generalize I.fn .sinh (c + d * x) = S at *
  generalize I.fn .cosh (c + d * x) = C at *
  generalize P.pow (e + f * x) m = M at *
  field_simp
  ring

theorem rule33_listRule33_fractional_real : rule33_listRule33.HoldsF .real := rule33_listRule33_linear .real

theorem rule33_listRule33_fractional_complex : rule33_listRule33.HoldsF .complex := rule33_listRule33_linear .complex

theorem rule34_listRule34_linear (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule34_listRule34.conditions rule34_listRule34.body rule34_listRule34.result rule34_listRule34.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule34_listRule34, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨⟨Hm, Dcsch, Hp⟩, Dsech, Hn⟩, -, H0⟩ := hF
  have zZ := L.pow.ne_zero _ _ Hp
  have zN := L.pow.ne_zero _ _ Hn
  have hN := L.shift (e := n + -1 * 1) (r := P.pow (I.fn .sech (c + d * x)) n * (I.fn .sech (c + d * x))⁻¹) 1 (-1) Hn rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have nS := L.fn.csch_ne _ Dcsch
  have nC := L.fn.sech_ne _ Dsech
  have dC := L.fn.sech_of _ nC
  have dS := L.fn.csch_of _ nS
  have dc := L.cosh_defined (c + d * x)
  have ds := L.sinh_defined (c + d * x)
  simp only [hN.2]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (I.fn .csch (c + d * x)) p = Z at *
  generalize P.pow (I.fn .sech (c + d * x)) n = N at *
  simp only [L.fn.csch_eq, L.fn.sech_eq] at *
  generalize I.fn .sinh (c + d * x) = S at *
  generalize I.fn .cosh (c + d * x) = C at *
  generalize P.pow (e + f * x) m = M at *
  field_simp
  ring

theorem rule34_listRule34_fractional_real : rule34_listRule34.HoldsF .real := rule34_listRule34_linear .real

theorem rule34_listRule34_fractional_complex : rule34_listRule34.HoldsF .complex := rule34_listRule34_linear .complex

end

end OSR.Rubi.S6_7_9
