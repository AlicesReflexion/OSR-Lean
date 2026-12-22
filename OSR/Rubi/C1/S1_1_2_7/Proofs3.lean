module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1_2_6.Proofs
public import OSR.Rubi.C1.S1_1_2_7.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.LiteralSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_2_7

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem r1127c55_refute [CharZero K] (I : Interp K) : ¬ AntiderivRecHolds I "x" rule55.conditions rule55.body rule55.result rule55.integrals := by
  let sample := fun s:String => (1:K)
  apply not_antiderivRecHolds_integrand sample (1:K) ?_ ?_ ?_
  · norm_num [rule55,Defined,eval,Cond.Holds,sample,Toolkit.toInt_neg_one,Toolkit.toInt_zero,Toolkit.toInt_one,Toolkit.toInt_two,Toolkit.toInt_three,Toolkit.toInt_four]
  ·
    have h0 : ContinuousAt (fun z:K => 1+z) 1 := by fun_prop
    have v0 := h0.eventually_ne (by norm_num : (fun z:K => 1+z) 1 ≠ 0)
    filter_upwards [v0] with z v0
    norm_num [rule55,Defined,eval,Cond.Holds,sample,Toolkit.toInt_neg_one,Toolkit.toInt_zero,Toolkit.toInt_one,Toolkit.toInt_two,Toolkit.toInt_three,Toolkit.toInt_four] at *
    all_goals tauto
  · refine ⟨rule55.integrals[0], List.getElem_mem .., ?_⟩
    norm_num [rule55,Defined,eval,Cond.Holds,sample,Toolkit.toInt_neg_one,Toolkit.toInt_zero,Toolkit.toInt_one,Toolkit.toInt_two,Toolkit.toInt_three,Toolkit.toInt_four]

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule55_counterexample_real : ¬ rule55.Holds .real := r1127c55_refute _

/-- counterexample over ℂ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule55_counterexample_complex : ¬ rule55.Holds .complex := r1127c55_refute _

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

/-- 1.1.2.7 #68 fails over `ℝ` at `a = -1`, `b = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule60_fractional_counterexample_real : ¬rule60.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule60 h (by simp [rule60, List.lookup])
    (fun s => if s = "a" then -1 else if s = "b" then 4 else 1)
    (by real_defined [rule60])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule60, h0, h0.ne', pow_pos h0 2, Toolkit.real_pow_four v]
      have hn := Toolkit.power_bounds_near_one h1 h2
      real_near hn)
  real_defined [rule60] at hΦ

/-- 1.1.2.7 #71 fails over `ℝ` at `a = -1`, `b = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule63_fractional_counterexample_real : ¬rule63.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule63 h (by simp [rule63, List.lookup])
    (fun s => if s = "a" then -1 else if s = "b" then 4 else 1)
    (by real_defined [rule63])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule63, h0, h0.ne', pow_pos h0 2, Toolkit.real_pow_four v]
      have hn := Toolkit.power_bounds_near_one h1 h2
      real_near hn)
  real_defined [rule63] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

/-- 1.1.2.7 #64 fails over `ℝ` at `n = -2`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rule56_fractional_counterexample_real : ¬rule56.HoldsF .real := by
  intro h
  have hΦ := Toolkit.residual_integral_defined rule56 h
    (fun s => if s = "n" then -2 else 1)
    (by real_defined [rule56, Toolkit.real_toInt_halves_ne, Toolkit.halves_are_rational])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule56, h0, h0.ne', pow_pos h0 2, Toolkit.real_toInt_halves_ne, Toolkit.halves_are_rational])
  real_defined [rule56, substAtF, List.lookup, Toolkit.real_root_one_and_four, Toolkit.real_toInt_halves_ne, Toolkit.halves_are_rational]
    at hΦ

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule67_fractional_real : CRule.HoldsF rule67 .real :=
  antiderivSubstHoldsF_linear PowerCalc.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rule67_fractional_complex : CRule.HoldsF rule67 .complex :=
  antiderivSubstHoldsF_linear PowerCalc.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end

end OSR.Rubi.S1_1_2_7

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_2_7

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule64_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule64.conditions rule64.body rule64.result rule64.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule64, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨ha, ⟨ha0, hb⟩, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h3 : I.lt 0 (-1 * b * a⁻¹) := by
    rw [show -1 * b * a⁻¹ = -(b * a⁻¹) by ring]
    exact L.lt_neg _ hb
  have h4 := (L.root_of_pos _ h3).1
  have h5 := L.root_sq _ h4
  generalize I.root (-1 * b * a⁻¹) 2 = r at *
  have h6 : a + b * x ^ 2 = a * ((1 + r * x) * (1 + -1 * r * x)) := by
    have h7 : a * r ^ 2 = -b := by rw [h5]; field_simp
    linear_combination x ^ 2 * h7
  rw [h6] at h2 ⊢
  obtain ⟨h8, h9, h10⟩ := L.scale _ _ p (.inr ha) h2
  have h11 : I.lt 0 (1 : 𝕜) := by simpa using L.lt_nat 1 one_ne_zero
  have h12 := L.conj (1 + r * x) (1 + -1 * r * x) 1 1 p (.inr ⟨h11, h11⟩) (by ring)
  obtain ⟨h13, h14⟩ := h12.1.1 h9
  exact ⟨⟨⟨h1, ⟨ha0, h4⟩, h13⟩, ⟨ha0, h4⟩, h14⟩, h8, by rw [h10, h12.2 h9]; ring⟩

theorem rule64_fractional_real : rule64.HoldsF .real := rule64_linear NearLaws.real

theorem rule64_fractional_complex : rule64.HoldsF .complex := rule64_linear NearLaws.complex

end

end OSR.Rubi.S1_1_2_7
