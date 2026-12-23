module

public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.PowerSplit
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

/-! ### Corrected rules that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_2_7

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The result has the factor a^(-1/3) for the list's a^(1/3). -/
def rule53_corrected : CRule where
  id := "integration.rubi_1_2_1_2_r123_corrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:123"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1))))
  result := (.app2 .mul (.pow (.var "a") (.app2 .mul (.int (-1)) (.pow (.int 3) (.int (-1))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "e")) (.var "x")) (.pow (.var "d") (.int (-1))))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.var "e")) (.var "x")) (.pow (.var "d") (.int (-1))))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1)))))]
  independent := ["d", "e", "a", "c"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int 9) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.var "d") (.int 0),
    .gt (.var "a") (.int 0)]
  priority := 200686
  description := "RUBI 1.2.1.2 #123"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:123" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#123"

theorem third_not_int [CharZero 𝕜] (n : ℤ) : (1 * 3⁻¹ : 𝕜) ≠ n := by
  intro h
  have h1 : (3 * n : 𝕜) = 1 := by rw [← h]; norm_num
  have h2 : (3 * n : ℤ) = 1 := by exact_mod_cast h1
  omega

theorem rule53_corrected_linear [CharZero 𝕜] (L : Laws I P)
    (pos : ∀ u v p, I.lt 0 u → P.powDefined v p → P.powDefined (u * v) p)
    (inv : ∀ u, I.lt 0 u → I.lt 0 u⁻¹)
    (split : ∀ z p, P.powDefined ((1 - z) * (1 + z)) p → P.powDefined (1 - z) p ∧
      P.powDefined (1 + z) p ∧ P.pow ((1 - z) * (1 + z)) p = P.pow (1 - z) p * P.pow (1 + z) p) :
    AntiderivRecHoldsF I P "x" rule53_corrected.conditions rule53_corrected.body
      rule53_corrected.result rule53_corrected.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule53_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨h9, hd, ha⟩ := hc
  obtain ⟨hT, hne⟩ := hF
  replace hT := hT.resolve_left fun ⟨n, h, _⟩ => third_not_int n h
  obtain ⟨hD, -⟩ := mul_ne_zero_iff.1 hne
  have ha1 := L.pow_of_pos (p := 1 * 3⁻¹) ha
  have ha0 := L.pow.ne_zero _ _ ha1
  have hu : (1 - 3 * e * x * d⁻¹) * (1 + 3 * e * x * d⁻¹) = a⁻¹ * (a + c * x ^ 2) := by
    field_simp
    linear_combination -x ^ 2 * h9
  have hu1 : P.powDefined ((1 - 3 * e * x * d⁻¹) * (1 + 3 * e * x * d⁻¹)) (1 * 3⁻¹) := by
    rw [hu]
    exact pos _ _ _ (inv _ ha) hT
  have hT' : a + c * x ^ 2 = a * ((1 - 3 * e * x * d⁻¹) * (1 + 3 * e * x * d⁻¹)) := by
    rw [hu, mul_inv_cancel_left₀ ha0]
  obtain ⟨-, e1⟩ := L.alg.mul_base a _ (1 * 3⁻¹) (.inr ha) (hT' ▸ hT) hu1
  obtain ⟨d1, d2, e2⟩ := split _ _ hu1
  obtain ⟨d3, e3⟩ := L.shift (-1) 0 ha1 rfl (e := -1 * 3⁻¹) (by push_cast; ring) rfl
  have hs : (1 + -1 * 3 * e * x * d⁻¹ : 𝕜) = 1 - 3 * e * x * d⁻¹ := by ring
  rw [hs, hT', e1, e2, e3, zpow_zero, zpow_neg_one, mul_one]
  refine ⟨⟨⟨⟨hd, .inr d1⟩, hd, .inr d2⟩, mul_ne_zero (mul_ne_zero hD (L.pow_ne d1)) (L.pow_ne d2)⟩,
    .inr d3, ?_⟩
  simp only [mul_inv]
  ring

theorem rule53_corrected_fractional_real : rule53_corrected.HoldsF .real :=
  rule53_corrected_linear Laws.real pos_mul_real inv_pos_real split_one_sub_sq_real

theorem rule53_corrected_fractional_complex : rule53_corrected.HoldsF .complex :=
  rule53_corrected_linear Laws.complex pos_mul_complex inv_pos_complex split_one_sub_sq_complex

end

end OSR.Rubi.S1_1_2_7
