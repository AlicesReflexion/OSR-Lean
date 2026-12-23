module

public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1_3_2.Lemmas
public import OSR.Rubi.C1.S1_1_3_2.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_2

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | exact Or.inl ⟨real_root_ne (by nlinarith), real_root_ne (by nlinarith)⟩
              | exact Or.inl (real_pow_ne _ (by nlinarith))
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 1.1.3.2 #36 fails over `ℝ` at `a = 1`, `b = -1`, `x = 0`: the integrand `x² / (1 - x⁴)^(1/4)`
is defined near `0`, and the integrand `(x² (1 - x⁴)^(1/4))⁻¹` of its integral is not defined
  at `0`. -/
theorem rule54_fractional_counterexample_real : ¬rule54.HoldsF .real := by
  intro h
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    rule54.conditions rule54.body
      rule54.result rule54.integrals at h
  have h' := h (fun s => if s = "a" then 1 else if s = "b" then -1 else 0) ?_ 0 ?_
  · simp [rule54, DefinedF, evalF, recEnv] at h'
    simp only [PowerCalc.real.pow_neg_one, Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_rpow_four] at h'
    have h0 := h'.1.2.self_of_nhds
    norm_num at h0
  · simp [rule54, CondF, DefinedF, evalF]
    simp only [PowerCalc.real.pow_neg_one]
    show -(1 : ℝ)⁻¹ < 0
    norm_num
  · simp [rule54, DefinedF, evalF]
    simp only [PowerCalc.real.pow_neg_one, Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_rpow_four]
    exact ⟨near0.mono fun x hx => Or.inr (Or.inl hx),
      near0.mono fun x hx => Or.inl (Real.rpow_pos_of_pos hx _).ne'⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.3.2 #35: raising `4⁻¹` by 1. -/
theorem rubi1132r35_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" rule53.conditions
      rule53.body rule53.result
      rule53.integrals := by
  intro env _ t hF
  simp [rule53, CondF, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [Toolkit.noInt_4 I, Toolkit.noInt_5_4 I, false_or] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 4) (5 * 4⁻¹) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬P.pow (a + b * x ^ 4) (5 * 4⁻¹) = 0 ∨ P.powDefined
    (P.pow (a + b * x ^ 4) (5 * 4⁻¹)) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_of_closed_neg_one hbb
    have := (PowerAlg.combo K al (1) (0) (1) (5 * 4⁻¹) hba hba (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬P.pow (a + b * x ^ 4) 4⁻¹ = 0 ∨ P.powDefined
    (2 * P.pow (a + b * x ^ 4) (4⁻¹)) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_of_closed_neg_one hbb
    have hbaw := al.ne_zero _ _ hba
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_id' t).fun_pow 3).fun_mul (((K.hasDerivAt_comp'
    (f := fun v => a + b * v ^ 4) hba.self_of_nhds ((((hasDerivAt_id' t).fun_pow 4).const_mul
    _).const_add _)).const_mul _).fun_inv (by grind))).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 4) (5 * 4⁻¹) = P.pow (a + b * t ^ 4) (4⁻¹) * (a + b * t ^ 4) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  generalize P.pow (a + b * t ^ 4) (5 * 4⁻¹) = W1 at *
  generalize P.pow (a + b * t ^ 4) (4⁻¹) = W2 at *
  generalize hz1 : a + b * t ^ 4 = z1 at *
  field_simp
  subst hz1
  grind

theorem rule53_fractional_real : rule53.HoldsF .real :=
  rubi1132r35_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real

theorem rule53_fractional_complex : rule53.HoldsF .complex :=
  rubi1132r35_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `5 / 4` is not an integer. -/
theorem not_int_five_fourths : ¬∃ k : ℤ, (5 : ℝ) * 4⁻¹ = k := by
  rintro ⟨k, hk⟩
  have h1 : (1 : ℤ) < k := by exact_mod_cast (show (1 : ℝ) < k by rw [← hk]; norm_num)
  have h2 : k < 2 := by exact_mod_cast (show (k : ℝ) < 2 by rw [← hk]; norm_num)
  omega

/-- 1.1.3.2 #23, recurrence for `x^m / (a + b x⁴)^(5/4)` with `b / a > 0` and `m = 4 k + 2`,
`k < 0`. -/
theorem rule26_fractional_real : rule26.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule26.conditions
    rule26.body rule26.result
      rule26.integrals
  intro env hcs t hF
  simp [rule26, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m at *
  simp only [K.pow_neg_one, Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_rpow_four] at *
  obtain ⟨⟨ha, -⟩, ⟨n, hn⟩, hneg⟩ := hcs
  have ha : a ≠ 0 := by rcases ha with h | h | h; exacts [h, h.ne', h.1]
  rw [Interp.real.toInt?_eq] at hn
  have hm : m = 4 * n + 2 := by linarith
  have hm1 : m + 1 ≠ 0 := by
    have h0 : (n : ℝ) < 0 := by rw [← hn]; exact hneg
    have h1 : n < 0 := by exact_mod_cast h0
    have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    rw [hm]
    exact ne_of_lt (by linarith)
  obtain ⟨hX, hQ5, -⟩ := hF
  have hX : ∀ᶠ x in 𝓝 t, x ≠ 0 := hX.mono fun x h => by rcases h with h | h; exacts [h.ne', h.1]
  have hQ : ∀ᶠ x in 𝓝 t, 0 < a + b * x ^ 4 := hQ5.mono fun x h => by
    rcases h with ⟨k, hk, -⟩ | h | ⟨-, h⟩
    · exact absurd ⟨k, (Interp.real.toInt?_eq _ _).1 hk⟩ not_int_five_fourths
    · exact h
    · exact absurd h not_int_five_fourths
  have ht0 := hX.self_of_nhds
  have hQ0 := hQ.self_of_nhds
  refine ⟨⟨hX.mono fun x h => Or.inr ⟨h, 4 * n + 6, by push_cast; linarith⟩,
    hQ.mono fun x h => Or.inr (Or.inl h),
    hQ.mono fun x h => Or.inl (Real.rpow_pos_of_pos h _).ne'⟩, fun Φ i1 => ⟨⟨⟨hX.mono fun x h =>
      Or.inr ⟨h, 4 * n + 3, by push_cast; linarith⟩, hQ.mono fun x h => Or.inr (Or.inl h),
    hQ.mono fun x h => Or.inl ⟨⟨ha, hm1⟩, (Real.rpow_pos_of_pos h _).ne'⟩⟩, Or.inl ⟨ha, hm1⟩⟩, ?_⟩⟩
  have dX := Real.hasDerivAt_rpow_const (p := m + 1) (Or.inl ht0)
  have dQq := (((hasDerivAt_pow 4 t).const_mul b).const_add a).rpow_const (p := 4⁻¹)
    (Or.inl hQ0.ne')
  have hR : (a + b * t ^ 4) ^ (4⁻¹ : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hQ0 _).ne'
  have hD : a * (m + 1) * (a + b * t ^ 4) ^ (4⁻¹ : ℝ) ≠ 0 := mul_ne_zero (mul_ne_zero ha hm1) hR
  have main := (dX.mul ((dQq.const_mul (a * (m + 1))).inv hD)).add
    (i1.const_mul (b * m * (a * (m + 1))⁻¹)).neg
  refine main.congr_deriv ?_
  simp only [Pi.inv_apply]
  rw [show m + 1 - 1 = m by ring, show m + 4 = m + ((4 : ℕ) : ℝ) by norm_num,
    Real.rpow_add_natCast ht0, Real.rpow_add_one ht0, show (5 : ℝ) * 4⁻¹ = 4⁻¹ + 1 by norm_num,
    Real.rpow_add hQ0, Real.rpow_one, Real.rpow_sub_one hQ0.ne']
  have hT : t ^ m ≠ 0 := by
    rw [hm, show 4 * (n : ℝ) + 2 = ((4 * n + 2 : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast]
    exact zpow_ne_zero _ ht0
  generalize (a + b * t ^ 4) ^ (4⁻¹ : ℝ) = R at hR ⊢
  generalize t ^ m = T at hT ⊢
  have hq := hQ0.ne'
  have hq' : t ^ 4 * b + a ≠ 0 := by rw [mul_comm, add_comm]; exact hq
  field_simp
  linear_combination (-(4 + 4 * m)) * mul_inv_cancel₀ hq'

end

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem rule47_linear {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule47.conditions rule47.body rule47.result rule47.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule47, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨ha, h1⟩, hr⟩ := hc
  obtain ⟨hW, hW0⟩ := hF
  refine ⟨⟨⟨hW, hW0⟩, ⟨ha, h1⟩, hW, hW0⟩, ⟨⟨⟨ha, h1⟩, hr⟩, ⟨ha, h1⟩, hr⟩, ?_⟩
  generalize I.root (b * a⁻¹) 2 = r at *
  generalize I.root (a + b * x ^ 4) 2 = W at *
  field_simp
  ring

theorem rule47_fractional_real : rule47.HoldsF .real := rule47_linear Laws.real

theorem rule47_fractional_complex : rule47.HoldsF .complex := rule47_linear Laws.complex

/-- 1.1.3.2 #97: the integrand is a linear combination of the two integrands. -/
theorem rule48_fractional_real : rule48.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule48.conditions
    rule48.body rule48.result
      rule48.integrals
  intro env hcs t hF
  simp [rule48, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_four, Toolkit.real_powDefined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hm, hb⟩ := hcs
  have ha : ¬a = 0 ∨ (0 < a ∨ a ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k) := Or.inl hm.ne
  have hl : 0 < -(b * a⁻¹) := neg_pos.2 (mul_neg_of_pos_of_neg hb (inv_lt_zero.2 hm))
  have q0 := (Real.sqrt_pos.2 hl).ne'
  have s0 := Toolkit.base_ne_zero_of_neg_one_power id h2.self_of_nhds
  refine ⟨⟨⟨h1, h2⟩, ⟨ha, hl.le⟩, h1, h2⟩, fun Φ i1 i2 => ⟨⟨⟨ha, hl.le⟩, Or.inl q0⟩, ?_⟩⟩
  refine ((i1.const_mul _).fun_add (i2.const_mul _).fun_neg).congr_deriv ?_
  generalize √(-(b * a⁻¹)) = q at *
  generalize √(a + b * t ^ 4) = S at *
  field_simp
  ring

theorem rule49_linear {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule49.conditions rule49.body rule49.result rule49.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule49, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨ha, h1⟩, hr⟩ := hc
  obtain ⟨hW, hW0⟩ := hF
  refine ⟨⟨⟨hW, hW0⟩, ⟨ha, h1⟩, hW, hW0⟩, ⟨⟨⟨ha, h1⟩, hr⟩, ⟨ha, h1⟩, hr⟩, ?_⟩
  generalize I.root (-1 * b * a⁻¹) 2 = r at *
  generalize I.root (a + b * x ^ 4) 2 = W at *
  field_simp
  ring

theorem rule49_fractional_real : rule49.HoldsF .real := rule49_linear Laws.real

theorem rule49_fractional_complex : rule49.HoldsF .complex := rule49_linear Laws.complex

end

end OSR.Rubi.S1_1_3_2

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_3_2

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- RUBI 1.1.3.2 #32, with a > 0, b > 0. -/
def rule32_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_2_r32_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.int 3) (.pow (.var "a") (.pow (.int 3) (.int (-1))))) (.pow (.var "b") (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 3) (.pow (.var "a") (.pow (.int 3) (.int (-1))))) (.pow (.var "b") (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.var "a") (.pow (.int 3) (.int (-1)))) (.app2 .mul (.pow (.var "b") (.pow (.int 3) (.int (-1)))) (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.pow (.var "a") (.pow (.int 3) (.int (-1)))) (.app2 .mul (.pow (.var "b") (.pow (.int 3) (.int (-1)))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.pow (.var "a") (.pow (.int 3) (.int (-1)))) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.pow (.int 3) (.int (-1))))) (.pow (.var "b") (.pow (.int 3) (.int (-1))))) (.var "x"))) (.app2 .mul (.pow (.pow (.var "b") (.pow (.int 3) (.int (-1)))) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .gt (.var "a") (.int 0),
    .gt (.var "b") (.int 0)]
  priority := 201061
  description := "RUBI 1.1.3.2 #32"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:32" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#32"

theorem rule32_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule32_nondegenerate.conditions rule32_nondegenerate.body rule32_nondegenerate.result rule32_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule32_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, Hg1, Hg2⟩ := hc
  have hn1 : P.pow a 3⁻¹ + P.pow b 3⁻¹ * x ≠ 0 := fun h => hF (by
    linear_combination (P.pow a 3⁻¹ ^ 2 - P.pow a 3⁻¹ * P.pow b 3⁻¹ * x + P.pow b 3⁻¹ ^ 2
        * x ^ 2) * h + -x ^ 3
        * L.pow_root (p := 3⁻¹) (L.pow_of_pos Hg2) 3 (by norm_num) + -1 * L.pow_root (p := 3⁻¹) (L.pow_of_pos Hg1) 3 (by norm_num))
  have hn2 : P.pow a 3⁻¹ + P.pow b 3⁻¹ * x ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn3 : P.pow a 3⁻¹ ^ 2 - P.pow a 3⁻¹ * P.pow b 3⁻¹ * x + P.pow b 3⁻¹ ^ 2
      * x ^ 2 ≠ 0 := fun h => hF (by
    linear_combination (P.pow a 3⁻¹ + P.pow b 3⁻¹ * x) * h + -x ^ 3
        * L.pow_root (p := 3⁻¹) (L.pow_of_pos Hg2) 3 (by norm_num) + -1 * L.pow_root (p := 3⁻¹) (L.pow_of_pos Hg1) 3 (by norm_num))
  have hn4 : P.pow a 3⁻¹ ^ 2 + -1 * P.pow a 3⁻¹ * P.pow b 3⁻¹ * x + P.pow b 3⁻¹ ^ 2
      * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨⟨⟨Or.inr (L.pow_of_pos Hg1), Or.inr (L.pow_of_pos Hg2)⟩, hn2⟩,
      ⟨Or.inr (L.pow_of_pos Hg1), Or.inr (L.pow_of_pos Hg2)⟩, ⟨⟨Or.inr (L.pow_of_pos Hg1),
      Or.inr (L.pow_of_pos Hg1), Or.inr (L.pow_of_pos Hg2)⟩, Or.inr (L.pow_of_pos Hg2)⟩, hn4⟩,
      ⟨⟨⟨Or.inr (L.pow_of_pos Hg1), Or.inr (L.pow_of_pos Hg2)⟩,
      mul_ne_zero (mul_ne_zero (by norm_num) ((L.pow_ne (L.pow_of_pos Hg1)))) ((L.pow_ne (L.pow_of_pos Hg2)))⟩, ⟨Or.inr (L.pow_of_pos Hg1), Or.inr (L.pow_of_pos Hg2)⟩, mul_ne_zero (mul_ne_zero (by norm_num) ((L.pow_ne (L.pow_of_pos Hg1)))) ((L.pow_ne (L.pow_of_pos Hg2)))⟩, ?_⟩
  have hx1 : P.pow a 3⁻¹ ≠ 0 := (L.pow_ne (L.pow_of_pos Hg1))
  have hx2 : P.pow b 3⁻¹ ≠ 0 := (L.pow_ne (L.pow_of_pos Hg2))
  have hs1 := L.pow_root (p := 3⁻¹) (L.pow_of_pos Hg1) 3 (by norm_num)
  have hs2 := L.pow_root (p := 3⁻¹) (L.pow_of_pos Hg2) 3 (by norm_num)
  generalize P.pow a 3⁻¹ = X1 at *
  generalize P.pow b 3⁻¹ = X2 at *
  obtain rfl : a = X1 ^ 3 := by linear_combination -hs1
  obtain rfl : b = X2 ^ 3 := by linear_combination -hs2
  generalize eD1 : X1 + X2 * x = D1 at *
  generalize eD2 : X1 ^ 2 + -1 * X1 * X2 * x + X2 ^ 2 * x ^ 2 = D2 at *
  generalize eD3 : (X1 ^ 3) + (X2 ^ 3) * x ^ 3 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule32_nondegenerate_fractional_real : rule32_nondegenerate.HoldsF .real := rule32_nondegenerate_linear Laws.real

theorem rule32_nondegenerate_fractional_complex : rule32_nondegenerate.HoldsF .complex := rule32_nondegenerate_linear Laws.complex

/-- RUBI 1.1.3.2 #34, with b a^(-1) > 0. -/
def rule52_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_2_r34_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 8)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1))))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1))))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 8)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1))))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 8)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .gt (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 0)]
  priority := 201078
  description := "RUBI 1.1.3.2 #34"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:34" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#34"

theorem rule52_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule52_nondegenerate.conditions rule52_nondegenerate.body rule52_nondegenerate.result rule52_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule52_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, Hg1⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  refine ⟨⟨⟨⟨H1, Or.inr (L.pow_of_pos Hg1)⟩, H4, H5⟩, ⟨H1, Or.inr (L.pow_of_pos Hg1)⟩, H4, H5⟩,
      ⟨⟨⟨H1, Or.inr (L.pow_of_pos Hg1)⟩,
      mul_ne_zero (by norm_num) ((L.pow_ne (L.pow_of_pos Hg1)))⟩, ⟨H1, Or.inr (L.pow_of_pos Hg1)⟩,
      mul_ne_zero (by norm_num) ((L.pow_ne (L.pow_of_pos Hg1)))⟩, ?_⟩
  have hx1 : P.pow (b * a⁻¹) 4⁻¹ ≠ 0 := (L.pow_ne (L.pow_of_pos Hg1))
  generalize P.pow (b * a⁻¹) 4⁻¹ = X1 at *
  generalize I.root (a + b * x ^ 8) 2 = X2 at *
  field_simp
  ring

theorem rule52_nondegenerate_fractional_real : rule52_nondegenerate.HoldsF .real := rule52_nondegenerate_linear Laws.real

theorem rule52_nondegenerate_fractional_complex : rule52_nondegenerate.HoldsF .complex := rule52_nondegenerate_linear Laws.complex

end

end OSR.Rubi.S1_1_3_2
