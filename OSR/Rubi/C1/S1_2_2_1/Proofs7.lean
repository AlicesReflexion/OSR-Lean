module

public import OSR.Rubi.C1.S1_2_2_1.Stated
public import OSR.Toolkit.BranchCutResult
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.ConstantFactor
public import OSR.Toolkit.CosecantReduction
public import OSR.Toolkit.General
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.RealRootSigns
public import OSR.Toolkit.RealRule
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! Variants of rules in section 1.2.2.1 that are refuted as RUBI prints them. -/

namespace OSR.Rubi.S1_2_2_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule22` with a change: the point x = 0 is left out (`excluded`: x), and the condition c ≠ 0 is
kept; the test b ≠ 0 is not needed. Without it: the integrand has a finite value at x = 0, but the
result or a new integrand divides by 0 there. -/
def rule22_nondegenerate : CRule := {rule22 with
  id := rule22.id ++ "_nondegenerate"
  conditions := [.ne (.var "c") (.int 0)]
  excluded := [.var "x"]}

/-- The heads `rule22_nondegenerate` uses, with their registered meanings. -/
def rule22_nondegenerate.heads : List OSR.HeadSem := []

theorem rule22_nondegenerate_v2fractional_real : CRule.HoldsFX rule22_nondegenerate.heads rule22_nondegenerate .real := by
  refine ⟨by simp [Supported, rule22_nondegenerate.heads], fun E _ => ⟨?_, ?_⟩⟩
  · intro env hc t _ e' he'
    obtain rfl := List.mem_singleton.1 he'
    exact (eventually_ne_zero_linear 0 (b := 1) one_ne_zero t).mono fun v hv =>
      ⟨trivial, by simpa [evalF, rule22_nondegenerate, rule22] using hv⟩
  change AntiderivHoldsUnderF (Interp.real.withExt E) (PowerExt.realWith E) "x" rule22_nondegenerate.conditions
    (away rule22.body [.var "x"]) rule22.result
  intro env hc t hF
  have hc0 : env "c" ≠ 0 := by
    simpa [CondF, DefinedF, evalF] using hc (.ne (.var "c") (.int 0)) (by simp [rule22_nondegenerate])
  have hF1 : ∀ᶠ v in 𝓝 t, v ≠ 0 ∧ 0 ≤ env "b" * v ^ 2 + env "c" * v ^ 4 := by
    refine hF.mono fun v hv => ?_
    obtain ⟨h1, h2⟩ := (definedF_away _ _ _ _ _).1 hv
    have h3 := h2 _ (List.mem_singleton_self _)
    simp [rule22, DefinedF, evalF, rootDefined_withExt, PowerExt.realWith] at h1 h3
    exact ⟨h3, h1⟩
  have ht := hF1.self_of_nhds.1
  have hpos : ∀ᶠ v in 𝓝 t, v ≠ 0 ∧ 0 < env "b" * v ^ 2 + env "c" * v ^ 4 :=
    hF1.eventually_nhds.mono fun v hv =>
      ⟨hv.self_of_nhds.1, quartic_pos_of_near hc0 hv.self_of_nhds.1 (hv.mono fun _ h => h.2)⟩
  rw [evalF_away]
  constructor
  · refine hpos.mono fun v hv => ?_
    simp [rule22, DefinedF, evalF, PowerExt.realWith]
    exact ⟨.inr (.inl hv.2), .inl ⟨hc0, hv.1⟩⟩
  · have d := hasDerivAt_three_halves hc0 ht hpos.self_of_nhds.2
    simp only [rule22, evalF, sqrt_withExt, PowerExt.realWith, Function.update_self, ne_eq,
      String.reduceEq, not_false_eq_true, Function.update_of_ne, Int.cast_ofNat, Int.cast_neg,
      Int.cast_one, Real.rpow_neg_one, Real.rpow_ofNat]
    exact d

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The power of a product where the two arguments cannot add up to more than a half turn. -/
theorem arg_add_mem {u w : ℂ} (h : (0 < u.im ∧ w.im < 0) ∨ (u.im < 0 ∧ 0 < w.im) ∨
    u.arg = 0 ∨ w.arg = 0) : u.arg + w.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
  have u1 := Complex.neg_pi_lt_arg u
  have u2 := Complex.arg_le_pi u
  have w1 := Complex.neg_pi_lt_arg w
  have w2 := Complex.arg_le_pi w
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h
  · have h3 := Complex.arg_nonneg_iff.2 h1.le
    have h4 := Complex.arg_neg_iff.2 h2
    exact ⟨by linarith, by linarith⟩
  · have h3 := Complex.arg_neg_iff.2 h1
    have h4 := Complex.arg_nonneg_iff.2 h2.le
    exact ⟨by linarith, by linarith⟩
  · rw [h, zero_add]
    exact ⟨w1, w2⟩
  · rw [h, add_zero]
    exact ⟨u1, u2⟩

/-- The two factors of `a + b X + c X²`: with an exponent `p` that is an integer, or with real
coefficients, `a > 0`, `d > 0`, and `c < 0`, the power splits. -/
theorem split_power {a b c d e X p q : ℂ} (hd : d ≠ 0) (he : e ≠ 0)
    (h : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = 0)
    (hs : (∃ k : ℤ, p = k) ∨ ∃ a' c' d' e' : ℝ, 0 < a' ∧ c' < 0 ∧ 0 < d' ∧
      a = a' ∧ c = c' ∧ d = d' ∧ e = e')
    (hU : d + e * X ∈ Complex.slitPlane ∨ d + e * X ≠ 0 ∧ ∃ k : ℤ, q = k)
    (hQ : a + b * X + c * X ^ 2 ∈ Complex.slitPlane ∨
      a + b * X + c * X ^ 2 ≠ 0 ∧ ∃ k : ℤ, p = k) :
    (d + e * X ∈ Complex.slitPlane ∨ d + e * X ≠ 0 ∧ ∃ k : ℤ, p + q = k) ∧
      (a * d⁻¹ + c * e⁻¹ * X ∈ Complex.slitPlane ∨ a * d⁻¹ + c * e⁻¹ * X ≠ 0 ∧ ∃ k : ℤ, p = k) ∧
      (d + e * X) ^ (p + q) * (a * d⁻¹ + c * e⁻¹ * X) ^ p =
        (d + e * X) ^ q * (a + b * X + c * X ^ 2) ^ p := by
  have eQ : a + b * X + c * X ^ 2 = (d + e * X) * (a * d⁻¹ + c * e⁻¹ * X) := by
    field_simp
    linear_combination -X * h
  have hQ0 : a + b * X + c * X ^ 2 ≠ 0 := hQ.elim Complex.slitPlane_ne_zero And.left
  rw [eQ] at hQ hQ0
  have hU0 := left_ne_zero_of_mul hQ0
  have hW0 := right_ne_zero_of_mul hQ0
  rw [eQ, Complex.cpow_add _ _ hU0]
  by_cases hp : ∃ k : ℤ, p = k
  · obtain ⟨k, rfl⟩ := hp
    refine ⟨hU.imp_right fun ⟨h, j, hj⟩ => ⟨h, k + j, by rw [hj]; push_cast; ring⟩,
      .inr ⟨hW0, k, rfl⟩, ?_⟩
    simp only [Complex.cpow_intCast, mul_zpow]
    ring
  obtain ⟨a', c', d', e', ha, hc, hd', rfl, rfl, rfl, rfl⟩ := hs.resolve_left hp
  have he' : e' ≠ 0 := by exact_mod_cast he
  have hr : c' * (e' ^ 2)⁻¹ < 0 := mul_neg_of_neg_of_pos hc (inv_pos.2 (by positivity))
  have eW : (a' : ℂ) * (d' : ℂ)⁻¹ + c' * (e' : ℂ)⁻¹ * X =
      ((a' * d'⁻¹ - c' * (e' ^ 2)⁻¹ * d' : ℝ) : ℂ) + ((c' * (e' ^ 2)⁻¹ : ℝ) : ℂ) * (d' + e' * X) := by
    push_cast
    field_simp
    ring
  have hs0 : 0 < a' * d'⁻¹ - c' * (e' ^ 2)⁻¹ * d' := by
    have := mul_pos ha (inv_pos.2 hd')
    have := mul_neg_of_neg_of_pos hr hd'
    linarith
  rw [eW] at hQ hW0 ⊢
  generalize a' * d'⁻¹ - c' * (e' ^ 2)⁻¹ * d' = s at *
  generalize c' * (e' ^ 2)⁻¹ = r at *
  generalize (d' : ℂ) + e' * X = U at *
  have him : ((s : ℂ) + (r : ℂ) * U).im = r * U.im := by simp
  have hre : ((s : ℂ) + (r : ℂ) * U).re = s + r * U.re := by simp
  have hQs := hQ.resolve_right fun h => hp h.2
  have hUs : U ∈ Complex.slitPlane := by
    by_contra hn
    rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hn
    have h1 : U = ((U.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hn.2])
    rw [h1] at hQs
    have h2 : 0 < s + r * U.re := by nlinarith [mul_nonneg_of_nonpos_of_nonpos hr.le hn.1]
    have h3 : ((U.re : ℝ) : ℂ) * ((s : ℂ) + r * ((U.re : ℝ) : ℂ)) =
        ((U.re * (s + r * U.re) : ℝ) : ℂ) := by push_cast; ring
    rw [h3, Complex.ofReal_mem_slitPlane] at hQs
    nlinarith
  have hW : (s : ℂ) + r * U ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff, him, hre]
    by_cases hi : U.im = 0
    · left
      have h1 : U = ((U.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hi])
      have h2 : 0 < U.re := by
        rw [h1, Complex.ofReal_mem_slitPlane] at hUs
        exact hUs
      rw [h1] at hQs
      have h3 : ((U.re : ℝ) : ℂ) * ((s : ℂ) + r * ((U.re : ℝ) : ℂ)) =
          ((U.re * (s + r * U.re) : ℝ) : ℂ) := by push_cast; ring
      rw [h3, Complex.ofReal_mem_slitPlane] at hQs
      exact (pos_iff_pos_of_mul_pos hQs).1 h2
    · exact .inr (mul_ne_zero hr.ne hi)
  refine ⟨.inl hUs, .inl hW, ?_⟩
  rw [Complex.mul_cpow (arg_add_mem ?_)]
  · ring
  rw [him]
  rcases lt_trichotomy U.im 0 with hi | hi | hi
  · exact .inr (.inl ⟨hi, mul_pos_of_neg_of_neg hr hi⟩)
  · refine .inr (.inr (.inl (Complex.arg_eq_zero_iff.2 ⟨?_, hi⟩)))
    exact ((Complex.mem_slitPlane_iff.1 hUs).resolve_right fun h => h hi).le
  · exact .inl ⟨hi, mul_neg_of_neg_of_pos hr hi⟩

/-- `rule10` with a change: the condition that p is an integer, or a > 0, d > 0, c < 0, and e² > 0
(so all are real numbers). This is sufficient, not exact: the arguments of the two factors then
never add up to more than π. Other parameters, for which this also holds, are not covered. Without
it: over ℂ (a + b xⁿ + c x²ⁿ)^p is not the product (d + e xⁿ)^p (a/d + c xⁿ/e)^p in an open region
if the arguments of the factors add up to more than π. Leaving out a curve does not help, because
the formula fails in a whole region, not only on a cut. -/
def rule10_real_constants_nondegenerate : CRule := {rule10 with
  id := rule10.id ++ "_real_constants_nondegenerate"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .or (.int (.var "p")) (.gt (.var "a") (.int 0)), .or (.int (.var "p")) (.gt (.var "d") (.int 0)), .or (.int (.var "p")) (.gt (.int 0) (.var "c")), .or (.int (.var "p")) (.gt (.pow (.var "e") (.int 2)) (.int 0)), .ne (.var "d") (.int 0), .ne (.var "e") (.int 0)]}

theorem rule10_real_constants_nondegenerate_fractional_complex : rule10_real_constants_nondegenerate.HoldsF .complex := by
  refine Laws.complex.reduction (derivative% rule10_real_constants_nondegenerate) rfl (by decide)
    fun env hc x hF => ?_
  simp only [rule10_real_constants_nondegenerate, rule10, List.cons_append, List.nil_append,     Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
    env "n2" = n2, env "p" = p, env "q" = q, env "u" = u at *
  obtain ⟨rfl, h, ha, hd, hc', he2, hd0, he0⟩ := hc
  have re : ∀ z : ℂ, z.im = 0 → z = ((z.re : ℝ) : ℂ) := fun z h =>
    Complex.ext (by simp) (by simp [h])
  have hs : (∃ k : ℤ, p = k) ∨ ∃ a' c' d' e' : ℝ, 0 < a' ∧ c' < 0 ∧ 0 < d' ∧
      a = a' ∧ c = c' ∧ d = d' ∧ e = e' := by
    by_cases hp : ∃ k : ℤ, p = k
    · exact .inl hp
    obtain ⟨-, a1, a2⟩ := ha.resolve_left hp
    obtain ⟨-, d1, d2⟩ := hd.resolve_left hp
    obtain ⟨c1, -, c2⟩ := hc'.resolve_left hp
    obtain ⟨-, e1, e2⟩ := he2.resolve_left hp
    have e3 : e.im = 0 := by
      simp only [pow_two, Complex.mul_im, Complex.mul_re, Complex.zero_re] at e1 e2
      have h1 : e.re * e.im = 0 := by linarith
      rcases mul_eq_zero.1 h1 with h2 | h2
      · rw [h2] at e2
        nlinarith [mul_self_nonneg e.im]
      · exact h2
    exact .inr ⟨a.re, c.re, d.re, e.re, a2, c2, d2, re a a1, re c c1, re d d1, re e e3⟩
  obtain ⟨⟨hx, hU⟩, -, hQ⟩ := hF
  have e2 : PowerExt.complex.pow x (2 * n) = PowerExt.complex.pow x n ^ 2 := by
    change x ^ (2 * n) = (x ^ n) ^ 2
    rw [← Complex.cpow_nat_mul]
    norm_num
  rw [e2] at hQ ⊢
  obtain ⟨k1, k2, k3⟩ := split_power hd0 he0 h hs hU hQ
  refine ⟨⟨⟨hx, k1⟩, ⟨hd0, he0, hx⟩, k2⟩, ?_⟩
  change u * (d + e * PowerExt.complex.pow x n) ^ (p + q) *
    (a * d⁻¹ + c * e⁻¹ * PowerExt.complex.pow x n) ^ p = u * (d + e * PowerExt.complex.pow x n) ^ q *
    (a + b * PowerExt.complex.pow x n + c * PowerExt.complex.pow x n ^ 2) ^ p
  linear_combination u * k3

end OSR.Rubi.S1_2_2_1
