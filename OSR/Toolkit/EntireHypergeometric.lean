module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

/-!
# The entire generalized hypergeometric functions

Mathlib's `Complex.regularizedHGFun a b` is `pFq(a; b; z) / ∏ Γ(b)`, an entire function if there are
at most as many upper parameters `a` as lower ones `b`.  `hypergeometricPFQ` multiplies the gamma
factors back, `Σ (a₁)ₙ … (a_p)ₙ / ((b₁)ₙ … (b_q)ₙ n!) zⁿ`.

`mul_deriv_add_regularizedHGFun`: a pair of parameters `s; s + 1` is removed by one derivative,
`z F' + s F = G`, where `G` is the regularized function without the pair (the regularization turns the
factor `s` of the usual formula into `1`).  RUBI's rules use nothing else.
-/

namespace OSR.Toolkit

open Complex Filter Topology

/-- The coefficients of an entire hypergeometric series, against any power. -/
theorem summable_norm_regularizedHGFunCoeff {a b : Multiset ℂ} (h : a.card ≤ b.card) (R : ℝ) :
    Summable fun n => ‖regularizedHGFunCoeff a b n‖ * |R| ^ n := by
  have := (regularizedHGFunSeries a b).summable_norm_mul_pow (r := ⟨|R|, abs_nonneg R⟩)
    (by rw [radius_regularizedHGFunSeries_eq_top h]; exact ENNReal.coe_lt_top)
  simp only [regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_norm] at this
  exact this

theorem hasSum_regularizedHGFun {a b : Multiset ℂ} (h : a.card ≤ b.card) (z : ℂ) :
    HasSum (fun n => regularizedHGFunCoeff a b n * z ^ n) (regularizedHGFun a b z) := by
  have h1 : Summable fun n => regularizedHGFunCoeff a b n * z ^ n :=
    .of_norm (by simpa using summable_norm_regularizedHGFunCoeff h ‖z‖)
  convert h1.hasSum using 1
  simp [regularizedHGFun, FormalMultilinearSeries.sum, mul_comm]

/-- The derivative, term by term. -/
theorem hasSum_deriv_regularizedHGFun {a b : Multiset ℂ} (h : a.card ≤ b.card) (z : ℂ) :
    HasSum (fun n : ℕ => regularizedHGFunCoeff a b n * (n * z ^ (n - 1)))
      (deriv (regularizedHGFun a b) z) := by
  set c := regularizedHGFunCoeff a b
  set R : ℝ := ‖z‖ + 1
  have hR : 0 < R := by positivity
  have hu : Summable fun n : ℕ => (n : ℝ) * ‖c n‖ * R ^ (n - 1) := by
    refine .of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((summable_norm_regularizedHGFunCoeff h (2 * R)).mul_left R⁻¹)
    rcases n with _ | n
    · simp; positivity
    have h2 : ((n + 1 : ℕ) : ℝ) ≤ 2 ^ (n + 1) := by exact_mod_cast Nat.lt_two_pow_self.le
    rw [abs_of_pos (by positivity), mul_pow, Nat.add_sub_cancel]
    calc ((n + 1 : ℕ) : ℝ) * ‖c (n + 1)‖ * R ^ n
        ≤ 2 ^ (n + 1) * ‖c (n + 1)‖ * R ^ n := by gcongr
      _ = R⁻¹ * (‖c (n + 1)‖ * (2 ^ (n + 1) * R ^ (n + 1))) := by field_simp; ring
  have hz : z ∈ Metric.ball (0 : ℂ) R := by simp [R]
  have hs : ∀ (n : ℕ) (y : ℂ), y ∈ Metric.ball (0 : ℂ) R →
      HasDerivAt (fun y => c n * y ^ n) (c n * (n * y ^ (n - 1))) y := fun n y _ =>
    (hasDerivAt_pow n y).const_mul _
  have hb : ∀ (n : ℕ) (y : ℂ), y ∈ Metric.ball (0 : ℂ) R →
      ‖c n * (n * y ^ (n - 1))‖ ≤ (n : ℝ) * ‖c n‖ * R ^ (n - 1) := fun n y hy => by
    have : ‖y‖ ≤ R := by simpa using (mem_ball_zero_iff.1 hy).le
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    calc ‖c n‖ * (n * ‖y‖ ^ (n - 1)) ≤ ‖c n‖ * (n * R ^ (n - 1)) := by gcongr
      _ = _ := by ring
  have hd := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) R).isPreconnected hs hb (Metric.mem_ball_self hR)
    (hasSum_regularizedHGFun h 0).summable hz
  have he : (fun y => ∑' n, c n * y ^ n) = regularizedHGFun a b :=
    funext fun y => (hasSum_regularizedHGFun h y).tsum_eq
  rw [he] at hd
  have hsum : Summable fun n : ℕ => c n * (n * z ^ (n - 1)) :=
    .of_norm_bounded hu fun n => hb n z hz
  rw [hd.deriv]
  exact hsum.hasSum

theorem hasSum_mul_deriv_regularizedHGFun {a b : Multiset ℂ} (h : a.card ≤ b.card) (z : ℂ) :
    HasSum (fun n : ℕ => (n : ℂ) * regularizedHGFunCoeff a b n * z ^ n)
      (z * deriv (regularizedHGFun a b) z) := by
  refine ((hasSum_deriv_regularizedHGFun h z).mul_left z).congr_fun fun n => ?_
  rcases n with _ | n
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]; ring

theorem hasDerivAt_regularizedHGFun {a b : Multiset ℂ} (h : a.card ≤ b.card) (z : ℂ) :
    HasDerivAt (regularizedHGFun a b) (deriv (regularizedHGFun a b) z) z :=
  (analyticAt_regularizedHGFun_of_card_le h z).differentiableAt.hasDerivAt

/-- A pair of parameters `s; s + 1` is removed by one derivative. -/
theorem mul_deriv_add_regularizedHGFun {a b : Multiset ℂ} (h : a.card ≤ b.card) {s : ℂ}
    (hs : ∀ m : ℕ, s ≠ -m) (z : ℂ) :
    z * deriv (regularizedHGFun (s ::ₘ a) ((s + 1) ::ₘ b)) z
      + s * regularizedHGFun (s ::ₘ a) ((s + 1) ::ₘ b) z = (Gamma s)⁻¹ * regularizedHGFun a b z := by
  have h' : (s ::ₘ a).card ≤ ((s + 1) ::ₘ b).card := by simpa using h
  refine ((hasSum_mul_deriv_regularizedHGFun h' z).add
    ((hasSum_regularizedHGFun h' z).mul_left s)).unique ?_
  refine ((hasSum_regularizedHGFun h z).mul_left _).congr_fun fun n => ?_
  have hn : ∀ n : ℕ, (ascPochhammer ℂ n).eval s * Gamma s = Gamma (s + n) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have h0 : s + n ≠ 0 := fun h0 => hs n (eq_neg_of_add_eq_zero_left h0)
      rw [ascPochhammer_succ_eval, mul_right_comm, ih, Nat.cast_succ, ← add_assoc,
        Gamma_add_one _ h0, mul_comm]
  have h0 : s + n ≠ 0 := fun h0 => hs n (eq_neg_of_add_eq_zero_left h0)
  have hG : Gamma s ≠ 0 := Gamma_ne_zero hs
  have hGn : Gamma (s + n) ≠ 0 := Gamma_ne_zero fun m hm =>
    hs (n + m) (by push_cast; linear_combination hm)
  have e : (ascPochhammer ℂ n).eval s = Gamma (s + n) / Gamma s := by
    rw [eq_div_iff hG, hn n]
  simp only [regularizedHGFunCoeff, Multiset.map_cons, Multiset.prod_cons, e,
    show s + 1 + (n : ℂ) = s + n + 1 by ring, Gamma_add_one _ h0]
  field_simp
  ring

/-- The derivative of `₀F₁`. -/
theorem hasDerivAt_regularizedHGFun_zero (c z : ℂ) :
    HasDerivAt (regularizedHGFun 0 {c}) (regularizedHGFun 0 {c + 1} z) z := by
  refine (hasDerivAt_regularizedHGFun (by simp) z).congr_deriv ?_
  have h1 := (hasSum_nat_add_iff' 1).2 (hasSum_deriv_regularizedHGFun (a := 0) (b := {c}) (by simp) z)
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, mul_zero, sub_zero] at h1
  refine h1.unique ((hasSum_regularizedHGFun (by simp) z).congr_fun fun n => ?_)
  have hn : (n : ℂ) + 1 ≠ 0 := n.cast_add_one_ne_zero
  simp only [regularizedHGFunCoeff, Multiset.map_zero, Multiset.prod_zero, Multiset.map_singleton,
    Multiset.prod_singleton, Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  rw [show c + ((n : ℂ) + 1) = c + 1 + n by ring]
  field_simp

end OSR.Toolkit
