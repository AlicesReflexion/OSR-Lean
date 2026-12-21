module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Stated.Section1_1_2_9
public import OSR.Rubi.Stated.Section1_1_1_4
public import OSR.Rubi.Stated.Section1_1_3_1
public import OSR.Rubi.Stated.Section1_2_1_1
public import OSR.Rubi.Stated.Section1_1_3_3
public import OSR.Rubi.Stated.Section1_1_3_4
public import OSR.Rubi.Stated.Section1_1_1_3
public import OSR.Rubi.Stated.Section1_2_1_2

@[expose] public section

/-! # RUBI chapter 1: rules that rewrite the integrand, mechanically stated rules

Proofs over `ℝ` under `fractional_powers/1` of rules stated in `OSR/Rubi/Stated/` whose result is
  one
integral of an equal integrand. Where an exponent is not an integer, the base is positive where the
integrand is defined; where it is an integer, the base is nonzero, and the identities hold for
  either sign. -/

namespace OSR.Rubi.Section1StatedRewrites

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

private theorem pow_r (u p : ℝ) : PowerExt.real.pow u p = u ^ p := rfl
private theorem def_r (u p : ℝ) :
    PowerExt.real.powDefined u p ↔ 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k := Iff.rfl

private theorem root_r (u : ℝ) : Interp.real.root u 2 = Real.sqrt u := rfl
private theorem rootDef_r (u : ℝ) : Interp.real.rootDefined u 2 ↔ 0 ≤ u := by
  simp [Interp.real, intValue?_eq]

/-- If `m + 1/2` is an integer, `m` is not. -/
private theorem not_int_of_half {m : ℝ} {n : ℤ} (hn : m + 2⁻¹ = n) : ¬∃ k : ℤ, m = k := by
  rintro ⟨k, rfl⟩
  have : ((2 * (n - k) : ℤ) : ℝ) = 1 := by push_cast; linarith
  have : 2 * (n - k) = 1 := by exact_mod_cast this
  omega

/-- Rewriting `u^m / √v` as `u^(m+1/2) / (√u √v)`, for `u > 0`. -/
private theorem half_shift {u v A m : ℝ} (hu : 0 < u) (hv : √v ≠ 0) (hA : A ≠ 0) :
    (√u * √v)⁻¹ * (u ^ (m + 2⁻¹) * A⁻¹) = u ^ m * (√v * A)⁻¹ := by
  rw [Real.rpow_add hu, show (2⁻¹ : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have := Real.sqrt_ne_zero'.2 hu
  field_simp

/-- 1.1.2.9 #105: `(d + e x)^m / (√(f + g x) (a + c x²))` with `m + 1/2` a positive integer
is `(d + e x)^(m+1/2) / (√(d + e x) √(f + g x) (a + c x²))`. -/
theorem rubi1129r105_holdsF_real : Rubi.Section1_1_2_9.rubi1129r105.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    Rubi.Section1_1_2_9.rubi1129r105.conditions Rubi.Section1_1_2_9.rubi1129r105.body
      Rubi.Section1_1_2_9.rubi1129r105.result Rubi.Section1_1_2_9.rubi1129r105.integrals
  intro env hcs t hF
  simp [Rubi.Section1_1_2_9.rubi1129r105, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g,
    env "m" = m at *
  simp only [K.pow_neg_one, K.pow_two, pow_r, def_r, root_r, rootDef_r] at *
  obtain ⟨⟨n, hn⟩, -⟩ := hcs
  rw [Interp.real.toInt?_eq] at hn
  obtain ⟨hD, hR, hS⟩ := hF
  have hD : ∀ᶠ x in 𝓝 t, 0 < d + e * x :=
    hD.mono fun x h => h.resolve_right fun ⟨_, hk⟩ => not_int_of_half hn hk
  have hS : ∀ᶠ x in 𝓝 t, √(f + g * x) ≠ 0 ∧ a + c * x ^ 2 ≠ 0 := hS.mono fun x h => by
    rcases h with h | h | ⟨h, -⟩
    exacts [h, mul_ne_zero_iff.1 h.ne', mul_ne_zero_iff.1 h]
  refine ⟨⟨⟨⟨hD.mono fun x h => h.le, hR⟩, (hD.and hS).mono fun x h =>
    Or.inl ⟨Real.sqrt_ne_zero'.2 h.1, h.2.1⟩⟩, hD.mono fun x h => Or.inl h,
    hS.mono fun x h => Or.inl h.2⟩, fun Φ i1 => i1.congr_deriv ?_⟩
  exact half_shift hD.self_of_nhds hS.self_of_nhds.1 hS.self_of_nhds.2

/-- 1.1.2.9 #176: `(f + g x)^n / ((d + e x) √(a + c x²))` with `n + 1/2` an integer is
`(f + g x)^(n+1/2) / (√(f + g x) √(a + c x²) (d + e x))`. -/
theorem rubi1129r176_holdsF_real : Rubi.Section1_1_2_9.rubi1129r176.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    Rubi.Section1_1_2_9.rubi1129r176.conditions Rubi.Section1_1_2_9.rubi1129r176.body
      Rubi.Section1_1_2_9.rubi1129r176.result Rubi.Section1_1_2_9.rubi1129r176.integrals
  intro env hcs t hF
  simp [Rubi.Section1_1_2_9.rubi1129r176, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g,
    env "n" = n at *
  simp only [K.pow_neg_one, K.pow_two, pow_r, def_r, root_r, rootDef_r] at *
  obtain ⟨k0, hn⟩ := hcs
  rw [Interp.real.toInt?_eq] at hn
  obtain ⟨hU, hR, hS⟩ := hF
  have hU : ∀ᶠ x in 𝓝 t, 0 < f + g * x :=
    hU.mono fun x h => h.resolve_right fun ⟨_, hk⟩ => not_int_of_half hn hk
  have hS : ∀ᶠ x in 𝓝 t, d + e * x ≠ 0 ∧ √(a + c * x ^ 2) ≠ 0 := hS.mono fun x h => by
    rcases h with h | h | ⟨h, -⟩
    exacts [h, mul_ne_zero_iff.1 h.ne', mul_ne_zero_iff.1 h]
  refine ⟨⟨⟨⟨hU.mono fun x h => h.le, hR⟩, (hU.and hS).mono fun x h =>
    Or.inl ⟨Real.sqrt_ne_zero'.2 h.1, h.2.2⟩⟩, hU.mono fun x h => Or.inl h,
    hS.mono fun x h => Or.inl h.1⟩, fun Φ i1 => i1.congr_deriv ?_⟩
  rw [mul_comm (d + e * t)]
  exact half_shift hU.self_of_nhds hS.self_of_nhds.2 hS.self_of_nhds.1

/-- 1.1.1.4 c41: `(a + b x)^m (c + d x)^n / (√(e + f x) √(g + h x))` with `m` and `n + 1/2`
integers is `(a + b x)^m (c + d x)^(n+1/2) / (√(c + d x) √(e + f x) √(g + h x))`. -/
theorem r1114c41_holdsF_real : Rubi.Section1_1_1_4.r1114c41.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_1_1_4.r1114c41.conditions
    Rubi.Section1_1_1_4.r1114c41.body Rubi.Section1_1_1_4.r1114c41.result
      Rubi.Section1_1_1_4.r1114c41.integrals
  intro env hcs t hF
  simp [Rubi.Section1_1_1_4.r1114c41, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "g" = g, env "h" = h, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one, pow_r, def_r, root_r, rootDef_r] at *
  obtain ⟨-, k0, hn⟩ := hcs
  rw [Interp.real.toInt?_eq] at hn
  obtain ⟨⟨hA, hU⟩, ⟨hE, hG⟩, hS⟩ := hF
  have hU : ∀ᶠ x in 𝓝 t, 0 < c + d * x :=
    hU.mono fun x h => h.resolve_right fun ⟨_, hk⟩ => not_int_of_half hn hk
  have hS : ∀ᶠ x in 𝓝 t, √(e + f * x) ≠ 0 ∧ √(g + h * x) ≠ 0 := hS.mono fun x h => by
    rcases h with h | h | ⟨h, -⟩
    exacts [h, mul_ne_zero_iff.1 h.ne', mul_ne_zero_iff.1 h]
  refine ⟨⟨⟨⟨⟨hU.mono fun x h => h.le, hE⟩, hG⟩, (hU.and hS).mono fun x h =>
    Or.inl ⟨⟨Real.sqrt_ne_zero'.2 h.1, h.2.1⟩, h.2.2⟩⟩, hA, hU.mono fun x h => Or.inl h⟩,
    fun Φ i1 => i1.congr_deriv ?_⟩
  have hu := hU.self_of_nhds
  obtain ⟨he, hg⟩ := hS.self_of_nhds
  rw [Real.rpow_add hu, show (2⁻¹ : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have := Real.sqrt_ne_zero'.2 hu
  field_simp

/-- 1.2.1.1 c4: `(b x + c x²)^p = x^p (b + c x)^p` for an integer `p`. -/
theorem r1211c4_holdsF_real : Rubi.Section1_2_1_1.r1211c4.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_1_1.r1211c4.conditions
    Rubi.Section1_2_1_1.r1211c4.body Rubi.Section1_2_1_1.r1211c4.result
      Rubi.Section1_2_1_1.r1211c4.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_1_1.r1211c4, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "p" = p at *
  simp only [K.pow_two, pow_r, def_r] at *
  obtain ⟨k, hk⟩ := hcs
  rw [Interp.real.toInt?_eq] at hk
  subst hk
  have hU : ∀ᶠ x in 𝓝 t, x ≠ 0 ∧ b + c * x ≠ 0 := hF.mono fun x h => by
    have h : b * x + c * x ^ 2 ≠ 0 := by rcases h with h | h; exacts [h.ne', h.1]
    rw [show b * x + c * x ^ 2 = x * (b + c * x) by ring] at h
    exact mul_ne_zero_iff.1 h
  refine ⟨⟨hU.mono fun x h => Or.inr ⟨h.1, k, rfl⟩, hU.mono fun x h => Or.inr ⟨h.2, k, rfl⟩⟩,
    fun Φ i1 => i1.congr_deriv ?_⟩
  simp only [Real.rpow_intCast]
  rw [← mul_zpow]
  ring_nf

/-- 1.1.3.1 c35: `(a + b x^n)^p = x^(n p) (b + a x^(-n))^p` for integers `n < 0` and `p`. -/
theorem r1131c35_holdsF_real : Rubi.Section1_1_3_1.r1131c35.HoldsF .real := by
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_1_3_1.r1131c35.conditions
    Rubi.Section1_1_3_1.r1131c35.body Rubi.Section1_1_3_1.r1131c35.result
      Rubi.Section1_1_3_1.r1131c35.integrals
  intro env hcs t hF
  simp [Rubi.Section1_1_3_1.r1131c35, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  simp only [pow_r, def_r] at *
  obtain ⟨⟨n1, hn⟩, -, ⟨k, hk⟩⟩ := hcs
  rw [Interp.real.toInt?_eq] at hn hk
  subst hn hk
  simp only [← Int.cast_neg, ← Int.cast_mul, Real.rpow_intCast] at *
  have key : ∀ x : ℝ, x ≠ 0 → b + a * x ^ (-n1) = x ^ (-n1) * (a + b * x ^ n1) := fun x hx => by
    rw [zpow_neg]
    field_simp
    ring
  have hU : ∀ᶠ x in 𝓝 t, x ≠ 0 ∧ b + a * x ^ (-n1) ≠ 0 := (hF.1.and hF.2).mono fun x h => by
    have hx : x ≠ 0 := by rcases h.1 with h | h; exacts [h.ne', h.1]
    have hq : a + b * x ^ n1 ≠ 0 := by rcases h.2 with h | h; exacts [h.ne', h.1]
    exact ⟨hx, by rw [key x hx]; exact mul_ne_zero (zpow_ne_zero _ hx) hq⟩
  refine ⟨⟨hU.mono fun x h => Or.inr ⟨h.1, n1 * k, rfl⟩, hU.mono fun x h => Or.inr ⟨h.1, -n1, rfl⟩,
    hU.mono fun x h => Or.inr ⟨h.2, k, rfl⟩⟩, fun Φ i1 => i1.congr_deriv ?_⟩
  have ht := hU.self_of_nhds.1
  rw [key t ht, mul_zpow, zpow_mul, ← mul_assoc, ← mul_zpow, ← zpow_add₀ ht]
  simp

/-- Where `x^n` is defined, `x^(-n) = (x^n)⁻¹` and `x^n ≠ 0`. -/
private theorem npow_inv {x n : ℝ} (h : 0 < x ∨ x ≠ 0 ∧ ∃ k : ℤ, n = k) :
    x ^ (-n) = (x ^ n)⁻¹ ∧ x ^ n ≠ 0 := by
  rcases h with h | ⟨h, k, rfl⟩
  · exact ⟨Real.rpow_neg h.le _, (Real.rpow_pos_of_pos h _).ne'⟩
  · rw [← Int.cast_neg, Real.rpow_intCast, Real.rpow_intCast, zpow_neg]
    exact ⟨rfl, zpow_ne_zero _ h⟩

/-- Where `x^n` is defined, `x^(n k) = (x^n)^k` for an integer `k`. -/
private theorem pow_mul_int {x n : ℝ} (k : ℤ) (h : 0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, n = j) :
    x ^ (n * k) = (x ^ n) ^ k := by
  rcases h with h | ⟨h, j, rfl⟩
  · rw [Real.rpow_mul h.le, Real.rpow_intCast]
  · rw [← Int.cast_mul, Real.rpow_intCast, Real.rpow_intCast, zpow_mul]

/-- `x^(m + n k) = x^m (x^n)^k` where `x^m` and `x^n` are defined, for an integer `k`. -/
private theorem pow_add_mul {x m n : ℝ} (k : ℤ) (hm : 0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, m = j)
    (hn : 0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, n = j) : x ^ (m + n * k) = x ^ m * (x ^ n) ^ k := by
  rcases hm with hx | ⟨hx, j, rfl⟩
  · rw [Real.rpow_add hx, pow_mul_int k (Or.inl hx)]
  rcases hn with hx' | ⟨-, i, rfl⟩
  · rw [Real.rpow_add hx', pow_mul_int k (Or.inl hx')]
  rw [show (j : ℝ) + i * k = ((j + i * k : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast,
    Real.rpow_intCast, Real.rpow_intCast, zpow_add₀ hx, zpow_mul]

/-- `x^(m + n k)` is defined where `x^m` and `x^n` are, for an integer `k`. -/
private theorem def_add_mul {x m n : ℝ} (k : ℤ) (hm : 0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, m = j)
    (hn : 0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, n = j) : 0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, m + n * k = j := by
  rcases hm with hx | ⟨hx, j, rfl⟩
  · exact Or.inl hx
  rcases hn with hx' | ⟨-, i, rfl⟩
  · exact Or.inl hx'
  exact Or.inr ⟨hx, j + i * k, by push_cast; ring⟩

/-- `x^(n k)` is defined where `x^n` is, for an integer `k`. -/
private theorem def_mul {x n : ℝ} (k : ℤ) (h : 0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, n = j) :
    0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, n * k = j := by
  rcases h with h | ⟨h, j, rfl⟩
  exacts [Or.inl h, Or.inr ⟨h, j * k, by push_cast; ring⟩]

/-- `x^(-n)` is defined where `x^n` is. -/
private theorem def_neg {x n : ℝ} (h : 0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, n = j) :
    0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, -n = j := by
  rcases h with h | ⟨h, j, rfl⟩
  exacts [Or.inl h, Or.inr ⟨h, -j, by push_cast; ring⟩]

/-- `b + a x^(-n) = (x^n)⁻¹ (a + b x^n)` where `x^n` is defined. -/
private theorem flip_eq {x n : ℝ} (a b : ℝ) (h : 0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, n = j) :
    b + a * x ^ (-n) = (x ^ n)⁻¹ * (a + b * x ^ n) := by
  obtain ⟨e, hne⟩ := npow_inv h
  rw [e]
  field_simp
  ring

private theorem flip_ne {x n a b : ℝ} (h : 0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, n = j)
    (hq : a + b * x ^ n ≠ 0) : b + a * x ^ (-n) ≠ 0 := by
  rw [flip_eq a b h]
  exact mul_ne_zero (inv_ne_zero (npow_inv h).2) hq

private theorem ne_of_def {u p : ℝ} (h : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k) : u ≠ 0 := by
  rcases h with h | h; exacts [h.ne', h.1]

/-- The integrand identity of 1.1.3.3 #2 and 1.1.3.4 #10, with `X = x^n`. -/
private theorem flip_id {X a b c d : ℝ} (k l : ℤ) (hX : X ≠ 0) :
    X ^ (k + l) * (X⁻¹ * (a + b * X)) ^ k * (X⁻¹ * (c + d * X)) ^ l =
      (a + b * X) ^ k * (c + d * X) ^ l := by
  rw [mul_zpow, mul_zpow, zpow_add₀ hX, inv_zpow, inv_zpow]
  field_simp

/-- 1.1.3.3 #2: `(a + b x^n)^p (c + d x^n)^q = x^(n (p + q)) (b + a x^(-n))^p (d + c x^(-n))^q`
for integers `p` and `q`. -/
theorem rubi1133r2_holdsF_real : Rubi.Section1_1_3_3.rubi1133r2.HoldsF .real := by
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_1_3_3.rubi1133r2.conditions
    Rubi.Section1_1_3_3.rubi1133r2.body Rubi.Section1_1_3_3.rubi1133r2.result
      Rubi.Section1_1_3_3.rubi1133r2.integrals
  intro env hcs t hF
  simp [Rubi.Section1_1_3_3.rubi1133r2, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p,
    env "q" = q at *
  simp only [pow_r, def_r] at *
  obtain ⟨-, ⟨k, hk⟩, ⟨l, hl⟩, -⟩ := hcs
  rw [Interp.real.toInt?_eq] at hk hl
  subst hk hl
  obtain ⟨⟨hX, hA⟩, -, hC⟩ := hF
  have hP := hX.and (hA.and hC)
  rw [show (k : ℝ) + l = ((k + l : ℤ) : ℝ) by push_cast; ring]
  refine ⟨⟨⟨hP.mono fun x h => def_mul (k + l) h.1, hP.mono fun x h => def_neg h.1,
    hP.mono fun x h => Or.inr ⟨flip_ne h.1 (ne_of_def h.2.1), k, rfl⟩⟩,
    hP.mono fun x h => def_neg h.1,
    hP.mono fun x h => Or.inr ⟨flip_ne h.1 (ne_of_def h.2.2), l, rfl⟩⟩,
    fun Φ i1 => i1.congr_deriv ?_⟩
  have h0 := hP.self_of_nhds.1
  rw [pow_mul_int (k + l) h0, flip_eq a b h0, flip_eq c d h0]
  simp only [Real.rpow_intCast]
  exact flip_id k l (npow_inv h0).2

/-- 1.1.3.4 #10: `x^m (a + b x^n)^p (c + d x^n)^q` is
`x^(m + n (p + q)) (b + a x^(-n))^p (d + c x^(-n))^q` for integers `p` and `q`. -/
theorem rubi1134r10_holdsF_real : Rubi.Section1_1_3_4.rubi1134r10.HoldsF .real := by
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_1_3_4.rubi1134r10.conditions
    Rubi.Section1_1_3_4.rubi1134r10.body Rubi.Section1_1_3_4.rubi1134r10.result
      Rubi.Section1_1_3_4.rubi1134r10.integrals
  intro env hcs t hF
  simp [Rubi.Section1_1_3_4.rubi1134r10, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p,
    env "q" = q, env "m" = m at *
  simp only [pow_r, def_r] at *
  obtain ⟨-, ⟨k, hk⟩, ⟨l, hl⟩, -⟩ := hcs
  rw [Interp.real.toInt?_eq] at hk hl
  subst hk hl
  obtain ⟨⟨hM, hX, hA⟩, -, hC⟩ := hF
  have hP := hM.and (hX.and (hA.and hC))
  rw [show (k : ℝ) + l = ((k + l : ℤ) : ℝ) by push_cast; ring]
  refine ⟨⟨⟨hP.mono fun x h => def_add_mul (k + l) h.1 h.2.1, hP.mono fun x h => def_neg h.2.1,
    hP.mono fun x h => Or.inr ⟨flip_ne h.2.1 (ne_of_def h.2.2.1), k, rfl⟩⟩,
    hP.mono fun x h => def_neg h.2.1,
    hP.mono fun x h => Or.inr ⟨flip_ne h.2.1 (ne_of_def h.2.2.2), l, rfl⟩⟩,
    fun Φ i1 => i1.congr_deriv ?_⟩
  obtain ⟨hm0, h0, -⟩ := hP.self_of_nhds
  rw [pow_add_mul (k + l) hm0 h0, flip_eq a b h0, flip_eq c d h0]
  simp only [Real.rpow_intCast]
  linear_combination t ^ m * flip_id (a := a) (b := b) (c := c) (d := d) k l (npow_inv h0).2

/-- 1.1.3.3 #56: `(a + b x^n)^p (c + d x^(-n))^q = (a + b x^n)^p (d + c x^n)^q / x^(n q)` for an
integer `q`. -/
theorem rubi1133r56_holdsF_real : Rubi.Section1_1_3_3.rubi1133r56.HoldsF .real := by
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_1_3_3.rubi1133r56.conditions
    Rubi.Section1_1_3_3.rubi1133r56.body Rubi.Section1_1_3_3.rubi1133r56.result
      Rubi.Section1_1_3_3.rubi1133r56.integrals
  intro env hcs t hF
  simp [Rubi.Section1_1_3_3.rubi1133r56, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p,
    env "q" = q, env "mn" = mn at *
  simp only [pow_r, def_r] at *
  obtain ⟨rfl, ⟨l, hl⟩, -⟩ := hcs
  rw [Interp.real.toInt?_eq] at hl
  subst hl
  obtain ⟨⟨hX, hA⟩, -, hC⟩ := hF
  have hP := hX.and hC
  have hY : ∀ᶠ x in 𝓝 t, d + c * x ^ n ≠ 0 := hP.mono fun x h => by
    have := ne_of_def h.2
    rw [flip_eq d c h.1] at this
    exact right_ne_zero_of_mul this
  refine ⟨⟨⟨⟨hX, hA⟩, hX, hY.mono fun x h => Or.inr ⟨h, l, rfl⟩⟩, hX.mono fun x h => def_mul l h,
    hX.mono fun x h => Or.inl (by rw [pow_mul_int l h]; exact zpow_ne_zero _ (npow_inv h).2)⟩,
    fun Φ i1 => i1.congr_deriv ?_⟩
  have h0 := hX.self_of_nhds
  rw [Real.rpow_neg_one, pow_mul_int l h0, flip_eq d c h0]
  simp only [Real.rpow_intCast]
  rw [mul_zpow, inv_zpow]
  ring

/-- 1.1.3.4 #69: `x^m (a + b x^n)^p (c + d x^(-n))^q = x^(m - n q) (a + b x^n)^p (d + c x^n)^q`
for an integer `q`. -/
theorem rubi1134r69_holdsF_real : Rubi.Section1_1_3_4.rubi1134r69.HoldsF .real := by
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_1_3_4.rubi1134r69.conditions
    Rubi.Section1_1_3_4.rubi1134r69.body Rubi.Section1_1_3_4.rubi1134r69.result
      Rubi.Section1_1_3_4.rubi1134r69.integrals
  intro env hcs t hF
  simp [Rubi.Section1_1_3_4.rubi1134r69, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p,
    env "q" = q, env "mn" = mn, env "m" = m at *
  simp only [pow_r, def_r] at *
  obtain ⟨rfl, ⟨l, hl⟩, -⟩ := hcs
  rw [Interp.real.toInt?_eq] at hl
  subst hl
  obtain ⟨⟨hM, hX, hA⟩, -, hC⟩ := hF
  have hP := hM.and (hX.and hC)
  have hY : ∀ᶠ x in 𝓝 t, d + c * x ^ n ≠ 0 := hP.mono fun x h => by
    have := ne_of_def h.2.2
    rw [flip_eq d c h.2.1] at this
    exact right_ne_zero_of_mul this
  rw [show m + -(n * l) = m + n * ((-l : ℤ) : ℝ) by push_cast; ring]
  refine ⟨⟨⟨hP.mono fun x h => def_add_mul (-l) h.1 h.2.1, hX, hA⟩, hX,
    hY.mono fun x h => Or.inr ⟨h, l, rfl⟩⟩, fun Φ i1 => i1.congr_deriv ?_⟩
  obtain ⟨hm0, h0, -⟩ := hP.self_of_nhds
  rw [pow_add_mul (-l) hm0 h0, flip_eq d c h0]
  simp only [Real.rpow_intCast]
  rw [mul_zpow, inv_zpow, zpow_neg]
  ring

/-- Where `u^m` is defined and `m - n = k` is an integer, `u^n` is defined and
`u^m = u^n u^(m - n)`. -/
private theorem split_pow {u m n : ℝ} {k : ℤ} (hk : m + -n = k)
    (h : 0 < u ∨ u ≠ 0 ∧ ∃ j : ℤ, m = j) :
    (0 < u ∨ u ≠ 0 ∧ ∃ j : ℤ, n = j) ∧ u ^ m = u ^ n * u ^ (m + -n) := by
  rcases h with hu | ⟨hu, j, rfl⟩
  · exact ⟨Or.inl hu, by rw [← Real.rpow_add hu, show n + (m + -n) = m by ring]⟩
  have hn : n = ((j - k : ℤ) : ℝ) := by push_cast; linarith
  refine ⟨Or.inr ⟨hu, j - k, hn⟩, ?_⟩
  rw [hk, hn, Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, ← zpow_add₀ hu]
  congr 1
  ring

/-- 1.1.1.3 #1: `(a + b x)^m (c + d x)^m = (a c + b d x²)^m` for an integer `m`, where
`b c + a d = 0`. -/
theorem rubi1113r1_holdsF_real : Rubi.Section1_1_1_3.rubi1113r1.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_1_1_3.rubi1113r1.conditions
    Rubi.Section1_1_1_3.rubi1113r1.body Rubi.Section1_1_1_3.rubi1113r1.result
      Rubi.Section1_1_1_3.rubi1113r1.integrals
  intro env hcs t hF
  simp [Rubi.Section1_1_1_3.rubi1113r1, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p,
    env "m" = m, env "e" = e, env "f" = f at *
  simp only [K.pow_two, pow_r, def_r] at *
  obtain ⟨hbc, hnm, ⟨k, hk⟩, -⟩ := hcs
  rw [Interp.real.toInt?_eq] at hk
  subst hnm
  subst hk
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have e1 : ∀ x : ℝ, a * c + b * d * x ^ 2 = (a + b * x) * (c + d * x) := fun x => by
    linear_combination (-x) * hbc
  have hP : ∀ᶠ x in 𝓝 t, a * c + b * d * x ^ 2 ≠ 0 := (hA.and hC).mono fun x h => by
    rw [e1]
    exact mul_ne_zero (ne_of_def h.1) (ne_of_def h.2)
  refine ⟨⟨hP.mono fun x h => Or.inr ⟨h, k, rfl⟩, hE⟩, fun Φ i1 => i1.congr_deriv ?_⟩
  rw [e1]
  simp only [Real.rpow_intCast]
  rw [mul_zpow]

/-- 1.1.1.3 #60: `(a + b x)^m = (a + b x)^n (a + b x)^(m-n)` where `m - n` is a positive integer.
-/
theorem rubi1113r60_holdsF_real : Rubi.Section1_1_1_3.rubi1113r60.HoldsF .real := by
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_1_1_3.rubi1113r60.conditions
    Rubi.Section1_1_1_3.rubi1113r60.body Rubi.Section1_1_1_3.rubi1113r60.result
      Rubi.Section1_1_1_3.rubi1113r60.integrals
  intro env hcs t hF
  simp [Rubi.Section1_1_1_3.rubi1113r60, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p,
    env "m" = m, env "f" = f at *
  simp only [pow_r, def_r] at *
  obtain ⟨-, ⟨k, hk⟩, -⟩ := hcs
  rw [Interp.real.toInt?_eq] at hk
  obtain ⟨⟨hA, hC⟩, hF⟩ := hF
  refine ⟨⟨⟨⟨hA.mono fun x h => (split_pow hk h).1, hC⟩, hF⟩,
    hA.mono fun x h => Or.inr ⟨ne_of_def h, k, hk⟩⟩, fun Φ i1 => i1.congr_deriv ?_⟩
  rw [(split_pow hk hA.self_of_nhds).2]
  ring

/-- With `c < 0`, a positive `b x + c x²` has `b x > 0`, and splits as `b x (1 + c x / b)`. -/
private theorem split_q {b c x : ℝ} (hc : c < 0) (hQ : 0 < b * x + c * x ^ 2) :
    b ≠ 0 ∧ 0 < b * x ∧ 0 < 1 + c * b⁻¹ * x ∧ b * x + c * x ^ 2 = b * x * (1 + c * b⁻¹ * x) := by
  have h1 : c * x ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc.le (sq_nonneg x)
  have hbx : 0 < b * x := by linarith
  have hb : b ≠ 0 := by rintro rfl; simp at hbx
  have e : b * x + c * x ^ 2 = b * x * (1 + c * b⁻¹ * x) := by field_simp
  refine ⟨hb, hbx, pos_of_mul_pos_right (e ▸ hQ) hbx.le, e⟩

/-- 1.2.1.2 c76: `√(b x + c x²) = √(b x) √(1 + c x / b)` where `c < 0` and the left side is
positive. -/
theorem r1212c76_holdsF_real : Rubi.Section1_2_1_2.r1212c76.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_1_2.r1212c76.conditions
    Rubi.Section1_2_1_2.r1212c76.body Rubi.Section1_2_1_2.r1212c76.result
      Rubi.Section1_2_1_2.r1212c76.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_1_2.r1212c76, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_neg_one, K.pow_two, pow_r, def_r, root_r, rootDef_r] at *
  have hc : c < 0 := hcs.2.2.1
  obtain ⟨hD, hR, hS⟩ := hF
  have hQ : ∀ᶠ x in 𝓝 t, 0 < b * x + c * x ^ 2 := hS.mono fun x h => by
    apply Real.sqrt_ne_zero'.1
    rcases h with h | h | h; exacts [h, h.ne', h.1]
  have hP := hQ.mono fun x h => split_q hc h
  refine ⟨⟨hD, ⟨hP.mono fun x h => h.2.1.le, Or.inl hP.self_of_nhds.1,
    hP.mono fun x h => h.2.2.1.le⟩, hP.mono fun x h =>
      Or.inl ⟨Real.sqrt_ne_zero'.2 h.2.1, Real.sqrt_ne_zero'.2 h.2.2.1⟩⟩,
    fun Φ i1 => i1.congr_deriv ?_⟩
  obtain ⟨-, hbx, -, e⟩ := hP.self_of_nhds
  rw [e, Real.sqrt_mul hbx.le]

/-- 1.2.1.2 #87: `√(b x + c x²) = √(b x) √(1 + c x / b)` where `c < 0` and the left side is
positive. -/
theorem rubi1212r87_holdsF_real : Rubi.Section1_2_1_2.rubi1212r87.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section1_2_1_2.rubi1212r87.conditions
    Rubi.Section1_2_1_2.rubi1212r87.body Rubi.Section1_2_1_2.rubi1212r87.result
      Rubi.Section1_2_1_2.rubi1212r87.integrals
  intro env hcs t hF
  simp [Rubi.Section1_2_1_2.rubi1212r87, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_neg_one, K.pow_two, pow_r, def_r, root_r, rootDef_r] at *
  have hc : c < 0 := hcs.2.2.2.1
  obtain ⟨hD, hR, hS⟩ := hF
  have hQ : ∀ᶠ x in 𝓝 t, 0 < b * x + c * x ^ 2 := hS.mono fun x h => by
    apply Real.sqrt_ne_zero'.1
    rcases h with h | h | h; exacts [h, h.ne', h.1]
  have hP := hQ.mono fun x h => split_q hc h
  refine ⟨⟨hD, ⟨hP.mono fun x h => h.2.1.le, Or.inl hP.self_of_nhds.1,
    hP.mono fun x h => h.2.2.1.le⟩, hP.mono fun x h =>
      Or.inl ⟨Real.sqrt_ne_zero'.2 h.2.1, Real.sqrt_ne_zero'.2 h.2.2.1⟩⟩,
    fun Φ i1 => i1.congr_deriv ?_⟩
  obtain ⟨-, hbx, -, e⟩ := hP.self_of_nhds
  rw [e, Real.sqrt_mul hbx.le]

end OSR.Rubi.Section1StatedRewrites
