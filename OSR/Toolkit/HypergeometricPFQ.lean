module

public import OSR.Toolkit.EntireHypergeometric
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-!
# `pFq(a; b; z)` with at most as many upper as lower parameters

`hypergeometricPFQ a b z = Σ (a₁)ₙ … (a_p)ₙ / ((b₁)ₙ … (b_q)ₙ n!) zⁿ`, from Mathlib's regularized
function, and `realHypergeometricPFQ` for real parameters.  `PFQLaws` states the identities that
RUBI's rules need, for both functions.
-/

namespace OSR.Toolkit

open Filter Topology

/-- `pFq(a; b; z)`, for `a.card ≤ b.card`. -/
noncomputable def hypergeometricPFQ (a b : Multiset ℂ) (z : ℂ) : ℂ :=
  (b.map Complex.Gamma).prod * Complex.regularizedHGFun a b z

/-- `pFq(a; b; x)` for real parameters and argument. -/
noncomputable def realHypergeometricPFQ (a b : Multiset ℝ) (x : ℝ) : ℝ :=
  (hypergeometricPFQ (a.map (↑)) (b.map (↑)) x).re

/-- The laws of `F a b z = pFq(a; b; z)` over a field with exponential function `e`. -/
structure PFQLaws {𝕜 : Type} [NontriviallyNormedField 𝕜] (F : Multiset 𝕜 → Multiset 𝕜 → 𝕜 → 𝕜)
    (e : 𝕜 → 𝕜) : Prop where
  /-- `₀F₀ = exp`. -/
  exp : F 0 0 = e
  /-- One derivative removes a pair of parameters `s; s + 1`. -/
  step : ∀ {a b : Multiset 𝕜}, a.card ≤ b.card → ∀ {s : 𝕜}, (∀ m : ℕ, s ≠ -m) → ∀ z, ∃ d,
    HasDerivAt (F (s ::ₘ a) ((s + 1) ::ₘ b)) d z ∧
      z * d + s * F (s ::ₘ a) ((s + 1) ::ₘ b) z = s * F a b z
  /-- The equation of `₁F₁(1; c + 1; z)`. -/
  one : ∀ {c : 𝕜}, (∀ m : ℕ, c ≠ -m) → ∀ z, ∃ d,
    HasDerivAt (F {1} {c + 1}) d z ∧ z * d + c * F {1} {c + 1} z = c + z * F {1} {c + 1} z
  /-- `₁F₁(s; s + 1; z) = eᶻ - z/(s + 1) ₁F₁(s + 1; s + 2; z)`. -/
  shift : ∀ {s : 𝕜}, (∀ m : ℕ, s ≠ -m) → ∀ z,
    F {s} {s + 1} z = e z - z / (s + 1) * F {s + 1} {s + 1 + 1} z

theorem Gamma_ne_zero_of_shift {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) (n : ℕ) :
    s + n ≠ 0 ∧ Complex.Gamma (s + n) ≠ 0 :=
  ⟨fun h0 => hs n (eq_neg_of_add_eq_zero_left h0), Complex.Gamma_ne_zero fun m hm =>
    hs (n + m) (by push_cast; linear_combination hm)⟩

theorem ne_neg_natCast_add_one {R : Type} [CommRing R] {s : R} (hs : ∀ m : ℕ, s ≠ -m) (m : ℕ) : s + 1 ≠ -m := fun h =>
  hs (m + 1) (by push_cast; linear_combination h)

theorem coeff_shift {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) (n : ℕ) :
    Complex.Gamma (s + 1) * Complex.regularizedHGFunCoeff {s} {s + 1} n =
      s / ((s + n) * n.factorial) := by
  have hn : ∀ n : ℕ, (ascPochhammer ℂ n).eval s * Complex.Gamma s = Complex.Gamma (s + n) :=
    fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [ascPochhammer_succ_eval, mul_right_comm, ih, Nat.cast_succ, ← add_assoc,
          Complex.Gamma_add_one _ (Gamma_ne_zero_of_shift hs n).1, mul_comm]
  obtain ⟨h1, h2⟩ := Gamma_ne_zero_of_shift hs n
  have h3 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  simp only [Complex.regularizedHGFunCoeff, Multiset.map_singleton, Multiset.prod_singleton]
  rw [Complex.Gamma_add_one _ (by simpa using hs 0), show s + 1 + (n : ℂ) = s + n + 1 by ring,
    Complex.Gamma_add_one _ h1, mul_div_assoc', mul_right_comm, mul_assoc, hn n]
  field_simp

theorem hypergeometricPFQ_laws : PFQLaws hypergeometricPFQ Complex.exp where
  exp := by
    funext z
    simp [hypergeometricPFQ, Complex.regularizedHGFun_zero_zero]
  step := fun {a b} h {s} hs z => by
    have h' : (s ::ₘ a).card ≤ ((s + 1) ::ₘ b).card := by simpa using h
    refine ⟨_, (hasDerivAt_regularizedHGFun h' z).const_mul _, ?_⟩
    have h1 := mul_deriv_add_regularizedHGFun h hs z
    have h2 := (Gamma_ne_zero_of_shift hs 0).2
    rw [Nat.cast_zero, add_zero] at h2
    simp only [hypergeometricPFQ, Multiset.map_cons, Multiset.prod_cons]
    rw [Complex.Gamma_add_one _ (by simpa using hs 0)]
    have h3 : Complex.Gamma s * (Complex.Gamma s)⁻¹ = 1 := mul_inv_cancel₀ h2
    linear_combination (s * Complex.Gamma s * (b.map Complex.Gamma).prod) * h1 +
      s * (b.map Complex.Gamma).prod * Complex.regularizedHGFun a b z * h3
  one := fun {c} hc z => by
    have h : ({1} : Multiset ℂ).card ≤ ({c + 1} : Multiset ℂ).card := by simp
    refine ⟨_, (hasDerivAt_regularizedHGFun h z).const_mul _, ?_⟩
    have e : ∀ n : ℕ, Complex.regularizedHGFunCoeff {1} {c + 1} n =
        (Complex.Gamma (c + 1 + n))⁻¹ := fun n => by
      have h3 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      simp [Complex.regularizedHGFunCoeff, h3, div_mul_cancel_left₀]
    have g : ∀ n : ℕ, (n + c) * Complex.regularizedHGFunCoeff {1} {c + 1} n =
        (Complex.Gamma (c + n))⁻¹ := fun n => by
      obtain ⟨h1, h2⟩ := Gamma_ne_zero_of_shift hc n
      rw [e, show c + 1 + (n : ℂ) = c + n + 1 by ring, Complex.Gamma_add_one _ h1, add_comm (n : ℂ)]
      field_simp
    have s1 := (hasSum_mul_deriv_regularizedHGFun h z).add ((hasSum_regularizedHGFun h z).mul_left c)
    have s2 := (hasSum_nat_add_iff' 1).2 s1
    have s3 := s2.unique (((hasSum_regularizedHGFun h z).mul_left z).congr_fun fun n => by
      have g1 := g (n + 1)
      rw [e n]
      push_cast at g1 ⊢
      rw [show c + ((n : ℂ) + 1) = c + 1 + n by ring] at g1
      linear_combination z ^ (n + 1) * g1)
    have g0 := g 0
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, pow_zero, mul_one, zero_add,
      add_zero] at s3 g0
    have h2 := (Gamma_ne_zero_of_shift hc 0).2
    rw [Nat.cast_zero, add_zero] at h2
    rw [g0] at s3
    simp only [hypergeometricPFQ, Multiset.map_singleton, Multiset.prod_singleton]
    rw [Complex.Gamma_add_one _ (by simpa using hc 0)]
    have h3 : Complex.Gamma c * (Complex.Gamma c)⁻¹ = 1 := mul_inv_cancel₀ h2
    linear_combination (c * Complex.Gamma c) * s3 + c * h3
  shift := fun {s} hs z => by
    have hs' := ne_neg_natCast_add_one hs
    have h : ∀ t : ℂ, ({t} : Multiset ℂ).card ≤ ({t + 1} : Multiset ℂ).card := by simp
    have s1 := (hasSum_regularizedHGFun (h s) z).mul_left (Complex.Gamma (s + 1))
    have s2 := (hasSum_regularizedHGFun (h (s + 1)) z).mul_left (Complex.Gamma (s + 1 + 1))
    have s3 : HasSum (fun n : ℕ => (n : ℂ) / ((s + n) * n.factorial) * z ^ n)
        (z / (s + 1) * (Complex.Gamma (s + 1 + 1) *
          Complex.regularizedHGFun {s + 1} {s + 1 + 1} z)) := by
      refine (hasSum_nat_add_iff' 1).1 ?_
      simp only [Finset.sum_range_one, Nat.cast_zero, zero_div, zero_mul, sub_zero]
      refine (s2.mul_left (z / (s + 1))).congr_fun fun n => ?_
      rw [← mul_assoc (Complex.Gamma _), coeff_shift hs']
      have h1 := (Gamma_ne_zero_of_shift hs' n).1
      have h2 : s + 1 ≠ 0 := by simpa using hs' 0
      have h3 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      have h4 : (n : ℂ) + 1 ≠ 0 := n.cast_add_one_ne_zero
      have h5 : s + ((n : ℂ) + 1) ≠ 0 := by rwa [add_comm (n : ℂ), ← add_assoc]
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      field_simp
      ring
    have s4 : HasSum (fun n : ℕ => z ^ n / n.factorial) (Complex.exp z) := by
      rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp z
    simp only [hypergeometricPFQ, Multiset.map_singleton, Multiset.prod_singleton]
    refine s1.unique ((s4.sub s3).congr_fun fun n => ?_)
    rw [← mul_assoc, coeff_shift hs]
    have h1 := (Gamma_ne_zero_of_shift hs n).1
    have h3 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    field_simp
    ring

/-! ### Over ℝ -/

theorem hypergeometricPFQ_im {a b : Multiset ℝ} (h : a.card ≤ b.card) (x : ℝ) :
    (hypergeometricPFQ (a.map (↑)) (b.map (↑)) x).im = 0 := by
  have hp : ∀ (m : Multiset ℝ) (f : ℂ → ℂ) (g : ℝ → ℝ), (∀ t : ℝ, f t = g t) →
      ((m.map ((↑) : ℝ → ℂ)).map f).prod = ((m.map g).prod : ℝ) := fun m f g hfg => by
    rw [Multiset.map_map, show f ∘ ((↑) : ℝ → ℂ) = ((↑) : ℝ → ℂ) ∘ g from funext hfg,
      ← Multiset.map_map]
    exact (map_multiset_prod Complex.ofRealHom _).symm
  have ha : ∀ (n : ℕ) (t : ℝ), (ascPochhammer ℂ n).eval (t : ℂ) = ((ascPochhammer ℝ n).eval t : ℝ) :=
    fun n t => by
      rw [← ascPochhammer_map Complex.ofRealHom, Polynomial.eval_map]
      exact Polynomial.eval₂_at_apply Complex.ofRealHom t
  have hc : ∀ n : ℕ, Complex.regularizedHGFunCoeff (a.map (↑)) (b.map (↑)) n * (x : ℂ) ^ n =
      (((a.map fun t => (ascPochhammer ℝ n).eval t).prod /
        (n.factorial * (b.map fun t => Real.Gamma (t + n)).prod) * x ^ n : ℝ) : ℂ) := fun n => by
    rw [Complex.regularizedHGFunCoeff, hp a _ _ (ha n), hp b _ (fun t => Real.Gamma (t + n))
      fun t => by rw [← Complex.Gamma_ofReal]; push_cast; rfl]
    push_cast
    rfl
  rw [hypergeometricPFQ, hp b _ _ Complex.Gamma_ofReal, Complex.im_ofReal_mul,
    ← (hasSum_regularizedHGFun (by simpa using h) _).tsum_eq, tsum_congr hc, ← Complex.ofReal_tsum,
    Complex.ofReal_im, mul_zero]

/-- The complex function extends the real one. -/
theorem hypergeometricPFQ_ofReal {a b : Multiset ℝ} (h : a.card ≤ b.card) (x : ℝ) :
    hypergeometricPFQ (a.map (↑)) (b.map (↑)) x = realHypergeometricPFQ a b x :=
  Complex.ext rfl (hypergeometricPFQ_im h x)

theorem realHypergeometricPFQ_laws : PFQLaws realHypergeometricPFQ Real.exp where
  exp := by
    funext x
    simp [realHypergeometricPFQ, hypergeometricPFQ_laws.exp, Complex.exp_ofReal_re]
  step := fun {a b} h {s} hs x => by
    obtain ⟨d, h1, h2⟩ := hypergeometricPFQ_laws.step (a := a.map (↑)) (b := b.map (↑))
      (by simpa using h) (s := s) (fun m => by exact_mod_cast hs m) x
    have e : ((s ::ₘ a).map ((↑) : ℝ → ℂ)) = (s : ℂ) ::ₘ a.map (↑) := by simp
    have e' : (((s + 1) ::ₘ b).map ((↑) : ℝ → ℂ)) = ((s : ℂ) + 1) ::ₘ b.map (↑) := by simp
    rw [← e, ← e'] at h1 h2
    refine ⟨d.re, h1.real_of_complex, ?_⟩
    rw [hypergeometricPFQ_ofReal (by simpa using h), hypergeometricPFQ_ofReal h] at h2
    simpa using congrArg Complex.re h2
  one := fun {c} hc x => by
    obtain ⟨d, h1, h2⟩ := hypergeometricPFQ_laws.one (c := c) (fun m => by exact_mod_cast hc m) x
    have e : (({1} : Multiset ℝ).map ((↑) : ℝ → ℂ)) = {1} := by simp
    have e' : (({c + 1} : Multiset ℝ).map ((↑) : ℝ → ℂ)) = {(c : ℂ) + 1} := by simp
    rw [← e, ← e'] at h1 h2
    refine ⟨d.re, h1.real_of_complex, ?_⟩
    rw [hypergeometricPFQ_ofReal (by simp)] at h2
    simpa using congrArg Complex.re h2
  shift := fun {s} hs x => by
    have h := hypergeometricPFQ_laws.shift (s := s) (fun m => by exact_mod_cast hs m) x
    have e : ∀ t : ℝ, (({t} : Multiset ℝ).map ((↑) : ℝ → ℂ)) = {(t : ℂ)} := by simp
    have h1 : (s : ℂ) + 1 = ((s + 1 : ℝ) : ℂ) := by push_cast; rfl
    have h2 : ((s + 1 : ℝ) : ℂ) + 1 = ((s + 1 + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, h2, ← e, ← e, ← e, hypergeometricPFQ_ofReal (by simp), hypergeometricPFQ_ofReal (by simp)]
      at h
    exact_mod_cast h

end OSR.Toolkit
