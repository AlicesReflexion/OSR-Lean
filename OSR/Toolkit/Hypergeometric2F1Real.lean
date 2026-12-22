module

public import OSR.Toolkit.Hypergeometric2F1Calc
public import OSR.Toolkit.MathlibImports

@[expose] public section

/-! # `₂F₁` in RUBI's results over ℝ

RUBI's rules for `∫ u^m v^p w^q` with a relation between the exponents have results
`y · B^(-p) · ₂F₁(-p, b; b + 1; 1 - B)` with a quotient `B` of the bases (`hyp2F1_base`), or
`y · ₂F₁(-p, b; b + 1; z)` for an integer `p` (`hyp2F1_int`). -/

namespace OSR.Toolkit

open OSR OSR.FractionalPower Filter Topology

theorem pow_realWith (E : Ext ℝ) (u p : ℝ) : (PowerExt.realWith E).pow u p = u ^ p := rfl

theorem pos_of_powDefined {E : Ext ℝ} {u p : ℝ} (h : (PowerExt.realWith E).powDefined u p)
    (hp : ∀ k : ℤ, p ≠ k) : 0 < u := by
  rcases h with h | ⟨-, k, hk⟩
  · exact h
  · exact absurd hk (hp k)

theorem powDefined_pos {E : Ext ℝ} {u p : ℝ} (h : 0 < u) :
    (PowerExt.realWith E).powDefined u p := Or.inl h

/-- A base with a negative integer exponent is not zero. -/
theorem ne_of_powInt {E : Ext ℝ} {u p : ℝ} {k : ℤ} {Q : Prop} (hp : p = k) (hk : k < 0)
    (h : (∃ n : ℤ, p = n ∧ (n < 0 → Q)) ∨ (PowerExt.realWith E).powDefined u p)
    (hQ : Q → u ≠ 0) : u ≠ 0 := by
  rcases h with ⟨n, hn, h⟩ | h
  · have : n = k := by exact_mod_cast hn.symm.trans hp
    exact hQ (h (this ▸ hk))
  · exact (PowerCalc.realWith E).ne_zero _ _ h

theorem nonposInt_neg {p : ℝ} (hp : ∀ k : ℤ, p ≠ k) : ¬NonposInt p :=
  Hyp2F1Calc.not_nonposInt_of hp

theorem not_nonposInt_pos {p : ℝ} (hp : 0 < p) : ¬NonposInt p := by
  rintro ⟨n, hn⟩
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith

theorem hasDerivAt_rpow {f : ℝ → ℝ} {f' t : ℝ} (p : ℝ) (hf : HasDerivAt f f' t) (h0 : 0 < f t) :
    HasDerivAt (fun v => f v ^ p) (f' * p * (f t ^ p / f t)) t :=
  (hf.rpow_const (.inl h0.ne')).congr_deriv (by rw [Real.rpow_sub_one h0.ne'])

section

variable {b c p R t y' z' : ℝ} {y z B : ℝ → ℝ}

/-- The general step: `y' = b R` and `y z' = R z`. -/
theorem hyp2F1_int (hb : ¬NonposInt b) (hc : c = b + 1) (hz1 : z t < 1)
    (hy : HasDerivAt y (b * R) t) (hz : HasDerivAt z z' t) (e : y t * z' = R * z t) :
    HasDerivAt (fun v => y v * realHypergeometric2F1 (-p) b c (z v))
      (b * R * (1 - z t) ^ p) t := by
  subst hc
  obtain ⟨F', h1, h2⟩ := realHypergeometric2F1_deriv (a := -p) hb (.inl hz1)
  refine (hy.fun_mul (h1.comp t hz)).congr_deriv ?_
  simp only [Function.comp, neg_neg] at h2 ⊢
  linear_combination F' * e + R * h2

/-- The step for a result with the factor `B^(-p)`, `B = 1 - z`. -/
theorem hyp2F1_base (hb : ¬NonposInt b) (hc : c = b + 1) (hz : ∀ᶠ v in 𝓝 t, z v = 1 - B v)
    (h0 : 0 < B t) (hB : HasDerivAt B z' t) (hy : HasDerivAt y (b * R + p * (z' / B t) * y t) t)
    (e : y t * -z' = R * (1 - B t)) :
    HasDerivAt (fun v => y v * (B v ^ p)⁻¹ * realHypergeometric2F1 (-p) b c (z v)) (b * R) t := by
  have h1 := Real.rpow_pos_of_pos h0 p
  have h2 : HasDerivAt (fun v => y v * (B v ^ p)⁻¹) (b * (R * (B t ^ p)⁻¹)) t := by
    refine (hy.fun_mul ((hasDerivAt_rpow p hB h0).fun_inv h1.ne')).congr_deriv ?_
    field_simp
    ring
  have h3 : HasDerivAt z (-z') t :=
    (hB.const_sub 1).congr_of_eventuallyEq hz
  refine (hyp2F1_int (p := p) hb hc (by rw [hz.self_of_nhds]; linarith) h2 h3
    (by rw [hz.self_of_nhds]; linear_combination (B t ^ p)⁻¹ * e)).congr_deriv ?_
  rw [hz.self_of_nhds, sub_sub_cancel]
  field_simp

theorem hyp2F1_symm (a b : ℝ) {c z : ℝ} (h : c = b + 1) :
    realHypergeometric2F1 b a c z = realHypergeometric2F1 a b c z := by
  unfold realHypergeometric2F1
  rw [hypergeometric2F1_symm _ (.inr (by rw [h]; push_cast; rfl))]

theorem hyp2F1_dom {a z : ℝ} (hb : ¬NonposInt b) (hc : c = b + 1) (h : z < 1) :
    Hypergeometric2F1Domain (· < 1) a b c z := .inl ⟨hc, hb, .inl h⟩

/-- `hyp2F1_int` with the first two parameters exchanged. -/
theorem hyp2F1_int_symm (hb : ¬NonposInt b) (hc : c = b + 1) (hz1 : z t < 1)
    (hy : HasDerivAt y (b * R) t) (hz : HasDerivAt z z' t) (e : y t * z' = R * z t) :
    HasDerivAt (fun v => y v * realHypergeometric2F1 b (-p) c (z v))
      (b * R * (1 - z t) ^ p) t := by
  simp only [hyp2F1_symm (-p) b hc]
  exact hyp2F1_int hb hc hz1 hy hz e

/-- `hyp2F1_base` with the first two parameters exchanged. -/
theorem hyp2F1_base_symm (hb : ¬NonposInt b) (hc : c = b + 1)
    (hz : ∀ᶠ v in 𝓝 t, z v = 1 - B v) (h0 : 0 < B t) (hB : HasDerivAt B z' t)
    (hy : HasDerivAt y (b * R + p * (z' / B t) * y t) t) (e : y t * -z' = R * (1 - B t)) :
    HasDerivAt (fun v => y v * (B v ^ p)⁻¹ * realHypergeometric2F1 b (-p) c (z v)) (b * R) t := by
  simp only [hyp2F1_symm (-p) b hc]
  exact hyp2F1_base hb hc hz h0 hB hy e

end

theorem affine_deriv {a b t : ℝ} : HasDerivAt (fun v => a + b * v) b t := by
  simpa using ((hasDerivAt_id t).const_mul b).const_add a

theorem square_deriv {a b t : ℝ} : HasDerivAt (fun v => a + b * v ^ 2) (b * (2 * t)) t := by
  simpa using ((hasDerivAt_pow 2 t).const_mul b).const_add a

theorem quadratic_deriv {a b c t : ℝ} :
    HasDerivAt (fun v => a + b * v + c * v ^ 2) (b + 2 * c * t) t :=
  (affine_deriv.fun_add ((hasDerivAt_pow 2 t).const_mul c)).congr_deriv (by
    norm_num; ring)

theorem rpow_inv_mul {u q r : ℝ} (hu : 0 < u) (h : q = -r - 1) : u ^ q = (u ^ r)⁻¹ * u⁻¹ := by
  rw [h, Real.rpow_sub_one hu.ne', Real.rpow_neg hu.le, div_eq_mul_inv]

/-- Closes a definedness goal whose bases have known signs. -/
syntax "hyp_leaf" : tactic
macro_rules
  | `(tactic| hyp_leaf) => `(tactic| first
      | assumption
      | exact le_of_lt (by assumption)
      | trivial
      | exact powDefined_pos (by first | assumption | positivity)
      | positivity
      | (refine ne_of_gt ?_; first | assumption | positivity)
      | (apply And.intro <;> hyp_leaf)
      | (left; hyp_leaf)
      | linarith)

/-- Definedness of a result from facts `h` near the point. -/
syntax "hyp_dom " term : tactic
macro_rules
  | `(tactic| hyp_dom $h) => `(tactic| (repeat' apply And.intro) <;> first
      | hyp_leaf
      | (filter_upwards [$h] with v hv
         (try casesm* _ ∧ _)
         hyp_leaf))

/-- `x^n` for `n > 0`: `x (x^n)' = n x^n`, also at `x = 0` for an integer `n`. -/
theorem monomial_deriv {E : Ext ℝ} {n t : ℝ} {Q : ℤ → Prop} (hn : 0 < n)
    (h : (∃ k : ℤ, n = k ∧ Q k) ∨ (PowerExt.realWith E).powDefined t n) :
    ∃ m, HasDerivAt (fun v : ℝ => v ^ n) m t ∧ t * m = n * t ^ n := by
  have key : ∀ k : ℤ, n = k → ∃ m, HasDerivAt (fun v : ℝ => v ^ n) m t ∧ t * m = n * t ^ n := by
    rintro k rfl
    have hk : 0 < k := by exact_mod_cast hn
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
    have e : ∀ v : ℝ, v ^ ((j : ℤ) : ℝ) = v ^ j := fun v => by
      rw [Int.cast_natCast, Real.rpow_natCast]
    simp only [e]
    refine ⟨_, hasDerivAt_pow j t, ?_⟩
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    push_cast
    rw [pow_succ]
    ring
  rcases h with ⟨k, hk, -⟩ | h | ⟨-, k, hk⟩
  · exact key k hk
  · refine ⟨_, hasDerivAt_rpow n (hasDerivAt_id' t) h, ?_⟩
    field_simp
  · exact key k hk

end OSR.Toolkit
