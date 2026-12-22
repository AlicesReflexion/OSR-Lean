module

public import OSR.Toolkit.EllipticArc
public import OSR.Toolkit.EllipticPi
public import OSR.FractionalPower.HalfPowers

@[expose] public section

/-! # Elliptic integrals over ℝ at a differentiable amplitude

`ampF`, `ampE`, and `ampPi` are the derivatives of `F(g x | m)`, `E(g x | m)`, and `Π(n; g x | m)`
in terms of the values of `1 - m sin² (g x)` and `1 - n sin² (g x)`; the lemmas after them give
these values and the domains for the amplitudes `arcsin w`, `arctan w`, and `2 arctan w`.
`ell_dom h` proves the definedness of a result from the signs `h` of the radicands near the point. -/

namespace OSR.Toolkit

open OSR OSR.FractionalPower Filter Topology Heads

theorem ne_of_neg_one_real {E : Ext ℝ} {u : ℝ} {Q : Prop}
    (h : Q ∨ (PowerExt.realWith E).powDefined u (-1)) (hQ : Q → u ≠ 0) : u ≠ 0 :=
  (PowerCalc.realWith E).ne_of_closed_neg_one (h.imp_left hQ)

theorem pos_of_sqrt_ne {u : ℝ} (h : √u ≠ 0) : 0 < u :=
  Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _) h.symm)

/-- The power `3/2` over ℝ. -/
theorem pow_three_halves_real {E : Ext ℝ} (u : ℝ) :
    (PowerExt.realWith E).pow u (3 * 2⁻¹) = √u ^ 3 := HalfPow.real.pow_three u

theorem pow_three_halves_defined {E : Ext ℝ} {u : ℝ} {q : ℤ → Prop}
    (h : (∃ n, intValue? (3 * 2⁻¹ : ℝ) = some n ∧ q n) ∨
      (PowerExt.realWith E).powDefined u (3 * 2⁻¹)) : 0 ≤ u := by
  rcases h with ⟨n, h, -⟩ | h
  · exfalso
    have h1 := (intValue?_eq _ _).1 h
    have h2 : (3 : ℝ) = ((2 * n : ℤ) : ℝ) := by push_cast; linarith
    have h3 : (3 : ℤ) = 2 * n := by exact_mod_cast h2
    omega
  · exact ((HalfPow.real.def_three u).1 h).1.2

/-- A radicand that is not constant near `t` to first order is not zero at `t`. -/
theorem pos_of_nonneg_nhds {f : ℝ → ℝ} {f' t : ℝ} (hd : HasDerivAt f f' t) (h0 : f' ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, 0 ≤ f v) : 0 < f t := by
  refine lt_of_le_of_ne h.self_of_nhds fun h1 => h0 ?_
  have h2 : IsLocalMin f t := h.mono fun v hv => by rw [← h1]; exact hv
  exact h2.hasDerivAt_eq_zero hd

theorem quadratic_pos {a b t : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, 0 ≤ a + b * v ^ 2) : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 2 := by
  refine h.eventually_nhds.mono fun v hv => ?_
  rcases eq_or_ne v 0 with rfl | h0
  · have := hv.self_of_nhds
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at this ⊢
    exact lt_of_le_of_ne this ha.symm
  · refine pos_of_nonneg_nhds (f := fun v => a + b * v ^ 2) (f' := b * (2 * v)) ?_
      (mul_ne_zero hb (mul_ne_zero two_ne_zero h0)) hv
    exact (((hasDerivAt_pow 2 v).const_mul b).const_add a).congr_deriv (by simp)

/-- `v/√(d v²)` is constant on each side of `0`. -/
theorem sign_eventually {d t : ℝ} (hd : 0 < d) (ht : t ≠ 0) :
    ∀ᶠ v in 𝓝 t, v * (√(d * v ^ 2))⁻¹ = t * (√(d * t ^ 2))⁻¹ := by
  have hd' := Real.sqrt_pos.2 hd
  have key : ∀ v, v ≠ 0 → v * (√(d * v ^ 2))⁻¹ = v / |v| * (√d)⁻¹ := fun v hv => by
    have := abs_ne_zero.2 hv
    rw [Real.sqrt_mul hd.le, Real.sqrt_sq_eq_abs]; field_simp
  rcases lt_or_gt_of_ne ht with h | h
  · filter_upwards [eventually_lt_nhds h] with v hv
    rw [key v hv.ne, key t h.ne, abs_of_neg hv, abs_of_neg h, div_neg, div_neg, div_self hv.ne,
      div_self h.ne]
  · filter_upwards [eventually_gt_nhds h] with v hv
    rw [key v hv.ne', key t h.ne', abs_of_pos hv, abs_of_pos h, div_self hv.ne', div_self h.ne']

/-- The fourth power over ℝ. -/
theorem pow_four_real {E : Ext ℝ} (u : ℝ) : (PowerExt.realWith E).pow u 4 = u ^ 4 := by
  have := (PowerCalc.realWith E).pow_int u 4
  simpa using this

theorem pow_four_defined {p q : Prop} :
    ((∃ n, intValue? (4 : ℝ) = some n ∧ (n < 0 → p)) ∨ q) ↔ True := by
  refine iff_true_intro (.inl ⟨4, (intValue?_eq _ _).2 (by norm_num), fun h => ?_⟩)
  norm_num at h

/-- The power `1/4` of a positive number. -/
theorem quarter_real {E : Ext ℝ} {u : ℝ} (hu : 0 < u) :
    (PowerExt.realWith E).powDefined u 4⁻¹ ∧
      ∃ q, 0 < q ∧ q ^ 4 = u ∧ (PowerExt.realWith E).pow u 4⁻¹ = q := by
  have R := EllipticRoot.real E
  have h1 : (Interp.real.withExt E).rootDefined u 2 := (R.pos u hu).1
  have h2 : √(√u) = (PowerExt.realWith E).pow u 4⁻¹ := R.quarter u h1 hu.ne'
  refine ⟨R.defined u _ h1 hu.ne', √(√u), Real.sqrt_pos.2 (Real.sqrt_pos.2 hu), ?_, h2.symm⟩
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg u), Real.sq_sqrt hu.le]

/-- Closes a definedness goal whose radicands and denominators have known signs. -/
syntax "ell_leaf" : tactic
macro_rules
  | `(tactic| ell_leaf) => `(tactic| first
      | assumption
      | trivial
      | (right; assumption)
      | positivity
      | (refine ne_of_gt ?_; positivity)
      | (refine le_of_lt ?_; assumption)
      | (apply And.intro <;> ell_leaf)
      | (left; ell_leaf)
      | linarith)

syntax "ell_dom " term : tactic
macro_rules
  | `(tactic| ell_dom $h) => `(tactic| (repeat' apply And.intro) <;> first
      | ell_leaf
      | (filter_upwards [$h] with v hv
         (try casesm* _ ∧ _)
         ell_leaf))

section

variable {g : ℝ → ℝ} {n m t g' : ℝ}

theorem ampF {S : ℝ} (hd : RealEllipticDomain (g t) m) (hg : HasDerivAt g g' t)
    (hS : 1 - m * Real.sin (g t) ^ 2 = S) :
    HasDerivAt (fun v => realEllipticF (g v) m) ((√S)⁻¹ * g') t := by
  subst hS
  exact ((HasDerivAt.comp (h := g) (h₂ := fun z => realEllipticF z m) t
    (hasDerivAt_realEllipticF hd) hg)).congr_deriv (by simp)

theorem ampE {S : ℝ} (hg : HasDerivAt g g' t) (hS : 1 - m * Real.sin (g t) ^ 2 = S) :
    HasDerivAt (fun v => realEllipticE (g v) m) (√S * g') t := by
  subst hS
  exact HasDerivAt.comp (h := g) (h₂ := fun z => realEllipticE z m) t
    (hasDerivAt_realEllipticE _ m) hg

theorem ampPi {S N : ℝ} (hd : RealEllipticPiDomain n (g t) m) (hg : HasDerivAt g g' t)
    (hS : 1 - m * Real.sin (g t) ^ 2 = S) (hN : 1 - n * Real.sin (g t) ^ 2 = N) :
    HasDerivAt (fun v => realEllipticPi n (g v) m) (N⁻¹ * (√S)⁻¹ * g') t := by
  subst hS hN
  exact (HasDerivAt.comp (h := g) (h₂ := fun z => realEllipticPi n z m) t
    (hasDerivAt_realEllipticPi hd) hg).congr_deriv (by simp [mul_comm])

end

/-! ### Values and domains -/

theorem arcsin_dom {y m : ℝ} (h1 : -1 ≤ y) (h2 : y ≤ 1) (h : 0 < 1 - m * y ^ 2) :
    RealEllipticDomain (Real.arcsin y) m :=
  realEllipticDomain_of_abs_le (Real.neg_pi_div_two_le_arcsin y) (Real.arcsin_le_pi_div_two y)
    (by rwa [Real.sin_arcsin h1 h2])

theorem abs_le_of_sq {y Y : ℝ} (hy : y ^ 2 = Y) (h : 0 ≤ 1 - Y) : -1 ≤ y ∧ y ≤ 1 :=
  abs_le.1 ((sq_le_one_iff_abs_le_one y).1 (by linarith))

theorem sin_two_arctan_sq (y : ℝ) :
    Real.sin (2 * Real.arctan y) ^ 2 = 4 * y ^ 2 / (1 + y ^ 2) ^ 2 := by
  have h : 0 < 1 + y ^ 2 := by positivity
  rw [Real.sin_two_mul, mul_pow, mul_pow, sin_arctan_sq, Real.cos_arctan, div_pow, one_pow,
    Real.sq_sqrt h.le]
  field_simp; ring

/-! ### The amplitude `2 arctan (q x)`

`A x = a ((1 + q² x²)² - 4 m q² x²)` is the radicand of the integrand, with `a > 0` and `m < 1`. -/

section twoArctan

variable {a q m n t : ℝ} {A : ℝ → ℝ}

theorem hasDerivAt_two_arctan (q t : ℝ) : HasDerivAt (fun v => 2 * Real.arctan (q * v))
    (2 * q / (1 + (q * t) ^ 2)) t := by
  have h : HasDerivAt (fun v => q * v) q t := by simpa using (hasDerivAt_id t).const_mul q
  exact (h.arctan.const_mul 2).congr_deriv (by ring)

theorem two_arctan_value (ha : 0 < a) (hA : A t = a * ((1 + (q * t) ^ 2) ^ 2 - 4 * m * (q * t) ^ 2)) :
    1 - m * Real.sin (2 * Real.arctan (q * t)) ^ 2 = A t / (a * (1 + (q * t) ^ 2) ^ 2) := by
  have h : 0 < 1 + (q * t) ^ 2 := by positivity
  rw [sin_two_arctan_sq, hA]; field_simp

theorem two_arctan_sqrt (ha : 0 < a) (hp : 0 < A t) :
    √(A t / (a * (1 + (q * t) ^ 2) ^ 2)) = √(A t) / (√a * (1 + (q * t) ^ 2)) := by
  have h : 0 < 1 + (q * t) ^ 2 := by positivity
  rw [Real.sqrt_div hp.le, Real.sqrt_mul ha.le, Real.sqrt_sq h.le]

/-- The square root in the results. -/
theorem two_arctan_factor (ha : 0 < a) (hp : 0 < A t) :
    0 ≤ A t * (((1 + q ^ 2 * t ^ 2) ^ 2)⁻¹ * a⁻¹) ∧
    √(A t * (((1 + q ^ 2 * t ^ 2) ^ 2)⁻¹ * a⁻¹)) = √(A t) / (√a * (1 + q ^ 2 * t ^ 2)) := by
  have h := two_arctan_sqrt (q := q) ha hp
  rw [mul_pow] at h
  have e : A t * (((1 + q ^ 2 * t ^ 2) ^ 2)⁻¹ * a⁻¹) = A t / (a * (1 + q ^ 2 * t ^ 2) ^ 2) := by
    field_simp
  exact ⟨by positivity, by rw [e, h]⟩

/-- The coefficient of a quartic with `b/a > 0` or negative discriminant. -/
theorem quartic_param {a b c q : ℝ} (hq : q ^ 4 = c * a⁻¹) (h0 : 0 < q) (ha : 0 < a)
    (h : b ^ 2 - 4 * a * c < 0 ∨ 0 < b) :
    2⁻¹ + -(b * q ^ 2 * (c⁻¹ * 4⁻¹)) < 1 ∧ ∀ v, a + b * v ^ 2 + c * v ^ 4 =
      a * ((1 + (q * v) ^ 2) ^ 2 - 4 * (2⁻¹ + -(b * q ^ 2 * (c⁻¹ * 4⁻¹))) * (q * v) ^ 2) := by
  have hc : c = a * q ^ 4 := by rw [hq]; field_simp
  have hc0 : 0 < c := by rw [hc]; positivity
  have e : b * q ^ 2 * (c⁻¹ * 4⁻¹) = b / (4 * a * q ^ 2) := by rw [hc]; field_simp
  refine ⟨?_, fun v => by rw [e, hc]; field_simp; ring⟩
  have h1 : -(2 * a * q ^ 2) < b := by
    rcases h with h | h
    · have : b ^ 2 < (2 * a * q ^ 2) ^ 2 := by
        rw [hc] at h; nlinarith
      exact (abs_lt.1 (abs_lt_of_sq_lt_sq this (by positivity))).1
    · have : 0 < 2 * a * q ^ 2 := by positivity
      linarith
  have h2 : -(1 / 2) < b / (4 * a * q ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  rw [e]; linarith

theorem two_arctan_F (ha : 0 < a) (hp : 0 < A t) (hm : m < 1)
    (hA : A t = a * ((1 + (q * t) ^ 2) ^ 2 - 4 * m * (q * t) ^ 2)) :
    HasDerivAt (fun v => realEllipticF (2 * Real.arctan (q * v)) m) (2 * q * √a / √(A t)) t := by
  have h : 0 < 1 + (q * t) ^ 2 := by positivity
  refine (ampF (realEllipticDomain_of_lt_one hm _) (hasDerivAt_two_arctan q t)
    (two_arctan_value ha hA)).congr_deriv ?_
  rw [two_arctan_sqrt ha hp]
  have := Real.sqrt_pos.2 hp
  have := Real.sqrt_pos.2 ha
  field_simp

theorem two_arctan_E (ha : 0 < a) (hp : 0 < A t)
    (hA : A t = a * ((1 + (q * t) ^ 2) ^ 2 - 4 * m * (q * t) ^ 2)) :
    HasDerivAt (fun v => realEllipticE (2 * Real.arctan (q * v)) m)
      (2 * q * √(A t) / (√a * (1 + (q * t) ^ 2) ^ 2)) t := by
  have h : 0 < 1 + (q * t) ^ 2 := by positivity
  refine (ampE (hasDerivAt_two_arctan q t) (two_arctan_value ha hA)).congr_deriv ?_
  rw [two_arctan_sqrt ha hp]
  have := Real.sqrt_pos.2 hp
  have := Real.sqrt_pos.2 ha
  field_simp

theorem two_arctan_Pi (ha : 0 < a) (hp : 0 < A t) (hm : m < 1) (hn : n < 1)
    (hA : A t = a * ((1 + (q * t) ^ 2) ^ 2 - 4 * m * (q * t) ^ 2)) :
    RealEllipticPiDomain n (2 * Real.arctan (q * t)) m ∧
    HasDerivAt (fun v => realEllipticPi n (2 * Real.arctan (q * v)) m)
      (2 * q * √a * (1 + (q * t) ^ 2) ^ 2 /
        (√(A t) * ((1 + (q * t) ^ 2) ^ 2 - 4 * n * (q * t) ^ 2))) t := by
  have h : 0 < 1 + (q * t) ^ 2 := by positivity
  have h1 := (realEllipticDomain_of_lt_one hn (2 * Real.arctan (q * t))).pos
  have hd : RealEllipticPiDomain n (2 * Real.arctan (q * t)) m :=
    ⟨realEllipticDomain_of_lt_one hm _, h1.ne', fun h => absurd h hn.ne⟩
  have hN : 1 - n * Real.sin (2 * Real.arctan (q * t)) ^ 2 =
      ((1 + (q * t) ^ 2) ^ 2 - 4 * n * (q * t) ^ 2) / (1 + (q * t) ^ 2) ^ 2 := by
    rw [sin_two_arctan_sq]; field_simp
  have h2 : (1 + (q * t) ^ 2) ^ 2 - 4 * n * (q * t) ^ 2 ≠ 0 := fun h0 => by
    rw [hN, h0, zero_div] at h1; exact lt_irrefl _ h1
  refine ⟨hd, (ampPi (g := fun v => 2 * Real.arctan (q * v)) hd (hasDerivAt_two_arctan q t) (two_arctan_value ha hA) hN).congr_deriv ?_⟩
  rw [two_arctan_sqrt ha hp]
  have := Real.sqrt_pos.2 hp
  have := Real.sqrt_pos.2 ha
  field_simp

end twoArctan

theorem hasDerivAt_arcsin_of_sq {w : ℝ → ℝ} {w' t Y : ℝ} (hw : HasDerivAt w w' t)
    (hY : w t ^ 2 = Y) (h : 0 < 1 - Y) :
    HasDerivAt (fun v => Real.arcsin (w v)) ((√(1 - Y))⁻¹ * w') t := by
  subst hY
  have h1 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one (w t)).1 (by linarith))
  exact (HasDerivAt.comp (h := w) (h₂ := Real.arcsin) t (Real.hasDerivAt_arcsin h1.1.ne' h1.2.ne)
    hw).congr_deriv (by rw [one_div])

/-! ### The amplitude `arcsin (√(2 c)/√(c + k x²))` with parameter `1/2`, where `k x² > c > 0` -/

section arcsinHalf

variable {c k t : ℝ}

theorem arcsinHalf (hc : 0 < c) (hk : 0 < k) (h : c < k * t ^ 2) :
    (√2 * √c * (√(c + k * t ^ 2))⁻¹ ≤ 1 ∧ -1 ≤ √2 * √c * (√(c + k * t ^ 2))⁻¹) ∧
    RealEllipticDomain (Real.arcsin (√2 * √c * (√(c + k * t ^ 2))⁻¹)) 2⁻¹ ∧
    HasDerivAt (fun v => realEllipticF (Real.arcsin (√2 * √c * (√(c + k * v ^ 2))⁻¹)) 2⁻¹)
      (-(√2 * √c * k * t / (√(k * t ^ 2) * √(k * t ^ 2 - c) * √(c + k * t ^ 2)))) t ∧
    HasDerivAt (fun v => realEllipticE (Real.arcsin (√2 * √c * (√(c + k * v ^ 2))⁻¹)) 2⁻¹)
      (-(√2 * √c * k * t * √(k * t ^ 2) /
        (√(k * t ^ 2 - c) * (c + k * t ^ 2) * √(c + k * t ^ 2)))) t := by
  have h1 : 0 < k * t ^ 2 := hc.trans h
  have h2 : 0 < c + k * t ^ 2 := by linarith
  have h3 : 0 < k * t ^ 2 - c := by linarith
  have hw : (√2 * √c * (√(c + k * t ^ 2))⁻¹) ^ 2 = 2 * c / (c + k * t ^ 2) := by
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt h2.le, Real.sq_sqrt hc.le,
      Real.sq_sqrt zero_le_two]; rfl
  have e1 : 1 - 2 * c / (c + k * t ^ 2) = (k * t ^ 2 - c) / (c + k * t ^ 2) := by field_simp; ring
  have e2 : 1 - 2⁻¹ * (2 * c / (c + k * t ^ 2)) = k * t ^ 2 / (c + k * t ^ 2) := by field_simp; ring
  have p1 : 0 < 1 - 2 * c / (c + k * t ^ 2) := by rw [e1]; positivity
  have hle := abs_le_of_sq hw p1.le
  have hd : RealEllipticDomain (Real.arcsin (√2 * √c * (√(c + k * t ^ 2))⁻¹)) 2⁻¹ :=
    realEllipticDomain_of_lt_one (by norm_num) _
  have dC : HasDerivAt (fun v => c + k * v ^ 2) (2 * k * t) t :=
    ((((hasDerivAt_id' t).fun_pow 2).const_mul k).const_add c).congr_deriv (by simp; ring)
  have dw := ((dC.sqrt h2.ne').fun_inv (Real.sqrt_pos.2 h2).ne').const_mul (√2 * √c)
  have das := hasDerivAt_arcsin_of_sq dw hw p1
  have hS : 1 - 2⁻¹ * Real.sin (Real.arcsin (√2 * √c * (√(c + k * t ^ 2))⁻¹)) ^ 2 =
      k * t ^ 2 / (c + k * t ^ 2) := by rw [Real.sin_arcsin hle.1 hle.2, hw, e2]
  have q1 := Real.sq_sqrt h2.le
  have r1 := Real.sqrt_pos.2 h1
  have r2 := Real.sqrt_pos.2 h2
  have r3 := Real.sqrt_pos.2 h3
  refine ⟨⟨hle.2, hle.1⟩, hd,
    (ampF (g := fun v => Real.arcsin (√2 * √c * (√(c + k * v ^ 2))⁻¹)) hd das hS).congr_deriv ?_,
    (ampE (g := fun v => Real.arcsin (√2 * √c * (√(c + k * v ^ 2))⁻¹)) das hS).congr_deriv ?_⟩ <;>
  · rw [e1, Real.sqrt_div h1.le, Real.sqrt_div h3.le]
    generalize √(c + k * t ^ 2) = C at *
    generalize √(k * t ^ 2 - c) = D at *
    generalize √(k * t ^ 2) = G at *
    try rw [← q1]
    field_simp

end arcsinHalf

/-! ### The amplitude `arcsin (cos u/(1 + σ sin u))` with `σ = ±1`, where `σ sin u > 0` -/

section arcsinCos

variable {σ e f t : ℝ}

private theorem cos_sq_aux (hσ : σ = 1 ∨ σ = -1) (u : ℝ) :
    Real.cos u ^ 2 = 1 - (σ * Real.sin u) ^ 2 := by
  rcases hσ with rfl | rfl <;> · rw [Real.cos_sq']; ring

theorem arcsinCos_sq (hσ : σ = 1 ∨ σ = -1) (h : 0 < σ * Real.sin (e + f * t)) :
    (Real.cos (e + f * t) * (1 + σ * Real.sin (e + f * t))⁻¹) ^ 2 =
      (1 - σ * Real.sin (e + f * t)) / (1 + σ * Real.sin (e + f * t)) := by
  rw [mul_pow, cos_sq_aux hσ]
  have : 0 < 1 + σ * Real.sin (e + f * t) := by linarith
  field_simp
  ring

theorem arcsinCos_bound (hσ : σ = 1 ∨ σ = -1) (h : 0 < σ * Real.sin (e + f * t)) :
    -1 ≤ Real.cos (e + f * t) * (1 + σ * Real.sin (e + f * t))⁻¹ ∧
      Real.cos (e + f * t) * (1 + σ * Real.sin (e + f * t))⁻¹ ≤ 1 := by
  refine abs_le_of_sq (arcsinCos_sq hσ h) ?_
  have : 0 < 1 + σ * Real.sin (e + f * t) := by linarith
  rw [sub_nonneg, div_le_one this]; linarith

theorem arcsinCos_sin (hσ : σ = 1 ∨ σ = -1) (h : 0 < σ * Real.sin (e + f * t)) :
    Real.sin (Real.arcsin (Real.cos (e + f * t) * (1 + σ * Real.sin (e + f * t))⁻¹)) ^ 2 =
      (1 - σ * Real.sin (e + f * t)) / (1 + σ * Real.sin (e + f * t)) := by
  have := arcsinCos_bound hσ h
  rw [Real.sin_arcsin this.1 this.2, arcsinCos_sq hσ h]

theorem hasDerivAt_arcsinCos (hσ : σ = 1 ∨ σ = -1) (h : 0 < σ * Real.sin (e + f * t)) :
    HasDerivAt (fun v => Real.arcsin (Real.cos (e + f * v) * (1 + σ * Real.sin (e + f * v))⁻¹))
      (-(σ * f / (√2 * √(σ * Real.sin (e + f * t)) * √(1 + σ * Real.sin (e + f * t))))) t := by
  have h1 : 0 < 1 + σ * Real.sin (e + f * t) := by linarith
  have du : HasDerivAt (fun v => e + f * v) f t := by
    simpa using ((hasDerivAt_id t).const_mul f).const_add e
  have e1 : 1 - (1 - σ * Real.sin (e + f * t)) / (1 + σ * Real.sin (e + f * t)) =
      2 * (σ * Real.sin (e + f * t)) / (1 + σ * Real.sin (e + f * t)) := by field_simp; ring
  refine (hasDerivAt_arcsin_of_sq
    (w := fun v => Real.cos (e + f * v) * (1 + σ * Real.sin (e + f * v))⁻¹)
    (du.cos.fun_mul (((du.sin.const_mul σ).const_add 1).fun_inv h1.ne')) (arcsinCos_sq hσ h)
    (by rw [e1]; positivity)).congr_deriv ?_
  have e2 := cos_sq_aux hσ (e + f * t)
  have e3 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [e1, Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two]
  have q1 := Real.sq_sqrt h1.le
  have r1 := Real.sqrt_pos.2 h1
  have r2 := Real.sqrt_pos.2 h
  have h2 : -(Real.sin (e + f * t) * f) * (1 + σ * Real.sin (e + f * t))⁻¹ +
      Real.cos (e + f * t) * (-(σ * (Real.cos (e + f * t) * f)) /
        (1 + σ * Real.sin (e + f * t)) ^ 2) = -(σ * f / (1 + σ * Real.sin (e + f * t))) := by
    clear q1 r1 r2 e1 du h
    have h3 := h1.ne'
    generalize Real.sin (e + f * t) = s at *
    generalize Real.cos (e + f * t) = c at *
    obtain ⟨D, hD⟩ : ∃ D, 1 + σ * s = D := ⟨_, rfl⟩
    rw [hD] at h3 ⊢
    rw [← sub_eq_zero]
    field_simp
    rw [← hD]
    linear_combination f * (-σ) * e2 + f * (s + σ * s ^ 2) * e3
  simp only [neg_mul, mul_neg, neg_div] at h2 ⊢
  rw [h2]
  generalize √(1 + σ * Real.sin (e + f * t)) = X at *
  rw [← q1]
  field_simp

theorem arcsinCos_param {a b : ℝ} (hσ : σ = 1 ∨ σ = -1) (h : 0 < σ * Real.sin (e + f * t))
    (hab : 0 < a + b) :
    1 - (b + -a) * (a + b)⁻¹ *
      Real.sin (Real.arcsin (Real.cos (e + f * t) * (1 + σ * Real.sin (e + f * t))⁻¹)) ^ 2 =
      2 * (a + b * (σ * Real.sin (e + f * t))) / ((a + b) * (1 + σ * Real.sin (e + f * t))) := by
  have h1 : 0 < 1 + σ * Real.sin (e + f * t) := by linarith
  rw [arcsinCos_sin hσ h]; field_simp; ring

theorem arcsinCos_dom {a b : ℝ} (hσ : σ = 1 ∨ σ = -1) (h : 0 < σ * Real.sin (e + f * t))
    (hab : 0 < a + b) (hA : 0 < a + b * (σ * Real.sin (e + f * t))) :
    RealEllipticDomain (Real.arcsin (Real.cos (e + f * t) * (1 + σ * Real.sin (e + f * t))⁻¹))
      ((b + -a) * (a + b)⁻¹) := by
  have h1 : 0 < 1 + σ * Real.sin (e + f * t) := by linarith
  refine realEllipticDomain_of_abs_le (Real.neg_pi_div_two_le_arcsin _)
    (Real.arcsin_le_pi_div_two _) ?_
  rw [arcsinCos_param hσ h hab]; positivity

end arcsinCos

end OSR.Toolkit
