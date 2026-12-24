module

public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.PositiveFactor
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

/-! # Identities of powers with principal values

A power of `u⁻¹` is the power of `u` with the opposite exponent wherever it has a value, and for
`a > 0` a power of `(a + z) (a - z)` is the product of the powers: over ℂ the imaginary parts of the
two factors are opposite, so their angles add without a jump. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

/-- Identities of powers that hold wherever the powers have a value. -/
structure PowerIdentities {𝕜 : Type} [RCLike 𝕜] (I : Interp 𝕜) (P : PowerExt I) : Prop where
  one : I.lt 0 1
  pos : ∀ k p, I.lt 0 k → P.powDefined k p
  pos_inv : ∀ k, I.lt 0 k → I.lt 0 k⁻¹
  /-- A positive constant times a base. -/
  mul_pos : ∀ k u p, I.lt 0 k → P.powDefined u p → P.powDefined (k * u) p
  /-- A power of an inverse. -/
  inv : ∀ u p, P.powDefined u p → P.powDefined u⁻¹ (-p) ∧ P.pow u⁻¹ (-p) = P.pow u p
  /-- A power of a difference of two squares. -/
  conj : ∀ a z p, I.lt 0 a → P.powDefined (a + z) p → P.powDefined (a - z) p →
    P.powDefined ((a + z) * (a - z)) p ∧
      P.pow ((a + z) * (a - z)) p = P.pow (a + z) p * P.pow (a - z) p
  /-- A base shifted away from the branch cut. -/
  shift : ∀ a u p, I.lt 0 a → P.powDefined u p → a + u ≠ 0 → P.powDefined (a + u) p
  /-- A power of a quotient of two bases with a positive difference. -/
  quot : ∀ a u p, I.lt 0 a → P.powDefined u p → P.powDefined (a + u) p →
    P.powDefined (u * (a + u)⁻¹) p ∧
      P.pow (u * (a + u)⁻¹) p = P.pow u p * (P.pow (a + u) p)⁻¹

theorem PowerIdentities.realWith (E : Ext ℝ) :
    PowerIdentities (Interp.real.withExt E) (PowerExt.realWith E) where
  one := one_pos (α := ℝ)
  pos _ _ h := .inl h
  pos_inv _ h := inv_pos (G₀ := ℝ).2 h
  mul_pos k u p hk h :=
    have hk : 0 < k := hk
    h.imp (_root_.mul_pos hk) fun h => ⟨mul_ne_zero hk.ne' h.1, h.2⟩
  inv u p h := by
    rcases h with h | ⟨h, k, rfl⟩
    · refine ⟨.inl (inv_pos.2 h), ?_⟩
      change u⁻¹ ^ (-p) = u ^ p
      rw [Real.inv_rpow h.le, Real.rpow_neg h.le, inv_inv]
    · refine ⟨.inr ⟨inv_ne_zero h, -k, by push_cast; rfl⟩, ?_⟩
      change u⁻¹ ^ (-(k : ℝ)) = u ^ (k : ℝ)
      rw [← Int.cast_neg, Real.rpow_intCast, Real.rpow_intCast, inv_zpow, zpow_neg, inv_inv]
  conj a z p _ h1 h2 := by
    rcases h1 with h1 | ⟨h1, k, rfl⟩
    · rcases h2 with h2 | ⟨h2, k, rfl⟩
      · exact ⟨.inl (_root_.mul_pos h1 h2), Real.mul_rpow h1.le h2.le⟩
      · refine ⟨.inr ⟨mul_ne_zero h1.ne' h2, k, rfl⟩, ?_⟩
        change ((a + z) * (a - z)) ^ (k : ℝ) = (a + z) ^ (k : ℝ) * (a - z) ^ (k : ℝ)
        rw [Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, mul_zpow]
    · have h2 : a - z ≠ 0 := h2.elim (fun h => ne_of_gt h) fun h => h.1
      refine ⟨.inr ⟨mul_ne_zero h1 h2, k, rfl⟩, ?_⟩
      change ((a + z) * (a - z)) ^ (k : ℝ) = (a + z) ^ (k : ℝ) * (a - z) ^ (k : ℝ)
      rw [Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, mul_zpow]
  shift a u p ha h h0 := by
    rcases h with h | ⟨-, k, hk⟩
    · exact .inl (add_pos ha h)
    · exact .inr ⟨h0, k, hk⟩
  quot a u p ha h1 h2 := by
    rcases h1 with h1 | ⟨h1, k, rfl⟩
    · have h3 : 0 < a + u := add_pos ha h1
      refine ⟨.inl (_root_.mul_pos h1 (inv_pos.2 h3)), ?_⟩
      change (u * (a + u)⁻¹) ^ p = u ^ p * ((a + u) ^ p)⁻¹
      rw [Real.mul_rpow h1.le (inv_pos.2 h3).le, Real.inv_rpow h3.le]
    · have h2 : a + u ≠ 0 := h2.elim (fun h => ne_of_gt h) fun h => h.1
      refine ⟨.inr ⟨mul_ne_zero h1 (inv_ne_zero h2), k, rfl⟩, ?_⟩
      change (u * (a + u)⁻¹) ^ (k : ℝ) = u ^ (k : ℝ) * ((a + u) ^ (k : ℝ))⁻¹
      rw [Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, mul_zpow, inv_zpow]

/-- For `r > 0` the angles of `r + z` and `r - z` add without a jump. -/
theorem arg_conj {r : ℝ} {z : ℂ} (h1 : (r : ℂ) + z ∈ Complex.slitPlane)
    (h2 : (r : ℂ) - z ∈ Complex.slitPlane) :
    Complex.arg (r + z) + Complex.arg (r - z) ∈ Set.Ioo (-Real.pi) Real.pi := by
  have a1 := Complex.arg_lt_pi_iff.2 (Complex.mem_slitPlane_iff.1 h1 |>.imp le_of_lt id)
  have a2 := Complex.arg_lt_pi_iff.2 (Complex.mem_slitPlane_iff.1 h2 |>.imp le_of_lt id)
  have b1 := Complex.neg_pi_lt_arg ((r : ℂ) + z)
  have b2 := Complex.neg_pi_lt_arg ((r : ℂ) - z)
  have i1 : ((r : ℂ) + z).im = z.im := by simp
  have i2 : ((r : ℂ) - z).im = -z.im := by simp
  have p := Real.pi_pos
  rcases lt_trichotomy z.im 0 with h | h | h
  · have c1 := Complex.arg_neg_iff.2 (i1 ▸ h)
    have c2 := Complex.arg_nonneg_iff.2 (i2 ▸ (neg_pos.2 h).le)
    constructor <;> linarith
  · have c1 : Complex.arg (r + z) = 0 := Complex.arg_eq_zero_iff.2
      ⟨((Complex.mem_slitPlane_iff.1 h1).resolve_right (by rw [i1]; exact not_not.2 h)).le,
        i1.trans h⟩
    have c2 : Complex.arg (r - z) = 0 := Complex.arg_eq_zero_iff.2
      ⟨((Complex.mem_slitPlane_iff.1 h2).resolve_right (by rw [i2, h]; simp)).le,
        by rw [i2, h, neg_zero]⟩
    rw [c1, c2]
    constructor <;> linarith
  · have c1 := Complex.arg_nonneg_iff.2 (i1 ▸ h.le)
    have c2 := Complex.arg_neg_iff.2 (i2 ▸ neg_neg_of_pos h)
    constructor <;> linarith

/-- The angles of `u` and `r + u` have the same sign, so their difference has no jump. -/
theorem arg_shift {r : ℝ} {u : ℂ} (h1 : u ∈ Complex.slitPlane)
    (h2 : (r : ℂ) + u ∈ Complex.slitPlane) :
    Complex.arg u + -Complex.arg (r + u) ∈ Set.Ioo (-Real.pi) Real.pi := by
  have a1 := Complex.arg_lt_pi_iff.2 (Complex.mem_slitPlane_iff.1 h1 |>.imp le_of_lt id)
  have a2 := Complex.arg_lt_pi_iff.2 (Complex.mem_slitPlane_iff.1 h2 |>.imp le_of_lt id)
  have b1 := Complex.neg_pi_lt_arg u
  have b2 := Complex.neg_pi_lt_arg ((r : ℂ) + u)
  have i2 : ((r : ℂ) + u).im = u.im := by simp
  rcases lt_or_ge u.im 0 with h | h
  · have c1 := Complex.arg_neg_iff.2 h
    have c2 := Complex.arg_neg_iff.2 (i2 ▸ h)
    constructor <;> linarith
  · have c1 := Complex.arg_nonneg_iff.2 h
    have c2 := Complex.arg_nonneg_iff.2 (i2 ▸ h)
    constructor <;> linarith

theorem PowerIdentities.complexWith (E : Ext ℂ) :
    PowerIdentities (Interp.complex.withExt E) (PowerExt.complexWith E) where
  one := by
    refine ⟨Complex.zero_im, Complex.one_im, ?_⟩
    rw [Complex.zero_re, Complex.one_re]
    exact one_pos
  pos k p h := by
    obtain ⟨r, hr, rfl⟩ := exists_real_of_pos h
    exact .inl (Complex.ofReal_mem_slitPlane.2 hr)
  pos_inv k h := by
    obtain ⟨r, hr, rfl⟩ := exists_real_of_pos h
    rw [← Complex.ofReal_inv]
    refine ⟨Complex.zero_im, Complex.ofReal_im _, ?_⟩
    rw [Complex.zero_re, Complex.ofReal_re]
    exact inv_pos.2 hr
  mul_pos k u p hk h := by
    obtain ⟨r, hr, rfl⟩ := exists_real_of_pos hk
    refine h.imp (fun h => ?_) fun h => ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') h.1, h.2⟩
    have h1 := Complex.arg_real_mul u hr
    rw [Complex.mem_slitPlane_iff_arg] at h ⊢
    exact ⟨h1 ▸ h.1, mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') h.2⟩
  inv u p h := by
    rcases h with h | ⟨h, k, rfl⟩
    · have hs : u⁻¹ ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff_arg, Complex.arg_inv,
          ite_eq_right (Complex.slitPlane_arg_ne_pi h)]
        exact ⟨fun e => by linarith [Complex.neg_pi_lt_arg u],
          inv_ne_zero (Complex.slitPlane_ne_zero h)⟩
      refine ⟨.inl hs, ?_⟩
      change u⁻¹ ^ (-p) = u ^ p
      rw [Complex.inv_cpow _ _ (Complex.slitPlane_arg_ne_pi h), Complex.cpow_neg, inv_inv]
    · refine ⟨.inr ⟨inv_ne_zero h, -k, by push_cast; rfl⟩, ?_⟩
      change u⁻¹ ^ (-(k : ℂ)) = u ^ (k : ℂ)
      rw [← Int.cast_neg, Complex.cpow_intCast, Complex.cpow_intCast, inv_zpow, zpow_neg, inv_inv]
  conj a z p ha h1 h2 := by
    have hz : ∀ k : ℤ, p = k → a + z ≠ 0 → a - z ≠ 0 →
        (PowerExt.complexWith E).powDefined ((a + z) * (a - z)) p ∧
          ((a + z) * (a - z)) ^ p = (a + z) ^ p * (a - z) ^ p := by
      rintro k rfl h1 h2
      exact ⟨.inr ⟨mul_ne_zero h1 h2, k, rfl⟩, by
        rw [Complex.cpow_intCast, Complex.cpow_intCast, Complex.cpow_intCast, mul_zpow]⟩
    rcases h1 with h1 | ⟨h1, k, hk⟩
    · rcases h2 with h2 | ⟨h2, k, hk⟩
      · obtain ⟨r, hr, rfl⟩ := exists_real_of_pos ha
        have h := arg_conj h1 h2
        have n1 := Complex.slitPlane_ne_zero h1
        have n2 := Complex.slitPlane_ne_zero h2
        have hs : (r + z) * (r - z) ∈ Complex.slitPlane := by
          rw [Complex.mem_slitPlane_iff_arg]
          refine ⟨?_, mul_ne_zero n1 n2⟩
          rw [Complex.arg_mul n1 n2 ⟨h.1, h.2.le⟩]
          exact h.2.ne
        refine ⟨.inl hs, ?_⟩
        change ((r + z) * (r - z)) ^ p = (r + z) ^ p * (r - z) ^ p
        exact Complex.mul_cpow (by rw [Set.mem_Ioc]; exact ⟨h.1, h.2.le⟩) p
      · exact hz k hk (Complex.slitPlane_ne_zero h1) h2
    · exact hz k hk h1 (h2.elim Complex.slitPlane_ne_zero fun h => h.1)
  shift a u p ha h h0 := by
    rcases h with h | ⟨-, k, hk⟩
    · obtain ⟨r, hr, rfl⟩ := exists_real_of_pos ha
      refine .inl (Complex.mem_slitPlane_iff.2 ?_)
      rcases Complex.mem_slitPlane_iff.1 h with h | h
      · exact .inl (by rw [Complex.add_re, Complex.ofReal_re]; linarith)
      · exact .inr (by rwa [Complex.add_im, Complex.ofReal_im, zero_add])
    · exact .inr ⟨h0, k, hk⟩
  quot a u p ha h1 h2 := by
    have hz : ∀ k : ℤ, p = k → u ≠ 0 → a + u ≠ 0 →
        (PowerExt.complexWith E).powDefined (u * (a + u)⁻¹) p ∧
          (u * (a + u)⁻¹) ^ p = u ^ p * ((a + u) ^ p)⁻¹ := by
      rintro k rfl h1 h2
      exact ⟨.inr ⟨mul_ne_zero h1 (inv_ne_zero h2), k, rfl⟩, by
        rw [Complex.cpow_intCast, Complex.cpow_intCast, Complex.cpow_intCast, mul_zpow, inv_zpow]⟩
    rcases h1 with h1 | ⟨h1, k, hk⟩
    · rcases h2 with h2 | ⟨h2, k, hk⟩
      · obtain ⟨r, hr, rfl⟩ := exists_real_of_pos ha
        have h := arg_shift h1 h2
        have n1 := Complex.slitPlane_ne_zero h1
        have n2 := Complex.slitPlane_ne_zero h2
        have e := Complex.arg_inv ((r : ℂ) + u)
        rw [ite_eq_right (Complex.slitPlane_arg_ne_pi h2)] at e
        rw [← e] at h
        have hs : u * ((r : ℂ) + u)⁻¹ ∈ Complex.slitPlane := by
          rw [Complex.mem_slitPlane_iff_arg]
          refine ⟨?_, mul_ne_zero n1 (inv_ne_zero n2)⟩
          rw [Complex.arg_mul n1 (inv_ne_zero n2) ⟨h.1, h.2.le⟩]
          exact h.2.ne
        refine ⟨.inl hs, ?_⟩
        change (u * ((r : ℂ) + u)⁻¹) ^ p = u ^ p * (((r : ℂ) + u) ^ p)⁻¹
        rw [Complex.mul_cpow (by rw [Set.mem_Ioc]; exact ⟨h.1, h.2.le⟩) p,
          Complex.inv_cpow _ _ (Complex.slitPlane_arg_ne_pi h2)]
      · exact hz k hk (Complex.slitPlane_ne_zero h1) h2
    · exact hz k hk h1 (h2.elim Complex.slitPlane_ne_zero fun h => h.1)

section
variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- A constant `k` taken out of a power, if `k > 0` or the exponent is an integer. -/
theorem Laws.take_constant (L : Laws I P) {U k D p : 𝕜} (hk : (∃ j : ℤ, p = j) ∨ I.lt 0 k)
    (e : U = k * D) (hU : P.powDefined U p) (hD : P.powDefined D p) :
    P.powDefined k p ∧ P.pow U p = P.pow k p * P.pow D p := by
  subst e
  exact L.alg.mul_base _ _ _ hk hU hD

/-- A power of `k (a + z) (a - z)` for `a > 0`. -/
theorem Laws.take_conjugates (L : Laws I P) (J : PowerIdentities I P) {U k D E a z p : 𝕜}
    (ha : (∃ j : ℤ, p = j) ∨ I.lt 0 a) (h1 : D = a + z) (h2 : E = a - z) (hk : (∃ j : ℤ, p = j) ∨ I.lt 0 k)
    (e : U = k * (D * E)) (hU : P.powDefined U p) (hD : P.powDefined D p)
    (hE : P.powDefined E p) :
    P.powDefined k p ∧ P.pow U p = P.pow k p * (P.pow D p * P.pow E p) := by
  subst h1 h2
  obtain ⟨m1, m2⟩ : P.powDefined ((a + z) * (a - z)) p ∧
      P.pow ((a + z) * (a - z)) p = P.pow (a + z) p * P.pow (a - z) p := by
    rcases ha with ⟨j, rfl⟩ | ha
    · have h0 := mul_ne_zero (L.pow.ne_zero _ _ hD) (L.pow.ne_zero _ _ hE)
      have h1 := L.pow.int_defined _ j h0
      exact ⟨h1, (L.alg.mul_base _ _ _ (.inl ⟨j, rfl⟩) h1 hE).2⟩
    · exact J.conj a z p ha hD hE
  rw [← m2]
  exact L.take_constant hk e hU m1

end

/-- Over ℝ a power of a product has a value where the powers of both factors have one. -/
theorem defined_mul {E : Ext ℝ} {u v p : ℝ} (hu : (PowerExt.realWith E).powDefined u p)
    (hv : (PowerExt.realWith E).powDefined v p) : (PowerExt.realWith E).powDefined (u * v) p := by
  have h0 := mul_ne_zero ((Laws.realWith E).pow.ne_zero _ _ hu)
    ((Laws.realWith E).pow.ne_zero _ _ hv)
  rcases hu with hu | ⟨-, j⟩
  · rcases hv with hv | ⟨-, j⟩
    · exact .inl (mul_pos hu hv)
    · exact .inr ⟨h0, j⟩
  · exact .inr ⟨h0, j⟩

/-- Over ℝ the two factors `D` and `E` with a positive sum are positive where a power of
`k D E` with a non-integer exponent has a value. -/
theorem defined_conj {E : Ext ℝ} {U k D F s p : ℝ} (hs : 0 < s) (hk : (∃ j : ℤ, p = j) ∨ 0 < k)
    (h : D + F = s) (e : U = k * (D * F)) (hU : (PowerExt.realWith E).powDefined U p) :
    (PowerExt.realWith E).powDefined D p ∧ (PowerExt.realWith E).powDefined F p := by
  subst e
  have hz : ∀ j : ℤ, p = j → k * (D * F) ≠ 0 →
      (PowerExt.realWith E).powDefined D p ∧ (PowerExt.realWith E).powDefined F p := fun j hj h0 =>
    have h0 := right_ne_zero_of_mul h0
    ⟨.inr ⟨left_ne_zero_of_mul h0, j, hj⟩, .inr ⟨right_ne_zero_of_mul h0, j, hj⟩⟩
  rcases hU with hU | ⟨hU, j, hj⟩
  · rcases hk with ⟨j, hj⟩ | hk
    · exact hz j hj hU.ne'
    · have h0 := (mul_pos_iff_of_pos_left hk).1 hU
      rcases mul_pos_iff.1 h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨.inl h1, .inl h2⟩
      · linarith
  · exact hz j hj hU

/-- A condition that a term has a value. -/
theorem Laws.dom_of_defined {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {env : String → 𝕜} {e : Expr} (h : CondF I P env (.defined e)) : Dom I P env e :=
  (L.read _ _).2.1 ((L.cond env (.defined e)).2 h)

end OSR.Toolkit
