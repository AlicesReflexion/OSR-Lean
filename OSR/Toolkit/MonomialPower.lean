module

public import OSR.Toolkit.RealRule
public import OSR.Toolkit.ReductionFormula

@[expose] public section

/-!
# Powers of products over ℝ

Over ℝ a power of a product is the product of the powers where those are defined
(`MonomialLaws`).  `PowerIs v p w` says that `v ^ p` is defined and equal to `w`; its rules compute
a power of a monomial from the powers of its factors.  Over ℂ the first of these rules is false on
the branch cuts.
-/

namespace OSR.Toolkit

open OSR OSR.FractionalPower

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `v ^ p` is defined and has the value `w`. -/
def PowerIs (P : PowerExt I) (v p w : 𝕜) : Prop := P.powDefined v p ∧ P.pow v p = w

/-- The powers of products and inverses, and the bases that have powers. -/
structure MonomialLaws (I : Interp 𝕜) (P : PowerExt I) : Prop where
  mul : ∀ {u v p w z : 𝕜}, PowerIs P u p w → PowerIs P v p z → PowerIs P (u * v) p (w * z)
  inv : ∀ {u p w : 𝕜}, PowerIs P u p w → PowerIs P u⁻¹ p w⁻¹
  /-- A positive number has all powers. -/
  of_pos : ∀ {u : 𝕜} (p : 𝕜), I.lt 0 u → P.powDefined u p
  /-- The square of a nonzero number has all powers. -/
  sq : ∀ {u : 𝕜} (p : 𝕜), u ≠ 0 → P.powDefined (u ^ 2) p
  /-- A base with one power that is not an integer power has all powers. -/
  of_nint : ∀ {u q : 𝕜} (p : 𝕜), P.powDefined u q → (¬ ∃ k : ℤ, q = k) → P.powDefined u p
  /-- `1` and the squares are positive. -/
  one : I.lt 0 1
  sq_pos : ∀ {c : 𝕜}, c ≠ 0 → I.lt 0 (c * c)
  /-- The sign of `s` from a power of `c s ^ p`: for odd `p` it is the sign of `c`, and `s > 0` if
  `p` is not an integer. -/
  nested : ∀ {s c β p m q : 𝕜}, P.powDefined (c * P.pow s p) m → P.powDefined s p → β ≠ 0 →
    ((∃ k : ℤ, m = k) → (∃ k : ℤ, p = k) → ∃ k : ℤ, q = k) →
    ((∃ k : ℤ, q = k) ∨ ((∃ k : ℤ, (p - 1) * 2⁻¹ = k) ∧ I.lt 0 (β * c)) ∨
      ((¬ ∃ k : ℤ, p = k) ∧ I.lt 0 β)) → P.powDefined (β * s) q

namespace MonomialLaws

variable (Mo : MonomialLaws I P)
include Mo

/-- A constant `c t²` with `c > 0` has all powers, and one with `c ≠ 0` the integer powers. -/
theorem const {c v q : 𝕜} (h : (∃ k : ℤ, q = k) ∨ I.lt 0 c) (t : 𝕜) (ht : t ≠ 0)
    (hv : v = c * t ^ 2) (K : PowerCalc I P) (hc : c ≠ 0) : PowerIs P v q (P.pow v q) := by
  refine ⟨?_, rfl⟩
  subst hv
  rcases h with ⟨n, rfl⟩ | h
  · exact K.int_defined _ _ (mul_ne_zero hc (pow_ne_zero 2 ht))
  · exact (mul Mo ⟨of_pos Mo q h, rfl⟩ ⟨sq Mo q ht, rfl⟩).1

/-- A base with a power `q` that is not an integer power also has the power `p`. -/
theorem lift {u p q : 𝕜} (K : PowerCalc I P) (hu : P.powDefined u q)
    (h : (∃ k : ℤ, p = k) ∨ ¬ ∃ k : ℤ, q = k) : P.powDefined u p := by
  rcases h with ⟨n, rfl⟩ | h
  · exact K.int_defined _ _ (K.ne_zero _ _ hu)
  · exact of_nint Mo p hu h

/-- `nested` for a base `c s ^ p` with the same constant as in `c s`. -/
theorem nested_same {s c p m q : 𝕜} (hs : P.powDefined s p) (h : P.powDefined (c * P.pow s p) m)
    (hc : c ≠ 0) (hm : (∃ k : ℤ, m = k) → (∃ k : ℤ, p = k) → ∃ k : ℤ, q = k)
    (h₁ : (∃ k : ℤ, q = k) ∨ (∃ k : ℤ, (p - 1) * 2⁻¹ = k) ∨ ¬ ∃ k : ℤ, p = k)
    (h₂ : (∃ k : ℤ, q = k) ∨ (∃ k : ℤ, (p - 1) * 2⁻¹ = k) ∨ I.lt 0 c) :
    P.powDefined (c * s) q :=
  Mo.nested h hs hc hm (by have := Mo.sq_pos hc; tauto)

/-- `nested` for a base `c s ^ p` and a power of `s`. -/
theorem nested_one {s c p m q : 𝕜} (hs : P.powDefined s p) (h : P.powDefined (c * P.pow s p) m)
    (hm : (∃ k : ℤ, m = k) → (∃ k : ℤ, p = k) → ∃ k : ℤ, q = k) (h1 : I.lt 0 1)
    (h₁ : (∃ k : ℤ, q = k) ∨ (∃ k : ℤ, (p - 1) * 2⁻¹ = k) ∨ ¬ ∃ k : ℤ, p = k)
    (h₂ : (∃ k : ℤ, q = k) ∨ (¬ ∃ k : ℤ, p = k) ∨ I.lt 0 c) : P.powDefined s q := by
  have := Mo.nested (β := 1) h hs one_ne_zero hm (by rw [one_mul]; tauto)
  rwa [one_mul] at this

end MonomialLaws

/-- An integer combination of integers is an integer, as an alternative to `Q`. -/
theorem int_or {p₁ p₂ r : 𝕜} {Q : Prop} (h₁ : (∃ k : ℤ, p₁ = k) ∨ Q) (h₂ : (∃ k : ℤ, p₂ = k) ∨ Q)
    (i j l : ℤ) (e : r = i * p₁ + j * p₂ + l) : (∃ k : ℤ, r = k) ∨ Q := by
  rcases h₁ with ⟨m, rfl⟩ | h
  · rcases h₂ with ⟨n, rfl⟩ | h
    · exact .inl ⟨i * m + j * n + l, by rw [e]; push_cast; ring⟩
    · exact .inr h
  · exact .inr h

namespace PowerIs

theorem of {v p : 𝕜} (h : P.powDefined v p) : PowerIs P v p (P.pow v p) := ⟨h, rfl⟩

theorem congr {u v p w : 𝕜} (h : PowerIs P u p w) (e : v = u) : PowerIs P v p w := e ▸ h

/-- The power `p + k`. -/
theorem shift (L : Laws I P) {v p w : 𝕜} (h : PowerIs P v p w) (k : ℤ) {q : 𝕜} (e : q = p + k) :
    PowerIs P v q (w * v ^ k) := by
  subst e
  exact ⟨L.pow.shift_defined _ _ k h.1, by
    rw [L.pow.pow_add_int _ _ k (L.pow.ne_zero _ _ h.1), h.2]⟩

theorem ne_zero (L : Laws I P) {v p w : 𝕜} (h : PowerIs P v p w) : w ≠ 0 :=
  h.2 ▸ L.alg.ne_zero _ _ h.1

end PowerIs

theorem MonomialLaws.real : MonomialLaws Interp.real PowerExt.real where
  mul {u v p w z} hu hv := by
    obtain ⟨h₁, rfl⟩ := hu
    obtain ⟨h₂, rfl⟩ := hv
    obtain ⟨h, e⟩ := RealRule.mul_rpow h₁ h₂
    exact ⟨h, e⟩
  inv {u p w} hu := by
    obtain ⟨h, rfl⟩ := hu
    rcases h with h | ⟨h, k, rfl⟩
    · exact ⟨.inl (inv_pos.2 h), Real.inv_rpow h.le _⟩
    · refine ⟨.inr ⟨inv_ne_zero h, k, rfl⟩, ?_⟩
      show u⁻¹ ^ (k : ℝ) = (u ^ (k : ℝ))⁻¹
      rw [Real.rpow_intCast, Real.rpow_intCast, inv_zpow]
  of_pos p h := .inl h
  sq p h := .inl (by positivity)
  of_nint p h hq := .inl (h.resolve_right fun h' => hq h'.2)
  one := by show (0 : ℝ) < 1; norm_num
  sq_pos h := mul_self_pos.2 h
  nested {s c β p m q} h hs hβ hm H := by
    have h₀ : s ≠ 0 := hs.elim (fun h => h.ne') fun h => h.1
    by_cases hq : ∃ k : ℤ, q = k
    · exact .inr ⟨mul_ne_zero hβ h₀, hq⟩
    rcases H with H | ⟨⟨k, hk⟩, H⟩ | ⟨hp, H⟩
    · exact absurd H hq
    · have hp : p = ((2 * k + 1 : ℤ) : ℝ) := by push_cast; linarith
      have h₁ := h.resolve_right fun h' => hq (hm h'.2 ⟨_, hp⟩)
      have h₂ : c * PowerExt.real.pow s p = c * s * (s ^ k) ^ 2 := by
        show c * s ^ p = _
        rw [hp, Real.rpow_intCast, zpow_add₀ h₀, zpow_mul, zpow_one, zpow_ofNat]
        rw [show (s ^ (2 : ℕ)) ^ k = (s ^ k) ^ 2 by rw [← zpow_natCast, ← zpow_mul,
          ← zpow_natCast, ← zpow_mul, mul_comm]]
        ring
      rw [h₂] at h₁
      have h₃ : 0 < c * s := pos_of_mul_pos_left h₁ (sq_nonneg _)
      have h₄ : (0 : ℝ) < β * c := H
      have h₅ : 0 < β * s * c ^ 2 := by nlinarith [mul_pos h₄ h₃]
      exact .inl (pos_of_mul_pos_left h₅ (sq_nonneg _))
    · exact .inl (mul_pos H (hs.resolve_right fun h' => hp h'.2))

theorem MonomialLaws.realWith (E : Ext ℝ) :
    MonomialLaws (Interp.real.withExt E) (PowerExt.realWith E) :=
  ⟨MonomialLaws.real.mul, MonomialLaws.real.inv, MonomialLaws.real.of_pos, MonomialLaws.real.sq,
    MonomialLaws.real.of_nint, MonomialLaws.real.one,
    MonomialLaws.real.sq_pos, MonomialLaws.real.nested⟩

end OSR.Toolkit
