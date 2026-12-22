module

public import Mathlib.Algebra.CharZero.Infinite
public import OSR.Heads.Identity
public import OSR.Heads.Polynomial
public import OSR.Toolkit.LinearCombinationNear

@[expose] public section

/-!
# Linear combinations of integrals: polynomial heads

Rules on a polynomial `P(x)` write it as a quotient times a divisor (`PolynomialQuotient`), by its
coefficients (`Coeff`, `Expon`).  In each case the new integrand is the old one because of one
identity between values:

* `poly_quotient_mul`, `quotient_mul_of_coeff`: `Q(t) D(t) = P(t)` if the remainder is `0`;
* `quotient_mul_left`: the quotient of a product by one of its factors;
* `eval_two`, `eval_three`: `P(t) = c₀ + c₁ t + c₂ t² (+ c₃ t³)` if the degree is at most 2 (3).

`PolyLaws` adds to `NearLaws` what the conditions on degrees need: the order of the integers.
-/

namespace OSR.Toolkit

open OSR OSR.Heads Polynomial

/-- What a condition with a predicate head says. -/
theorem condF_pred {α : Type} [Field α] (I : Interp α) (P : FractionalPower.PowerExt I)
    (env : String → α) (s : OMSymbol) (x : String) (b a : Expr) :
    FractionalPower.CondF I P env (.pred s x b a) = (FractionalPower.DefinedArgsF I P env a ∧
      DefinedSomewhere I env x b ∧ I.ext.pred s (evalFns I env x b)
        (FractionalPower.evalArgsF I P env a)) := rfl

/-- An integer power with exponent `n ≥ 0` is defined at every point. -/
theorem pow_dom {α : Type} [Field α] (n : ℕ) (v : α) :
    ∃ k : ℤ, some (n : ℤ) = some k ∧ (k < 0 → ¬ v = 0) :=
  ⟨n, rfl, fun h => absurd h (by omega)⟩

/-- The laws for rules on polynomials: a comparison of integers is the usual one. -/
structure PolyLaws {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜)
    (P : FractionalPower.PowerExt I) : Prop extends NearLaws I P where
  lt_intCast : ∀ m n : ℤ, I.lt (m : 𝕜) (n : 𝕜) → m < n
  /-- Where a power with an exponent that is not an integer is defined, every power is. -/
  pow_of_nonint : ∀ u p q : 𝕜, (¬∃ k : ℤ, p = k) → P.powDefined u p → P.powDefined u q

theorem PolyLaws.realWith (E : Ext ℝ) :
    PolyLaws (Interp.real.withExt E) (FractionalPower.PowerExt.realWith E) :=
  ⟨NearLaws.realWith E, fun _ _ h => Int.cast_lt.1 (show ((_ : ℤ) : ℝ) < _ from h),
    fun _ _ _ hp h => h.elim .inl fun ⟨_, k, hk⟩ => (hp ⟨k, hk⟩).elim⟩

theorem PolyLaws.complexWith (E : Ext ℂ) :
    PolyLaws (Interp.complex.withExt E) (FractionalPower.PowerExt.complexWith E) :=
  ⟨NearLaws.complexWith E, fun m n h => by
    have h1 : (m : ℂ).re < (n : ℂ).re := h.2.2
    rwa [Complex.intCast_re, Complex.intCast_re, Int.cast_lt] at h1,
    fun _ _ _ hp h => h.elim .inl fun ⟨_, k, hk⟩ => (hp ⟨k, hk⟩).elim⟩

theorem PolyLaws.real : PolyLaws Interp.real FractionalPower.PowerExt.real :=
  ⟨NearLaws.real, (PolyLaws.realWith Interp.real.ext).lt_intCast,
    (PolyLaws.realWith Interp.real.ext).pow_of_nonint⟩

theorem PolyLaws.complex : PolyLaws Interp.complex FractionalPower.PowerExt.complex :=
  ⟨NearLaws.complex, (PolyLaws.complexWith Interp.complex.ext).lt_intCast,
    (PolyLaws.complexWith Interp.complex.ext).pow_of_nonint⟩

theorem PolyLaws.lt_natCast {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}
    {P : FractionalPower.PowerExt I} (L : PolyLaws I P) (m n : ℕ)
    (h : I.lt (m : 𝕜) (n : 𝕜)) : m < n := by
  have h1 := L.lt_intCast m n (by rwa [Int.cast_natCast, Int.cast_natCast])
  exact_mod_cast h1

/-- An integer that a condition makes positive is a natural number. -/
theorem PolyLaws.pos_nat {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}
    {P : FractionalPower.PowerExt I} (L : PolyLaws I P) {e : 𝕜} (k : ℤ) (he : e = k)
    (h : I.lt 0 e) : ∃ K : ℕ, 0 < K ∧ e = K := by
  have h1 := L.lt_intCast 0 k (by rwa [Int.cast_zero, ← he])
  obtain ⟨K, rfl⟩ := Int.eq_ofNat_of_zero_le h1.le
  exact ⟨K, by exact_mod_cast h1, by rw [he, Int.cast_natCast]⟩

variable {α : Type} [Field α] [CharZero α] {E : Ext α}

theorem toPoly_eval {f : PFun α} (h : IsPoly f) (t : α) : (toPoly f.val).eval t = f.val t := by
  obtain ⟨p, hp⟩ := h
  rw [toPoly_eq fun v => (hp v).2, (hp t).2]

/-- A quotient without remainder, as a polynomial function. -/
theorem quotient_mul_aux {f g : PFun α} (hf : IsPoly f) (hg : IsPoly g)
    (hr : toPoly f.val % toPoly g.val = 0) (t : α) :
    (toPoly f.val / toPoly g.val).eval t * g.val t = f.val t := by
  rw [← toPoly_eval hf, ← toPoly_eval hg, ← eval_mul, mul_comm]
  congr 1
  simpa [hr] using EuclideanDomain.div_add_mod (toPoly f.val) (toPoly g.val)

/-- **`PolynomialQuotient` with remainder `0`**: the quotient is defined, and times the divisor it
is the polynomial. -/
theorem poly_quotient_mul (hP : E.Gives polyQ.sym polyQMeaning)
    (hQ : E.Gives polynomialQuotient.sym quotientMeaning)
    (hR : E.Gives polynomialRemainder.sym remainderMeaning)
    (hI : E.Gives identity.sym identityMeaning) {f g : PFun α} {r z : PFun α}
    (h1 : E.pred polyQ.sym [f] []) (h2 : E.pred identity.sym [r, z] [])
    (hr : ∀ v, r.val v = E.bind polynomialRemainder.sym [f.val, g.val] [v])
    (hz : ∀ v, z.val v = 0) (hg : IsPoly g) (hg0 : ∃ v, g.val v ≠ 0) (t : α) :
    E.bindDefined polynomialQuotient.sym [f, g] [t] ∧
      E.bind polynomialQuotient.sym [f.val, g.val] [t] * g.val t = f.val t := by
  have hf : IsPoly f := (hP _ _).1 h1
  have h3 := (hI _ _).1 h2
  obtain ⟨v, hv⟩ := hg0
  refine ⟨(hQ.2 _ _).2 ⟨hf, hg, fun h => hv (by rw [← toPoly_eval hg, h, eval_zero])⟩, ?_⟩
  rw [hQ.1]
  refine quotient_mul_aux hf hg (Polynomial.funext fun v => ?_) t
  have h4 := (h3 v).2.2
  rw [hr, hz, hR.1] at h4
  simpa using h4

/-- **`PolynomialQuotient[P, x]`** for a polynomial with constant coefficient `0`. -/
theorem quotient_mul_of_coeff (hP : E.Gives polyQ.sym polyQMeaning)
    (hQ : E.Gives polynomialQuotient.sym quotientMeaning)
    (hC : E.Gives coefficient.sym coeffMeaning) {f g : PFun α}
    (h1 : E.pred polyQ.sym [f] []) (h2 : E.bind coefficient.sym [f.val] [0] = 0)
    (hg : ∀ v, g.dom v ∧ g.val v = v) (t : α) :
    E.bindDefined polynomialQuotient.sym [f, g] [t] ∧
      E.bind polynomialQuotient.sym [f.val, g.val] [t] * t = f.val t := by
  have hf : IsPoly f := (hP _ _).1 h1
  have hg' : IsPoly g := ⟨X, fun v => ⟨(hg v).1, by rw [(hg v).2, eval_X]⟩⟩
  have hX : toPoly g.val = X := toPoly_eq fun v => by rw [(hg v).2, eval_X]
  refine ⟨(hQ.2 _ _).2 ⟨hf, hg', hX ▸ X_ne_zero⟩, ?_⟩
  rw [hQ.1]
  have h3 : (toPoly f.val).coeff 0 = 0 := by
    rw [hC.1] at h2
    have h4 : natValue? (0 : α) = some 0 := by
      have h5 : ∃ n : ℕ, (n : α) = 0 := ⟨0, Nat.cast_zero⟩
      rw [natValue?, dite_eq_left h5]
      exact congrArg some (Nat.cast_eq_zero.1 h5.choose_spec)
    simpa only [h4] using h2
  have h5 := quotient_mul_aux hf hg' (by
    rw [hX]; exact (EuclideanDomain.mod_eq_zero).2 (X_dvd_iff.2 h3)) t
  rwa [(hg t).2] at h5

theorem natValue_cast (n : ℕ) : natValue? (n : α) = some n := by
  have h : ∃ k : ℕ, (k : α) = n := ⟨n, rfl⟩
  rw [natValue?, dite_eq_left h]
  exact congrArg some (Nat.cast_injective h.choose_spec)

/-- `Coeff[P, x, k]`. -/
theorem coeff_eq (hC : E.Gives coefficient.sym coeffMeaning) {f : PFun α} (hf : IsPoly f)
    {k : α} (n : ℕ) (hk : k = n) :
    E.bindDefined coefficient.sym [f] [k] ∧
      E.bind coefficient.sym [f.val] [k] = (toPoly f.val).coeff n := by
  subst hk
  exact ⟨(hC.2 _ _).2 ⟨hf, n, rfl⟩, by rw [hC.1]; simp only [natValue_cast]⟩

omit [CharZero α] in
/-- `Expon[P, x]`. -/
theorem expon_eq (hX : E.Gives exponent.sym exponMeaning) (f : PFun α) :
    E.bind exponent.sym [f.val] [] = ((toPoly f.val).natDegree : α) := hX.1 _ _

/-- A degree that a condition fixes. -/
theorem natDegree_eq (hX : E.Gives exponent.sym exponMeaning) {f : PFun α} (n : ℕ)
    (h : E.bind exponent.sym [f.val] [] = n) : (toPoly f.val).natDegree = n := by
  rw [expon_eq hX] at h
  exact Nat.cast_injective h

/-- A degree that a condition bounds. -/
theorem natDegree_lt {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜}
    {P : FractionalPower.PowerExt I} (L : PolyLaws I P)
    (hX : I.ext.Gives exponent.sym exponMeaning) {f : PFun 𝕜} (n : ℕ)
    (h : I.lt (I.ext.bind exponent.sym [f.val] []) n ∨ (n : 𝕜) = I.ext.bind exponent.sym [f.val]
        []) :
    (toPoly f.val).natDegree < n + 1 := by
  rw [expon_eq hX] at h
  rcases h with h | h
  · exact Nat.lt_succ_of_lt (L.lt_natCast _ _ h)
  · exact Nat.lt_succ_of_le (Nat.cast_injective h).ge

/-- The value of a polynomial by its coefficients. -/
theorem eval_coeffs {f : PFun α} (hf : IsPoly f) {n : ℕ} (hn : (toPoly f.val).natDegree < n) (t :
    α) :
    f.val t = ∑ i ∈ Finset.range n, (toPoly f.val).coeff i * t ^ i := by
  rw [← toPoly_eval hf, eval_eq_sum_range' hn]

/-- A polynomial with degree at most 2. -/
theorem eval_two (hC : E.Gives coefficient.sym coeffMeaning) {f : PFun α} (hf : IsPoly f)
    (hn : (toPoly f.val).natDegree < 3) (t : α) :
    f.val t = E.bind coefficient.sym [f.val] [0] + E.bind coefficient.sym [f.val] [1] * t +
      E.bind coefficient.sym [f.val] [2] * t ^ 2 := by
  rw [(coeff_eq hC hf 0 Nat.cast_zero.symm).2, (coeff_eq hC hf 1 Nat.cast_one.symm).2,
    (coeff_eq hC hf 2 (Nat.cast_ofNat (n := 2)).symm).2, eval_coeffs hf hn]
  simp [Finset.sum_range_succ]

/-- A polynomial with degree at most 3. -/
theorem eval_three (hC : E.Gives coefficient.sym coeffMeaning) {f : PFun α} (hf : IsPoly f)
    (hn : (toPoly f.val).natDegree < 4) (t : α) :
    f.val t = E.bind coefficient.sym [f.val] [0] + E.bind coefficient.sym [f.val] [1] * t +
      E.bind coefficient.sym [f.val] [2] * t ^ 2 + E.bind coefficient.sym [f.val] [3] * t ^ 3 := by
  rw [(coeff_eq hC hf 0 Nat.cast_zero.symm).2, (coeff_eq hC hf 1 Nat.cast_one.symm).2,
    (coeff_eq hC hf 2 (Nat.cast_ofNat (n := 2)).symm).2,
    (coeff_eq hC hf 3 (Nat.cast_ofNat (n := 3)).symm).2, eval_coeffs hf hn]
  simp [Finset.sum_range_succ]

/-- A coefficient with a numeral as index is defined. -/
theorem coeff_defined (hC : E.Gives coefficient.sym coeffMeaning) {f : PFun α} (hf : IsPoly f) :
    E.bindDefined coefficient.sym [f] [0] ∧ E.bindDefined coefficient.sym [f] [1] ∧
      E.bindDefined coefficient.sym [f] [2] ∧ E.bindDefined coefficient.sym [f] [3] :=
  ⟨(coeff_eq hC hf 0 Nat.cast_zero.symm).1, (coeff_eq hC hf 1 Nat.cast_one.symm).1,
    (coeff_eq hC hf 2 (Nat.cast_ofNat (n := 2)).symm).1,
    (coeff_eq hC hf 3 (Nat.cast_ofNat (n := 3)).symm).1⟩

/-- **A quotient by a factor of a product.** -/
theorem quotient_mul_left (hQ : E.Gives polynomialQuotient.sym quotientMeaning) {f g a : PFun α}
    (hg : IsPoly g) (ha : IsPoly a) (hf : ∀ v, f.dom v ∧ f.val v = g.val v * a.val v)
    (hg0 : ∃ v, g.val v ≠ 0) (t : α) :
    E.bindDefined polynomialQuotient.sym [f, g] [t] ∧
      E.bind polynomialQuotient.sym [f.val, g.val] [t] = a.val t := by
  obtain ⟨v, hv⟩ := hg0
  have h0 : toPoly g.val ≠ 0 := fun h => hv (by rw [← toPoly_eval hg, h, eval_zero])
  have h1 : ∀ v, f.val v = (toPoly g.val * toPoly a.val).eval v := fun v => by
    rw [(hf v).2, eval_mul, toPoly_eval hg, toPoly_eval ha]
  refine ⟨(hQ.2 _ _).2 ⟨⟨_, fun v => ⟨(hf v).1, h1 v⟩⟩, hg, h0⟩, ?_⟩
  rw [hQ.1]
  change (toPoly f.val / toPoly g.val).eval t = _
  rw [toPoly_eq h1, mul_div_cancel_left₀ _ h0, toPoly_eval ha]

end OSR.Toolkit
