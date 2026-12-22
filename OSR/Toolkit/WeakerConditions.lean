module

public import OSR.HeadSemantics

/-!
A rule follows from a rule with the same statement and weaker conditions.

`CRule.Holds.real_of`, `CRule.Holds.complex_of`, `CRule.HoldsF.real_of`, and
`CRule.HoldsF.complex_of` take the proof of such a rule `r` (say a `_nondegenerate` variant), the
conditions `new` of `r` that `s` does not have, and a proof that the conditions of `s` imply them.
-/

@[expose] public section

open OSR OSR.FractionalPower

namespace OSR.Calculus

/-! Integer literals, for evaluating the powers in conditions. -/

section Literals

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem intValue?_zero : intValue? (0 : 𝕜) = some 0 := (intValue?_eq _ _).2 (by simp)

theorem intValue?_one : intValue? (1 : 𝕜) = some 1 := (intValue?_eq _ _).2 (by simp)

theorem intValue?_neg_one : intValue? (-1 : 𝕜) = some (-1) := (intValue?_eq _ _).2 (by simp)

theorem intValue?_intCast (n : ℤ) : intValue? (n : 𝕜) = some n := (intValue?_eq _ _).2 rfl

theorem intValue?_intCast_add_one (n : ℤ) : intValue? ((n : 𝕜) + 1) = some (n + 1) :=
  (intValue?_eq _ _).2 (by push_cast; rfl)

theorem intValue?_ofNat (n : ℕ) [n.AtLeastTwo] :
    intValue? (no_index (OfNat.ofNat n : 𝕜)) = some (OfNat.ofNat n) :=
  (intValue?_eq _ _).2 (by norm_cast)

theorem intValue?_neg_ofNat (n : ℕ) [n.AtLeastTwo] :
    intValue? (-(no_index (OfNat.ofNat n : 𝕜))) = some (-(OfNat.ofNat n)) :=
  (intValue?_eq _ _).2 (by push_cast; rfl)

theorem intValue?_ofNat_mul (k : ℕ) [k.AtLeastTwo] (n : ℤ) :
    intValue? (no_index (OfNat.ofNat k) * (n : 𝕜)) = some (OfNat.ofNat k * n) :=
  (intValue?_eq _ _).2 (by push_cast; rfl)

theorem ne_neg_one_of_nonint {p : 𝕜} (h : ∀ n : ℤ, ¬ intValue? p = some n) : ¬ p = -1 :=
  fun e => h (-1) ((intValue?_eq _ _).2 (by push_cast; exact e))

theorem exists_ofNat_mul (k : ℕ) [k.AtLeastTwo] (n : ℤ) :
    ∃ a : ℤ, no_index (OfNat.ofNat k) * (n : 𝕜) = a := ⟨OfNat.ofNat k * n, by push_cast; rfl⟩

theorem add_one_ne_zero_of_nonint {p : 𝕜} (h : ∀ n : ℤ, ¬ intValue? p = some n) : ¬ p + 1 = 0 :=
  fun e => h (-1) ((intValue?_eq _ _).2 (by push_cast; linear_combination e))

theorem add_one_ne_zero_of_half_int {m : 𝕜}
    (h : ∃ n : ℤ, intValue? (m * (1 / 2)) = some n) : ¬ m + 1 = 0 := by
  rintro e
  obtain ⟨n, hn⟩ := h
  have eq := (intValue?_eq _ _).1 hn
  have two : ((2 * n : ℤ) : 𝕜) = ((-1 : ℤ) : 𝕜) := by push_cast; linear_combination e - 2 * eq
  have := Int.cast_injective two
  omega

end Literals

theorem rpow_intCast_add_one (x : ℝ) (n : ℤ) : x ^ ((n : ℝ) + 1) = x ^ (n + 1) := by
  rw [← Real.rpow_intCast]; push_cast; rfl

theorem cpow_intCast_add_one (x : ℂ) (n : ℤ) : x ^ ((n : ℂ) + 1) = x ^ (n + 1) := by
  rw [← Complex.cpow_intCast]; push_cast; rfl

theorem rpow_ofNat_mul (x : ℝ) (k : ℕ) [k.AtLeastTwo] (n : ℤ) :
    x ^ (no_index (OfNat.ofNat k) * (n : ℝ)) = x ^ (OfNat.ofNat k * n : ℤ) := by
  rw [← Real.rpow_intCast]; push_cast; rfl

theorem cpow_ofNat_mul (x : ℂ) (k : ℕ) [k.AtLeastTwo] (n : ℤ) :
    x ^ (no_index (OfNat.ofNat k) * (n : ℂ)) = x ^ (OfNat.ofNat k * n : ℤ) := by
  rw [← Complex.cpow_intCast]; push_cast; rfl

theorem exists_intCast_add_one {𝕜 : Type} [NontriviallyNormedField 𝕜] (n : ℤ) :
    ∃ k : ℤ, (n : 𝕜) + 1 = k := ⟨n + 1, by push_cast; rfl⟩

/-- Everything a statement says except its conditions. -/
def CRule.core (r : CRule) :=
  (r.shape, r.x, r.body, r.point, r.result, r.integrals, r.substs)

theorem CRule.Holds.real_of {r s : CRule} (same : s.core = r.core) (new : List Cond)
    (sub : ∀ c ∈ r.conditions, c ∈ s.conditions ∨ c ∈ new)
    (imp : ∀ env, (∀ c ∈ s.conditions, c.Holds Interp.real env) →
      ∀ c ∈ new, c.Holds Interp.real env)
    (h : r.Holds .real) : s.Holds .real := by
  have hc : ∀ env, (∀ c ∈ s.conditions, c.Holds Interp.real env) →
      ∀ c ∈ r.conditions, c.Holds Interp.real env :=
    fun env g c m => (sub c m).elim (g c) (imp env g c)
  simp only [CRule.core, Prod.mk.injEq] at same
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := same
  simp only [CRule.Holds, h1, h2, h3, h4, h5, h6, h7] at h ⊢
  split <;> simp_all only [] <;> first | exact h | exact fun env g => h env (hc env g)

theorem CRule.Holds.complex_of {r s : CRule} (same : s.core = r.core) (new : List Cond)
    (sub : ∀ c ∈ r.conditions, c ∈ s.conditions ∨ c ∈ new)
    (imp : ∀ env, (∀ c ∈ s.conditions, c.Holds Interp.complex env) →
      ∀ c ∈ new, c.Holds Interp.complex env)
    (h : r.Holds .complex) : s.Holds .complex := by
  have hc : ∀ env, (∀ c ∈ s.conditions, c.Holds Interp.complex env) →
      ∀ c ∈ r.conditions, c.Holds Interp.complex env :=
    fun env g c m => (sub c m).elim (g c) (imp env g c)
  simp only [CRule.core, Prod.mk.injEq] at same
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := same
  simp only [CRule.Holds, h1, h2, h3, h4, h5, h6, h7] at h ⊢
  split <;> simp_all only [] <;> first | exact h | exact fun env g => h env (hc env g)

theorem CRule.HoldsF.real_of {r s : CRule} (same : s.core = r.core) (new : List Cond)
    (sub : ∀ c ∈ r.conditions, c ∈ s.conditions ∨ c ∈ new)
    (imp : ∀ env, (∀ c ∈ s.conditions, CondF Interp.real PowerExt.real env c) →
      ∀ c ∈ new, CondF Interp.real PowerExt.real env c)
    (h : r.HoldsF .real) : s.HoldsF .real := by
  have hc : ∀ env, (∀ c ∈ s.conditions, CondF Interp.real PowerExt.real env c) →
      ∀ c ∈ r.conditions, CondF Interp.real PowerExt.real env c :=
    fun env g c m => (sub c m).elim (g c) (imp env g c)
  simp only [CRule.core, Prod.mk.injEq] at same
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := same
  simp only [CRule.HoldsF, h1, h2, h3, h4, h5, h6, h7] at h ⊢
  split <;> simp_all only [] <;> first | exact h | exact fun env g => h env (hc env g)

theorem CRule.HoldsF.complex_of {r s : CRule} (same : s.core = r.core) (new : List Cond)
    (sub : ∀ c ∈ r.conditions, c ∈ s.conditions ∨ c ∈ new)
    (imp : ∀ env, (∀ c ∈ s.conditions, CondF Interp.complex PowerExt.complex env c) →
      ∀ c ∈ new, CondF Interp.complex PowerExt.complex env c)
    (h : r.HoldsF .complex) : s.HoldsF .complex := by
  have hc : ∀ env, (∀ c ∈ s.conditions, CondF Interp.complex PowerExt.complex env c) →
      ∀ c ∈ r.conditions, CondF Interp.complex PowerExt.complex env c :=
    fun env g c m => (sub c m).elim (g c) (imp env g c)
  simp only [CRule.core, Prod.mk.injEq] at same
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := same
  simp only [CRule.HoldsF, h1, h2, h3, h4, h5, h6, h7] at h ⊢
  split <;> simp_all only [] <;> first | exact h | exact fun env g => h env (hc env g)

end OSR.Calculus
