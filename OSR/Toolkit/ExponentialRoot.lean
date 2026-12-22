module

public import OSR.Toolkit.GeneralRoot
public import Mathlib.Topology.Algebra.Module.Cardinality

@[expose] public section

/-!
# The substitution `y = F ^ (e (c + d x) / k)`

The integrand has the factor `G ^ (h (f + g x)) H ^ (t (r + s x))`, whose logarithmic derivative is
`q d e ln F` for a rational number `q` with the denominator `k`.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

/-- Powers of a constant base where they are defined at all exponents near a point. -/
structure ExpPower {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) (P : PowerExt I)
    (S : 𝕜 → Prop) : Prop where
  defined : ∀ u q, S u → P.powDefined u q
  near : ∀ u α β v, β ≠ 0 → (∀ᶠ w in 𝓝 v, P.powDefined u (α + β * w)) → S u
  exp_ln : ∀ u q, S u → P.pow u q = I.exp (q * I.ln u)
  exp_add : ∀ a b, I.exp (a + b) = I.exp a * I.exp b
  exp_zero : I.exp 0 = 1
  exp_int_mul : ∀ a (z : ℤ), I.exp (z * a) = I.exp a ^ z
  deriv : ∀ u, HasStrictDerivAt I.exp (I.exp u) u

theorem not_eventually_int {𝕜 : Type} [RCLike 𝕜] {α β v : 𝕜} (hβ : β ≠ 0) :
    ¬ ∀ᶠ w in 𝓝 v, ∃ k : ℤ, α + β * w = k := by
  intro h
  have hs : (Set.range fun k : ℤ => ((k : 𝕜) - α) * β⁻¹) ∈ 𝓝 v :=
    mem_of_superset h fun w ⟨k, hk⟩ => ⟨k, by
      dsimp only
      rw [← hk]
      field_simp
      ring⟩
  obtain ⟨w, h₁, h₂⟩ := ((Set.countable_range fun k : ℤ =>
    ((k : 𝕜) - α) * β⁻¹).dense_compl 𝕜).inter_nhds_nonempty hs
  exact h₁ h₂

theorem ExpPower.real : ExpPower Interp.real PowerExt.real (fun u => 0 < u) where
  defined _ _ h := .inl h
  near u α β v hβ h := by
    by_contra hu
    exact not_eventually_int hβ (h.mono fun w hw => (hw.resolve_left hu).2)
  exp_ln u q h := by
    change u ^ q = Real.exp (q * Real.log u)
    rw [Real.rpow_def_of_pos h, mul_comm]
  exp_add := Real.exp_add
  exp_zero := Real.exp_zero
  exp_int_mul a z := by
    change Real.exp (z * a) = Real.exp a ^ z
    rw [mul_comm, Real.exp_mul, Real.rpow_intCast]
  deriv := Real.hasStrictDerivAt_exp

theorem ExpPower.complex : ExpPower Interp.complex PowerExt.complex (fun u => u ∈ Complex.slitPlane) where
  defined _ _ h := .inl h
  near u α β v hβ h := by
    by_contra hu
    exact not_eventually_int hβ (h.mono fun w hw => (hw.resolve_left hu).2)
  exp_ln u q h := by
    change u ^ q = Complex.exp (q * Complex.log u)
    rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero h), mul_comm]
  exp_add := Complex.exp_add
  exp_zero := Complex.exp_zero
  exp_int_mul := fun a z => Complex.exp_int_mul a z
  deriv := Complex.hasStrictDerivAt_exp

theorem ExpPower.realWith (E : Ext ℝ) :
    ExpPower (Interp.real.withExt E) (PowerExt.realWith E) (fun u => 0 < u) :=
  ⟨ExpPower.real.1, ExpPower.real.2, ExpPower.real.3, ExpPower.real.4, ExpPower.real.5,
    ExpPower.real.6, ExpPower.real.7⟩

theorem ExpPower.complexWith (E : Ext ℂ) :
    ExpPower (Interp.complex.withExt E) (PowerExt.complexWith E) (fun u => u ∈ Complex.slitPlane) :=
  ⟨ExpPower.complex.1, ExpPower.complex.2, ExpPower.complex.3, ExpPower.complex.4,
    ExpPower.complex.5, ExpPower.complex.6, ExpPower.complex.7⟩

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {S : 𝕜 → Prop}

theorem ExpPower.ne_zero (X : ExpPower I P S) (a : 𝕜) : I.exp a ≠ 0 := fun h => by
  have := X.exp_add a (-a)
  rw [add_neg_cancel, X.exp_zero, h, zero_mul] at this
  exact one_ne_zero this

/-- `exp a = C · exp (b / k) ^ z` with `a = a₀ + q b`. -/
theorem ExpPower.carry (X : ExpPower I P S) {a₁ a₂ c₁ c₂ b : 𝕜} {q : ℚ}
    (h : a₁ + a₂ = c₁ + c₂ + q * b) :
    I.exp a₁ * I.exp a₂ = I.exp c₁ * I.exp c₂ * I.exp (b * (q.den : 𝕜)⁻¹) ^ q.num ∧
      I.exp (b * (q.den : 𝕜)⁻¹) ^ q.den = I.exp b := by
  have hk : (q.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  constructor
  · rw [← X.exp_add, ← X.exp_add, ← X.exp_int_mul, ← X.exp_add, h, Rat.cast_def]
    congr 1
    field_simp
  · rw [← zpow_natCast, ← X.exp_int_mul]
    congr 1
    push_cast
    field_simp

end

end OSR.FractionalPower
