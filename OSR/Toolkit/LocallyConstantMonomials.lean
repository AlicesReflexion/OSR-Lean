module

public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios

@[expose] public section

/-! # Powers of `x` with sums of exponents

RUBI takes a power of `x` out of a sum, and writes `(k x ^ s v) ^ p` as `k ^ p x ^ (s p) v ^ p`
times a factor that is constant between the branch cuts.  `PowerValue x a u` says that `x ^ a` has
the value `u`; with it each power of `x` in such a rule is written with a few chosen ones. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `x ^ a` is defined and has the value `u`. -/
def PowerValue (P : PowerExt I) (x a u : 𝕜) : Prop := P.powDefined x a ∧ P.pow x a = u

namespace PowerValue

variable {x a b u v : 𝕜}

theorem self (h : P.powDefined x a) : PowerValue P x a (P.pow x a) := ⟨h, rfl⟩

theorem congr (h : PowerValue P x a u) (e : a = b) : PowerValue P x b u := e ▸ h

theorem add (L : Laws I P) (h : PowerValue P x a u) (h' : PowerValue P x b v) :
    PowerValue P x (a + b) (u * v) := by
  obtain ⟨h1, h2⟩ := L.alg.add x a b h.1 h'.1
  exact ⟨h1, by rw [h2, h.2, h'.2]⟩

theorem int (L : Laws I P) (h : x ≠ 0) (j : ℤ) : PowerValue P x j (x ^ j) :=
  ⟨L.pow.int_defined _ _ h, L.pow.pow_int _ _⟩

theorem ne_zero (L : Laws I P) (h : PowerValue P x a u) : u ≠ 0 :=
  h.2 ▸ L.alg.ne_zero _ _ h.1

/-- `x ^ (j a) = (x ^ a) ^ j` for an integer `j`. -/
theorem zpow (L : Laws I P) (h : PowerValue P x a u) (j : ℤ) : PowerValue P x (j * a) (u ^ j) := by
  have x0 := L.pow.ne_zero _ _ h.1
  have u0 := h.ne_zero L
  have h0 : PowerValue P x ((0 : ℤ) : 𝕜) (x ^ (0 : ℤ)) := int L x0 0
  have hn : PowerValue P x (-a) u⁻¹ := by
    obtain ⟨h1, h2⟩ := L.shift (-1) 0 h.1 rfl (e := -a) (by push_cast; ring) rfl
    exact ⟨h1, by rw [h2, h.2, zpow_neg_one, zpow_zero, mul_one]⟩
  induction j with
  | zero => exact (h0.congr (by simp)).1 |> fun k => ⟨k, by simpa using h0.2⟩
  | succ i ih =>
    have := ih.add L h
    exact ⟨(this.congr (by push_cast; ring)).1, by
      rw [(this.congr (b := ((i + 1 : ℤ) : 𝕜) * a) (by push_cast; ring)).2, zpow_add_one₀ u0]⟩
  | pred i ih =>
    have := ih.add L hn
    exact ⟨(this.congr (by push_cast; ring)).1, by
      rw [(this.congr (b := ((-i - 1 : ℤ) : 𝕜) * a) (by push_cast; ring)).2, zpow_sub_one₀ u0]⟩

end PowerValue

/-- An integer power of a power with a literal exponent. -/
theorem natPow_zpow (a : 𝕜) (n : ℕ) (j : ℤ) : (a ^ n) ^ j = (a ^ j) ^ n := by
  rw [← zpow_natCast, ← zpow_natCast, zpow_comm]

/-- The logarithmic derivative of `u = k x ^ s v`, without fractions in `u` and `v`. -/
theorem slope_monomial {u v u' v' s x : 𝕜} (u0 : u ≠ 0) (v0 : v ≠ 0) (x0 : x ≠ 0)
    (h : u' * v * x = u * (s * v + x * v')) : u' * u⁻¹ = s * x⁻¹ + v' * v⁻¹ := by
  field_simp
  linear_combination h

/-- The logarithmic derivative of `u = k x ^ s v w`. -/
theorem slope_monomial₂ {u v w u' v' w' s x : 𝕜} (u0 : u ≠ 0) (v0 : v ≠ 0) (w0 : w ≠ 0)
    (x0 : x ≠ 0) (h : u' * v * w * x = u * (s * v * w + x * v' * w + x * v * w')) :
    u' * u⁻¹ = s * x⁻¹ + v' * v⁻¹ + w' * w⁻¹ := by
  field_simp
  linear_combination h

/-- The logarithmic derivative of `u = k v`. -/
theorem slope_ratio {u v u' v' : 𝕜} (u0 : u ≠ 0) (v0 : v ≠ 0) (h : u' * v = u * v') :
    u' * u⁻¹ = v' * v⁻¹ := by
  field_simp
  linear_combination h

/-- The logarithmic derivative of `u = k v ^ p`. -/
theorem slope_power {u v u' v' p : 𝕜} (u0 : u ≠ 0) (v0 : v ≠ 0) (h : u' * v = p * u * v') :
    u' * u⁻¹ = p * (v' * v⁻¹) := by
  field_simp
  linear_combination h

/-- The logarithmic derivative of `u = k v ^ p w ^ q`. -/
theorem slope_powers {u v w u' v' w' p q : 𝕜} (u0 : u ≠ 0) (v0 : v ≠ 0) (w0 : w ≠ 0)
    (h : u' * v * w = u * (p * v' * w + q * v * w')) :
    u' * u⁻¹ = p * (v' * v⁻¹) + q * (w' * w⁻¹) := by
  field_simp
  linear_combination h

/-- The logarithmic derivative of `u = k v w`. -/
theorem slope_product {u v w u' v' w' : 𝕜} (u0 : u ≠ 0) (v0 : v ≠ 0) (w0 : w ≠ 0)
    (h : u' * v * w = u * (v' * w + v * w')) : u' * u⁻¹ = v' * v⁻¹ + w' * w⁻¹ := by
  field_simp
  linear_combination h

/-- The logarithmic derivative of `u = k v w`, from the derivative of the equation. -/
theorem slope_of_product {u v w u' v' w' k : 𝕜} (u0 : u ≠ 0) (v0 : v ≠ 0) (w0 : w ≠ 0)
    (e : u = k * (v) * (w)) (h : u' = k * (v' * w + v * w')) :
    u' * u⁻¹ = v' * v⁻¹ + w' * w⁻¹ := by
  field_simp
  rw [h, e]
  ring

/-- The inverse of a term that varies. -/
theorem Varies.inv {t : ℂ} {f : ℂ → ℂ} (h : Varies t f) (h0 : ∀ᶠ v in 𝓝 t, f v ≠ 0) :
    Varies t fun v => (f v)⁻¹ :=
  h.comp (g := fun w => w⁻¹) (g' := fun w => -(w ^ 2)⁻¹) (h0.mono fun _ hv =>
    ⟨(hasDerivAt_inv hv), neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 hv))⟩)

/-- A trinomial in a power of `x` varies where the power has a value. -/
theorem varies_power_trinomial {E : Ext ℂ} {t n : ℂ} (a : ℂ) {b c : ℂ} (hn : n ≠ 0)
    (h : b ≠ 0 ∨ c ≠ 0) (hd : ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined v n) :
    Varies t fun v => a + b * (PowerExt.complexWith E).pow v n +
      c * (PowerExt.complexWith E).pow v (2 * n) := by
  have L := Laws.complexWith E
  obtain ⟨k, hk⟩ := (varies_quadratic (varies_power hn hd)
    (hd.mono fun v hv => (L.pow.deriv v n hv).differentiableAt) h).const_add a
  have hg : ∀ᶠ v in 𝓝 t, a + b * (PowerExt.complexWith E).pow v n +
      c * (PowerExt.complexWith E).pow v (2 * n) =
      a + (b * (PowerExt.complexWith E).pow v n + c * (PowerExt.complexWith E).pow v n ^ 2) :=
    hd.mono fun v hv => by rw [L.pow_two_mul hv, add_assoc]
  exact ⟨k, (hk.and (nhdsWithin_le_nhds hg.eventually_nhds)).mono fun v hv =>
    ⟨hv.1.1.congr_of_eventuallyEq hv.2, hv.1.2⟩⟩

end OSR.Toolkit
