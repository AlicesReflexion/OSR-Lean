module

public import OSR.FractionalPower.Semantics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.ZPow

@[expose] public section

/-!
# Fractional powers: the facts the proofs use

`PowerCalc I P` collects the properties of the extension's power that the
rule proofs need, so that each rule is proved once for ℝ and ℂ.
`PowerCalc.real` and `PowerCalc.complex` establish them for the two domains.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Properties of the extension's power used by the rule proofs. -/
structure PowerCalc (I : Interp 𝕜) (P : PowerExt I) : Prop where
  ne_zero : ∀ u p, P.powDefined u p → u ≠ 0
  int_defined : ∀ u (k : ℤ), u ≠ 0 → P.powDefined u k
  shift_defined : ∀ u p (k : ℤ), P.powDefined u p → P.powDefined u (p + k)
  pow_add_int : ∀ u p (k : ℤ), u ≠ 0 → P.pow u (p + k) = P.pow u p * u ^ k
  pow_int : ∀ u (k : ℤ), P.pow u k = u ^ k
  deriv : ∀ u p, P.powDefined u p → HasDerivAt (fun w => P.pow w p) (p * P.pow u (p - 1)) u
  defined_nhds : ∀ u p, P.powDefined u p → ∀ᶠ w in 𝓝 u, P.powDefined w p

namespace PowerCalc

variable {I : Interp 𝕜} {P : PowerExt I}

theorem defined_of_eq (K : PowerCalc I P) {u p q : 𝕜} (k : ℤ) (h : P.powDefined u p)
    (hq : q = p + k) : P.powDefined u q := hq ▸ K.shift_defined u p k h

theorem pow_eq (K : PowerCalc I P) {u p q : 𝕜} (k : ℤ) (hu : u ≠ 0) (hq : q = p + k) :
    P.pow u q = P.pow u p * u ^ k := hq ▸ K.pow_add_int u p k hu

theorem pow_neg_one (K : PowerCalc I P) (u : 𝕜) : P.pow u (-1) = u⁻¹ := by
  have := K.pow_int u (-1)
  simpa using this

theorem pow_one (K : PowerCalc I P) (u : 𝕜) : P.pow u 1 = u := by
  have := K.pow_int u 1
  simpa using this

theorem pow_two (K : PowerCalc I P) (u : 𝕜) : P.pow u 2 = u ^ 2 := by
  have := K.pow_int u 2
  simpa using this

theorem mul_pow_neg_one (K : PowerCalc I P) {u : 𝕜} (hu : u ≠ 0) : u * P.pow u (-1) = 1 := by
  rw [K.pow_neg_one, mul_inv_cancel₀ hu]

theorem ne_of_closed_neg_one (K : PowerCalc I P) {u : 𝕜} (h : ¬u = 0 ∨ P.powDefined u (-1)) :
    u ≠ 0 := h.elim id (K.ne_zero _ _)

theorem defined_neg_one (K : PowerCalc I P) {u : 𝕜} (hu : u ≠ 0) : P.powDefined u (-1) := by
  simpa using K.int_defined u (-1) hu

theorem defined_one (K : PowerCalc I P) {u : 𝕜} (hu : u ≠ 0) : P.powDefined u 1 := by
  simpa using K.int_defined u 1 hu

theorem defined_two (K : PowerCalc I P) {u : 𝕜} (hu : u ≠ 0) : P.powDefined u 2 := by
  simpa using K.int_defined u 2 hu

/-- The chain rule for a power with a constant exponent. -/
theorem hasDerivAt_comp (K : PowerCalc I P) {f : 𝕜 → 𝕜} {f' t p : 𝕜}
    (hp : P.powDefined (f t) p) (hf : HasDerivAt f f' t) :
    HasDerivAt (fun v => P.pow (f v) p) (p * P.pow (f t) (p - 1) * f') t :=
  (K.deriv (f t) p hp).comp t hf

/-- The chain rule with the derivative written without the shifted power. -/
theorem hasDerivAt_comp' (K : PowerCalc I P) {f : 𝕜 → 𝕜} {f' t p : 𝕜}
    (hp : P.powDefined (f t) p) (hf : HasDerivAt f f' t) :
    HasDerivAt (fun v => P.pow (f v) p) (p * P.pow (f t) p * f' / f t) t := by
  have h := K.hasDerivAt_comp hp hf
  have hu := K.ne_zero _ _ hp
  have e : P.pow (f t) p = P.pow (f t) (p - 1) * f t := by
    rw [K.pow_eq 1 hu (show p = p - 1 + ((1 : ℤ) : 𝕜) by push_cast; ring), zpow_one]
  convert h using 1
  rw [e]
  field_simp

/-- The bound variable as base. -/
theorem hasDerivAt_var (K : PowerCalc I P) {t p : 𝕜} (hp : P.powDefined t p) :
    HasDerivAt (fun v => P.pow v p) (p * P.pow t p / t) t := by
  convert K.hasDerivAt_comp' (f := fun v => v) hp (hasDerivAt_id t) using 1
  ring

/-- An affine base `a + b v`. -/
theorem hasDerivAt_affine (K : PowerCalc I P) {a b t p : 𝕜}
    (hp : P.powDefined (a + b * t) p) :
    HasDerivAt (fun v => P.pow (a + b * v) p) (p * b * P.pow (a + b * t) p / (a + b * t)) t := by
  have hf : HasDerivAt (fun v => a + b * v) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add a
  convert K.hasDerivAt_comp' (f := fun v => a + b * v) hp hf using 1
  ring

/-- A scaled base `c v`. -/
theorem hasDerivAt_scale (K : PowerCalc I P) {c t p : 𝕜} (hp : P.powDefined (c * t) p) :
    HasDerivAt (fun v => P.pow (c * v) p) (p * c * P.pow (c * t) p / (c * t)) t := by
  convert K.hasDerivAt_comp' (f := fun v => c * v) hp ((hasDerivAt_id t).const_mul c) using 1
  ring

/-- A binomial base `a + b v ^ n`. -/
theorem hasDerivAt_binomial (K : PowerCalc I P) {a b n t p : 𝕜} (hn : P.powDefined t n)
    (hp : P.powDefined (a + b * P.pow t n) p) :
    HasDerivAt (fun v => P.pow (a + b * P.pow v n) p)
      (p * P.pow (a + b * P.pow t n) p / (a + b * P.pow t n) * (b * (n * P.pow t n / t))) t := by
  have hf : HasDerivAt (fun v => a + b * P.pow v n) (b * (n * P.pow t n / t)) t :=
    ((K.hasDerivAt_var hn).const_mul b).const_add a
  convert K.hasDerivAt_comp' (f := fun v => a + b * P.pow v n) hp hf using 1
  ring

/-! The same derivatives with the exponent lowered by one, free of division. -/

theorem hasDerivAt_var1 (K : PowerCalc I P) {t p : 𝕜} (hp : P.powDefined t p) :
    HasDerivAt (fun v => P.pow v p) (p * P.pow t (p - 1)) t := K.deriv t p hp

theorem hasDerivAt_affine1 (K : PowerCalc I P) {a b t p : 𝕜}
    (hp : P.powDefined (a + b * t) p) :
    HasDerivAt (fun v => P.pow (a + b * v) p) (p * P.pow (a + b * t) (p - 1) * b) t := by
  have hf : HasDerivAt (fun v => a + b * v) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add a
  exact K.hasDerivAt_comp (f := fun v => a + b * v) hp hf

theorem hasDerivAt_scale1 (K : PowerCalc I P) {c t p : 𝕜} (hp : P.powDefined (c * t) p) :
    HasDerivAt (fun v => P.pow (c * v) p) (p * P.pow (c * t) (p - 1) * c) t := by
  have hf : HasDerivAt (fun v => c * v) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  exact K.hasDerivAt_comp (f := fun v => c * v) hp hf

theorem hasDerivAt_binomial1 (K : PowerCalc I P) {a b n t p : 𝕜} (hn : P.powDefined t n)
    (hp : P.powDefined (a + b * P.pow t n) p) :
    HasDerivAt (fun v => P.pow (a + b * P.pow v n) p)
      (p * P.pow (a + b * P.pow t n) (p - 1) * (b * (n * P.pow t (n - 1)))) t := by
  have hf : HasDerivAt (fun v => a + b * P.pow v n) (b * (n * P.pow t (n - 1))) t :=
    ((K.hasDerivAt_var1 hn).const_mul b).const_add a
  exact K.hasDerivAt_comp (f := fun v => a + b * P.pow v n) hp hf

/-! Integer shifts of the exponent, in the forms the simplifier leaves. -/

theorem pow_add_one (K : PowerCalc I P) {u : 𝕜} (p : 𝕜) (hu : u ≠ 0) :
    P.pow u (p + 1) = P.pow u p * u := by
  rw [K.pow_eq 1 hu (by push_cast; ring), zpow_one]

theorem pow_add_two (K : PowerCalc I P) {u : 𝕜} (p : 𝕜) (hu : u ≠ 0) :
    P.pow u (p + 2) = P.pow u p * u ^ 2 := by
  rw [K.pow_eq 2 hu (by push_cast; ring)]; norm_cast

theorem pow_add_neg_one (K : PowerCalc I P) {u : 𝕜} (p : 𝕜) (hu : u ≠ 0) :
    P.pow u (p + -1) = P.pow u p / u := by
  rw [K.pow_eq (-1) hu (by push_cast; ring), zpow_neg_one, div_eq_mul_inv]

theorem pow_sub_one (K : PowerCalc I P) {u : 𝕜} (p : 𝕜) (hu : u ≠ 0) :
    P.pow u (p - 1) = P.pow u p / u := by
  rw [K.pow_eq (-1) hu (by push_cast; ring), zpow_neg_one, div_eq_mul_inv]

theorem pow_add_neg_two (K : PowerCalc I P) {u : 𝕜} (p : 𝕜) (hu : u ≠ 0) :
    P.pow u (p + -2) = P.pow u p / u ^ 2 := by
  rw [K.pow_eq (-2) hu (by push_cast; ring), div_eq_mul_inv, ← zpow_natCast, ← zpow_neg]
  norm_num

theorem pow_sub_two (K : PowerCalc I P) {u : 𝕜} (p : 𝕜) (hu : u ≠ 0) :
    P.pow u (p - 2) = P.pow u p / u ^ 2 := by
  rw [sub_eq_add_neg]; exact K.pow_add_neg_two p hu

theorem pow_shift (K : PowerCalc I P) {u : 𝕜} (hu : u ≠ 0) (p q : 𝕜) (k : ℕ) (h : p = q + k) :
    P.pow u p = P.pow u q * u ^ k := by
  rw [K.pow_eq (k : ℤ) hu (by rw [h]; push_cast; ring), zpow_natCast]

theorem pow_eq_sub_one_mul (K : PowerCalc I P) {u : 𝕜} (p : 𝕜) (hu : u ≠ 0) :
    P.pow u p = P.pow u (p - 1) * u := by
  rw [← K.pow_add_one _ hu, sub_add_cancel]

theorem pow_eq_sub_two_mul (K : PowerCalc I P) {u : 𝕜} (p : 𝕜) (hu : u ≠ 0) :
    P.pow u p = P.pow u (p - 2) * u ^ 2 := by
  rw [← K.pow_add_two _ hu, sub_add_cancel]

theorem defined_add_int (K : PowerCalc I P) {u p : 𝕜} (k : ℤ) (h : P.powDefined u p) :
    P.powDefined u (p + k) := K.shift_defined u p k h

theorem defined_add_one (K : PowerCalc I P) {u p : 𝕜} (h : P.powDefined u p) :
    P.powDefined u (p + 1) := K.defined_of_eq 1 h (by push_cast; ring)

theorem defined_add_neg_one (K : PowerCalc I P) {u p : 𝕜} (h : P.powDefined u p) :
    P.powDefined u (p + -1) := K.defined_of_eq (-1) h (by push_cast; ring)

theorem defined_sub_one (K : PowerCalc I P) {u p : 𝕜} (h : P.powDefined u p) :
    P.powDefined u (p - 1) := K.defined_of_eq (-1) h (by push_cast; ring)

theorem defined_add_neg_two (K : PowerCalc I P) {u p : 𝕜} (h : P.powDefined u p) :
    P.powDefined u (p + -2) := K.defined_of_eq (-2) h (by push_cast; ring)

theorem defined_add_two (K : PowerCalc I P) {u p : 𝕜} (h : P.powDefined u p) :
    P.powDefined u (p + 2) := K.defined_of_eq 2 h (by push_cast; ring)

/-- Definedness of a power of an affine function is open in its argument. -/
theorem defined_affine_nhds (K : PowerCalc I P) {a b u p : 𝕜} (h : P.powDefined (a + b * u) p) :
    ∀ᶠ w in 𝓝 u, P.powDefined (a + b * w) p :=
  ((continuous_const.add (continuous_const.mul continuous_id)).tendsto u).eventually
    (K.defined_nhds _ _ h)

/-- Definedness of an integer power of a nonzero base holds near that base. -/
theorem int_defined_nhds (K : PowerCalc I P) {u : 𝕜} (hu : u ≠ 0) (k : ℤ) :
    ∀ᶠ w in 𝓝 u, P.powDefined w k :=
  Filter.mem_of_superset (isOpen_ne.mem_nhds hu) fun w hw => K.int_defined w k hw

end PowerCalc

/-- The real extension satisfies `PowerCalc`. -/
theorem PowerCalc.real : PowerCalc Interp.real PowerExt.real where
  ne_zero u p h := h.elim (fun h => h.ne') (fun h => h.1)
  int_defined u k hu := Or.inr ⟨hu, k, rfl⟩
  shift_defined u p k h := h.elim Or.inl fun ⟨hu, j, hj⟩ =>
    Or.inr ⟨hu, j + k, by rw [hj]; push_cast; ring⟩
  pow_add_int u p k hu := Real.rpow_add_intCast hu p k
  pow_int u k := Real.rpow_intCast u k
  deriv u p h := Real.hasDerivAt_rpow_const (Or.inl (h.elim (fun h => h.ne') (fun h => h.1)))
  defined_nhds u p h := h.elim (fun h => Filter.Eventually.mono (lt_mem_nhds h) fun _ hw => Or.inl hw)
    fun ⟨hu, hk⟩ => Filter.mem_of_superset (isOpen_ne.mem_nhds hu) fun _ hw => Or.inr ⟨hw, hk⟩

/-- The complex extension satisfies `PowerCalc`. -/
theorem PowerCalc.complex : PowerCalc Interp.complex PowerExt.complex where
  ne_zero u p h := h.elim Complex.slitPlane_ne_zero (fun h => h.1)
  int_defined u k hu := Or.inr ⟨hu, k, rfl⟩
  shift_defined u p k h := h.elim Or.inl fun ⟨hu, j, hj⟩ =>
    Or.inr ⟨hu, j + k, by rw [hj]; push_cast; ring⟩
  pow_add_int u p k hu := by
    change u ^ (p + (k : ℂ)) = u ^ p * u ^ k
    rw [Complex.cpow_add _ _ hu, Complex.cpow_intCast]
  pow_int u k := Complex.cpow_intCast u k
  deriv u p h := by
    change HasDerivAt (fun w : ℂ => w ^ p) (p * u ^ (p - 1)) u
    rcases h with h | ⟨hu, k, rfl⟩
    · exact (Complex.hasStrictDerivAt_cpow_const h).hasDerivAt
    · have e : (fun w : ℂ => w ^ (k : ℂ)) = fun w => w ^ k := by
        funext w; exact Complex.cpow_intCast w k
      rw [e, show (k : ℂ) - 1 = ((k - 1 : ℤ) : ℂ) by push_cast; ring, Complex.cpow_intCast]
      exact hasDerivAt_zpow k u (Or.inl hu)
  defined_nhds u p h := h.elim (fun h => Filter.mem_of_superset (Complex.isOpen_slitPlane.mem_nhds h) fun _ hw => Or.inl hw)
    fun ⟨hu, hk⟩ => Filter.mem_of_superset (isOpen_ne.mem_nhds hu) fun _ hw => Or.inr ⟨hw, hk⟩

end OSR.FractionalPower
