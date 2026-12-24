module

public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.OffCutWeights
public import OSR.Toolkit.DefinedCondition
public import OSR.Toolkit.LinearCombinationNear

@[expose] public section

/-! # A power divided by the power of a constant multiple of its base

If `u = k v` for a constant `k ≠ 0`, then `u ^ p / v ^ p` is constant wherever both powers have a
value.  Over ℝ both have one if `k` is positive or `p` is an integer. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- A fraction that is not an integer. -/
theorem not_integer {x : 𝕜} (a b : ℤ) (hd : ¬b ∣ a) (hx : (b : 𝕜) * x = a) (n : ℤ) : x ≠ n := by
  rintro rfl
  exact hd ⟨n, by exact_mod_cast hx.symm⟩

/-- The two cases of a power with a numerical exponent. -/
theorem Laws.defined_of_or (L : Laws I P) {u p : 𝕜} (u0 : u ≠ 0)
    (h : (∃ n : ℤ, p = n ∧ (n < 0 → ¬u = 0)) ∨ P.powDefined u p) : P.powDefined u p :=
  h.elim (fun ⟨n, hn, _⟩ => hn ▸ L.pow.int_defined _ _ u0) id

/-- `c ^ k u ^ (p - k) / (d ^ k v ^ (p - k)) v ^ p = u ^ p` with `d u = c v`. -/
theorem Laws.ratio_over (L : Laws I P) {u v c d p K : 𝕜} {j : ℤ} (hK : K = j)
    (h1 : P.powDefined u p) (h2 : P.powDefined v p) (c0 : c ≠ 0) (d0 : d ≠ 0) (e : d * u = c * v) :
    P.powDefined u (p + -1 * K) ∧ P.powDefined v (p + -1 * K) ∧ P.powDefined c K ∧
      P.powDefined d K ∧ P.pow d K * P.pow v (p + -1 * K) ≠ 0 ∧
      P.pow c K * P.pow u (p + -1 * K) * (P.pow d K * P.pow v (p + -1 * K))⁻¹ * P.pow v p =
        P.pow u p := by
  subst hK
  have u0 := L.pow.ne_zero _ _ h1
  have v0 := L.pow.ne_zero _ _ h2
  have d2 := (L.defined_sub_int j).2 h2
  refine ⟨(L.defined_sub_int j).2 h1, d2, L.pow.int_defined _ _ c0, L.pow.int_defined _ _ d0,
    mul_ne_zero (L.alg.ne_zero _ _ (L.pow.int_defined _ _ d0)) (L.alg.ne_zero _ _ d2), ?_⟩
  rw [L.pow_sub_int u0, L.pow_sub_int v0, L.pow.pow_int, L.pow.pow_int]
  have e1 : d ^ j * u ^ j = c ^ j * v ^ j := by rw [← mul_zpow, e, mul_zpow]
  have := zpow_ne_zero j u0
  have := zpow_ne_zero j v0
  have := zpow_ne_zero j d0
  have := L.alg.ne_zero _ _ h2
  field_simp
  linear_combination -P.pow u p * e1

/-- `u ^ m = u ^ j √u` for `m = j + 1/2`. -/
theorem Laws.pow_half_over (L : Laws I P) {u m : 𝕜} {j : ℤ} (hm : m = j + 2⁻¹)
    (h : P.powDefined u m) : I.rootDefined u 2 ∧ I.root u 2 ≠ 0 ∧ P.pow u m = u ^ j * I.root u 2 := by
  have u0 := L.pow.ne_zero _ _ h
  have r := L.root_of_half u m (j + 1) h (by rw [hm]; push_cast; ring)
  refine ⟨r, L.root_ne r u0, ?_⟩
  rw [hm, (L.alg.add u j 2⁻¹ (L.pow.int_defined _ _ u0) (L.root_pow _ _ r u0)).2, L.pow.pow_int,
    L.pow_half _ u0]

/-- `k ^ e √u / √v v ^ m = u ^ m` with `u = k v`, for an integer `e = m - 1/2`. -/
theorem Laws.half_over (L : Laws I P) {u v k m e : 𝕜} {j : ℤ} (he : e = j) (hm : m = e + 2⁻¹)
    (h1 : P.powDefined u m) (h2 : P.powDefined v m) (k0 : k ≠ 0) (h : u = k * v) :
    I.rootDefined u 2 ∧ I.rootDefined v 2 ∧ I.root u 2 ≠ 0 ∧ I.root v 2 ≠ 0 ∧ P.powDefined k e ∧
      P.pow k e * I.root u 2 * (I.root v 2)⁻¹ * P.pow v m = P.pow u m := by
  subst he
  obtain ⟨a1, a2, a3⟩ := L.pow_half_over hm h1
  obtain ⟨b1, b2, b3⟩ := L.pow_half_over hm h2
  refine ⟨a1, b1, a2, b2, L.pow.int_defined _ _ k0, ?_⟩
  rw [a3, b3, L.pow.pow_int, show u ^ j = k ^ j * v ^ j by rw [h, mul_zpow]]
  field_simp

/-- `k ^ e √v / √u v ^ m = u ^ m` with `u = k v`, for an integer `e = m + 1/2`. -/
theorem Laws.half_under (L : Laws I P) {u v k m e : 𝕜} {j : ℤ} (he : e = j) (hm : m = e + -2⁻¹)
    (h1 : P.powDefined u m) (h2 : P.powDefined v m) (k0 : k ≠ 0) (h : u = k * v) :
    I.rootDefined u 2 ∧ I.rootDefined v 2 ∧ I.root u 2 ≠ 0 ∧ I.root v 2 ≠ 0 ∧ P.powDefined k e ∧
      P.pow k e * I.root v 2 * (I.root u 2)⁻¹ * P.pow v m = P.pow u m := by
  subst he
  have u0 := L.pow.ne_zero _ _ h1
  have v0 := L.pow.ne_zero _ _ h2
  have hm' : m = ((j - 1 : ℤ) : 𝕜) + 2⁻¹ := by rw [hm]; push_cast; ring
  obtain ⟨a1, a2, a3⟩ := L.pow_half_over hm' h1
  obtain ⟨b1, b2, b3⟩ := L.pow_half_over hm' h2
  refine ⟨a1, b1, a2, b2, L.pow.int_defined _ _ k0, ?_⟩
  have a4 := L.root_sq _ a1
  have b4 := L.root_sq _ b1
  rw [a3, b3, L.pow.pow_int, zpow_sub_one₀ u0, zpow_sub_one₀ v0,
    show u ^ j = k ^ j * v ^ j by rw [h, mul_zpow]]
  field_simp
  rw [a4, b4]
  ring

/-- The logarithmic derivatives of `u` and `v` with `u = k v`. -/
theorem ratio_slope {u v u' v' k : 𝕜} (u0 : u ≠ 0) (v0 : v ≠ 0) (e : u = k * v)
    (h : u' = k * v') : u' * u⁻¹ = v' * v⁻¹ := by
  field_simp
  linear_combination v * h - v' * e

/-- Over ℝ a power of `z` has a value where the same power of `k z` has one, if `k` is positive or
the exponent is an integer. -/
theorem defined_of_mul_or {E : Ext ℝ} {u z k p : ℝ} (h : (PowerExt.realWith E).powDefined u p)
    (hk : (∃ j : ℤ, p = j) ∨ 0 < k) (e : u = k * z) : (PowerExt.realWith E).powDefined z p := by
  rcases hk with hk | hk
  · refine .inr ⟨fun hz => ?_, hk⟩
    exact (Laws.realWith E).pow.ne_zero _ _ h (by rw [e, hz, mul_zero])
  · exact defined_of_eq_mul h hk e

/-- Over ℝ, a condition that `ln e` has a value says that `e` is positive. -/
theorem positive_of_defined {E : Ext ℝ} {env : String → ℝ} {e : Expr}
    (h : CondF (Interp.real.withExt E) (PowerExt.realWith E) env (.defined (.app1 .ln e))) :
    0 < val (Interp.real.withExt E) (PowerExt.realWith E) env e :=
  have L := Laws.realWith E
  ((L.read _ _).2.1 ((L.cond env (.defined (.app1 .ln e))).2 h)).2

/-- `a + b sin (c + d x)` with `a ^ 2 ≠ b ^ 2` has no zero where its square root is defined
nearby. -/
theorem radicand_sin {E : Ext ℝ} {a b c d t : ℝ}
    (hd : ∀ᶠ y in 𝓝 t, (Interp.real.withExt E).rootDefined (a + b * Real.sin (c + d * y)) 2)
    (hb : b ≠ 0) (hd0 : d ≠ 0) (h : a ^ 2 + -1 * b ^ 2 ≠ 0) : a + b * Real.sin (c + d * t) ≠ 0 := by
  refine (NearLaws.realWith E).radicand (fun y => a + b * Real.sin (c + d * y)) _ t
    ((((((hasStrictDerivAt_id t).const_mul d).const_add c).sin).const_mul b).const_add a) hd
    fun h0 h1 => h ?_
  have h2 : Real.cos (c + d * t) = 0 := by simpa [hb, hd0] using h1
  have h3 := Real.sin_sq_add_cos_sq (c + d * t)
  have h0 : a + b * Real.sin (c + d * t) = 0 := h0
  rw [h2] at h3
  linear_combination (a - b * Real.sin (c + d * t)) * h0 + b ^ 2 * h3

/-- The same for `a + b sin (c + d x) ^ 2` with `a ≠ 0` and `a + b ≠ 0`. -/
theorem radicand_sin_sq {E : Ext ℝ} {a b c d t : ℝ}
    (hd : ∀ᶠ y in 𝓝 t, (Interp.real.withExt E).rootDefined (a + b * Real.sin (c + d * y) ^ 2) 2)
    (hb : b ≠ 0) (hd0 : d ≠ 0) (ha : a ≠ 0) (h : a + b ≠ 0) :
    a + b * Real.sin (c + d * t) ^ 2 ≠ 0 := by
  refine (NearLaws.realWith E).radicand (fun y => a + b * Real.sin (c + d * y) ^ 2) _ t
    (((((((hasStrictDerivAt_id t).const_mul d).const_add c).sin).pow 2).const_mul b).const_add a) hd
    fun h0 h1 => ?_
  have h0 : a + b * Real.sin (c + d * t) ^ 2 = 0 := h0
  have h2 : Real.sin (c + d * t) = 0 ∨ Real.cos (c + d * t) = 0 := by simpa [hb, hd0] using h1
  rcases h2 with h2 | h2
  · exact ha (by rw [h2] at h0; linear_combination h0)
  · have h3 := Real.sin_sq_add_cos_sq (c + d * t)
    rw [h2] at h3
    exact h (by linear_combination h0 - b * h3)

/-- `sin (a + b x) ^ 2` varies. -/
theorem varies_sin_sq (a : ℂ) {b : ℂ} (hb : b ≠ 0) (t : ℂ) :
    Varies t fun v => Complex.sin (a + b * v) ^ 2 :=
  (varies_quadratic (b := 0) (c := 1) (varies_sin a hb t)
    (.of_forall fun v => by fun_prop) (.inr one_ne_zero)).congr fun v => by ring

/-- `cos (a + b x)` varies. -/
theorem varies_cos (a : ℂ) {b : ℂ} (hb : b ≠ 0) (t : ℂ) :
    Varies t fun v => Complex.cos (a + b * v) :=
  (varies_sin (a + Real.pi / 2) hb t).congr fun v => by
    rw [← Complex.sin_add_pi_div_two]
    ring_nf

/-- `x ^ 4` varies. -/
theorem varies_fourth (t : ℂ) : Varies t fun v => v ^ 4 :=
  (varies_quadratic (b := 0) (c := 1) (Varies.sq t) (.of_forall fun v => by fun_prop)
    (.inr one_ne_zero)).congr fun v => by ring

/-- `a + b x + c x ^ 2` varies if `b` or `c` is not zero. -/
theorem varies_trinomial (a : ℂ) {b c : ℂ} (h : b ≠ 0 ∨ c ≠ 0) (t : ℂ) :
    Varies t fun v => a + b * v + c * v ^ 2 :=
  ((varies_quadratic (Varies.var t) (.of_forall fun v => by fun_prop) h).const_add a).congr
    fun v => by ring

end OSR.Toolkit
