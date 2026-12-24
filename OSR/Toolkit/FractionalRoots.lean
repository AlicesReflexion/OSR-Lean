module

public import OSR.Toolkit.DerivedSubstitution
public import OSR.Toolkit.SubstitutionPowers
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.AbsoluteFactors
public import OSR.Toolkit.RealRootSigns
public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.ReductionScale
public import OSR.Rubi.Stated.Common
public import OSR.HeadSemantics

@[expose] public section

/-!
# Substitutions with cube and fourth roots

Powers with an exponent like 1/3 or 3/4 as powers of one root, for all domains and over ℝ, and the two substitutions
y = (1 + q x)/(a + b x ^ 3) ^ (1/3) with a q ^ 3 = b.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- A power `u ^ p` as an integer power of the root `s = u ^ q` with `q = 1 / n`. -/
theorem Laws.root_of_power (L : Laws I P) {u p q : 𝕜} (n : ℕ) (m i k : ℤ) (h : P.powDefined u p)
    (hq : q = i * p + k) (hn : q * n = 1) (hm : p = q * m) :
    P.powDefined u q ∧ P.pow u q ^ n = u ∧ P.pow u q ≠ 0 ∧ u ≠ 0 ∧ P.pow u p = P.pow u q ^ m := by
  have h0 := (L.shift i k h rfl hq rfl).1
  have h1 := (L.alg.mul_int u q n h0).2
  rw [Int.cast_natCast, hn, zpow_natCast] at h1
  have h2 := L.pow.pow_int u 1
  rw [Int.cast_one, zpow_one] at h2
  exact ⟨h0, by rw [← h1, h2], L.alg.ne_zero u q h0, L.pow.ne_zero u q h0, by rw [hm, (L.alg.mul_int u q m h0).2]⟩

/-- The root in the derivative of a root. -/
theorem Laws.pow_pred (L : Laws I P) {u p : 𝕜} (h : P.powDefined u p) :
    P.pow u (p + -1) = P.pow u p * u⁻¹ :=
  (L.shift 1 (-1) h rfl (by push_cast; ring) (by rw [zpow_one, zpow_neg_one])).2

/-- A power whose exponent `a / b` is no integer has a value only where its base is not 0. -/
theorem Laws.of_frac [CharZero 𝕜] {e : 𝕜} {Q : ℤ → Prop} {D : Prop} (a b : ℤ) (h : ¬ b ∣ a) (he : e * b = a)
    (hd : (∃ n : ℤ, e = n ∧ Q n) ∨ D) : D := hd.resolve_left (not_int a b h he)

/-- The rule whose result is the second integrand of `r`, for `derivative%`. -/
def second (r : CRule) : CRule :=
  { r with result := (r.integrals.getD 1 ("", .int 0)).2, integrals := [] }

/-- **Two integrals, of which the second has a substitution**, with constant factors. -/
theorem Laws.subst_second_derived [CharZero 𝕜] (L : Laws I P) {n₁ n₂ : String} {cs : List Cond}
    {F C₁ C₂ H₁ H₂ g : Expr} (g' H₁' H₂' : Expr) (hg : derivE "x" [] g = some g')
    (h₁ : derivE "x" [] H₁ = some H₁') (h₂ : derivE "x" [] H₂ = some H₂')
    (hx : (constExps "x" g = true ∧ constExps "x" H₁ = true ∧ constExps "x" H₂ = true) ∧
      (n₁ ≠ n₂ ∧ n₁ ≠ "x" ∧ n₂ ≠ "x") ∧ constIn "x" [n₁, n₂] C₁ = true ∧ constIn "x" [n₁, n₂] C₂ = true)
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∀ t : 𝕜, Dom I P (Function.update env "x" t) F →
      (∀ᶠ v in 𝓝 t, Dom I P (Function.update env "x" v) F) →
      (Dom I P (Function.update env "x" t) g ∧ Smooth I P "x" (Function.update env "x" t) g) ∧
      (Dom I P (Function.update env "x" t) H₁ ∧ Smooth I P "x" (Function.update env "x" t) H₁) ∧
      (Dom I P (Function.update env "x" (val I P (Function.update env "x" t) g)) H₂ ∧
        Smooth I P "x" (Function.update env "x" (val I P (Function.update env "x" t) g)) H₂) ∧
      (Dom I P (Function.update env "x" t) C₁ ∧ Dom I P (Function.update env "x" t) C₂) ∧
        val I P (Function.update env "x" t) F =
          val I P (Function.update env "x" t) C₁ * val I P (Function.update env "x" t) H₁ +
          val I P (Function.update env "x" t) C₂ *
            (val I P (Function.update env "x" (val I P (Function.update env "x" t) g)) H₂ *
              val I P (Function.update env "x" t) g')) :
    AntiderivSubstHoldsF I P "x" cs F (.app2 .add (.app2 .mul C₁ (.var n₁)) (.app2 .mul C₂ (.var n₂)))
      [(n₁, H₁), (n₂, H₂)] [(n₂, g)] := by
  obtain ⟨⟨cg, c1, c2⟩, ⟨hn, k1, k2⟩, hC₁, hC₂⟩ := hx
  have hf : ∀ {C : Expr}, constIn "x" [n₁, n₂] C = true → ∀ m ∈ C.varList, m ≠ "x" ∧ m ≠ n₁ ∧ m ≠ n₂ :=
    fun hC m hm => by simpa [constIn] using List.all_eq_true.1 hC m hm
  refine L.subst_second hn fun env hc t hF => ?_
  obtain ⟨⟨g1, g2⟩, ⟨a1, a2⟩, ⟨b1, b2⟩, ⟨d1, d2⟩, e⟩ := h env hc t hF.self_of_nhds hF
  obtain ⟨p1, p2⟩ := L.derived g' hg cg env t g1 g2
  refine ⟨_, _, _, _, p1, p2, fun v => rfl, (L.derived H₁' h₁ c1 env t a1 a2).2,
    (L.derived H₂' h₂ c2 env _ b1 b2).2, e, .of_forall fun v z₁ z₂ => ?_⟩
  have r : ∀ {C : Expr}, constIn "x" [n₁, n₂] C = true → _ := fun {C} hC =>
    L.val_congr (ρ := Function.update (fun k => if k = n₁ then z₁ else if k = n₂ then z₂ else env k) "x" v)
      (ρ' := Function.update env "x" t) C fun m hm => by
        obtain ⟨m1, m2, m3⟩ := hf hC m hm
        simp [Function.update_of_ne m1, m2, m3]
  refine ⟨⟨⟨(r hC₁).2.2 d1, trivial⟩, (r hC₂).2.2 d2, trivial⟩, ?_⟩
  change _ * _ + _ * _ = _
  rw [(r hC₁).1, (r hC₂).1]
  congr 2 <;> simp [val, Function.update_of_ne, k1, k2, hn.symm]

/-- The substitution `y = (1 + q x) / (a + b x ^ 3) ^ (1 / 3)` with `q ^ 3 = b / a`. -/
theorem cube_root_substitution [CharZero 𝕜] (L : Laws I P) {a b c d q t : 𝕜} (h1 : b * c + a * d = 0) (a0 : a ≠ 0)
    (c0 : c * q ≠ 0) (hq : a * q ^ 3 = b)
    (h : (∃ n : ℤ, 1 * 3⁻¹ = (n : 𝕜) ∧ (n < 0 → ¬a + b * t ^ 3 = 0)) ∨ P.powDefined (a + b * t ^ 3) (1 * 3⁻¹))
    (h0 : ¬c + d * t ^ 3 = 0) :
    P.pow (a + b * t ^ 3) (1 * 3⁻¹) ≠ 0 ∧
    (4 + -1 * a * ((1 + q * t) * (P.pow (a + b * t ^ 3) (1 * 3⁻¹))⁻¹) ^ 3) *
      (1 + 2 * a * ((1 + q * t) * (P.pow (a + b * t ^ 3) (1 * 3⁻¹))⁻¹) ^ 3) ≠ 0 ∧
    P.pow (a + b * t ^ 3) (1 * 3⁻¹) * (c + d * t ^ 3)⁻¹ = 9 * a * (c * q)⁻¹ *
      ((1 + q * t) * (P.pow (a + b * t ^ 3) (1 * 3⁻¹))⁻¹ *
        ((4 + -1 * a * ((1 + q * t) * (P.pow (a + b * t ^ 3) (1 * 3⁻¹))⁻¹) ^ 3) *
          (1 + 2 * a * ((1 + q * t) * (P.pow (a + b * t ^ 3) (1 * 3⁻¹))⁻¹) ^ 3))⁻¹ *
        (q * (P.pow (a + b * t ^ 3) (1 * 3⁻¹))⁻¹ + (1 + q * t) *
          (-1 * (P.pow (a + b * t ^ 3) (1 * 3⁻¹) ^ 2)⁻¹ *
            (1 * 3⁻¹ * P.pow (a + b * t ^ 3) (1 * 3⁻¹ + -1) * (b * (3 * t ^ 2)))))) := by
  obtain ⟨h2, h3, s0, u0, -⟩ := L.root_of_power (q := 1 * 3⁻¹) 3 1 1 0 (Laws.of_frac 1 3 (by decide) (by norm_num) h)
    (by norm_num) (by norm_num) (by norm_num)
  rw [L.pow_pred h2]
  generalize P.pow (a + b * t ^ 3) (1 * 3⁻¹) = s at *
  obtain ⟨c0, q0⟩ := mul_ne_zero_iff.1 c0
  subst hq
  obtain rfl : d = -c * q ^ 3 := mul_left_cancel₀ a0 (by linear_combination h1)
  have e0 : c + -c * q ^ 3 * t ^ 3 = c * ((1 - q * t) * (1 + q * t + (q * t) ^ 2)) := by ring
  have e1 : a + a * q ^ 3 * t ^ 3 = a * ((1 + q * t) * (1 - q * t + (q * t) ^ 2)) := by ring
  rw [e0] at h0
  rw [e1] at h3 u0
  obtain ⟨w1, w2⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul h0)
  obtain ⟨w3, w4⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul u0)
  have e2 : 4 + -1 * a * ((1 + q * t) * s⁻¹) ^ 3 = 3 * (1 - q * t) ^ 2 * (1 - q * t + (q * t) ^ 2)⁻¹ := by
    rw [mul_pow, inv_pow, h3]
    generalize hN : 1 - q * t + (q * t) ^ 2 = N at *
    field_simp
    rw [← hN]
    ring
  have e3 : 1 + 2 * a * ((1 + q * t) * s⁻¹) ^ 3 = 3 * (1 + q * t + (q * t) ^ 2) * (1 - q * t + (q * t) ^ 2)⁻¹ := by
    rw [mul_pow, inv_pow, h3]
    generalize hN : 1 - q * t + (q * t) ^ 2 = N at *
    field_simp
    rw [← hN]
    ring
  rw [e0, e1, e2, e3]
  refine ⟨s0, by simp [w1, w2, w4], ?_⟩
  have e4 : q * s⁻¹ + (1 + q * t) * (-1 * (s ^ 2)⁻¹ * (1 * 3⁻¹ * (s * (s ^ 3)⁻¹) * (a * q ^ 3 * (3 * t ^ 2)))) =
      a * q * (1 - q * t) * (1 + q * t) * (s ^ 4)⁻¹ := by
    field_simp
    rw [h3]
    ring
  rw [← h3, e4]
  have h5 : a * (1 + q * t) * (1 - q * t + (q * t) ^ 2) = s ^ 3 := by rw [h3]; ring
  generalize 1 - q * t + (q * t) ^ 2 = N at *
  generalize 1 + q * t + (q * t) ^ 2 = M at *
  generalize 1 - q * t = A at *
  generalize 1 + q * t = B at *
  field_simp
  rw [show s ^ 6 = (s ^ 3) ^ 2 by ring, ← h5]
  ring
/-- `x / ((a + b x ^ 3) ^ (1 / 3) (c + d x ^ 3))` in two parts, one of them with the substitution
`y = (1 + q x) / (a + b x ^ 3) ^ (1 / 3)`. -/
theorem cube_root_parts [CharZero 𝕜] (L : Laws I P) {a b c d q t : 𝕜} (h1 : b * c + a * d = 0) (a0 : a ≠ 0)
    (c0 : c * q ≠ 0) (hq : a * q ^ 3 = b)
    (h : (∃ n : ℤ, 1 * 3⁻¹ = (n : 𝕜) ∧ (n < 0 → ¬a + b * t ^ 3 = 0)) ∨ P.powDefined (a + b * t ^ 3) (1 * 3⁻¹))
    (h0 : ¬c + d * t ^ 3 = 0) :
    P.pow (a + b * t ^ 3) (1 * 3⁻¹) ≠ 0 ∧ (1 + -1 * q * t) * P.pow (a + b * t ^ 3) (1 * 3⁻¹) ≠ 0 ∧
    1 + 2 * a * ((1 + q * t) * (P.pow (a + b * t ^ 3) (1 * 3⁻¹))⁻¹) ^ 3 ≠ 0 ∧ d ≠ 0 ∧
    t * (P.pow (a + b * t ^ 3) (1 * 3⁻¹) * (c + d * t ^ 3))⁻¹ =
      -1 * q ^ 2 * (3 * d)⁻¹ * (1 * ((1 + -1 * q * t) * P.pow (a + b * t ^ 3) (1 * 3⁻¹))⁻¹) +
        q * d⁻¹ * (1 * (1 + 2 * a * ((1 + q * t) * (P.pow (a + b * t ^ 3) (1 * 3⁻¹))⁻¹) ^ 3)⁻¹ *
          (q * (P.pow (a + b * t ^ 3) (1 * 3⁻¹))⁻¹ + (1 + q * t) *
            (-1 * (P.pow (a + b * t ^ 3) (1 * 3⁻¹) ^ 2)⁻¹ *
              (1 * 3⁻¹ * P.pow (a + b * t ^ 3) (1 * 3⁻¹ + -1) * (b * (3 * t ^ 2)))))) := by
  obtain ⟨h2, h3, s0, u0, -⟩ := L.root_of_power (q := 1 * 3⁻¹) 3 1 1 0 (Laws.of_frac 1 3 (by decide) (by norm_num) h)
    (by norm_num) (by norm_num) (by norm_num)
  rw [L.pow_pred h2]
  generalize P.pow (a + b * t ^ 3) (1 * 3⁻¹) = s at *
  obtain ⟨c0, q0⟩ := mul_ne_zero_iff.1 c0
  subst hq
  obtain rfl : d = -c * q ^ 3 := mul_left_cancel₀ a0 (by linear_combination h1)
  have e0 : c + -c * q ^ 3 * t ^ 3 = c * ((1 - q * t) * (1 + q * t + (q * t) ^ 2)) := by ring
  have e1 : a + a * q ^ 3 * t ^ 3 = a * ((1 + q * t) * (1 - q * t + (q * t) ^ 2)) := by ring
  rw [e0] at h0
  rw [e1] at h3 u0
  obtain ⟨w1, w2⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul h0)
  obtain ⟨w3, w4⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul u0)
  have e3 : 1 + 2 * a * ((1 + q * t) * s⁻¹) ^ 3 = 3 * (1 + q * t + (q * t) ^ 2) * (1 - q * t + (q * t) ^ 2)⁻¹ := by
    rw [mul_pow, inv_pow, h3]
    generalize hN : 1 - q * t + (q * t) ^ 2 = N at *
    field_simp
    rw [← hN]
    ring
  have e2 : 1 + -1 * q * t = 1 - q * t := by ring
  have e4 : q * s⁻¹ + (1 + q * t) * (-1 * (s ^ 2)⁻¹ * (1 * 3⁻¹ * (s * (s ^ 3)⁻¹) * (a * q ^ 3 * (3 * t ^ 2)))) =
      a * q * (1 - q * t) * (1 + q * t) * (s ^ 4)⁻¹ := by
    field_simp
    rw [h3]
    ring
  rw [e0, e1, e2, e3]
  refine ⟨s0, mul_ne_zero w1 s0, by simp [w2, w4], mul_ne_zero (neg_ne_zero.2 c0) (pow_ne_zero 3 q0), ?_⟩
  rw [← h3, e4]
  have h5 : a * (1 + q * t) * (1 - q * t + (q * t) ^ 2) = s ^ 3 := by rw [h3]; ring
  have h6 : (1 - q * t) ^ 2 = 1 + q * t + (q * t) ^ 2 - 3 * (q * t) := by ring
  have h7 : 1 - q * t + (q * t) ^ 2 = (1 + q * t + (q * t) ^ 2) - 2 * (q * t) := by ring
  generalize 1 - q * t + (q * t) ^ 2 = N at *
  generalize 1 + q * t + (q * t) ^ 2 = M at *
  generalize 1 - q * t = A at *
  generalize 1 + q * t = B at *
  field_simp
  linear_combination A ^ 2 * h5 + s ^ 3 * h6

end

/-- `u ^ (1 / n)` over ℝ, for `u > 0`: its `n`-th power, its sign, and its derivative. -/
theorem real_root {u q : ℝ} (n : ℕ) (hu : 0 < u) (hq : q * n = 1) :
    0 < u ^ q ∧ (u ^ q) ^ n = u ∧ u ^ (q - 1) = u ^ q / u ∧ ∀ (m : ℕ) (p : ℝ), p = q * m → u ^ p = (u ^ q) ^ m := by
  refine ⟨Real.rpow_pos_of_pos hu q, ?_, Real.rpow_sub_one hu.ne' q, fun m p hp => ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le, hq, Real.rpow_one]
  · rw [hp, Real.rpow_mul hu.le, Real.rpow_natCast]

/-- A power whose exponent `a / b` is no integer has a value only for a positive base, over ℝ. -/
theorem real_base_pos {u e : ℝ} (a b : ℤ) (h : ¬ b ∣ a) (he : e * b = a)
    (hd : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, e = k) : 0 < u := hd.resolve_right fun ⟨_, k, hk⟩ => h ⟨k, by
  have : ((k * b : ℤ) : ℝ) = a := by push_cast; rw [← hk, he]
  rw [mul_comm]; exact_mod_cast this.symm⟩

/-- `|v| / v` is constant near each point but 0. -/
theorem abs_near {t : ℝ} (ht : t ≠ 0) : ∀ᶠ v in 𝓝 t, v ≠ 0 ∧ |v| = |t| / t * v := by
  rcases lt_or_gt_of_ne ht with h | h
  · filter_upwards [eventually_lt_nhds h] with v hv
    exact ⟨hv.ne, by rw [abs_of_neg hv, abs_of_neg h]; field_simp⟩
  · filter_upwards [eventually_gt_nhds h] with v hv
    exact ⟨hv.ne', by rw [abs_of_pos hv, abs_of_pos h]; field_simp⟩
/-- A rule over ℝ, read as statements about real numbers. -/
macro "read_real" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| (
  read_rule $[$loc]?
  simp only [realWith_pow_eq, realWith_powDefined_iff, withExt_abs, withExt_abs_defined, sqrt_withExt,
    rootDefined_withExt, abs_nonneg, zero_div, add_zero, true_and, and_true] $[$loc]?))

theorem deriv_quotient_sqrt {a b t : ℝ} (h : 0 < a + b * t ^ 2) :
    HasDerivAt (fun v : ℝ => v * (√(a + b * v ^ 2))⁻¹) (a * ((√(a + b * t ^ 2)) ^ 3)⁻¹) t := by
  have h0 := (Real.sqrt_pos.2 h).ne'
  have h1 := (hasDerivAt_id t).mul (((((hasDerivAt_pow 2 t).const_mul b).const_add a).sqrt h.ne').inv h0)
  refine (h1.congr_deriv ?_)
  have := Real.sq_sqrt h.le
  simp only [id, Pi.inv_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp
  linear_combination this

end OSR.Toolkit
