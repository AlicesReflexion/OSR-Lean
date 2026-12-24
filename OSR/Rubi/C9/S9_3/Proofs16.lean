module

public import OSR.Rubi.C9.S9_3.Stated
public import OSR.Rubi.C9.S9_3.Stated4
public import OSR.Toolkit.SubstitutionOpenMap

@[expose] public section
noncomputable section

/-! # Rubi section 9.3: `f((a + b x)^(1/n))`, `f(((a + b x)/(c + d x))^(1/n))`, and `f((c x)^k)/x` -/

namespace OSR.Rubi.S9_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The powers of `y = u^(1/n)` for an integer `n`. -/
theorem root_powers (L : Laws I P) {u n : 𝕜} (hn : ∃ k : ℤ, n = k) (n0 : n ≠ 0) (h : P.powDefined u n⁻¹) :
    P.pow u n⁻¹ ≠ 0 ∧ P.powDefined (P.pow u n⁻¹) (n + -1 * 1) ∧ P.powDefined (P.pow u n⁻¹) n ∧
      P.pow (P.pow u n⁻¹) n = u ∧ P.pow (P.pow u n⁻¹) (n + -1 * 1) * P.pow u n⁻¹ = u ∧
      P.pow u (n⁻¹ + -1) = P.pow u n⁻¹ * u⁻¹ := by
  obtain ⟨k, rfl⟩ := hn
  have y0 := L.alg.ne_zero _ _ h
  have u0 := L.pow.ne_zero _ _ h
  have e : P.pow u (k : 𝕜)⁻¹ ^ k = u := by
    rw [← (L.alg.mul_int _ _ k h).2, inv_mul_cancel₀ n0, L.pow.pow_one]
  have e1 : (k : 𝕜) + -1 * 1 = ((k - 1 : ℤ) : 𝕜) := by push_cast; ring
  refine ⟨y0, e1 ▸ L.pow.int_defined _ _ y0, L.pow.int_defined _ _ y0, by rw [L.pow.pow_int, e], ?_, ?_⟩
  · rw [e1, L.pow.pow_int, ← zpow_add_one₀ y0, sub_add_cancel, e]
  · have := L.pow.pow_add_int u (k : 𝕜)⁻¹ (-1) u0
    simpa using this

theorem rule38_open (L : Laws I P) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule38.conditions rule38.body rule38.result rule38.integrals rule38.substs := by
  refine L.subst_openMap hM fun env hc => ?_
  rw [rule38] at hc ⊢
  read_powers at hc ⊢
  simp only [L.pow.pow_neg_one, one_mul]
  obtain ⟨hn, -, b0⟩ := hc
  refine ⟨_, fun v => (env "n")⁻¹ * P.pow (env "a" + env "b" * v) ((env "n")⁻¹ + -1) * env "b",
    env "n" * (env "b")⁻¹, fun _ => rfl, fun v ⟨⟨h1, h2⟩, h3⟩ => ?_⟩
  have n0 : env "n" ≠ 0 := by
    rcases h1 with ⟨k, hk, h⟩ | h
    · rw [toInt?_neg_one] at hk
      exact h (by have := Option.some.inj hk; omega)
    · exact L.pow.ne_zero _ _ h
  obtain ⟨y0, d1, -, -, e2, e3⟩ := root_powers L hn n0 h2
  have u0 := L.pow.ne_zero _ _ h2
  have k : HasDerivAt (fun v => env "a" + env "b" * v) (env "b") v := by
    simpa using ((hasDerivAt_id' v).const_mul (env "b")).const_add (env "a")
  refine ⟨L.deriv_pow k (.inr h2), ?_, ⟨n0, h2⟩, ⟨d1, h3⟩, ?_, fun z => ⟨b0, rfl⟩⟩
  · beta_reduce
    rw [e3]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero n0) (mul_ne_zero y0 (inv_ne_zero u0))) b0
  · beta_reduce
    rw [e3]
    generalize P.pow (P.pow _ _) (env "n" + -1 * 1) = W at *
    generalize P.pow _ (env "n")⁻¹ = Y at *
    generalize I.ext.fn "f" _ = f0
    field_simp
    linear_combination -f0 * e2

theorem rule39_open (L : Laws I P) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule39.conditions rule39.body rule39.result rule39.integrals rule39.substs := by
  refine L.subst_openMap hM fun env hc => ?_
  rw [rule39] at hc ⊢
  read_powers at hc ⊢
  simp only [L.pow.pow_neg_one, one_mul, toInt?_neg_one]
  obtain ⟨hn, -, -, b0⟩ := hc
  refine ⟨_, fun v => (env "n")⁻¹ * P.pow ((env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹) ((env "n")⁻¹ + -1) *
      ((env "b" * env "c" + -1 * (env "a" * env "d")) * ((env "c" + env "d" * v) ^ 2)⁻¹),
    env "n" * (env "b" * env "c" + -1 * (env "a" * env "d")), fun _ => rfl, fun v ⟨⟨h0, h1, h2⟩, h3⟩ => ?_⟩
  have ne : ∀ w : 𝕜, ((∃ n, some (-1 : ℤ) = some n ∧ (n < 0 → ¬w = 0)) ∨ P.powDefined w (-1)) → w ≠ 0 := by
    rintro w (⟨k, hk, h⟩ | h)
    · exact h (by have := Option.some.inj hk; omega)
    · exact L.pow.ne_zero _ _ h
  have n0 := ne _ h1
  have w0 := ne _ h0
  obtain ⟨y0, d1, d2, e1, e2, e3⟩ := root_powers L hn n0 h2
  have u0 := L.pow.ne_zero _ _ h2
  have k1 : HasDerivAt (fun v => env "a" + env "b" * v) (env "b") v := by
    simpa using ((hasDerivAt_id' v).const_mul (env "b")).const_add (env "a")
  have k2 : HasDerivAt (fun v => env "c" + env "d" * v) (env "d") v := by
    simpa using ((hasDerivAt_id' v).const_mul (env "d")).const_add (env "c")
  have k : HasDerivAt (fun v => (env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹)
      ((env "b" * env "c" + -1 * (env "a" * env "d")) * ((env "c" + env "d" * v) ^ 2)⁻¹) v :=
    (k1.fun_mul (k2.fun_inv w0)).congr_deriv (by field_simp; ring)
  have q0 : env "b" + -1 * (env "d" * ((env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹)) =
      (env "b" * env "c" + -1 * (env "a" * env "d")) * (env "c" + env "d" * v)⁻¹ := by
    field_simp
    ring
  have q1 := mul_ne_zero b0 (inv_ne_zero w0)
  refine ⟨L.deriv_pow k (.inr h2), ?_, ⟨w0, n0, h2⟩, ⟨⟨d1, h3⟩, d2, ?_⟩, ?_, fun z => rfl⟩
  · beta_reduce
    rw [e3]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero n0) (mul_ne_zero y0 (inv_ne_zero u0)))
      (mul_ne_zero b0 (inv_ne_zero (pow_ne_zero 2 w0)))
  · rw [e1, q0]
    exact pow_ne_zero 2 q1
  · beta_reduce
    rw [e1, q0, e3]
    generalize P.pow (P.pow _ _) (env "n" + -1 * 1) = W at *
    generalize P.pow _ (env "n")⁻¹ = Y at *
    generalize I.ext.fn "f" _ = f0
    generalize (env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹ = q at *
    generalize env "b" * env "c" + -1 * (env "a" * env "d") = D at *
    field_simp
    linear_combination -f0 * e2

theorem rule53_open (L : Laws I P) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule53.conditions rule53.body rule53.result rule53.integrals rule53.substs := by
  refine L.subst_openMap hM fun env hc => ?_
  rw [rule53] at hc ⊢
  read_powers at hc ⊢
  obtain ⟨c0, k0⟩ := hc
  refine ⟨_, fun v => env "k" * P.pow (env "c" * v) (env "k" + -1) * env "c", (env "k")⁻¹, fun _ => rfl,
    fun v ⟨⟨h1, h2⟩, v0⟩ => ?_⟩
  have y0 := L.alg.ne_zero _ _ h1
  have u0 := L.pow.ne_zero _ _ h1
  have k : HasDerivAt (fun v => env "c" * v) (env "c") v := by
    simpa using (hasDerivAt_id' v).const_mul (env "c")
  have e3 : P.pow (env "c" * v) (env "k" + -1) = P.pow (env "c" * v) (env "k") * (env "c" * v)⁻¹ := by
    simpa using L.pow.pow_add_int (env "c" * v) (env "k") (-1) u0
  refine ⟨L.deriv_pow k (.inr h1), ?_, h1, ⟨h2, y0⟩, ?_, fun z => ⟨k0, by rw [one_mul]⟩⟩
  · beta_reduce
    rw [e3]
    exact mul_ne_zero (mul_ne_zero k0 (mul_ne_zero y0 (inv_ne_zero u0))) c0
  · beta_reduce
    rw [e3]
    field_simp

/-- The quotient of two square roots, where `C (d + e x) (f + g x) = e g D(x)`. -/
theorem root_quotient [CharZero 𝕜] (L : Laws I P) {d e f g v D C : 𝕜} (C0 : C ≠ 0) (h0 : e * f + -1 * d * g ≠ 0)
    (hD : C * ((d + e * v) * (f + g * v)) = e * g * D) (he : e * g ≠ 0) (D0 : D ≠ 0)
    (h1 : I.rootDefined (d + e * v) 2) (h2 : I.rootDefined (f + g * v) 2) :
    ∃ y', HasDerivAt (fun v => I.root (d + e * v) 2 * (I.root (f + g * v) 2)⁻¹) y' v ∧ y' ≠ 0 ∧
      I.root (d + e * v) 2 * (I.root (f + g * v) 2)⁻¹ ≠ 0 ∧
      D⁻¹ = 2 * e * g * (C * (e * f + -1 * d * g))⁻¹ * ((I.root (d + e * v) 2 * (I.root (f + g * v) 2)⁻¹)⁻¹ * y') := by
  have hp := mul_ne_zero he D0
  rw [← hD] at hp
  have u0 := left_ne_zero_of_mul (right_ne_zero_of_mul hp)
  have w0 := right_ne_zero_of_mul (right_ne_zero_of_mul hp)
  have k1 : HasDerivAt (fun v => d + e * v) e v := by
    simpa using ((hasDerivAt_id' v).const_mul e).const_add d
  have k2 : HasDerivAt (fun v => f + g * v) g v := by
    simpa using ((hasDerivAt_id' v).const_mul g).const_add f
  have r1 := (L.deriv_root k1 h1 u0).1
  have r2 := (L.deriv_root k2 h2 w0).1
  have s1 := L.root_sq _ h1
  have s2 := L.root_sq _ h2
  generalize hR1 : I.root (d + e * v) 2 = R1 at *
  generalize hR2 : I.root (f + g * v) 2 = R2 at *
  have R10 : R1 ≠ 0 := by rintro rfl; exact u0 (by rw [← s1]; ring)
  have R20 : R2 ≠ 0 := by rintro rfl; exact w0 (by rw [← s2]; ring)
  refine ⟨_, (r1.fun_mul (r2.fun_inv (by rwa [hR2]))).congr_deriv
    (g' := 2⁻¹ * (R1 * R2⁻¹) * ((e * f + -1 * d * g) * ((d + e * v) * (f + g * v))⁻¹)) ?_, ?_, ?_, ?_⟩
  · have hq : e * f + -1 * d * g = e * (f + g * v) - g * (d + e * v) := by ring
    simp only [hR1, hR2, hq]
    generalize d + e * v = U at *
    generalize f + g * v = W at *
    field_simp
    ring
  · exact mul_ne_zero (mul_ne_zero (inv_ne_zero two_ne_zero) (mul_ne_zero R10 (inv_ne_zero R20)))
      (mul_ne_zero h0 (inv_ne_zero (mul_ne_zero u0 w0)))
  · exact mul_ne_zero R10 (inv_ne_zero R20)
  · generalize e * f + -1 * d * g = K at *
    generalize d + e * v = U at *
    generalize f + g * v = W at *
    field_simp
    linear_combination hD

theorem rule1_open [CharZero 𝕜] (L : Laws I P) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals rule1.substs := by
  refine L.subst_openMap hM fun env hc => ?_
  rw [rule1] at hc ⊢
  read_powers at hc ⊢
  simp only [L.pow.pow_neg_one]
  obtain ⟨c1, c2, C0, h0⟩ := hc
  have he : env "e" * env "g" ≠ 0 := by
    intro h
    rcases mul_eq_zero.1 h with h | h <;> simp only [h, zero_mul, mul_zero, add_zero, zero_add] at c1 c2 h0 <;>
      simp_all
  refine ⟨_, fun v => deriv (fun v => I.root (env "d" + env "e" * v) 2 * (I.root (env "f" + env "g" * v) 2)⁻¹) v,
    2 * env "e" * env "g" * (env "C" * (env "e" * env "f" + -1 * env "d" * env "g"))⁻¹, fun _ => rfl,
    fun v ⟨⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩, h6⟩ => ?_⟩
  obtain ⟨y', k, y1, y0, e⟩ := root_quotient L (D := env "A" + env "B" * v + env "C" * v ^ 2) C0 h0
    (by linear_combination c1 - v * c2) he h6 h1 h2
  beta_reduce
  rw [k.deriv]
  rw [show env "c" * I.root (env "d" + env "e" * v) 2 * (I.root (env "f" + env "g" * v) 2)⁻¹ =
    env "c" * (I.root (env "d" + env "e" * v) 2 * (I.root (env "f" + env "g" * v) 2)⁻¹) by ring] at h4 h5 ⊢
  refine ⟨k, y1, ⟨h1, h2, ?_⟩, ⟨⟨h4, h5⟩, y0⟩, ?_, fun z => ⟨mul_ne_zero C0 h0, rfl⟩⟩
  · exact fun h => y0 (by rw [h]; simp)
  · rw [e]
    ring

theorem rule2_open [CharZero 𝕜] (L : Laws I P) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule2.conditions rule2.body rule2.result rule2.integrals rule2.substs := by
  refine L.subst_openMap hM fun env hc => ?_
  rw [rule2] at hc ⊢
  read_powers at hc ⊢
  simp only [L.pow.pow_neg_one]
  obtain ⟨c1, c2, C0, h0⟩ := hc
  have he : env "e" * env "g" ≠ 0 := by
    intro h
    rcases mul_eq_zero.1 h with h | h <;> simp only [h, zero_mul, mul_zero, add_zero, zero_add] at c1 c2 h0 <;>
      simp_all
  refine ⟨_, fun v => deriv (fun v => I.root (env "d" + env "e" * v) 2 * (I.root (env "f" + env "g" * v) 2)⁻¹) v,
    2 * env "e" * env "g" * (env "C" * (env "e" * env "f" + -1 * env "d" * env "g"))⁻¹, fun _ => rfl,
    fun v ⟨⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩, h6⟩ => ?_⟩
  obtain ⟨y', k, y1, y0, e⟩ := root_quotient L (D := env "A" + env "C" * v ^ 2) C0 h0
    (by linear_combination c1 + v * env "C" * c2) he h6 h1 h2
  beta_reduce
  rw [k.deriv]
  rw [show env "c" * I.root (env "d" + env "e" * v) 2 * (I.root (env "f" + env "g" * v) 2)⁻¹ =
    env "c" * (I.root (env "d" + env "e" * v) 2 * (I.root (env "f" + env "g" * v) 2)⁻¹) by ring] at h4 h5 ⊢
  refine ⟨k, y1, ⟨h1, h2, ?_⟩, ⟨⟨h4, h5⟩, y0⟩, ?_, fun z => ⟨mul_ne_zero C0 h0, rfl⟩⟩
  · exact fun h => y0 (by rw [h]; simp)
  · rw [e]
    ring

theorem rule1_v2fractional_real : CRule.HoldsFX rule1.heads rule1 .real :=
  ⟨by simp [Supported, rule1.heads], fun E _ => rule1_open (.realWith E) openMaps_real⟩

theorem rule1_v2fractional_complex : CRule.HoldsFX rule1.heads rule1 .complex :=
  ⟨by simp [Supported, rule1.heads], fun E _ => rule1_open (.complexWith E) openMaps_complex⟩

theorem rule2_v2fractional_real : CRule.HoldsFX rule2.heads rule2 .real :=
  ⟨by simp [Supported, rule2.heads], fun E _ => rule2_open (.realWith E) openMaps_real⟩

theorem rule2_v2fractional_complex : CRule.HoldsFX rule2.heads rule2 .complex :=
  ⟨by simp [Supported, rule2.heads], fun E _ => rule2_open (.complexWith E) openMaps_complex⟩

theorem rule38_v2fractional_real : CRule.HoldsFX rule38.heads rule38 .real :=
  ⟨by simp [Supported, rule38.heads], fun E _ => rule38_open (.realWith E) openMaps_real⟩

theorem rule38_v2fractional_complex : CRule.HoldsFX rule38.heads rule38 .complex :=
  ⟨by simp [Supported, rule38.heads], fun E _ => rule38_open (.complexWith E) openMaps_complex⟩

theorem rule39_v2fractional_real : CRule.HoldsFX rule39.heads rule39 .real :=
  ⟨by simp [Supported, rule39.heads], fun E _ => rule39_open (.realWith E) openMaps_real⟩

theorem rule39_v2fractional_complex : CRule.HoldsFX rule39.heads rule39 .complex :=
  ⟨by simp [Supported, rule39.heads], fun E _ => rule39_open (.complexWith E) openMaps_complex⟩

theorem rule53_v2fractional_real : CRule.HoldsFX rule53.heads rule53 .real :=
  ⟨by simp [Supported, rule53.heads], fun E _ => rule53_open (.realWith E) openMaps_real⟩

theorem rule53_v2fractional_complex : CRule.HoldsFX rule53.heads rule53 .complex :=
  ⟨by simp [Supported, rule53.heads], fun E _ => rule53_open (.complexWith E) openMaps_complex⟩

theorem rule67_v2fractional_real : CRule.HoldsFX rule67.heads rule67 .real :=
  ⟨by simp [Supported, rule67.heads], fun E _ => rule38_open (.realWith E) openMaps_real⟩

theorem rule67_v2fractional_complex : CRule.HoldsFX rule67.heads rule67 .complex :=
  ⟨by simp [Supported, rule67.heads], fun E _ => rule38_open (.complexWith E) openMaps_complex⟩

end

end OSR.Rubi.S9_3
