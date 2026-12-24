module

public import OSR.Rubi.C4.S4_5_1_4.Stated2
public import OSR.Toolkit.AppellF1Calc
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.4: proofs (core v2 layout, docs/core-v2.md)

`∫ (e cot u)^m (a + b csc u)^n du` for `a² = b²` and `a > 0`, over ℝ: with
`w = (a - b csc u)/(a + b csc u)`, `1 + w = 2 a/(a + b csc u)`, `1 - w = 2 b csc u/(a + b csc u)`, and
`cot² u = -(a - b csc u)(a + b csc u)/a²`.  Over ℂ `1 - w` can be on the cut of `F₁`. -/

namespace OSR.Rubi.S4_5_1_4

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

theorem rule11_nondegenerate_holdsF [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P)
    (H : AppellF1Calc I P F Off) (C : FunCalc I)
    (reg : ∀ a b u n : 𝕜, a ^ 2 + -b ^ 2 = 0 → I.lt 0 a → (∀ k : ℤ, n ≠ k) → I.sin u ≠ 0 →
      P.powDefined (a + b * (I.sin u)⁻¹) n → (∀ q, P.powDefined 2 q ∧
        P.powDefined (a * (a + b * (I.sin u)⁻¹)⁻¹) q ∧
        P.powDefined (2 * (a * (a + b * (I.sin u)⁻¹)⁻¹)) q) ∧
      Off ((b * (I.sin u)⁻¹ + -a) * (a + b * (I.sin u)⁻¹)⁻¹) ∧
      Off ((a + -(b * (I.sin u)⁻¹)) * (a + b * (I.sin u)⁻¹)⁻¹)) (h2 : I.lt 0 2) :
    AntiderivHoldsUnderF I P "x" rule11_nondegenerate.conditions rule11_nondegenerate.body
      rule11_nondegenerate.result := by
  intro env hcs t hF
  simp [rule11_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom,
    I.toInt?_eq, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "e" = e, env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b,
    env "n" = n at *
  obtain ⟨hab, hn, e0, d0, -, a0, b0, ha, hB'⟩ := hcs
  have hB : ¬NonposInt ((m + 1) * 2⁻¹) :=
    hB'.elim (fun h => Hyp2F1Calc.not_nonposInt_of h) fun h => H.pos _ h
  have hm : m + 1 ≠ 0 := fun h => hB ⟨0, by rw [h]; simp⟩
  have h20 : (2 : 𝕜) ≠ 0 := two_ne_zero
  simp only [C.csc_eq, C.cot_eq] at hF ⊢
  obtain ⟨⟨hF1, hF2⟩, hF3, hF4⟩ := hF
  have R : ∀ v, I.fnDefined .csc (c + d * v) → P.powDefined (a + b * (I.sin (c + d * v))⁻¹) n → _ :=
    fun v h1 h2 => reg a b (c + d * v) n hab ha hn (C.csc_ne _ h1) h2
  have s0 := C.csc_ne _ hF3.self_of_nhds
  have p1 := hF2.self_of_nhds
  have p2 := hF4.self_of_nhds
  have u0 := K.ne_zero _ _ p1
  have c0 : I.cos (c + d * t) ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul u0)
  have X0 := K.ne_zero _ _ p2
  obtain ⟨r1, r2, r3⟩ := R t hF3.self_of_nhds p2
  refine ⟨⟨⟨⟨⟨⟨(r1 _).1, hF1, hF2.mono fun v hv => K.defined_add_one hv⟩, hF3, hF4⟩,
    .inl ⟨⟨d0, e0⟩, hm⟩⟩, ⟨hF3, hF4.mono fun v hv => .inl (K.ne_zero _ _ hv)⟩,
    (hF3.and hF4).mono fun v hv => ((R v hv.1 hv.2).1 _).2.1⟩,
    ⟨hF3, hF4.mono fun v hv => .inl (K.ne_zero _ _ hv)⟩,
    (hF3.and hF4).mono fun v hv => ⟨by ring, hB, .inl (R v hv.1 hv.2).2.1, .inl (R v hv.1 hv.2).2.2⟩⟩,
    ?_⟩
  have hl : HasDerivAt (fun v => c + d * v) d t := by
    simpa using ((hasDerivAt_id' t).const_mul d).const_add c
  have ds : HasDerivAt (fun v => I.sin (c + d * v)) (I.cos (c + d * t) * d) t := (C.sin _).comp t hl
  have dc : HasDerivAt (fun v => I.cos (c + d * v)) (-I.sin (c + d * t) * d) t := (C.cos _).comp t hl
  have hsc := C.sq (c + d * t)
  have dX := ((ds.fun_inv s0).const_mul b).const_add a
  have d1 := K.hasDerivAt_comp' (f := fun v => e * (I.cos (c + d * v) * (I.sin (c + d * v))⁻¹))
    (p := m + 1) (K.defined_add_one p1) ((dc.fun_mul (ds.fun_inv s0)).const_mul e)
  have d2 := K.hasDerivAt_comp' (f := fun v => a + b * (I.sin (c + d * v))⁻¹) (p := n) p2 dX
  have d3 := K.hasDerivAt_comp' (f := fun v => a * (a + b * (I.sin (c + d * v))⁻¹)⁻¹)
    (p := m + n + 1) (r1 _).2.1 ((dX.fun_inv X0).const_mul a)
  have dw := ((((ds.fun_inv s0).const_mul b).fun_neg).const_add a).fun_mul (dX.fun_inv X0)
  have k1 : ∀ v, (b * (I.sin (c + d * v))⁻¹ + -a) * (a + b * (I.sin (c + d * v))⁻¹)⁻¹ =
      -1 * ((a + -(b * (I.sin (c + d * v))⁻¹)) * (a + b * (I.sin (c + d * v))⁻¹)⁻¹) := fun v => by ring
  have k2 : ∀ v, (a + -(b * (I.sin (c + d * v))⁻¹)) * (a + b * (I.sin (c + d * v))⁻¹)⁻¹ =
      1 * ((a + -(b * (I.sin (c + d * v))⁻¹)) * (a + b * (I.sin (c + d * v))⁻¹)⁻¹) := fun v => by ring
  have h := (H.mul_left (a := (m + 1) * 2⁻¹) (b₁ := m + n) (b₂ := 1) (k₁ := -1) (k₂ := 1)
    (w := fun v => (a + -(b * (I.sin (c + d * v))⁻¹)) * (a + b * (I.sin (c + d * v))⁻¹)⁻¹)
    (y := fun v => P.pow (e * (I.cos (c + d * v) * (I.sin (c + d * v))⁻¹)) (m + 1) *
      P.pow (a + b * (I.sin (c + d * v))⁻¹) n *
      P.pow (a * (a + b * (I.sin (c + d * v))⁻¹)⁻¹) (m + n + 1))
    (σ := -(2 * b * d * (a * I.cos (c + d * t))⁻¹) *
      (P.pow (e * (I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)) (m + 1) *
      P.pow (a + b * (I.sin (c + d * t))⁻¹) n *
      P.pow (a * (a + b * (I.sin (c + d * t))⁻¹)⁻¹) (m + n + 1))) hB
    (.inl (by rw [← k1]; exact r2)) (.inl (by rw [← k2]; exact r3))
    (((d1.fun_mul d2).fun_mul d3).congr_deriv ?_) dw ?_).const_mul
      (-(P.pow 2 (m + n + 1) * ((m + 1)⁻¹ * (e⁻¹ * d⁻¹))))
  · refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
    · have e1 : 1 - -1 * ((a + -(b * (I.sin (c + d * t))⁻¹)) * (a + b * (I.sin (c + d * t))⁻¹)⁻¹) =
          2 * (a * (a + b * (I.sin (c + d * t))⁻¹)⁻¹) := by
        have := mul_inv_cancel₀ X0
        linear_combination -this
      have e2 : 1 - 1 * ((a + -(b * (I.sin (c + d * t))⁻¹)) * (a + b * (I.sin (c + d * t))⁻¹)⁻¹) =
          2 * (b * (I.sin (c + d * t))⁻¹) * (a + b * (I.sin (c + d * t))⁻¹)⁻¹ := by
        have := mul_inv_cancel₀ X0
        linear_combination -this
      rw [e1, e2, K.pow_neg_one, K.pow_add_one m u0]
      have e3 := (A.mul_base 2 (a * (a + b * (I.sin (c + d * t))⁻¹)⁻¹) (-(m + n)) (.inr h2)
        (r1 _).2.2 (r1 _).2.1).2
      have e4 : ∀ u, u ≠ 0 → (∀ q, P.powDefined u q) → P.pow u (-(m + n)) * P.pow u (m + n + 1) = u :=
        fun u hu h => by
          rw [← (A.add u _ _ (h _) (h _)).2, show -(m + n) + (m + n + 1) = ((1 : ℤ) : 𝕜) by push_cast; ring,
            K.pow_int, zpow_one]
      have e5 := e4 2 h20 fun q => (r1 q).1
      have e6 := e4 _ (mul_ne_zero a0 (inv_ne_zero X0)) fun q => (r1 q).2.1
      rw [e3]
      generalize P.pow (a * (a + b * (I.sin (c + d * t))⁻¹)⁻¹) (-(m + n)) = U at *
      generalize P.pow (a * (a + b * (I.sin (c + d * t))⁻¹)⁻¹) (m + n + 1) = V at *
      generalize P.pow 2 (-(m + n)) = p at *
      generalize P.pow 2 (m + n + 1) = q at *
      generalize P.pow (a + b * (I.sin (c + d * t))⁻¹) n = Y at *
      generalize P.pow (e * (I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)) m = Z at *
      generalize a + b * (I.sin (c + d * t))⁻¹ = X at *
      generalize I.sin (c + d * t) = s at *
      generalize I.cos (c + d * t) = k at *
      trans (p * q) * (U * V) * (Z * Y) * (2 * a)⁻¹ * X
      · field_simp
      · rw [e5, e6]
        field_simp
    · simp only [← k1, one_mul]
      ring
  · generalize P.pow (a * (a + b * (I.sin (c + d * t))⁻¹)⁻¹) (m + n + 1) = V at *
    generalize P.pow (a + b * (I.sin (c + d * t))⁻¹) n = Y at *
    generalize P.pow (e * (I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)) (m + 1) = Z at *
    have X1 : I.sin (c + d * t) * a + b ≠ 0 := fun h => X0 (by field_simp; linear_combination h)
    generalize I.sin (c + d * t) = s at *
    generalize I.cos (c + d * t) = k at *
    field_simp
    linear_combination Z * Y * V * (m + 1) * (-(a ^ 2 * s) * hsc - s * hab)
  · generalize P.pow (a * (a + b * (I.sin (c + d * t))⁻¹)⁻¹) (m + n + 1) = V at *
    generalize P.pow (a + b * (I.sin (c + d * t))⁻¹) n = Y at *
    generalize P.pow (e * (I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)) (m + 1) = Z at *
    have X1 : I.sin (c + d * t) * a + b ≠ 0 := fun h => X0 (by field_simp; linear_combination h)
    generalize I.sin (c + d * t) = s at *
    generalize I.cos (c + d * t) = k at *
    field_simp
    linear_combination Z * Y * V * 2 * s * (a ^ 2 * hsc + hab)

theorem rule11_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule11_nondegenerate.heads rule11_nondegenerate .real := by
  refine ⟨appellF1_supported_real, fun E hE => rule11_nondegenerate_holdsF (PowerCalc.realWith E)
    (PowerAlg.realWith E) (AppellF1Calc.real (by simp [rule11_nondegenerate.heads, rule11.heads]) hE)
    (FunCalc.realWith E) (fun a b u n hab ha hn hs hX => ?_) two_pos⟩
  change Real.sin u ≠ 0 at hs
  change 0 < a at ha
  change 0 < a + b * (Real.sin u)⁻¹ ∨ _ at hX
  have hX := hX.resolve_right fun h => h.2.elim hn
  have h1 : a ^ 2 ≤ (b * (Real.sin u)⁻¹) ^ 2 := by
    have h2 : 1 ≤ ((Real.sin u) ^ 2)⁻¹ :=
      (one_le_inv₀ (sq_pos_of_ne_zero hs)).2 (Real.sin_sq_le_one u)
    rw [mul_pow, inv_pow, show b ^ 2 = a ^ 2 by linarith]
    exact le_mul_of_one_le_right (sq_nonneg a) h2
  have h3 : 0 < b * (Real.sin u)⁻¹ := by
    by_contra h
    push Not at h
    nlinarith
  refine ⟨fun q => ⟨.inl two_pos, .inl (mul_pos ha (_root_.inv_pos.2 hX)),
    .inl (mul_pos two_pos (mul_pos ha (_root_.inv_pos.2 hX)))⟩, ?_, ?_⟩
  · change (b * (Real.sin u)⁻¹ + -a) * (a + b * (Real.sin u)⁻¹)⁻¹ < 1
    rw [← div_eq_mul_inv, div_lt_one hX]
    linarith
  · change (a + -(b * (Real.sin u)⁻¹)) * (a + b * (Real.sin u)⁻¹)⁻¹ < 1
    rw [← div_eq_mul_inv, div_lt_one hX]
    linarith

end

end OSR.Rubi.S4_5_1_4
