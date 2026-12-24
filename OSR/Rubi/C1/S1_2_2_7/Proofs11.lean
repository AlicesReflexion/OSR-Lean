module

public import OSR.Rubi.C1.S1_2_2_7.Proofs9
public import OSR.Toolkit.EllipticPiQuartic
public import OSR.Toolkit.MathlibImports
@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.7: proofs (core v2 layout, docs/core-v2.md)

Rules #13 to #16 of the release, over ℂ: results in `EllipticPi`, off the cuts of the result. -/

namespace OSR.Rubi.S1_2_2_7
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule13_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule13.conditions rule13.body rule13.offCutComplex := by
  refine cutThin_near fun env hcs t => ?_
  have K := PowerCalc.complexWith E
  have p4 : ∀ u : ℂ, (PowerExt.complexWith E).pow u 4 = u ^ 4 := fun u => by simpa using K.pow_int u 4
  simp [rule13, CondF, DefinedF, evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex,
    intValue?_two_complex] at hcs
  generalize hA : env "A" = A, hB : env "B" = B, ha : env "a" = a, hb : env "b" = b, hc : env "c" = c, hd : env "d" = d, he' : env "e" = e' at *
  obtain ⟨-, -, -, -, -, A0, B0, d0, e0, a0, -, -, -⟩ := hcs
  filter_upwards [quartic_cuts (b := b) (c := c) A0 B0 a0 d0 e0 t] with s hs e he
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  simp only [rule13, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;>
    refine ⟨h1.mono fun v hv => ?_, ?_⟩
  any_goals
    simp [DefinedF, evalF, K.pow_two, p4, K.pow_neg_one, Interp.withExt, Interp.complex, intValue?_two_complex,
      hA, hB, ha, hb, hc, hd, he', A0, a0, d0, e0, hv.1, hv.2]
    done
  · refine .inl (h2.congr fun v => ?_)
    simp [evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex, hA, hB, ha, hb, hc, hd, he']
  · refine h3.imp (fun h => h.congr fun v => ?_) fun h => h.mono fun v hv => ?_
    · simp [evalF, K.pow_two, p4, K.pow_neg_one, Interp.withExt, Interp.complex, hA, hB, ha, hb, hc, hd, he']
      try ring
    · convert hv using 1
      simp [evalF, K.pow_two, p4, K.pow_neg_one, Interp.withExt, Interp.complex, hA, hB, ha, hb, hc, hd, he']
      try ring
  · refine h4.imp (fun h => h.congr fun v => ?_) fun h => h.mono fun v hv => ?_
    · simp [evalF, K.pow_two, p4, K.pow_neg_one, Interp.withExt, Interp.complex, hA, hB, ha, hb, hc, hd, he']
      try ring
    · convert hv using 1
      simp [evalF, K.pow_two, p4, K.pow_neg_one, Interp.withExt, Interp.complex, hA, hB, ha, hb, hc, hd, he']
      try ring
  · refine h5.imp (fun h => h.congr fun v => ?_) fun h => h.mono fun v hv => ?_
    · simp [evalF, K.pow_two, p4, K.pow_neg_one, Interp.withExt, Interp.complex, hA, hB, ha, hb, hc, hd, he']
      try ring
    · convert hv using 1
      simp [evalF, K.pow_two, p4, K.pow_neg_one, Interp.withExt, Interp.complex, hA, hB, ha, hb, hc, hd, he']
      try ring

/-- RUBI 1.2.2.7 #13, over ℂ. -/
theorem rule13_v2fractional_complex : CRule.HoldsFX rule13.heads rule13 .complex := by
  refine holdsFX_offCut_plain rfl rfl (by simp [rule13]) ellipticPi_supported_complex
    (fun E _ => rule13_thin E) fun E hE env hcs t hF hC => ?_
  have K := PowerCalc.complexWith E
  have hv : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).1
  have hd : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).2
  have p4 : ∀ u : ℂ, (PowerExt.complexWith E).pow u 4 = u ^ 4 := fun u => by simpa using K.pow_int u 4
  simp [rule13, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hv, hd, K.pow_two, p4,
    K.pow_neg_one, Interp.withExt, Interp.complex, intValue?_two_complex,
    intValue?_neg_one_complex] at hcs hF hC ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hcd, -, hc, ⟨-, u1, u2⟩, ⟨-, u3, u4⟩, A0, B0, d0, e0, a0, -, c0, hbA⟩ := hcs
  have hBA : B * A⁻¹ ∈ Complex.slitPlane := by
    obtain ⟨r, r0, hr⟩ := exists_pos_of_lt (u := B * A⁻¹)
      (by simp only [Complex.mul_im, Complex.inv_re, Complex.inv_im]; linarith)
      (by simp only [Complex.mul_re, Complex.inv_re, Complex.inv_im]; linarith)
    exact hr ▸ ofReal_slit r0
  have hP : -b + c * d * e⁻¹ + a * e * d⁻¹ ∈ Complex.slitPlane := by
    obtain ⟨r, r0, hr⟩ := exists_pos_of_lt (u := -b + c * d * e⁻¹ + a * e * d⁻¹)
      (by simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.mul_re, Complex.inv_re, Complex.inv_im]; linarith)
      (by simp only [Complex.add_re, Complex.neg_re, Complex.mul_im, Complex.mul_re, Complex.inv_re, Complex.inv_im]; linarith)
    exact hr ▸ ofReal_slit r0
  have sq : ∀ u : ℂ, FnC.sqrt u ^ 2 = u := fun u => by simp [FnC.sqrt]
  have qP := complexSqrt_ne_zero hP
  have qB := complexSqrt_ne_zero hBA
  have hnm : c * d ^ 2 + -(b * d * e) + a * e ^ 2 ≠ 0 := fun h => Complex.slitPlane_ne_zero hP (by
    field_simp; linear_combination h)
  have hbA : b * A + 2 * a * B ≠ 0 := hbA
  have hS : ∀ᶠ v in 𝓝 t, a + b * v ^ 2 + c * v ^ 4 ∈ Complex.slitPlane := by
    filter_upwards [hF.1.2, hC.2.1] with v l1 l2
    exact l1.resolve_right (left_ne_zero_of_mul (Complex.slitPlane_ne_zero l2))
  have hM : ∀ v : ℂ, (a + b * v ^ 2 + c * v ^ 4) * (((1 + B * A⁻¹ * v ^ 2) ^ 2)⁻¹ * a⁻¹) =
      (a + b * v ^ 2 + c * v ^ 4) * (a * (1 + B * A⁻¹ * v ^ 2) ^ 2)⁻¹ := fun v => by
    rw [mul_inv, mul_comm a⁻¹]
  have hC3 := hC.2.2.1.self_of_nhds
  have hC4 : (d + e * t ^ 2) * (a * e + c * d * t ^ 2) * (d * e * (a + b * t ^ 2 + c * t ^ 4))⁻¹ ∈ Complex.slitPlane := by
    convert hC.2.2.2.self_of_nhds using 1; simp only [mul_inv]; ring
  have hy := hC.2.2.2.and hS |>.mono fun v hv => (quartic_arctan (t := v) (a := a) (b := b) (c := c) (d := d) (e := e)
    (S := fun v => a + b * v ^ 2 + c * v ^ 4) (fun v => by ring) d0 e0 (p := FnC.sqrt (-b + c * d * e⁻¹ + a * e * d⁻¹)) (by rw [sq]) hv.2
      (by convert hv.1 using 1; simp only [mul_inv]; ring))
  obtain ⟨g1, g2, g3⟩ := quarticPi_form (A := A) (B := B) (a := a) (b := b) (c := c) (d := d) (e := e)
    (S := fun v => a + b * v ^ 2 + c * v ^ 4) (M := fun v => (a + b * v ^ 2 + c * v ^ 4) * (((1 + B * A⁻¹ * v ^ 2) ^ 2)⁻¹ * a⁻¹))
    (n := -((e + -(d * (B * A⁻¹))) ^ 2 * ((B * A⁻¹)⁻¹ * (e⁻¹ * (d⁻¹ * 4⁻¹))))) (m := 2⁻¹ + -(b * ((B * A⁻¹)⁻¹ * (a⁻¹ * 4⁻¹))))
    (p := FnC.sqrt (-b + c * d * e⁻¹ + a * e * d⁻¹)) (fun v => by ring) hc A0 B0 a0 d0 e0 qP hcd hbA hnm
    (by field_simp; try ring) (by field_simp) hM (by
      filter_upwards [hC.1, hS, hC.2.1, hC.2.2.1] with v l1 l2 l3 l4
      exact ⟨l1, l2, by exact l3, by convert l4 using 1; simp only [mul_inv]; ring⟩) hy.self_of_nhds.2
  simp only [sq (B * A⁻¹)]
  refine ⟨?_, (g3.congr_deriv (by rw [mul_inv]; ring)).congr_of_eventuallyEq (.of_forall fun v => ?_)⟩
  · have hQ : ∀ᶠ v : ℂ in 𝓝 t, 1 + B * A⁻¹ * v ^ 2 ≠ 0 := hC.1.mono fun v hv => Complex.slitPlane_ne_zero hv
    repeat' apply And.intro
    all_goals first
      | exact g2
      | exact hF.1.1
      | exact .inl hBA
      | exact .inl hP
      | exact hS.mono fun v hv => .inl hv
      | exact hS.mono fun v hv => .inl (complexSqrt_ne_zero hv)
      | exact g1.mono fun v hv => hv.1
      | exact g1.mono fun v hv => hv.2
      | exact hy.mono fun v hv => (ne_I_of_slit hv.1).1
      | exact hy.mono fun v hv => (ne_I_of_slit hv.1).2
      | exact hC.2.1.mono fun v hv => .inl hv
      | exact hQ.mono fun v hv => .inl ⟨a0, hv⟩
      | (simp [A0, B0, a0, d0, e0, qP, qB]; done)
      | exact hS.mono fun v hv => .inl ⟨by simp [A0, d0, e0, qB], complexSqrt_ne_zero hv⟩
  · ring

theorem rule14_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule14.conditions rule14.body rule14.offCutComplex := by
  refine cutThin_near fun env hcs t => ?_
  have K := PowerCalc.complexWith E
  have p4 : ∀ u : ℂ, (PowerExt.complexWith E).pow u 4 = u ^ 4 := fun u => by simpa using K.pow_int u 4
  simp [rule14, CondF, DefinedF, evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex,
    intValue?_two_complex] at hcs
  generalize hA : env "A" = A, hB : env "B" = B, ha : env "a" = a, hc : env "c" = c, hd : env "d" = d, he' : env "e" = e' at *
  obtain ⟨-, -, -, -, -, A0, B0, d0, e0, a0, -⟩ := hcs
  filter_upwards [quartic_cuts (b := 0) (c := c) A0 B0 a0 d0 e0 t] with s hs e he
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  simp only [zero_mul, add_zero] at h1 h3 h5
  simp only [rule14, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;>
    refine ⟨h1.mono fun v hv => ?_, ?_⟩
  any_goals
    simp [DefinedF, evalF, K.pow_two, p4, K.pow_neg_one, Interp.withExt, Interp.complex, intValue?_two_complex,
      hA, hB, ha, hc, hd, he', A0, a0, d0, e0, hv.1, hv.2]
    done
  · refine .inl (h2.congr fun v => ?_)
    simp [evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex, hA, hB, ha, hc, hd, he']
  · refine h3.imp (fun h => h.congr fun v => ?_) fun h => h.mono fun v hv => ?_
    · simp [evalF, K.pow_two, p4, K.pow_neg_one, Interp.withExt, Interp.complex, hA, hB, ha, hc, hd, he']
      try ring
    · convert hv using 1
      simp [evalF, K.pow_two, p4, K.pow_neg_one, Interp.withExt, Interp.complex, hA, hB, ha, hc, hd, he']
      try ring
  · refine h4.imp (fun h => h.congr fun v => ?_) fun h => h.mono fun v hv => ?_
    · simp [evalF, K.pow_two, p4, K.pow_neg_one, Interp.withExt, Interp.complex, hA, hB, ha, hc, hd, he']
      try ring
    · convert hv using 1
      simp [evalF, K.pow_two, p4, K.pow_neg_one, Interp.withExt, Interp.complex, hA, hB, ha, hc, hd, he']
      try ring
  · refine h5.imp (fun h => h.congr fun v => ?_) fun h => h.mono fun v hv => ?_
    · simp [evalF, K.pow_two, p4, K.pow_neg_one, Interp.withExt, Interp.complex, hA, hB, ha, hc, hd, he']
      try ring
    · convert hv using 1
      simp [evalF, K.pow_two, p4, K.pow_neg_one, Interp.withExt, Interp.complex, hA, hB, ha, hc, hd, he']
      try ring

/-- RUBI 1.2.2.7 #14, over ℂ. -/
theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex := by
  refine holdsFX_offCut_plain rfl rfl (by simp [rule14]) ellipticPi_supported_complex
    (fun E _ => rule14_thin E) fun E hE env hcs t hF hC => ?_
  have K := PowerCalc.complexWith E
  have hv : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).1
  have hd : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).2
  have p4 : ∀ u : ℂ, (PowerExt.complexWith E).pow u 4 = u ^ 4 := fun u => by simpa using K.pow_int u 4
  simp [rule14, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hv, hd, K.pow_two, p4,
    K.pow_neg_one, Interp.withExt, Interp.complex, intValue?_two_complex,
    intValue?_neg_one_complex] at hcs hF hC ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hcd, -, hc, ⟨-, u1, u2⟩, ⟨-, u3, u4⟩, A0, B0, d0, e0, a0, c0⟩ := hcs
  have hBA : B * A⁻¹ ∈ Complex.slitPlane := by
    obtain ⟨r, r0, hr⟩ := exists_pos_of_lt (u := B * A⁻¹)
      (by simp only [Complex.mul_im, Complex.inv_re, Complex.inv_im]; linarith)
      (by simp only [Complex.mul_re, Complex.inv_re, Complex.inv_im]; linarith)
    exact hr ▸ ofReal_slit r0
  have hP : c * d * e⁻¹ + a * e * d⁻¹ ∈ Complex.slitPlane := by
    obtain ⟨r, r0, hr⟩ := exists_pos_of_lt (u := c * d * e⁻¹ + a * e * d⁻¹)
      (by simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.mul_re, Complex.inv_re, Complex.inv_im]; linarith)
      (by simp only [Complex.add_re, Complex.neg_re, Complex.mul_im, Complex.mul_re, Complex.inv_re, Complex.inv_im]; linarith)
    exact hr ▸ ofReal_slit r0
  have sq : ∀ u : ℂ, FnC.sqrt u ^ 2 = u := fun u => by simp [FnC.sqrt]
  have qP := complexSqrt_ne_zero hP
  have qB := complexSqrt_ne_zero hBA
  have hnm : c * d ^ 2 + -(0 * d * e) + a * e ^ 2 ≠ 0 := fun h => Complex.slitPlane_ne_zero hP (by
    field_simp; linear_combination h)
  have hbA : (0 : ℂ) * A + 2 * a * B ≠ 0 := by simp [a0, B0]
  have hS : ∀ᶠ v in 𝓝 t, a + c * v ^ 4 ∈ Complex.slitPlane := by
    filter_upwards [hF.1.2, hC.2.1] with v l1 l2
    exact l1.resolve_right (left_ne_zero_of_mul (Complex.slitPlane_ne_zero l2))
  have hM : ∀ v : ℂ, (a + c * v ^ 4) * (((1 + B * A⁻¹ * v ^ 2) ^ 2)⁻¹ * a⁻¹) =
      (a + c * v ^ 4) * (a * (1 + B * A⁻¹ * v ^ 2) ^ 2)⁻¹ := fun v => by
    rw [mul_inv, mul_comm a⁻¹]
  have hC3 := hC.2.2.1.self_of_nhds
  have hC4 : (d + e * t ^ 2) * (a * e + c * d * t ^ 2) * (d * e * (a + c * t ^ 4))⁻¹ ∈ Complex.slitPlane := by
    convert hC.2.2.2.self_of_nhds using 1; simp only [mul_inv]; ring
  have hy := hC.2.2.2.and hS |>.mono fun v hv => (quartic_arctan (t := v) (a := a) (b := 0) (c := c) (d := d) (e := e)
    (S := fun v => a + c * v ^ 4) (fun v => by ring) d0 e0 (p := FnC.sqrt (c * d * e⁻¹ + a * e * d⁻¹)) (by rw [sq]; ring) hv.2
      (by convert hv.1 using 1; simp only [mul_inv]; ring))
  obtain ⟨g1, g2, g3⟩ := quarticPi_form (A := A) (B := B) (a := a) (b := 0) (c := c) (d := d) (e := e)
    (S := fun v => a + c * v ^ 4) (M := fun v => (a + c * v ^ 4) * (((1 + B * A⁻¹ * v ^ 2) ^ 2)⁻¹ * a⁻¹))
    (n := -((e + -(d * (B * A⁻¹))) ^ 2 * ((B * A⁻¹)⁻¹ * (e⁻¹ * (d⁻¹ * 4⁻¹))))) (m := 2⁻¹)
    (p := FnC.sqrt (c * d * e⁻¹ + a * e * d⁻¹)) (fun v => by ring) hc A0 B0 a0 d0 e0 qP hcd hbA hnm
    (by field_simp; try ring) (by ring) hM (by
      filter_upwards [hC.1, hS, hC.2.1, hC.2.2.1] with v l1 l2 l3 l4
      exact ⟨l1, l2, by exact l3, by convert l4 using 1; simp only [mul_inv]; ring⟩) hy.self_of_nhds.2
  simp only [sq (B * A⁻¹)]
  refine ⟨?_, (g3.congr_deriv (by rw [mul_inv]; ring)).congr_of_eventuallyEq (.of_forall fun v => ?_)⟩
  · have hQ : ∀ᶠ v : ℂ in 𝓝 t, 1 + B * A⁻¹ * v ^ 2 ≠ 0 := hC.1.mono fun v hv => Complex.slitPlane_ne_zero hv
    repeat' apply And.intro
    all_goals first
      | exact g2
      | exact hF.1.1
      | exact .inl hBA
      | exact .inl hP
      | exact hS.mono fun v hv => .inl hv
      | exact hS.mono fun v hv => .inl (complexSqrt_ne_zero hv)
      | exact g1.mono fun v hv => hv.1
      | exact g1.mono fun v hv => hv.2
      | exact hy.mono fun v hv => (ne_I_of_slit hv.1).1
      | exact hy.mono fun v hv => (ne_I_of_slit hv.1).2
      | exact hC.2.1.mono fun v hv => .inl hv
      | exact hQ.mono fun v hv => .inl ⟨a0, hv⟩
      | (simp [A0, B0, a0, d0, e0, qP, qB]; done)
      | exact hS.mono fun v hv => .inl ⟨by simp [A0, d0, e0, qB], complexSqrt_ne_zero hv⟩
  · ring

theorem rule15_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule15.conditions rule15.body rule15.offCutComplex := by
  refine cutThin_near fun env hcs t => ?_
  have K := PowerCalc.complexWith E
  have p4 : ∀ u : ℂ, (PowerExt.complexWith E).pow u 4 = u ^ 4 := fun u => by simpa using K.pow_int u 4
  simp [rule15, CondF, DefinedF, evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex,
    intValue?_two_complex] at hcs
  generalize hA : env "A" = A, hB : env "B" = B, ha : env "a" = a, hb : env "b" = b, hc : env "c" = c, hd : env "d" = d, he' : env "e" = e' at *
  obtain ⟨-, -, -, -, -, A0, B0, d0, e0, a0, -, -, -⟩ := hcs
  filter_upwards [quartic_cuts (b := b) (c := c) A0 B0 a0 d0 e0 t] with s hs e he
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  simp only [rule15, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;>
    refine ⟨h1.mono fun v hv => ?_, ?_⟩
  any_goals
    simp [DefinedF, evalF, K.pow_two, p4, K.pow_neg_one, Interp.withExt, Interp.complex, intValue?_two_complex,
      hA, hB, ha, hb, hc, hd, he', A0, a0, d0, e0, hv.1, hv.2]
    done
  · refine .inl (h2.congr fun v => ?_)
    simp [evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex, hA, hB, ha, hb, hc, hd, he']
  · refine h3.imp (fun h => h.congr fun v => ?_) fun h => h.mono fun v hv => ?_
    · simp [evalF, K.pow_two, p4, K.pow_neg_one, Interp.withExt, Interp.complex, hA, hB, ha, hb, hc, hd, he']
      try ring
    · convert hv using 1
      simp [evalF, K.pow_two, p4, K.pow_neg_one, Interp.withExt, Interp.complex, hA, hB, ha, hb, hc, hd, he']
      try ring
  · refine h4.imp (fun h => h.congr fun v => ?_) fun h => h.mono fun v hv => ?_
    · simp [evalF, K.pow_two, p4, K.pow_neg_one, Interp.withExt, Interp.complex, hA, hB, ha, hb, hc, hd, he']
      try ring
    · convert hv using 1
      simp [evalF, K.pow_two, p4, K.pow_neg_one, Interp.withExt, Interp.complex, hA, hB, ha, hb, hc, hd, he']
      try ring
  · refine h5.imp (fun h => h.congr fun v => ?_) fun h => h.mono fun v hv => ?_
    · simp [evalF, K.pow_two, p4, K.pow_neg_one, Interp.withExt, Interp.complex, hA, hB, ha, hb, hc, hd, he']
      try ring
    · convert hv using 1
      simp [evalF, K.pow_two, p4, K.pow_neg_one, Interp.withExt, Interp.complex, hA, hB, ha, hb, hc, hd, he']
      try ring

/-- RUBI 1.2.2.7 #15, over ℂ. -/
theorem rule15_v2fractional_complex : CRule.HoldsFX rule15.heads rule15 .complex := by
  refine holdsFX_offCut_plain rfl rfl (by simp [rule15]) ellipticPi_supported_complex
    (fun E _ => rule15_thin E) fun E hE env hcs t hF hC => ?_
  have K := PowerCalc.complexWith E
  have hv : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).1
  have hd : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).2
  have p4 : ∀ u : ℂ, (PowerExt.complexWith E).pow u 4 = u ^ 4 := fun u => by simpa using K.pow_int u 4
  simp [rule15, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hv, hd, K.pow_two, p4,
    K.pow_neg_one, Interp.withExt, Interp.complex, intValue?_two_complex,
    intValue?_neg_one_complex] at hcs hF hC ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hcd, -, hc, ⟨-, u1, u2⟩, ⟨-, u3, u4⟩, A0, B0, d0, e0, a0, -, c0, hbA⟩ := hcs
  have hBA : B * A⁻¹ ∈ Complex.slitPlane := by
    obtain ⟨r, r0, hr⟩ := exists_pos_of_lt (u := B * A⁻¹)
      (by simp only [Complex.mul_im, Complex.inv_re, Complex.inv_im]; linarith)
      (by simp only [Complex.mul_re, Complex.inv_re, Complex.inv_im]; linarith)
    exact hr ▸ ofReal_slit r0
  have hP : b + -(c * d * e⁻¹) + -(a * e * d⁻¹) ∈ Complex.slitPlane := by
    obtain ⟨r, r0, hr⟩ := exists_pos_of_lt (u := b + -(c * d * e⁻¹) + -(a * e * d⁻¹))
      (by simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.mul_re, Complex.inv_re, Complex.inv_im]; linarith)
      (by simp only [Complex.add_re, Complex.neg_re, Complex.mul_im, Complex.mul_re, Complex.inv_re, Complex.inv_im]; linarith)
    exact hr ▸ ofReal_slit r0
  have sq : ∀ u : ℂ, FnC.sqrt u ^ 2 = u := fun u => by simp [FnC.sqrt]
  have qP := complexSqrt_ne_zero hP
  have qB := complexSqrt_ne_zero hBA
  have hnm : c * d ^ 2 + -(b * d * e) + a * e ^ 2 ≠ 0 := fun h => Complex.slitPlane_ne_zero hP (by
    field_simp; linear_combination -h)
  have hbA : b * A + 2 * a * B ≠ 0 := hbA
  have hS : ∀ᶠ v in 𝓝 t, a + b * v ^ 2 + c * v ^ 4 ∈ Complex.slitPlane := by
    filter_upwards [hF.1.2, hC.2.1] with v l1 l2
    exact l1.resolve_right (left_ne_zero_of_mul (Complex.slitPlane_ne_zero l2))
  have hM : ∀ v : ℂ, (a + b * v ^ 2 + c * v ^ 4) * (((1 + B * A⁻¹ * v ^ 2) ^ 2)⁻¹ * a⁻¹) =
      (a + b * v ^ 2 + c * v ^ 4) * (a * (1 + B * A⁻¹ * v ^ 2) ^ 2)⁻¹ := fun v => by
    rw [mul_inv, mul_comm a⁻¹]
  have hC3 := hC.2.2.1.self_of_nhds
  have hC4 : (d + e * t ^ 2) * (a * e + c * d * t ^ 2) * (d * e * (a + b * t ^ 2 + c * t ^ 4))⁻¹ ∈ Complex.slitPlane := by
    convert hC.2.2.2.self_of_nhds using 1; simp only [mul_inv]; ring
  have hy := hC.2.2.2.and hS |>.mono fun v hv => (quartic_arctanh (t := v) (a := a) (b := b) (c := c) (d := d) (e := e)
    (S := fun v => a + b * v ^ 2 + c * v ^ 4) (fun v => by ring) d0 e0 (p := FnC.sqrt (b + -(c * d * e⁻¹) + -(a * e * d⁻¹))) (by rw [sq]) hv.2
      (by convert hv.1 using 1; simp only [mul_inv]; ring))
  obtain ⟨g1, g2, g3⟩ := quarticPi_form (A := A) (B := B) (a := a) (b := b) (c := c) (d := d) (e := e)
    (S := fun v => a + b * v ^ 2 + c * v ^ 4) (M := fun v => (a + b * v ^ 2 + c * v ^ 4) * (((1 + B * A⁻¹ * v ^ 2) ^ 2)⁻¹ * a⁻¹))
    (n := -((e + -(d * (B * A⁻¹))) ^ 2 * ((B * A⁻¹)⁻¹ * (e⁻¹ * (d⁻¹ * 4⁻¹))))) (m := 2⁻¹ + -(b * ((B * A⁻¹)⁻¹ * (a⁻¹ * 4⁻¹))))
    (p := FnC.sqrt (b + -(c * d * e⁻¹) + -(a * e * d⁻¹))) (fun v => by ring) hc A0 B0 a0 d0 e0 qP hcd hbA hnm
    (by field_simp; try ring) (by field_simp) hM (by
      filter_upwards [hC.1, hS, hC.2.1, hC.2.2.1] with v l1 l2 l3 l4
      exact ⟨l1, l2, by exact l3, by convert l4 using 1; simp only [mul_inv]; ring⟩) hy.self_of_nhds.2
  simp only [sq (B * A⁻¹)]
  refine ⟨?_, (g3.congr_deriv (by rw [mul_inv]; ring)).congr_of_eventuallyEq (.of_forall fun v => ?_)⟩
  · have hQ : ∀ᶠ v : ℂ in 𝓝 t, 1 + B * A⁻¹ * v ^ 2 ≠ 0 := hC.1.mono fun v hv => Complex.slitPlane_ne_zero hv
    repeat' apply And.intro
    all_goals first
      | exact g2
      | exact hF.1.1
      | exact .inl hBA
      | exact .inl hP
      | exact hS.mono fun v hv => .inl hv
      | exact hS.mono fun v hv => .inl (complexSqrt_ne_zero hv)
      | exact g1.mono fun v hv => hv.1
      | exact g1.mono fun v hv => hv.2
      | exact hy.mono fun v hv => hv.1.1
      | exact hy.mono fun v hv => hv.1.2
      | exact hy.mono fun v hv => hv.1
      | exact hC.2.1.mono fun v hv => .inl hv
      | exact hQ.mono fun v hv => .inl ⟨a0, hv⟩
      | (simp [A0, B0, a0, d0, e0, qP, qB]; done)
      | exact hS.mono fun v hv => .inl ⟨by simp [A0, d0, e0, qB], complexSqrt_ne_zero hv⟩
  · ring

theorem rule16_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule16.conditions rule16.body rule16.offCutComplex := by
  refine cutThin_near fun env hcs t => ?_
  have K := PowerCalc.complexWith E
  have p4 : ∀ u : ℂ, (PowerExt.complexWith E).pow u 4 = u ^ 4 := fun u => by simpa using K.pow_int u 4
  simp [rule16, CondF, DefinedF, evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex,
    intValue?_two_complex] at hcs
  generalize hA : env "A" = A, hB : env "B" = B, ha : env "a" = a, hc : env "c" = c, hd : env "d" = d, he' : env "e" = e' at *
  obtain ⟨-, -, -, -, -, A0, B0, d0, e0, a0, -⟩ := hcs
  filter_upwards [quartic_cuts (b := 0) (c := c) A0 B0 a0 d0 e0 t] with s hs e he
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  simp only [zero_mul, add_zero] at h1 h3 h5
  simp only [rule16, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;>
    refine ⟨h1.mono fun v hv => ?_, ?_⟩
  any_goals
    simp [DefinedF, evalF, K.pow_two, p4, K.pow_neg_one, Interp.withExt, Interp.complex, intValue?_two_complex,
      hA, hB, ha, hc, hd, he', A0, a0, d0, e0, hv.1, hv.2]
    done
  · refine .inl (h2.congr fun v => ?_)
    simp [evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex, hA, hB, ha, hc, hd, he']
  · refine h3.imp (fun h => h.congr fun v => ?_) fun h => h.mono fun v hv => ?_
    · simp [evalF, K.pow_two, p4, K.pow_neg_one, Interp.withExt, Interp.complex, hA, hB, ha, hc, hd, he']
      try ring
    · convert hv using 1
      simp [evalF, K.pow_two, p4, K.pow_neg_one, Interp.withExt, Interp.complex, hA, hB, ha, hc, hd, he']
      try ring
  · refine h4.imp (fun h => h.congr fun v => ?_) fun h => h.mono fun v hv => ?_
    · simp [evalF, K.pow_two, p4, K.pow_neg_one, Interp.withExt, Interp.complex, hA, hB, ha, hc, hd, he']
      try ring
    · convert hv using 1
      simp [evalF, K.pow_two, p4, K.pow_neg_one, Interp.withExt, Interp.complex, hA, hB, ha, hc, hd, he']
      try ring
  · refine h5.imp (fun h => h.congr fun v => ?_) fun h => h.mono fun v hv => ?_
    · simp [evalF, K.pow_two, p4, K.pow_neg_one, Interp.withExt, Interp.complex, hA, hB, ha, hc, hd, he']
      try ring
    · convert hv using 1
      simp [evalF, K.pow_two, p4, K.pow_neg_one, Interp.withExt, Interp.complex, hA, hB, ha, hc, hd, he']
      try ring

/-- RUBI 1.2.2.7 #16, over ℂ. -/
theorem rule16_v2fractional_complex : CRule.HoldsFX rule16.heads rule16 .complex := by
  refine holdsFX_offCut_plain rfl rfl (by simp [rule16]) ellipticPi_supported_complex
    (fun E _ => rule16_thin E) fun E hE env hcs t hF hC => ?_
  have K := PowerCalc.complexWith E
  have hv : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).1
  have hd : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).2
  have p4 : ∀ u : ℂ, (PowerExt.complexWith E).pow u 4 = u ^ 4 := fun u => by simpa using K.pow_int u 4
  simp [rule16, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hv, hd, K.pow_two, p4,
    K.pow_neg_one, Interp.withExt, Interp.complex, intValue?_two_complex,
    intValue?_neg_one_complex] at hcs hF hC ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hcd, -, hc, ⟨-, u1, u2⟩, ⟨-, u3, u4⟩, A0, B0, d0, e0, a0, c0⟩ := hcs
  have hBA : B * A⁻¹ ∈ Complex.slitPlane := by
    obtain ⟨r, r0, hr⟩ := exists_pos_of_lt (u := B * A⁻¹)
      (by simp only [Complex.mul_im, Complex.inv_re, Complex.inv_im]; linarith)
      (by simp only [Complex.mul_re, Complex.inv_re, Complex.inv_im]; linarith)
    exact hr ▸ ofReal_slit r0
  have hP : -(c * d * e⁻¹) + -(a * e * d⁻¹) ∈ Complex.slitPlane := by
    obtain ⟨r, r0, hr⟩ := exists_pos_of_lt (u := -(c * d * e⁻¹) + -(a * e * d⁻¹))
      (by simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.mul_re, Complex.inv_re, Complex.inv_im]; linarith)
      (by simp only [Complex.add_re, Complex.neg_re, Complex.mul_im, Complex.mul_re, Complex.inv_re, Complex.inv_im]; linarith)
    exact hr ▸ ofReal_slit r0
  have sq : ∀ u : ℂ, FnC.sqrt u ^ 2 = u := fun u => by simp [FnC.sqrt]
  have qP := complexSqrt_ne_zero hP
  have qB := complexSqrt_ne_zero hBA
  have hnm : c * d ^ 2 + -(0 * d * e) + a * e ^ 2 ≠ 0 := fun h => Complex.slitPlane_ne_zero hP (by
    field_simp; linear_combination -h)
  have hbA : (0 : ℂ) * A + 2 * a * B ≠ 0 := by simp [a0, B0]
  have hS : ∀ᶠ v in 𝓝 t, a + c * v ^ 4 ∈ Complex.slitPlane := by
    filter_upwards [hF.1.2, hC.2.1] with v l1 l2
    exact l1.resolve_right (left_ne_zero_of_mul (Complex.slitPlane_ne_zero l2))
  have hM : ∀ v : ℂ, (a + c * v ^ 4) * (((1 + B * A⁻¹ * v ^ 2) ^ 2)⁻¹ * a⁻¹) =
      (a + c * v ^ 4) * (a * (1 + B * A⁻¹ * v ^ 2) ^ 2)⁻¹ := fun v => by
    rw [mul_inv, mul_comm a⁻¹]
  have hC3 := hC.2.2.1.self_of_nhds
  have hC4 : (d + e * t ^ 2) * (a * e + c * d * t ^ 2) * (d * e * (a + c * t ^ 4))⁻¹ ∈ Complex.slitPlane := by
    convert hC.2.2.2.self_of_nhds using 1; simp only [mul_inv]; ring
  have hy := hC.2.2.2.and hS |>.mono fun v hv => (quartic_arctanh (t := v) (a := a) (b := 0) (c := c) (d := d) (e := e)
    (S := fun v => a + c * v ^ 4) (fun v => by ring) d0 e0 (p := FnC.sqrt (-(c * d * e⁻¹) + -(a * e * d⁻¹))) (by rw [sq]; ring) hv.2
      (by convert hv.1 using 1; simp only [mul_inv]; ring))
  obtain ⟨g1, g2, g3⟩ := quarticPi_form (A := A) (B := B) (a := a) (b := 0) (c := c) (d := d) (e := e)
    (S := fun v => a + c * v ^ 4) (M := fun v => (a + c * v ^ 4) * (((1 + B * A⁻¹ * v ^ 2) ^ 2)⁻¹ * a⁻¹))
    (n := -((e + -(d * (B * A⁻¹))) ^ 2 * ((B * A⁻¹)⁻¹ * (e⁻¹ * (d⁻¹ * 4⁻¹))))) (m := 2⁻¹)
    (p := FnC.sqrt (-(c * d * e⁻¹) + -(a * e * d⁻¹))) (fun v => by ring) hc A0 B0 a0 d0 e0 qP hcd hbA hnm
    (by field_simp; try ring) (by ring) hM (by
      filter_upwards [hC.1, hS, hC.2.1, hC.2.2.1] with v l1 l2 l3 l4
      exact ⟨l1, l2, by exact l3, by convert l4 using 1; simp only [mul_inv]; ring⟩) hy.self_of_nhds.2
  simp only [sq (B * A⁻¹)]
  refine ⟨?_, (g3.congr_deriv (by rw [mul_inv]; ring)).congr_of_eventuallyEq (.of_forall fun v => ?_)⟩
  · have hQ : ∀ᶠ v : ℂ in 𝓝 t, 1 + B * A⁻¹ * v ^ 2 ≠ 0 := hC.1.mono fun v hv => Complex.slitPlane_ne_zero hv
    repeat' apply And.intro
    all_goals first
      | exact g2
      | exact hF.1.1
      | exact .inl hBA
      | exact .inl hP
      | exact hS.mono fun v hv => .inl hv
      | exact hS.mono fun v hv => .inl (complexSqrt_ne_zero hv)
      | exact g1.mono fun v hv => hv.1
      | exact g1.mono fun v hv => hv.2
      | exact hy.mono fun v hv => hv.1.1
      | exact hy.mono fun v hv => hv.1.2
      | exact hy.mono fun v hv => hv.1
      | exact hC.2.1.mono fun v hv => .inl hv
      | exact hQ.mono fun v hv => .inl ⟨a0, hv⟩
      | (simp [A0, B0, a0, d0, e0, qP, qB]; done)
      | exact hS.mono fun v hv => .inl ⟨by simp [A0, d0, e0, qB], complexSqrt_ne_zero hv⟩
  · ring

end OSR.Rubi.S1_2_2_7
