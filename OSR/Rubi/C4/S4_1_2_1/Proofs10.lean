module

public import OSR.Rubi.C4.S4_1_2_1.Stated3
public import OSR.Rubi.C4.S4_1_2_1.Stated4
public import OSR.Toolkit.EllipticRatio
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.EllipticPi

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.1: proofs (core v2 layout, docs/core-v2.md)

Results in elliptic integrals over ℝ whose amplitude is the inverse sine of the square root of a
quotient, away from the points where the result divides by zero (`OSR/Toolkit/EllipticRatio.lean`).
-/

namespace OSR.Rubi.S4_1_2_1

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

set_option maxHeartbeats 1000000 in
/-- RUBI 4.1.2.1 #85 for `(b c - a d)/(a + b) > 0 > (b c - a d)/(a - b)`, away from `cos(e + f x) =
0`, over ℝ. -/
theorem rule88_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule88_nondegenerate.heads rule88_nondegenerate .real := by
  refine ⟨ellipticF_supported_real, fun E hE => ⟨fun env hcs t _ e he => ?_,
    fun env hcs t hF => ?_⟩⟩
  · simp [rule88_nondegenerate, CondF, DefinedF, evalF] at hcs he
    subst he
    simp only [DefinedF, evalF, true_and]
    exact cos_isolated _ (by tauto) t
  have K := PowerCalc.realWith E
  have hvF : ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = Heads.realEllipticF φ m :=
    (ReadsF.real hE).val
  have hdF : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ Heads.RealEllipticDomain φ m :=
    (ReadsF.real hE).dom
  simp [rule88_nondegenerate, away, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hvF, hdF,
    K.pow_two, K.pow_neg_one, Interp.withExt, Interp.real, intValue?_two_real,
    intValue?_neg_one_real] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  casesm* _ ∧ _
  have a0 : a ≠ 0 := by hyp
  have b0 : b ≠ 0 := by hyp
  have c0 : c ≠ 0 := by hyp
  have d0 : d ≠ 0 := by hyp
  have f0 : f ≠ 0 := by hyp
  have hn : b * c + -(a * d) ≠ 0 := by hyp
  have hC0 : ∀ᶠ v in 𝓝 t, Real.cos (e + f * v) ≠ 0 := by hyp
  have hC : ∀ᶠ v in 𝓝 t, Real.cos (e + f * v) ≠ 0 := hC0
  have hk : ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => Real.sin (e + f * v)) (Real.cos (e + f * v) * f) v ∧
      Real.cos (e + f * v) * f ≠ 0 :=
    hC.mono fun v h => ⟨lin_deriv.sin, mul_ne_zero h f0⟩
  have hP' : ∀ᶠ v in 𝓝 t, 0 ≤ a + b * Real.sin (e + f * v) := by hyp
  have hP : ∀ᶠ v in 𝓝 t, 0 < a + b * Real.sin (e + f * v) := ratio_pos b0 hk hP'
  have hQ' : ∀ᶠ v in 𝓝 t, 0 ≤ c + d * Real.sin (e + f * v) := by hyp
  have hQ : ∀ᶠ v in 𝓝 t, 0 < c + d * Real.sin (e + f * v) := ratio_pos d0 hk hQ'
  have ok : ∀ᶠ v in 𝓝 t, RatioOK a b c d (Real.sin (e + f * v)) := by
    filter_upwards [hP, hQ, hC] with v h1 h2 h3
    refine .of_lt h1 h2 (sin_sq_lt h3) ?_ ?_ ?_
    · assumption
    · assumption
    · assumption
  have e1 : ∀ (s : ℝ), (b * c + -(a * d)) * (1 + -s) * ((c + d * s)⁻¹ * (a + b)⁻¹) = ratioR1 a b c d
      s := fun s => by
    unfold ratioR1; ring
  have e2 : ∀ (s : ℝ), (a * d + -(b * c)) * (1 + s) * ((c + d * s)⁻¹ * (a + -b)⁻¹) = ratioR2 a b c d
      s := fun s => by
    unfold ratioR2; ring
  have e3 : ∀ (s : ℝ), √((c + d) * (a + b)⁻¹) * √(a + b * s) * (√(c + d * s))⁻¹ = ratioW a b c d s
      := fun s => by
    rfl
  have e4 : (a + b) * (c + -d) * ((c + d)⁻¹ * (a + -b)⁻¹) = ratioM a b c d := by
    unfold ratioM
    simp only [mul_inv]; ring
  have h' : ∀ᶠ v in 𝓝 t, 0 < a + b * Real.sin (e + f * v) ∧
      0 < c + d * Real.sin (e + f * v) ∧
      Real.cos (e + f * v) ≠ 0 ∧
      0 < (b * c + -(a * d)) * (1 + -Real.sin (e + f * v)) * ((c + d * Real.sin (e + f * v))⁻¹ * (a
          + b)⁻¹) ∧
      0 < (a * d + -(b * c)) * (1 + Real.sin (e + f * v)) * ((c + d * Real.sin (e + f * v))⁻¹ * (a +
          -b)⁻¹) ∧
      -1 ≤ √((c + d) * (a + b)⁻¹) * √(a + b * Real.sin (e + f * v)) * (√(c + d * Real.sin (e + f *
          v)))⁻¹ ∧
      √((c + d) * (a + b)⁻¹) * √(a + b * Real.sin (e + f * v)) * (√(c + d * Real.sin (e + f * v)))⁻¹
          ≤ 1 ∧
      Heads.RealEllipticDomain (Real.arcsin (√((c + d) * (a + b)⁻¹) * √(a + b * Real.sin (e + f *
          v)) * (√(c + d * Real.sin (e + f * v)))⁻¹)) ((a + b) * (c + -d) * ((c + d)⁻¹ * (a +
          -b)⁻¹)) := by
    filter_upwards [ok, hC] with v hv hc
    exact ⟨hv.P,
      hv.Q,
      hc,
      by rw [e1 _]; exact hv.r1,
      by rw [e2 _]; exact hv.r2,
      by rw [e3 _]; exact hv.bound.1,
      by rw [e3 _]; exact hv.bound.2,
      by rw [e3 _, e4]; exact hv.dom⟩
  have u1 := ok.self_of_nhds.ab
  have u2 := ok.self_of_nhds.ab'
  have u3 := ok.self_of_nhds.cd
  have u4 := ok.self_of_nhds.rho
  refine ⟨by ell_dom h', ?_⟩
  have main := (ratio_F (C := fun v => Real.cos (e + f * v)) (ε := 1) hk.self_of_nhds.1
    (by fun_prop) hC.self_of_nhds (fun v _ => by linear_combination Real.sin_sq_add_cos_sq (e + f *
        v)) (by norm_num) ok).const_mul
      (2 * (√((c + d) * (a + b)⁻¹))⁻¹ * ((b * c + -(a * d))⁻¹ * f⁻¹))
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [ok, hC] with v hv hc
    have q0 := hv.Q
    rw [e1 _, e2 _, e3 _, e4]
    simp only [ratioT]
    generalize √(ratioR1 a b c d (Real.sin (e + f * v))) = X
    generalize √(ratioR2 a b c d (Real.sin (e + f * v))) = Y
    generalize Heads.realEllipticF _ _ = Z
    have c1 := hc
    field_simp
  · have ht := ok.self_of_nhds
    have c1 := hC.self_of_nhds
    have q0 := ht.Q
    have p0 := ht.P
    have r0 := Real.sqrt_pos.2 ht.rho
    have r1 := Real.sqrt_pos.2 p0
    have r2 := Real.sqrt_pos.2 q0
    have q1 := Real.sq_sqrt p0.le
    have q2 := Real.sq_sqrt q0.le
    simp only [ratioW]
    generalize Real.sin (e + f * t) = s at *
    generalize Real.cos (e + f * t) = C at *
    generalize √(a + b * s) = X at *
    generalize √(c + d * s) = Y at *
    rw [← q1]
    have d1 : a * d + -(b * c) = -(b * c + -(a * d)) := by ring
    have d2 : d * a + -(c * b) = -(b * c + -(a * d)) := by ring
    generalize b * c + -(a * d) = D at *
    generalize √(_ * _) = Z at *
    field_simp

set_option maxHeartbeats 1000000 in
/-- RUBI 4.1.2.1 #78 for `(b c - a d)/(c + d) < 0 < (b c - a d)/(c - d)`, away from `cos(e + f x) =
0`, over ℝ. -/
theorem rule81_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule81_nondegenerate.heads rule81_nondegenerate .real := by
  refine ⟨ellipticPi_supported_real, fun E hE => ⟨fun env hcs t _ e he => ?_,
    fun env hcs t hF => ?_⟩⟩
  · simp [rule81_nondegenerate, CondF, DefinedF, evalF] at hcs he
    subst he
    simp only [DefinedF, evalF, true_and]
    exact cos_isolated _ (by tauto) t
  have K := PowerCalc.realWith E
  have hvPi : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = Heads.realEllipticPi n φ m :=
    fun n φ m => (ReadsPi.real hE n φ m).1
  have hdPi : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔
    Heads.RealEllipticPiDomain n φ m := fun n φ m => (ReadsPi.real hE n φ m).2
  simp [rule81_nondegenerate, away, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hvPi, hdPi,
    K.pow_two, K.pow_neg_one, Interp.withExt, Interp.real, intValue?_two_real,
    intValue?_neg_one_real] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  casesm* _ ∧ _
  have a0 : a ≠ 0 := by hyp
  have b0 : b ≠ 0 := by hyp
  have d0 : d ≠ 0 := by hyp
  have f0 : f ≠ 0 := by hyp
  have hn : b * c + -(a * d) ≠ 0 := by hyp
  have hC0 : ∀ᶠ v in 𝓝 t, Real.cos (e + f * v) ≠ 0 := by hyp
  have hC : ∀ᶠ v in 𝓝 t, Real.cos (e + f * v) ≠ 0 := hC0
  have hk : ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => Real.sin (e + f * v)) (Real.cos (e + f * v) * f) v ∧
      Real.cos (e + f * v) * f ≠ 0 :=
    hC.mono fun v h => ⟨lin_deriv.sin, mul_ne_zero h f0⟩
  have hP' : ∀ᶠ v in 𝓝 t, 0 ≤ c + d * Real.sin (e + f * v) := by hyp
  have hP : ∀ᶠ v in 𝓝 t, 0 < c + d * Real.sin (e + f * v) := ratio_pos d0 hk hP'
  have hQ' : ∀ᶠ v in 𝓝 t, 0 ≤ a + b * Real.sin (e + f * v) := by hyp
  have hQ : ∀ᶠ v in 𝓝 t, 0 < a + b * Real.sin (e + f * v) := ratio_pos b0 hk hQ'
  have ok : ∀ᶠ v in 𝓝 t, RatioOK c d a b (Real.sin (e + f * v)) := by
    filter_upwards [hP, hQ, hC] with v h1 h2 h3
    refine .of_lt h1 h2 (sin_sq_lt h3) ?_ ?_ ?_
    · assumption
    · have : (b * c + -(a * d)) * (c + d)⁻¹ < 0 := by hyp
      linarith
    · have : 0 < (b * c + -(a * d)) * (c + -d)⁻¹ := by hyp
      linarith
  have e1 : ∀ (s : ℝ), (a * d + -(b * c)) * (1 + -s) * ((a + b * s)⁻¹ * (c + d)⁻¹) = ratioR1 c d a b
      s := fun s => by
    unfold ratioR1; ring
  have e2 : ∀ (s : ℝ), (b * c + -(a * d)) * (1 + s) * ((a + b * s)⁻¹ * (c + -d)⁻¹) = ratioR2 c d a b
      s := fun s => by
    unfold ratioR2; ring
  have e3 : ∀ (s : ℝ), √((a + b) * (c + d)⁻¹) * √(c + d * s) * (√(a + b * s))⁻¹ = ratioW c d a b s
      := fun s => by
    rfl
  have e4 : (a + -b) * (c + d) * ((c + -d)⁻¹ * (a + b)⁻¹) = ratioM c d a b := by
    unfold ratioM
    simp only [mul_inv]; ring
  have eN : ∀ᶠ v in 𝓝 t, 1 - b * (c + d) * ((a + b)⁻¹ * d⁻¹) * ratioW c d a b (Real.sin (e + f * v))
      ^ 2 = (a * d + -(b * c)) / (d * (a + b * Real.sin (e + f * v))) ∧ (a * d + -(b * c)) / (d * (a
      + b * Real.sin (e + f * v))) ≠ 0 := by
    filter_upwards [ok, hC] with v hv hs
    have k0 := hs
    have q0 := hv.Q
    have s0 := hv.ab
    have s1 := hv.cd
    rw [hv.w_sq]
    generalize Real.sin (e + f * v) = s at *
    refine ⟨?_, ?_⟩
    · field_simp
      ring
    · have := hn; have h9 : a * d + -(b * c) ≠ 0 := fun h => hn (by linarith)
      refine div_ne_zero ?_ ?_ <;> positivity
  have h' : ∀ᶠ v in 𝓝 t, 0 < c + d * Real.sin (e + f * v) ∧
      0 < a + b * Real.sin (e + f * v) ∧
      Real.cos (e + f * v) ≠ 0 ∧
      0 < (a * d + -(b * c)) * (1 + -Real.sin (e + f * v)) * ((a + b * Real.sin (e + f * v))⁻¹ * (c
          + d)⁻¹) ∧
      0 < (b * c + -(a * d)) * (1 + Real.sin (e + f * v)) * ((a + b * Real.sin (e + f * v))⁻¹ * (c +
          -d)⁻¹) ∧
      -1 ≤ √((a + b) * (c + d)⁻¹) * √(c + d * Real.sin (e + f * v)) * (√(a + b * Real.sin (e + f *
          v)))⁻¹ ∧
      √((a + b) * (c + d)⁻¹) * √(c + d * Real.sin (e + f * v)) * (√(a + b * Real.sin (e + f * v)))⁻¹
          ≤ 1 ∧
      Heads.RealEllipticPiDomain (b * (c + d) * ((a + b)⁻¹ * d⁻¹)) (Real.arcsin (√((a + b) * (c +
          d)⁻¹) * √(c + d * Real.sin (e + f * v)) * (√(a + b * Real.sin (e + f * v)))⁻¹)) ((a + -b)
          * (c + d) * ((c + -d)⁻¹ * (a + b)⁻¹)) := by
    filter_upwards [ok, hC, eN] with v hv hc hn2
    exact ⟨hv.P,
      hv.Q,
      hc,
      by rw [e1 _]; exact hv.r1,
      by rw [e2 _]; exact hv.r2,
      by rw [e3 _]; exact hv.bound.1,
      by rw [e3 _]; exact hv.bound.2,
      by rw [e3 _, e4]; exact ⟨hv.dom, by rw [hv.sin_sq, hn2.1]; exact hn2.2, fun _ => hv.abs_lt⟩⟩
  have u1 := ok.self_of_nhds.ab
  have u2 := ok.self_of_nhds.ab'
  have u3 := ok.self_of_nhds.cd
  have u4 := ok.self_of_nhds.rho
  refine ⟨by ell_dom h', ?_⟩
  have main := (ratio_Pi (C := fun v => Real.cos (e + f * v)) (ε := 1) hk.self_of_nhds.1
    (by fun_prop) hC.self_of_nhds (fun v _ => by linear_combination Real.sin_sq_add_cos_sq (e + f *
        v)) (by norm_num) ok (n := b * (c + d) * ((a + b)⁻¹ * d⁻¹)) eN.self_of_nhds.1
        eN.self_of_nhds.2).const_mul
      (2 * (√((a + b) * (c + d)⁻¹))⁻¹ * (f⁻¹ * d⁻¹))
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [ok, hC] with v hv hc
    have q0 := hv.Q
    rw [e1 _, e2 _, e3 _, e4]
    simp only [ratioT]
    generalize √(ratioR1 c d a b (Real.sin (e + f * v))) = X
    generalize √(ratioR2 c d a b (Real.sin (e + f * v))) = Y
    generalize Heads.realEllipticPi _ _ _ = Z
    have c1 := hc
    field_simp
  · have ht := ok.self_of_nhds
    have c1 := hC.self_of_nhds
    have q0 := ht.Q
    have p0 := ht.P
    have r0 := Real.sqrt_pos.2 ht.rho
    have r1 := Real.sqrt_pos.2 p0
    have r2 := Real.sqrt_pos.2 q0
    have q1 := Real.sq_sqrt p0.le
    have q2 := Real.sq_sqrt q0.le
    simp only [ratioW]
    generalize Real.sin (e + f * t) = s at *
    generalize Real.cos (e + f * t) = C at *
    generalize √(c + d * s) = X at *
    generalize √(a + b * s) = Y at *
    rw [← q2]
    rw [← q1]
    have d1 : a * d + -(b * c) = -(b * c + -(a * d)) := by ring
    have d2 : d * a + -(c * b) = -(b * c + -(a * d)) := by ring
    rw [d1]
    rw [d2]
    generalize b * c + -(a * d) = D at *
    generalize √(_ * _) = Z at *
    field_simp

set_option maxHeartbeats 1000000 in
/-- RUBI 4.1.2.1 #83 for `a < 0 and d (a - b) < 0`, away from `cos(e + f x) = 0`, over ℝ. -/
theorem rule86_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule86_nondegenerate.heads rule86_nondegenerate .real := by
  refine ⟨ellipticF_supported_real, fun E hE => ⟨fun env hcs t _ e he => ?_,
    fun env hcs t hF => ?_⟩⟩
  · simp [rule86_nondegenerate, CondF, DefinedF, evalF] at hcs he
    subst he
    simp only [DefinedF, evalF, true_and

]
    exact cos_isolated _ (by tauto) t
  have K := PowerCalc.realWith E
  have hvF : ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = Heads.realEllipticF φ m :=
    (ReadsF.real hE).val
  have hdF : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ Heads.RealEllipticDomain φ m :=
    (ReadsF.real hE).dom
  simp [rule86_nondegenerate, away, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hvF, hdF,
    K.pow_two, K.pow_neg_one, Interp.withExt, Interp.real, intValue?_two_real,
    intValue?_neg_one_real] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  casesm* _ ∧ _
  have a0 : a ≠ 0 := by hyp
  have b0 : b ≠ 0 := by hyp
  have d0 : d ≠ 0 := by hyp
  have f0 : f ≠ 0 := by hyp
  have hC0 : ∀ᶠ v in 𝓝 t, Real.cos (e + f * v) ≠ 0 := by hyp
  have hC : ∀ᶠ v in 𝓝 t, Real.cos (e + f * v) ≠ 0 := hC0
  have hk : ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => Real.sin (e + f * v)) (Real.cos (e + f * v) * f) v ∧
      Real.cos (e + f * v) * f ≠ 0 :=
    hC.mono fun v h => ⟨lin_deriv.sin, mul_ne_zero h f0⟩
  have hP' : ∀ᶠ v in 𝓝 t, 0 ≤ a + b * Real.sin (e + f * v) := by hyp
  have hP : ∀ᶠ v in 𝓝 t, 0 < a + b * Real.sin (e + f * v) := ratio_pos b0 hk hP'
  have hQ' : ∀ᶠ v in 𝓝 t, 0 ≤ d * Real.sin (e + f * v) := by hyp
  have hQ : ∀ᶠ v in 𝓝 t, 0 < 0 + d * Real.sin (e + f * v) := ratio_pos d0 hk (by simpa using hQ')
  have ok : ∀ᶠ v in 𝓝 t, RatioOK a b 0 d (Real.sin (e + f * v)) := by
    filter_upwards [hP, hQ, hC] with v h1 h2 h3
    refine .of_lt h1 h2 (sin_sq_lt h3) ?_ ?_ ?_
    · have : 0 < (a + b) * d⁻¹ := by hyp
      have := inv_pos.2 this
      rw [mul_inv, inv_inv] at this
      linarith
    · have h4 : 0 < (a + b) * d⁻¹ := by hyp
      have h5 : a < 0 := by hyp
      have h6 : a + b ≠ 0 := fun h => by rw [h] at h4; simp at h4
      rw [show (b * 0 + -(a * d)) * (a + b)⁻¹ = -a * ((a + b) * d⁻¹)⁻¹ by
        field_simp; ring]
      exact mul_pos (neg_pos.2 h5) (inv_pos.2 h4)
    · have h4 : d * (a + -b) < 0 := by hyp
      have h5 : a < 0 := by hyp
      have h6 : a + -b ≠ 0 := fun h => by rw [h] at h4; simp at h4
      rw [show (b * 0 + -(a * d)) * (a + -b)⁻¹ = -(-a * -(d * (a + -b))) * ((a + -b)⁻¹) ^ 2 by
        field_simp; ring]
      have := mul_pos (mul_pos (neg_pos.2 h5) (neg_pos.2 h4)) (pow_pos (abs_pos.2 (inv_ne_zero h6))
          2)
      rw [sq_abs] at this
      linarith
  have t0 := ok.self_of_nhds.ab
  have t1 := ok.self_of_nhds.ab'
  have z0 : 0 < (a + b) * d⁻¹ := by hyp
  have e1 : ∀ (u : ℝ) (hu : Real.sin u ≠ 0), a * (1 + -Fn.csc u) * (a + b)⁻¹ = ratioR1 a b 0 d
      (Real.sin u) := fun u hu => by
    unfold ratioR1 Fn.csc; field_simp; ring
  have e2 : ∀ (u : ℝ) (hu : Real.sin u ≠ 0), a * (1 + Fn.csc u) * (a + -b)⁻¹ = ratioR2 a b 0 d
      (Real.sin u) := fun u hu => by
    unfold ratioR2 Fn.csc; field_simp; ring
  have ez : √((0 + d) * (a + b)⁻¹) = (√((a + b) * d⁻¹))⁻¹ := by
    rw [← Real.sqrt_inv]; congr 1; field_simp; ring
  have e3 : ∀ (u : ℝ) (hu : Real.sin u ≠ 0), √(a + b * Real.sin u) * (√(d * Real.sin u))⁻¹ * (√((a +
      b) * d⁻¹))⁻¹ = ratioW a b 0 d (Real.sin u) := fun u hu => by
    rw [ratioW, ez, zero_add]; ring
  have e4 : (-b + -a) * (a + -b)⁻¹ = ratioM a b 0 d := by
    unfold ratioM
    simp only [zero_add]; field_simp; ring
  have hS0 : ∀ᶠ v in 𝓝 t, Real.sin (e + f * v) ≠ 0 := hQ.mono fun v hv h => by
    rw [h] at hv; simp at hv
  have h' : ∀ᶠ v in 𝓝 t, 0 < a + b * Real.sin (e + f * v) ∧
      0 < d * Real.sin (e + f * v) ∧
      Real.cos (e + f * v) ≠ 0 ∧
      0 < a * (1 + -Fn.csc (e + f * v)) * (a + b)⁻¹ ∧
      0 < a * (1 + Fn.csc (e + f * v)) * (a + -b)⁻¹ ∧
      -1 ≤ √(a + b * Real.sin (e + f * v)) * (√(d * Real.sin (e + f * v)))⁻¹ * (√((a + b) * d⁻¹))⁻¹
          ∧
      √(a + b * Real.sin (e + f * v)) * (√(d * Real.sin (e + f * v)))⁻¹ * (√((a + b) * d⁻¹))⁻¹ ≤ 1 ∧
      Heads.RealEllipticDomain (Real.arcsin (√(a + b * Real.sin (e + f * v)) * (√(d * Real.sin (e +
          f * v)))⁻¹ * (√((a + b) * d⁻¹))⁻¹)) ((-b + -a) * (a + -b)⁻¹) ∧
      Real.sin (e + f * v) ≠ 0 := by
    filter_upwards [ok, hC, hS0] with v hv hc hs
    exact ⟨hv.P,
      by simpa using hv.Q,
      hc,
      by rw [e1 _ hs]; exact hv.r1,
      by rw [e2 _ hs]; exact hv.r2,
      by rw [e3 _ hs]; exact hv.bound.1,
      by rw [e3 _ hs]; exact hv.bound.2,
      by rw [e3 _ hs, e4]; exact hv.dom,
      hs⟩
  have u1 := ok.self_of_nhds.ab
  have u2 := ok.self_of_nhds.ab'
  have u4 := ok.self_of_nhds.rho
  refine ⟨by ell_dom h', ?_⟩
  have main := (ratio_F (C := fun v => Real.cos (e + f * v)) (ε := 1) hk.self_of_nhds.1
    (by fun_prop) hC.self_of_nhds (fun v _ => by linear_combination Real.sin_sq_add_cos_sq (e + f *
        v)) (by norm_num) ok).const_mul
      (-(2 * √((a + b) * d⁻¹) * (f⁻¹ * a⁻¹ * d⁻¹)))
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [ok, hC, hS0] with v hv hc hs
    have q0 := hv.Q
    rw [e1 _ hs, e2 _ hs, e3 _ hs, e4]
    simp only [ratioT, Real.tan_eq_sin_div_cos, zero_add]
    generalize √(ratioR1 a b 0 d (Real.sin (e + f * v))) = X
    generalize √(ratioR2 a b 0 d (Real.sin (e + f * v))) = Y
    generalize Heads.realEllipticF _ _ = Z
    have c1 := hc
    field_simp
  · have ht := ok.self_of_nhds
    have c1 := hC.self_of_nhds
    have s0 := hS0.self_of_nhds
    have q0 := ht.Q
    have p0 := ht.P
    have r0 := Real.sqrt_pos.2 ht.rho
    have r1 := Real.sqrt_pos.2 p0
    have r2 := Real.sqrt_pos.2 q0
    have q1 := Real.sq_sqrt p0.le
    have q2 := Real.sq_sqrt q0.le
    simp only [ratioW, ez]
    rw [ez] at r0
    simp only [zero_add] at *
    generalize Real.sin (e + f * t) = s at *
    generalize Real.cos (e + f * t) = C at *
    generalize √(a + b * s) = X at *
    generalize √(d * s) = Y at *
    obtain rfl : s = Y ^ 2 / d := by rw [q2]; field_simp
    rw [← q1]
    generalize √(_ * _) = Z at *
    have zz : Z ≠ 0 := (inv_pos.1 r0).ne'
    field_simp
    ring

set_option maxHeartbeats 1000000 in
/-- RUBI 4.1.2.1 #76 for `c < 0 and b (c - d) < 0`, away from `cos(e + f x) = 0`, over ℝ. -/
theorem rule77_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule77_nondegenerate.heads rule77_nondegenerate .real := by
  refine ⟨ellipticPi_supported_real, fun E hE => ⟨fun env hcs t _ e he => ?_,
    fun env hcs t hF => ?_⟩⟩
  · simp [rule77_nondegenerate, CondF, DefinedF, evalF] at hcs he
    subst he
    simp only [DefinedF, evalF, true_and

]
    exact cos_isolated _ (by tauto) t
  have K := PowerCalc.realWith E
  have hvPi : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = Heads.realEllipticPi n φ m :=
    fun n φ m => (ReadsPi.real hE n φ m).1
  have hdPi : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔
    Heads.RealEllipticPiDomain n φ m := fun n φ m => (ReadsPi.real hE n φ m).2
  simp [rule77_nondegenerate, away, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hvPi, hdPi,
    K.pow_two, K.pow_neg_one, Interp.withExt, Interp.real, intValue?_two_real,
    intValue?_neg_one_real] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  casesm* _ ∧ _
  have b0 : b ≠ 0 := by hyp
  have d0 : d ≠ 0 := by hyp
  have f0 : f ≠ 0 := by hyp
  have hC0 : ∀ᶠ v in 𝓝 t, Real.cos (e + f * v) ≠ 0 := by hyp
  have hC : ∀ᶠ v in 𝓝 t, Real.cos (e + f * v) ≠ 0 := hC0
  have hk : ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => Real.sin (e + f * v)) (Real.cos (e + f * v) * f) v ∧
      Real.cos (e + f * v) * f ≠ 0 :=
    hC.mono fun v h => ⟨lin_deriv.sin, mul_ne_zero h f0⟩
  have hP' : ∀ᶠ v in 𝓝 t, 0 ≤ c + d * Real.sin (e + f * v) := by hyp
  have hP : ∀ᶠ v in 𝓝 t, 0 < c + d * Real.sin (e + f * v) := ratio_pos d0 hk hP'
  have hQ' : ∀ᶠ v in 𝓝 t, 0 ≤ b * Real.sin (e + f * v) := by hyp
  have hQ : ∀ᶠ v in 𝓝 t, 0 < 0 + b * Real.sin (e + f * v) := ratio_pos b0 hk (by simpa using hQ')
  have ok : ∀ᶠ v in 𝓝 t, RatioOK c d 0 b (Real.sin (e + f * v)) := by
    filter_upwards [hP, hQ, hC] with v h1 h2 h3
    refine .of_lt h1 h2 (sin_sq_lt h3) ?_ ?_ ?_
    · have : 0 < (c + d) * b⁻¹ := by hyp
      have := inv_pos.2 this
      rw [mul_inv, inv_inv] at this
      linarith
    · have h4 : 0 < (c + d) * b⁻¹ := by hyp
      have h5 : c < 0 := by hyp
      have h6 : c + d ≠ 0 := fun h => by rw [h] at h4; simp at h4
      rw [show (d * 0 + -(c * b)) * (c + d)⁻¹ = -c * ((c + d) * b⁻¹)⁻¹ by
        field_simp; ring]
      exact mul_pos (neg_pos.2 h5) (inv_pos.2 h4)
    · have h4 : b * (c + -d) < 0 := by hyp
      have h5 : c < 0 := by hyp
      have h6 : c + -d ≠ 0 := fun h => by rw [h] at h4; simp at h4
      rw [show (d * 0 + -(c * b)) * (c + -d)⁻¹ = -(-c * -(b * (c + -d))) * ((c + -d)⁻¹) ^ 2 by
        field_simp; ring]
      have := mul_pos (mul_pos (neg_pos.2 h5) (neg_pos.2 h4)) (pow_pos (abs_pos.2 (inv_ne_zero h6))
          2)
      rw [sq_abs] at this
      linarith
  have t0 := ok.self_of_nhds.ab
  have t1 := ok.self_of_nhds.ab'
  have z0 : 0 < (c + d) * b⁻¹ := by hyp
  have e1 : ∀ (u : ℝ) (hu : Real.sin u ≠ 0), c * (1 + -Fn.csc u) * (c + d)⁻¹ = ratioR1 c d 0 b
      (Real.sin u) := fun u hu => by
    unfold ratioR1 Fn.csc; field_simp; ring
  have e2 : ∀ (u : ℝ) (hu : Real.sin u ≠ 0), c * (1 + Fn.csc u) * (c + -d)⁻¹ = ratioR2 c d 0 b
      (Real.sin u) := fun u hu => by
    unfold ratioR2 Fn.csc; field_simp; ring
  have ez : √((0 + b) * (c + d)⁻¹) = (√((c + d) * b⁻¹))⁻¹ := by
    rw [← Real.sqrt_inv]; congr 1; field_simp; ring
  have e3 : ∀ (u : ℝ) (hu : Real.sin u ≠ 0), √(c + d * Real.sin u) * (√(b * Real.sin u))⁻¹ * (√((c +
      d) * b⁻¹))⁻¹ = ratioW c d 0 b (Real.sin u) := fun u hu => by
    rw [ratioW, ez, zero_add]; ring
  have e4 : (-d + -c) * (c + -d)⁻¹ = ratioM c d 0 b := by
    unfold ratioM
    simp only [zero_add]; field_simp; ring
  have hS0 : ∀ᶠ v in 𝓝 t, Real.sin (e + f * v) ≠ 0 := hQ.mono fun v hv h => by
    rw [h] at hv; simp at hv
  have eN : ∀ᶠ v in 𝓝 t, 1 - (c + d) * d⁻¹ * ratioW c d 0 b (Real.sin (e + f * v)) ^ 2 = -c / (d *
      Real.sin (e + f * v)) ∧ -c / (d * Real.sin (e + f * v)) ≠ 0 := by
    filter_upwards [ok, hS0] with v hv hs
    have k0 := hs
    have q0 := hv.Q
    have s0 := hv.ab
    have s1 := hv.cd
    rw [hv.w_sq]
    rw [zero_add] at q0
    generalize Real.sin (e + f * v) = s at *
    refine ⟨?_, ?_⟩
    · simp only [zero_add]
      field_simp
      ring
    · refine div_ne_zero ?_ ?_ <;> first | positivity | exact neg_ne_zero.2 ‹_›
  have h' : ∀ᶠ v in 𝓝 t, 0 < c + d * Real.sin (e + f * v) ∧
      0 < b * Real.sin (e + f * v) ∧
      Real.cos (e + f * v) ≠ 0 ∧
      0 < c * (1 + -Fn.csc (e + f * v)) * (c + d)⁻¹ ∧
      0 < c * (1 + Fn.csc (e + f * v)) * (c + -d)⁻¹ ∧
      -1 ≤ √(c + d * Real.sin (e + f * v)) * (√(b * Real.sin (e + f * v)))⁻¹ * (√((c + d) * b⁻¹))⁻¹
          ∧
      √(c + d * Real.sin (e + f * v)) * (√(b * Real.sin (e + f * v)))⁻¹ * (√((c + d) * b⁻¹))⁻¹ ≤ 1 ∧
      Heads.RealEllipticPiDomain ((c + d) * d⁻¹) (Real.arcsin (√(c + d * Real.sin (e + f * v)) *
          (√(b * Real.sin (e + f * v)))⁻¹ * (√((c + d) * b⁻¹))⁻¹)) ((-d + -c) * (c + -d)⁻¹) ∧
      Real.sin (e + f * v) ≠ 0 := by
    filter_upwards [ok, hC, hS0, eN] with v hv hc hs hn2
    exact ⟨hv.P,
      by simpa using hv.Q,
      hc,
      by rw [e1 _ hs]; exact hv.r1,
      by rw [e2 _ hs]; exact hv.r2,
      by rw [e3 _ hs]; exact hv.bound.1,
      by rw [e3 _ hs]; exact hv.bound.2,
      by rw [e3 _ hs, e4]; exact ⟨hv.dom, by rw [hv.sin_sq, hn2.1]; exact hn2.2, fun _ =>
          hv.abs_lt⟩,
      hs⟩
  have u1 := ok.self_of_nhds.ab
  have u2 := ok.self_of_nhds.ab'
  have u4 := ok.self_of_nhds.rho
  refine ⟨by ell_dom h', ?_⟩
  have main := (ratio_Pi (C := fun v => Real.cos (e + f * v)) (ε := 1) hk.self_of_nhds.1
    (by fun_prop) hC.self_of_nhds (fun v _ => by linear_combination Real.sin_sq_add_cos_sq (e + f *
        v)) (by norm_num) ok (n := (c + d) * d⁻¹) eN.self_of_nhds.1 eN.self_of_nhds.2).const_mul
      (2 * √((c + d) * b⁻¹) * (f⁻¹ * d⁻¹))
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [ok, hC, hS0] with v hv hc hs
    have q0 := hv.Q
    rw [e1 _ hs, e2 _ hs, e3 _ hs, e4]
    simp only [ratioT, Real.tan_eq_sin_div_cos, zero_add]
    generalize √(ratioR1 c d 0 b (Real.sin (e + f * v))) = X
    generalize √(ratioR2 c d 0 b (Real.sin (e + f * v))) = Y
    generalize Heads.realEllipticPi _ _ _ = Z
    have c1 := hc
    field_simp
  · have ht := ok.self_of_nhds
    have c1 := hC.self_of_nhds
    have s0 := hS0.self_of_nhds
    have q0 := ht.Q
    have p0 := ht.P
    have r0 := Real.sqrt_pos.2 ht.rho
    have r1 := Real.sqrt_pos.2 p0
    have r2 := Real.sqrt_pos.2 q0
    have q1 := Real.sq_sqrt p0.le
    have q2 := Real.sq_sqrt q0.le
    simp only [ratioW, ez]
    rw [ez] at r0
    simp only [zero_add] at *
    generalize Real.sin (e + f * t) = s at *
    generalize Real.cos (e + f * t) = C at *
    generalize √(c + d * s) = X at *
    generalize √(b * s) = Y at *
    obtain rfl : s = Y ^ 2 / b := by rw [q2]; field_simp
    rw [← q1]
    generalize √(_ * _) = Z at *
    have zz : Z ≠ 0 := (inv_pos.1 r0).ne'
    field_simp
    ring

end

end OSR.Rubi.S4_1_2_1
