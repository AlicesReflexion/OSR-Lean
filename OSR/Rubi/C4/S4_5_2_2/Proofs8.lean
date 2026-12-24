module

public import OSR.Rubi.C4.S4_5_2_2.Stated3
public import OSR.Rubi.C4.S4_5_2_2.Stated4
public import OSR.Toolkit.EllipticRatio
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.EllipticPi

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.2.2: proofs (core v2 layout, docs/core-v2.md)

Results in elliptic integrals over ℝ whose amplitude is the inverse sine of the square root of a
quotient, away from the points where the result divides by zero (`OSR/Toolkit/EllipticRatio.lean`).
-/

namespace OSR.Rubi.S4_5_2_2

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

set_option maxHeartbeats 1000000 in
/-- RUBI 4.5.2.2 #33 for `c > |d| and b > |a|`, away from `cos(e + f x) = 0`, over ℝ. -/
theorem rule33_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule33_nondegenerate.heads rule33_nondegenerate .real := by
  refine ⟨ellipticPi_supported_real, fun E hE => ⟨fun env hcs t _ e he => ?_,
    fun env hcs t hF => ?_⟩⟩
  · simp [rule33_nondegenerate, CondF, DefinedF, evalF] at hcs he
    subst he
    simp only [DefinedF, evalF, true_and]
    exact cos_isolated _ (by tauto) t
  have K := PowerCalc.realWith E
  have hvPi : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = Heads.realEllipticPi n φ m :=
    fun n φ m => (ReadsPi.real hE n φ m).1
  have hdPi : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔
    Heads.RealEllipticPiDomain n φ m := fun n φ m => (ReadsPi.real hE n φ m).2
  simp [rule33_nondegenerate, away, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hvPi, hdPi,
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
  have hS0 : ∀ᶠ v in 𝓝 t, Real.sin (e + f * v) ≠ 0 := by hyp
  have hC : ∀ᶠ v in 𝓝 t, Real.cot (e + f * v) ≠ 0 := by
    filter_upwards [hS0, hC0] with v h1 h2 using cot_ne h1 h2
  have hk : ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => Fn.csc (e + f * v)) (-(Fn.csc (e + f * v) * Real.cot
      (e + f * v) * f)) v ∧
      -(Fn.csc (e + f * v) * Real.cot (e + f * v) * f) ≠ 0 := by
    filter_upwards [hS0, hC] with v h1 h2
    exact ⟨csc_deriv h1, neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (csc_ne h1) h2) f0)⟩
  have hP' : ∀ᶠ v in 𝓝 t, 0 ≤ c + d * Fn.csc (e + f * v) := by hyp
  have hP : ∀ᶠ v in 𝓝 t, 0 < c + d * Fn.csc (e + f * v) := ratio_pos d0 hk hP'
  have hQ' : ∀ᶠ v in 𝓝 t, 0 ≤ a + b * Fn.csc (e + f * v) := by hyp
  have hQ : ∀ᶠ v in 𝓝 t, 0 < a + b * Fn.csc (e + f * v) := ratio_pos b0 hk hQ'
  have ok : ∀ᶠ v in 𝓝 t, RatioOK c d a b (Fn.csc (e + f * v)) := by
    filter_upwards [hP, hQ, hC] with v h1 h2 h3
    exact .of_gt h1 h2 (csc_sq_gt h3) (by hyp) (by hyp) (by hyp) (by hyp)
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
  have eN : ∀ᶠ v in 𝓝 t, 1 - b * (c + d) * ((a + b)⁻¹ * d⁻¹) * ratioW c d a b (Fn.csc (e + f * v)) ^
      2 = (a * d + -(b * c)) / (d * (a + b * Fn.csc (e + f * v))) ∧ (a * d + -(b * c)) / (d * (a + b
      * Fn.csc (e + f * v))) ≠ 0 := by
    filter_upwards [ok, hS0] with v hv hs
    have k0 := csc_ne hs
    have q0 := hv.Q
    have s0 := hv.ab
    have s1 := hv.cd
    rw [hv.w_sq]
    generalize Fn.csc (e + f * v) = s at *
    refine ⟨?_, ?_⟩
    · field_simp
      ring
    · have := hn; have h9 : a * d + -(b * c) ≠ 0 := fun h => hn (by linarith)
      refine div_ne_zero ?_ ?_ <;> positivity
  have h' : ∀ᶠ v in 𝓝 t, 0 < c + d * Fn.csc (e + f * v) ∧
      0 < a + b * Fn.csc (e + f * v) ∧
      Real.cot (e + f * v) ≠ 0 ∧
      0 < (a * d + -(b * c)) * (1 + -Fn.csc (e + f * v)) * ((a + b * Fn.csc (e + f * v))⁻¹ * (c +
          d)⁻¹) ∧
      0 < (b * c + -(a * d)) * (1 + Fn.csc (e + f * v)) * ((a + b * Fn.csc (e + f * v))⁻¹ * (c +
          -d)⁻¹) ∧
      -1 ≤ √((a + b) * (c + d)⁻¹) * √(c + d * Fn.csc (e + f * v)) * (√(a + b * Fn.csc (e + f *
          v)))⁻¹ ∧
      √((a + b) * (c + d)⁻¹) * √(c + d * Fn.csc (e + f * v)) * (√(a + b * Fn.csc (e + f * v)))⁻¹ ≤ 1
          ∧
      Heads.RealEllipticPiDomain (b * (c + d) * ((a + b)⁻¹ * d⁻¹)) (Real.arcsin (√((a + b) * (c +
          d)⁻¹) * √(c + d * Fn.csc (e + f * v)) * (√(a + b * Fn.csc (e + f * v)))⁻¹)) ((a + -b) * (c
          + d) * ((c + -d)⁻¹ * (a + b)⁻¹)) ∧
      Real.sin (e + f * v) ≠ 0 := by
    filter_upwards [ok, hC, hS0, eN] with v hv hc hs hn2
    exact ⟨hv.P,
      hv.Q,
      hc,
      by rw [e1 _]; exact hv.r1,
      by rw [e2 _]; exact hv.r2,
      by rw [e3 _]; exact hv.bound.1,
      by rw [e3 _]; exact hv.bound.2,
      by rw [e3 _, e4]; exact ⟨hv.dom, by rw [hv.sin_sq, hn2.1]; exact hn2.2, fun _ => hv.abs_lt⟩,
      hs⟩
  have u1 := ok.self_of_nhds.ab
  have u2 := ok.self_of_nhds.ab'
  have u3 := ok.self_of_nhds.cd
  have u4 := ok.self_of_nhds.rho
  refine ⟨by ell_dom h', ?_⟩
  have main := (ratio_Pi (C := fun v => Real.cot (e + f * v)) (ε := (-1)) hk.self_of_nhds.1
    (cot_cont hS0.self_of_nhds) hC.self_of_nhds (fun v h => cot_csc h) (by norm_num) ok (n := b * (c
        + d) * ((a + b)⁻¹ * d⁻¹)) eN.self_of_nhds.1 eN.self_of_nhds.2).const_mul
      (-(2 * (√((a + b) * (c + d)⁻¹))⁻¹ * (f⁻¹ * d⁻¹)))
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [ok, hC, hS0] with v hv hc hs
    have q0 := hv.Q
    rw [e1 _, e2 _, e3 _, e4]
    simp only [ratioT, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin]
    generalize √(ratioR1 c d a b (Fn.csc (e + f * v))) = X
    generalize √(ratioR2 c d a b (Fn.csc (e + f * v))) = Y
    generalize Heads.realEllipticPi _ _ _ = Z
    have c1 := (cos_of_cot hc).2
    field_simp
  · have ht := ok.self_of_nhds
    have c1 := hC.self_of_nhds
    have s0 := hS0.self_of_nhds
    have k0 := csc_ne s0
    have q0 := ht.Q
    have p0 := ht.P
    have r0 := Real.sqrt_pos.2 ht.rho
    have r1 := Real.sqrt_pos.2 p0
    have r2 := Real.sqrt_pos.2 q0
    have q1 := Real.sq_sqrt p0.le
    have q2 := Real.sq_sqrt q0.le
    simp only [ratioW]
    generalize Fn.csc (e + f * t) = s at *
    generalize Real.cot (e + f * t) = C at *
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
/-- RUBI 4.5.2.2 #35 for `a > |b| and d > |c|`, away from `cos(e + f x) = 0`, over ℝ. -/
theorem rule35_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule35_nondegenerate.heads rule35_nondegenerate .real := by
  refine ⟨ellipticF_supported_real, fun E hE => ⟨fun env hcs t _ e he => ?_,
    fun env hcs t hF => ?_⟩⟩
  · simp [rule35_nondegenerate, CondF, DefinedF, evalF] at hcs he
    subst he
    simp only [DefinedF, evalF, true_and]
    exact cos_isolated _ (by tauto) t
  have K := PowerCalc.realWith E
  have hvF : ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = Heads.realEllipticF φ m :=
    (ReadsF.real hE).val
  have hdF : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ Heads.RealEllipticDomain φ m :=
    (ReadsF.real hE).dom
  simp [rule35_nondegenerate, away, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hvF, hdF,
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
  have hS0 : ∀ᶠ v in 𝓝 t, Real.sin (e + f * v) ≠ 0 := by hyp
  have hC : ∀ᶠ v in 𝓝 t, Real.cot (e + f * v) ≠ 0 := by
    filter_upwards [hS0, hC0] with v h1 h2 using cot_ne h1 h2
  have hk : ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => Fn.csc (e + f * v)) (-(Fn.csc (e + f * v) * Real.cot
      (e + f * v) * f)) v ∧
      -(Fn.csc (e + f * v) * Real.cot (e + f * v) * f) ≠ 0 := by
    filter_upwards [hS0, hC] with v h1 h2
    exact ⟨csc_deriv h1, neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (csc_ne h1) h2) f0)⟩
  have hP' : ∀ᶠ v in 𝓝 t, 0 ≤ a + b * Fn.csc (e + f * v) := by hyp
  have hP : ∀ᶠ v in 𝓝 t, 0 < a + b * Fn.csc (e + f * v) := ratio_pos b0 hk hP'
  have hQ' : ∀ᶠ v in 𝓝 t, 0 ≤ c + d * Fn.csc (e + f * v) := by hyp
  have hQ : ∀ᶠ v in 𝓝 t, 0 < c + d * Fn.csc (e + f * v) := ratio_pos d0 hk hQ'
  have ok : ∀ᶠ v in 𝓝 t, RatioOK a b c d (Fn.csc (e + f * v)) := by
    filter_upwards [hP, hQ, hC] with v h1 h2 h3
    exact .of_gt h1 h2 (csc_sq_gt h3) (by hyp) (by hyp) (by hyp) (by hyp)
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
  have h' : ∀ᶠ v in 𝓝 t, 0 < a + b * Fn.csc (e + f * v) ∧
      0 < c + d * Fn.csc (e + f * v) ∧
      Real.cot (e + f * v) ≠ 0 ∧
      0 < (b * c + -(a * d)) * (1 + -Fn.csc (e + f * v)) * ((c + d * Fn.csc (e + f * v))⁻¹ * (a +
          b)⁻¹) ∧
      0 < (a * d + -(b * c)) * (1 + Fn.csc (e + f * v)) * ((c + d * Fn.csc (e + f * v))⁻¹ * (a +
          -b)⁻¹) ∧
      -1 ≤ √((c + d) * (a + b)⁻¹) * √(a + b * Fn.csc (e + f * v)) * (√(c + d * Fn.csc (e + f *
          v)))⁻¹ ∧
      √((c + d) * (a + b)⁻¹) * √(a + b * Fn.csc (e + f * v)) * (√(c + d * Fn.csc (e + f * v)))⁻¹ ≤ 1
          ∧
      Heads.RealEllipticDomain (Real.arcsin (√((c + d) * (a + b)⁻¹) * √(a + b * Fn.csc (e + f * v))
          * (√(c + d * Fn.csc (e + f * v)))⁻¹)) ((a + b) * (c + -d) * ((c + d)⁻¹ * (a + -b)⁻¹)) ∧
      Real.sin (e + f * v) ≠ 0 := by
    filter_upwards [ok, hC, hS0] with v hv hc hs
    exact ⟨hv.P,
      hv.Q,
      hc,
      by rw [e1 _]; exact hv.r1,
      by rw [e2 _]; exact hv.r2,
      by rw [e3 _]; exact hv.bound.1,
      by rw [e3 _]; exact hv.bound.2,
      by rw [e3 _, e4]; exact hv.dom,
      hs⟩
  have u1 := ok.self_of_nhds.ab
  have u2 := ok.self_of_nhds.ab'
  have u3 := ok.self_of_nhds.cd
  have u4 := ok.self_of_nhds.rho
  refine ⟨by ell_dom h', ?_⟩
  have main := (ratio_F (C := fun v => Real.cot (e + f * v)) (ε := (-1)) hk.self_of_nhds.1
    (cot_cont hS0.self_of_nhds) hC.self_of_nhds (fun v h => cot_csc h) (by norm_num) ok).const_mul
      (-(2 * (√((c + d) * (a + b)⁻¹))⁻¹ * ((b * c + -(a * d))⁻¹ * f⁻¹)))
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [ok, hC, hS0] with v hv hc hs
    have q0 := hv.Q
    rw [e1 _, e2 _, e3 _, e4]
    simp only [ratioT, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin]
    generalize √(ratioR1 a b c d (Fn.csc (e + f * v))) = X
    generalize √(ratioR2 a b c d (Fn.csc (e + f * v))) = Y
    generalize Heads.realEllipticF _ _ = Z
    have c1 := (cos_of_cot hc).2
    field_simp
  · have ht := ok.self_of_nhds
    have c1 := hC.self_of_nhds
    have s0 := hS0.self_of_nhds
    have k0 := csc_ne s0
    have q0 := ht.Q
    have p0 := ht.P
    have r0 := Real.sqrt_pos.2 ht.rho
    have r1 := Real.sqrt_pos.2 p0
    have r2 := Real.sqrt_pos.2 q0
    have q1 := Real.sq_sqrt p0.le
    have q2 := Real.sq_sqrt q0.le
    simp only [ratioW]
    generalize Fn.csc (e + f * t) = s at *
    generalize Real.cot (e + f * t) = C at *
    generalize √(a + b * s) = X at *
    generalize √(c + d * s) = Y at *
    rw [← q1]
    have d1 : a * d + -(b * c) = -(b * c + -(a * d)) := by ring
    have d2 : d * a + -(c * b) = -(b * c + -(a * d)) := by ring
    generalize b * c + -(a * d) = D at *
    generalize √(_ * _) = Z at *
    field_simp

set_option maxHeartbeats 1000000 in
/-- RUBI 4.5.2.2 #46 for `a > |b| and d > |c|`, away from `cos(e + f x) = 0`, over ℝ. -/
theorem rule46_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule46_nondegenerate.heads rule46_nondegenerate .real := by
  refine ⟨ellipticE_supported_real, fun E hE => ⟨fun env hcs t _ e he => ?_,
    fun env hcs t hF => ?_⟩⟩
  · simp [rule46_nondegenerate, CondF, DefinedF, evalF] at hcs he
    subst he
    simp only [DefinedF, evalF, true_and]
    exact cos_isolated _ (by tauto) t
  have K := PowerCalc.realWith E
  have hvE : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = Heads.realEllipticE φ m :=
    (ReadsE.real hE).val
  have hdE : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m :=
    (ReadsE.real hE).dom
  simp [rule46_nondegenerate, away, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hvE, hdE,
    K.pow_two, K.pow_neg_one, Interp.withExt, Interp.real, intValue?_two_real,
    intValue?_neg_one_real] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e, env "f" = f at *
  casesm* _ ∧ _
  have a0 : a ≠ 0 := by hyp
  have b0 : b ≠ 0 := by hyp
  have c0 : c ≠ 0 := by hyp
  have d0 : d ≠ 0 := by hyp
  have f0 : f ≠ 0 := by hyp
  have hn : b * c + -(a * d) ≠ 0 := by hyp
  have hC0 : ∀ᶠ v in 𝓝 t, Real.cos (e + f * v) ≠ 0 := by hyp
  have hS0 : ∀ᶠ v in 𝓝 t, Real.sin (e + f * v) ≠ 0 := by hyp
  have hC : ∀ᶠ v in 𝓝 t, Real.cot (e + f * v) ≠ 0 := by
    filter_upwards [hS0, hC0] with v h1 h2 using cot_ne h1 h2
  have hk : ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => Fn.csc (e + f * v)) (-(Fn.csc (e + f * v) * Real.cot
      (e + f * v) * f)) v ∧
      -(Fn.csc (e + f * v) * Real.cot (e + f * v) * f) ≠ 0 := by
    filter_upwards [hS0, hC] with v h1 h2
    exact ⟨csc_deriv h1, neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (csc_ne h1) h2) f0)⟩
  have hP' : ∀ᶠ v in 𝓝 t, 0 ≤ a + b * Fn.csc (e + f * v) := by hyp
  have hP : ∀ᶠ v in 𝓝 t, 0 < a + b * Fn.csc (e + f * v) := ratio_pos b0 hk hP'
  have hQ' : ∀ᶠ v in 𝓝 t, 0 ≤ c + d * Fn.csc (e + f * v) := by
    have : ∀ᶠ v in 𝓝 t, (∃ n, intValue? (3 * 2⁻¹ : ℝ) = some n ∧ (n < 0 → ¬c + d * Fn.csc (e + f *
        v) = 0)) ∨
        (PowerExt.realWith E).powDefined (c + d * Fn.csc (e + f * v)) (3 * 2⁻¹) := by hyp
    exact this.mono fun v hv => pow_three_halves_defined hv
  have hQ : ∀ᶠ v in 𝓝 t, 0 < c + d * Fn.csc (e + f * v) := ratio_pos d0 hk hQ'
  have ok : ∀ᶠ v in 𝓝 t, RatioOK a b c d (Fn.csc (e + f * v)) := by
    filter_upwards [hP, hQ, hC] with v h1 h2 h3
    exact .of_gt h1 h2 (csc_sq_gt h3) (by hyp) (by hyp) (by hyp) (by hyp)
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
  have h' : ∀ᶠ v in 𝓝 t, 0 < a + b * Fn.csc (e + f * v) ∧
      0 < c + d * Fn.csc (e + f * v) ∧
      Real.cot (e + f * v) ≠ 0 ∧
      0 < (b * c + -(a * d)) * (1 + -Fn.csc (e + f * v)) * ((c + d * Fn.csc (e + f * v))⁻¹ * (a +
          b)⁻¹) ∧
      0 < (a * d + -(b * c)) * (1 + Fn.csc (e + f * v)) * ((c + d * Fn.csc (e + f * v))⁻¹ * (a +
          -b)⁻¹) ∧
      -1 ≤ √((c + d) * (a + b)⁻¹) * √(a + b * Fn.csc (e + f * v)) * (√(c + d * Fn.csc (e + f *
          v)))⁻¹ ∧
      √((c + d) * (a + b)⁻¹) * √(a + b * Fn.csc (e + f * v)) * (√(c + d * Fn.csc (e + f * v)))⁻¹ ≤ 1
          ∧
      Heads.RealEllipticEDomain (Real.arcsin (√((c + d) * (a + b)⁻¹) * √(a + b * Fn.csc (e + f * v))
          * (√(c + d * Fn.csc (e + f * v)))⁻¹)) ((a + b) * (c + -d) * ((c + d)⁻¹ * (a + -b)⁻¹)) ∧
      Real.sin (e + f * v) ≠ 0 := by
    filter_upwards [ok, hC, hS0] with v hv hc hs
    exact ⟨hv.P,
      hv.Q,
      hc,
      by rw [e1 _]; exact hv.r1,
      by rw [e2 _]; exact hv.r2,
      by rw [e3 _]; exact hv.bound.1,
      by rw [e3 _]; exact hv.bound.2,
      by rw [e3 _, e4]; exact hv.edom,
      hs⟩
  have u1 := ok.self_of_nhds.ab
  have u2 := ok.self_of_nhds.ab'
  have u3 := ok.self_of_nhds.cd
  have u4 := ok.self_of_nhds.rho
  refine ⟨by ell_dom h', ?_⟩
  have main := (ratio_E (C := fun v => Real.cot (e + f * v)) (ε := (-1)) hk.self_of_nhds.1
    (cot_cont hS0.self_of_nhds) hC.self_of_nhds (fun v h => cot_csc h) (by norm_num) ok).const_mul
      (2 * A * (a + -b) * (√((c + d) * (a + b)⁻¹))⁻¹ * (((b * c + -(a * d)) ^ 2)⁻¹ * f⁻¹))
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [ok, hC, hS0] with v hv hc hs
    have q0 := hv.Q
    rw [e1 _, e2 _, e3 _, e4]
    have h1 := hv.one_add hn
    have h2 : ∀ x y z w g : ℝ, 2 * A * (1 + Fn.csc (e + f * v)) * x * ((√(ratioR2 a b c d (Fn.csc (e
        + f * v))))⁻¹ * y) * g =
        2 * A * ((1 + Fn.csc (e + f * v)) * (√(ratioR2 a b c d (Fn.csc (e + f * v))))⁻¹) * x * y * g
            := fun x y z w g => by ring
    rw [h2 _ _ 0 0, h1]
    simp only [ratioT, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin]
    generalize √(ratioR1 a b c d (Fn.csc (e + f * v))) = X
    generalize √(ratioR2 a b c d (Fn.csc (e + f * v))) = Y
    generalize Heads.realEllipticE _ _ = Z
    have c1 := (cos_of_cot hc).2
    field_simp
  · have ht := ok.self_of_nhds
    have c1 := hC.self_of_nhds
    have s0 := hS0.self_of_nhds
    have k0 := csc_ne s0
    have q0 := ht.Q
    have p0 := ht.P
    have r0 := Real.sqrt_pos.2 ht.rho
    have r1 := Real.sqrt_pos.2 p0
    have r2 := Real.sqrt_pos.2 q0
    have q1 := Real.sq_sqrt p0.le
    have q2 := Real.sq_sqrt q0.le
    have hAB : A = B := by hyp
    simp only [ratioW, ratioR2, pow_three_halves_real]
    generalize Fn.csc (e + f * t) = s at *
    generalize Real.cot (e + f * t) = C at *
    subst hAB
    generalize √(a + b * s) = X at *
    generalize √(c + d * s) = Y at *
    rw [← q2]
    rw [← q1]
    have d1 : a * d + -(b * c) = -(b * c + -(a * d)) := by ring
    have d2 : d * a + -(c * b) = -(b * c + -(a * d)) := by ring
    generalize b * c + -(a * d) = D at *
    generalize √(_ * _) = Z at *
    field_simp

set_option maxHeartbeats 1000000 in
/-- RUBI 4.5.2.2 #45 for `a > |b| and d > |c|`, away from `sin(e + f x) = 0`, over ℝ. -/
theorem rule45_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule45_nondegenerate.heads rule45_nondegenerate .real := by
  refine ⟨ellipticE_supported_real, fun E hE => ⟨fun env hcs t _ e he => ?_,
    fun env hcs t hF => ?_⟩⟩
  · simp [rule45_nondegenerate, CondF, DefinedF, evalF] at hcs he
    subst he
    simp only [DefinedF, evalF, true_and]
    exact sin_isolated _ (by tauto) t
  have K := PowerCalc.realWith E
  have hvE : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = Heads.realEllipticE φ m :=
    (ReadsE.real hE).val
  have hdE : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m :=
    (ReadsE.real hE).dom
  simp [rule45_nondegenerate, away, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hvE, hdE,
    K.pow_two, K.pow_neg_one, Interp.withExt, Interp.real, intValue?_two_real,
    intValue?_neg_one_real] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e, env "f" = f at *
  casesm* _ ∧ _
  have a0 : a ≠ 0 := by hyp
  have b0 : b ≠ 0 := by hyp
  have c0 : c ≠ 0 := by hyp
  have d0 : d ≠ 0 := by hyp
  have f0 : f ≠ 0 := by hyp
  have hn : b * c + -(a * d) ≠ 0 := by hyp
  have hC0 : ∀ᶠ v in 𝓝 t, Real.sin (e + f * v) ≠ 0 := by hyp
  have hS0 : ∀ᶠ v in 𝓝 t, Real.cos (e + f * v) ≠ 0 := by hyp
  have hC : ∀ᶠ v in 𝓝 t, Real.tan (e + f * v) ≠ 0 := by
    filter_upwards [hS0, hC0] with v h1 h2 using tan_ne h2 h1
  have hk : ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => Fn.sec (e + f * v)) (Fn.sec (e + f * v) * Real.tan (e
      + f * v) * f) v ∧
      Fn.sec (e + f * v) * Real.tan (e + f * v) * f ≠ 0 := by
    filter_upwards [hS0, hC] with v h1 h2
    exact ⟨sec_deriv h1, mul_ne_zero (mul_ne_zero (sec_ne h1) h2) f0⟩
  have hP' : ∀ᶠ v in 𝓝 t, 0 ≤ a + b * Fn.sec (e + f * v) := by hyp
  have hP : ∀ᶠ v in 𝓝 t, 0 < a + b * Fn.sec (e + f * v) := ratio_pos b0 hk hP'
  have hQ' : ∀ᶠ v in 𝓝 t, 0 ≤ c + d * Fn.sec (e + f * v) := by
    have : ∀ᶠ v in 𝓝 t, (∃ n, intValue? (3 * 2⁻¹ : ℝ) = some n ∧ (n < 0 → ¬c + d * Fn.sec (e + f *
        v) = 0)) ∨
        (PowerExt.realWith E).powDefined (c + d * Fn.sec (e + f * v)) (3 * 2⁻¹) := by hyp
    exact this.mono fun v hv => pow_three_halves_defined hv
  have hQ : ∀ᶠ v in 𝓝 t, 0 < c + d * Fn.sec (e + f * v) := ratio_pos d0 hk hQ'
  have ok : ∀ᶠ v in 𝓝 t, RatioOK a b c d (Fn.sec (e + f * v)) := by
    filter_upwards [hP, hQ, hC] with v h1 h2 h3
    exact .of_gt h1 h2 (sec_sq_gt h3) (by hyp) (by hyp) (by hyp) (by hyp)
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
  have h' : ∀ᶠ v in 𝓝 t, 0 < a + b * Fn.sec (e + f * v) ∧
      0 < c + d * Fn.sec (e + f * v) ∧
      Real.tan (e + f * v) ≠ 0 ∧
      0 < (b * c + -(a * d)) * (1 + -Fn.sec (e + f * v)) * ((c + d * Fn.sec (e + f * v))⁻¹ * (a +
          b)⁻¹) ∧
      0 < (a * d + -(b * c)) * (1 + Fn.sec (e + f * v)) * ((c + d * Fn.sec (e + f * v))⁻¹ * (a +
          -b)⁻¹) ∧
      -1 ≤ √((c + d) * (a + b)⁻¹) * √(a + b * Fn.sec (e + f * v)) * (√(c + d * Fn.sec (e + f *
          v)))⁻¹ ∧
      √((c + d) * (a + b)⁻¹) * √(a + b * Fn.sec (e + f * v)) * (√(c + d * Fn.sec (e + f * v)))⁻¹ ≤ 1
          ∧
      Heads.RealEllipticEDomain (Real.arcsin (√((c + d) * (a + b)⁻¹) * √(a + b * Fn.sec (e + f * v))
          * (√(c + d * Fn.sec (e + f * v)))⁻¹)) ((a + b) * (c + -d) * ((c + d)⁻¹ * (a + -b)⁻¹)) ∧
      Real.cos (e + f * v) ≠ 0 := by
    filter_upwards [ok, hC, hS0] with v hv hc hs
    exact ⟨hv.P,
      hv.Q,
      hc,
      by rw [e1 _]; exact hv.r1,
      by rw [e2 _]; exact hv.r2,
      by rw [e3 _]; exact hv.bound.1,
      by rw [e3 _]; exact hv.bound.2,
      by rw [e3 _, e4]; exact hv.edom,
      hs⟩
  have u1 := ok.self_of_nhds.ab
  have u2 := ok.self_of_nhds.ab'
  have u3 := ok.self_of_nhds.cd
  have u4 := ok.self_of_nhds.rho
  refine ⟨by ell_dom h', ?_⟩
  have main := (ratio_E (C := fun v => Real.tan (e + f * v)) (ε := (-1)) hk.self_of_nhds.1
    (tan_cont hS0.self_of_nhds) hC.self_of_nhds (fun v h => tan_sec h) (by norm_num) ok).const_mul
      (-(2 * A * (a + -b) * (√((c + d) * (a + b)⁻¹))⁻¹ * (((b * c + -(a * d)) ^ 2)⁻¹ * f⁻¹)))
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [ok, hC, hS0] with v hv hc hs
    have q0 := hv.Q
    rw [e1 _, e2 _, e3 _, e4]
    have h1 := hv.one_add hn
    have h2 : ∀ x y z w g : ℝ, 2 * A * (1 + Fn.sec (e + f * v)) * x * ((√(ratioR2 a b c d (Fn.sec (e
        + f * v))))⁻¹ * y) * g =
        2 * A * ((1 + Fn.sec (e + f * v)) * (√(ratioR2 a b c d (Fn.sec (e + f * v))))⁻¹) * x * y * g
            := fun x y z w g => by ring
    rw [h2 _ _ 0 0, h1]
    simp only [ratioT, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin]
    generalize √(ratioR1 a b c d (Fn.sec (e + f * v))) = X
    generalize √(ratioR2 a b c d (Fn.sec (e + f * v))) = Y
    generalize Heads.realEllipticE _ _ = Z
    have c1 := (cos_of_tan hc).1
    field_simp
  · have ht := ok.self_of_nhds
    have c1 := hC.self_of_nhds
    have s0 := hS0.self_of_nhds
    have k0 := sec_ne s0
    have q0 := ht.Q
    have p0 := ht.P
    have r0 := Real.sqrt_pos.2 ht.rho
    have r1 := Real.sqrt_pos.2 p0
    have r2 := Real.sqrt_pos.2 q0
    have q1 := Real.sq_sqrt p0.le
    have q2 := Real.sq_sqrt q0.le
    have hAB : A = B := by hyp
    simp only [ratioW, ratioR2, pow_three_halves_real]
    generalize Fn.sec (e + f * t) = s at *
    generalize Real.tan (e + f * t) = C at *
    subst hAB
    generalize √(a + b * s) = X at *
    generalize √(c + d * s) = Y at *
    rw [← q2]
    rw [← q1]
    have d1 : a * d + -(b * c) = -(b * c + -(a * d)) := by ring
    have d2 : d * a + -(c * b) = -(b * c + -(a * d)) := by ring
    generalize b * c + -(a * d) = D at *
    generalize √(_ * _) = Z at *
    field_simp

end

end OSR.Rubi.S4_5_2_2
