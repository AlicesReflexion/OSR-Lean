module

public import OSR.Rubi.C3.S3_5.Stated
public import OSR.Toolkit.BranchCutDirect
public import OSR.Toolkit.BranchCutResult
public import OSR.Toolkit.LogarithmRatios
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.SquareRootCalc
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 3.5: `ln (d + e x + f √(a + b x + c x^2))` for `e^2 = c f^2` -/

namespace OSR.Rubi.S3_5

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {a b c d e f s t : 𝕜}

/-- The product of the numerator of the derivative and the denominator of the new integral. -/
theorem ln_root_product (h : e ^ 2 + -(c * f ^ 2) = 0) (hs : s ^ 2 = a + b * t + c * t ^ 2) :
    (2 * e * s + f * (b + 2 * c * t)) *
        ((2 * d * e + -(b * f ^ 2)) * s + -(f * (b * d + -(2 * a * e) + (2 * c * d + -(b * e)) * t))) =
      -(f ^ 2 * (b ^ 2 + -(4 * a * c)) * (d + e * t + f * s)) := by
  linear_combination -(2 * e * (b * f ^ 2 - 2 * d * e)) * hs +
    2 * (2 * a * d + 2 * a * f * s + 2 * b * d * t + b * f * s * t + 2 * c * d * t ^ 2) * h

/-- The derivative of `d + e x + f √(a + b x + c x ^ 2)`. -/
theorem deriv_add_root [CharZero 𝕜] (C : RootCalc I) (hq : I.rootDefined (a + b * t + c * t ^ 2) 2)
    (q0 : a + b * t + c * t ^ 2 ≠ 0) : I.root (a + b * t + c * t ^ 2) 2 ≠ 0 ∧
      HasDerivAt (fun x => d + e * x + f * I.root (a + b * x + c * x ^ 2) 2)
        ((2 * e * I.root (a + b * t + c * t ^ 2) 2 + f * (b + 2 * c * t)) * (2 * I.root (a + b * t + c * t ^ 2) 2)⁻¹) t := by
  have hs := C.sq _ hq
  have s0 : I.root (a + b * t + c * t ^ 2) 2 ≠ 0 := fun h => q0 (by rw [← hs, h]; ring)
  have hd : HasDerivAt (fun x => a + b * x + c * x ^ 2) (b + 2 * c * t) t :=
    ((((hasDerivAt_id' t).const_mul b).const_add a).fun_add ((hasDerivAt_pow 2 t).const_mul c)).congr_deriv
      (by push_cast; ring)
  refine ⟨s0, ((((hasDerivAt_id' t).const_mul e).const_add d).fun_add
    ((chain (f := fun x => a + b * x + c * x ^ 2) (C.deriv _ hq q0) hd).const_mul f)).congr_deriv ?_⟩
  generalize I.root (a + b * t + c * t ^ 2) 2 = s at s0
  field_simp

/-- The derivative of the logarithm, and the new denominator, which is not zero. -/
theorem deriv_ln_root [CharZero 𝕜] (C : RootCalc I) (L : LogCalc I) (R : RootEdge I) (h : e ^ 2 + -(c * f ^ 2) = 0)
    (hD : b ^ 2 + -(4 * a * c) ≠ 0) (hf : f ≠ 0)
    (hq : ∀ᶠ v in 𝓝 t, I.rootDefined (a + b * v + c * v ^ 2) 2)
    (hl : I.lnDefined (d + e * t + f * I.root (a + b * t + c * t ^ 2) 2)) :
    (2 * d * e + -(b * f ^ 2)) * (a + b * t + c * t ^ 2) + -(f * (b * d + -(2 * a * e) + (2 * c * d + -(b * e)) * t) *
        I.root (a + b * t + c * t ^ 2) 2) ≠ 0 ∧
      HasDerivAt (fun x => I.ln (d + e * x + f * I.root (a + b * x + c * x ^ 2) 2))
        (-(f ^ 2 * (b ^ 2 + -(4 * a * c)) * 2⁻¹ * ((2 * d * e + -(b * f ^ 2)) * (a + b * t + c * t ^ 2) +
          -(f * (b * d + -(2 * a * e) + (2 * c * d + -(b * e)) * t) * I.root (a + b * t + c * t ^ 2) 2))⁻¹)) t := by
  have q0 : a + b * t + c * t ^ 2 ≠ 0 := R.quadratic a b c t hq fun h1 => hD (by linear_combination h1)
  have hs := C.sq _ hq.self_of_nhds
  obtain ⟨s0, hN⟩ := deriv_add_root (d := d) (e := e) (f := f) C hq.self_of_nhds q0
  have hln := chain (f := fun x => d + e * x + f * I.root (a + b * x + c * x ^ 2) 2) (L.ln _ hl) hN
  have n0 := L.ln_ne _ hl
  generalize I.root (a + b * t + c * t ^ 2) 2 = s at *
  have hp := ln_root_product (d := d) h hs
  have h3 := right_ne_zero_of_mul (hp ▸ neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hf) hD) n0))
  have h4 : (2 * d * e + -(b * f ^ 2)) * (a + b * t + c * t ^ 2) +
      -(f * (b * d + -(2 * a * e) + (2 * c * d + -(b * e)) * t) * s) =
        s * ((2 * d * e + -(b * f ^ 2)) * s + -(f * (b * d + -(2 * a * e) + (2 * c * d + -(b * e)) * t))) := by
    rw [← hs]; ring
  rw [h4]
  refine ⟨mul_ne_zero s0 h3, hln.congr_deriv ?_⟩
  generalize (2 * d * e + -(b * f ^ 2)) * s + -(f * (b * d + -(2 * a * e) + (2 * c * d + -(b * e)) * t)) = M at *
  generalize 2 * e * s + f * (b + 2 * c * t) = N at *
  field_simp
  linear_combination hp

/-- `deriv_ln_root` for `b = 0`. -/
theorem deriv_ln_root_even [CharZero 𝕜] (C : RootCalc I) (L : LogCalc I) (R : RootEdge I) (h : e ^ 2 + -(c * f ^ 2) = 0)
    (ha : a ≠ 0) (hc : c ≠ 0) (hf : f ≠ 0) (hq : ∀ᶠ v in 𝓝 t, I.rootDefined (a + c * v ^ 2) 2)
    (hl : I.lnDefined (d + e * t + f * I.root (a + c * t ^ 2) 2)) :
    d * e * (a + c * t ^ 2) + f * (a * e + -(c * d * t)) * I.root (a + c * t ^ 2) 2 ≠ 0 ∧
      HasDerivAt (fun x => I.ln (d + e * x + f * I.root (a + c * x ^ 2) 2))
        (a * c * f ^ 2 * (d * e * (a + c * t ^ 2) + f * (a * e + -(c * d * t)) * I.root (a + c * t ^ 2) 2)⁻¹) t := by
  have h0 : ∀ v : 𝕜, a + 0 * v + c * v ^ 2 = a + c * v ^ 2 := fun v => by ring
  obtain ⟨h1, h2⟩ := deriv_ln_root (a := a) (b := 0) (c := c) (d := d) (e := e) (f := f) C L R h
    (by simpa using ⟨ha, hc⟩) hf (by simpa only [h0] using hq) (by simpa only [h0] using hl)
  simp only [h0] at h1 h2
  generalize I.root (a + c * t ^ 2) 2 = s at *
  have h3 : (2 * d * e + -(0 * f ^ 2)) * (a + c * t ^ 2) + -(f * (0 * d + -(2 * a * e) + (2 * c * d + -(0 * e)) * t) * s) =
      2 * (d * e * (a + c * t ^ 2) + f * (a * e + -(c * d * t)) * s) := by ring
  rw [h3] at h1 h2
  have h4 := right_ne_zero_of_mul h1
  refine ⟨h4, h2.congr_deriv ?_⟩
  field_simp
  ring

/-- `d + e x + f √(a + b x + c x ^ 2)` has a nonzero derivative where it is not zero. -/
theorem slope_root [CharZero 𝕜] (C : RootCalc I) (R : RootEdge I) (h : e ^ 2 + -(c * f ^ 2) = 0)
    (hD : b ^ 2 + -(4 * a * c) ≠ 0) (hf : f ≠ 0)
    (hq : ∀ᶠ v in 𝓝 t, I.rootDefined (a + b * v + c * v ^ 2) 2)
    (h0 : d + e * t + f * I.root (a + b * t + c * t ^ 2) 2 ≠ 0) :
    ∃ s, s ≠ 0 ∧ HasDerivAt (fun x => d + e * x + f * I.root (a + b * x + c * x ^ 2) 2) s t := by
  have q0 : a + b * t + c * t ^ 2 ≠ 0 := R.quadratic a b c t hq fun h1 => hD (by linear_combination h1)
  obtain ⟨s0, hN⟩ := deriv_add_root (d := d) (e := e) (f := f) C hq.self_of_nhds q0
  have hp := ln_root_product (d := d) h (C.sq _ hq.self_of_nhds)
  exact ⟨_, mul_ne_zero (left_ne_zero_of_mul (hp ▸ neg_ne_zero.2
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hf) hD) h0))) (inv_ne_zero (mul_ne_zero two_ne_zero s0)), hN⟩
end

/-- The laws of the square root do not depend on the logarithm. -/
theorem RootCalc.offLog (E : Ext ℂ) : RootCalc (offLog E) :=
  let C := RootCalc.complex E
  ⟨C.sq, C.deriv, C.pos, C.pi_mul, C.pi_ne, C.neg_pos⟩

/-- `d + e x + f √(a + b x + c x ^ 2)` is not constant near any point. -/
theorem varies_root {E : Ext ℂ} {a b c d e f t : ℂ} (h : e ^ 2 + -(c * f ^ 2) = 0) (hD : b ^ 2 + -(4 * a * c) ≠ 0)
    (hf : f ≠ 0) (hq : ∀ᶠ v in 𝓝 t, (offLog E).rootDefined (a + b * v + c * v ^ 2) 2 ∧
      d + e * v + f * (offLog E).root (a + b * v + c * v ^ 2) 2 ≠ 0) :
    Varies t fun x => d + e * x + f * (offLog E).root (a + b * x + c * x ^ 2) 2 := by
  have h1 := (eventually_eventually_nhds.2 hq).mono fun v hv =>
    slope_root (RootCalc.offLog E) (RootEdge.offLog E) h hD hf (hv.mono fun _ h => h.1) hv.self_of_nhds.2
  refine ⟨deriv fun x => d + e * x + f * (offLog E).root (a + b * x + c * x ^ 2) 2, nhdsWithin_le_nhds (h1.mono ?_)⟩
  rintro v ⟨s, s0, hs⟩
  rw [hs.deriv]
  exact ⟨hs, s0⟩

/-- `varies_root` for `b = 0`. -/
theorem varies_root_even {E : Ext ℂ} {a c d e f t : ℂ} (h : e ^ 2 + -(c * f ^ 2) = 0) (ha : a ≠ 0) (hc : c ≠ 0)
    (hf : f ≠ 0) (hq : ∀ᶠ v in 𝓝 t, (offLog E).rootDefined (a + c * v ^ 2) 2 ∧
      d + e * v + f * (offLog E).root (a + c * v ^ 2) 2 ≠ 0) :
    Varies t fun x => d + e * x + f * (offLog E).root (a + c * x ^ 2) 2 := by
  have h0 : ∀ v : ℂ, a + 0 * v + c * v ^ 2 = a + c * v ^ 2 := fun v => by ring
  have h1 := varies_root (a := a) (b := 0) (c := c) (d := d) (e := e) (f := f) h (by simpa using ⟨ha, hc⟩) hf
    (by simpa only [h0] using hq)
  simpa only [h0] using h1

/-- RUBI 3.5 #9, over ℝ. -/
theorem rule16_v2fractional_real : rule16.HoldsFX rule16.heads .real :=
  ⟨by simp [Supported, rule16.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have L := LogCalc.realWith E
    have C := RootCalc.real E
    have R := RootEdge.realWith E
    simp [rule16, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
    obtain ⟨h, hD, f0⟩ := hcs
    have hl := (eventually_eventually_nhds.2 hF).mono fun v w =>
      deriv_ln_root C L R h hD f0 (w.mono fun _ w => w.1) w.self_of_nhds.2
    refine ⟨by filter_upwards [hF, hl] with v w z; exact ⟨w.1, .inl z.1⟩, fun Φ hΦ => ⟨hF, ?_⟩⟩
    refine (((hasDerivAt_id' t).fun_mul hl.self_of_nhds.2).fun_add (hΦ.const_mul (f ^ 2 * (b ^ 2 + -(4 * a * c)) * 2⁻¹))).congr_deriv ?_
    ring⟩

/-- RUBI 3.5 #9, off the branch cut. -/
theorem rule16_v2fractional_complex : rule16.HoldsFX rule16.heads .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule16.heads])
    (fun E _ => cutThin_of_varies fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerCalc.complexWith E
      simp [rule16, CondF, DefinedF, evalF, K.pow_two, -eventually_and] at hcs hF ⊢
      obtain ⟨h, hD, f0⟩ := hcs
      refine ⟨hF.mono fun v w => w.1, ?_⟩
      exact varies_root h hD f0 (hF.mono fun v w => ⟨w.1, w.2⟩)) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have L := Toolkit.LogCalc.offLog E
    have C := RootCalc.offLog E
    have R := RootEdge.offLog E
    simp [rule16, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
    obtain ⟨h, hD, f0⟩ := hcs
    have hl := (eventually_eventually_nhds.2 hF).mono fun v w =>
      deriv_ln_root C L R h hD f0 (w.mono fun _ w => w.1) w.self_of_nhds.2
    refine ⟨by filter_upwards [hF, hl] with v w z; exact ⟨w.1, .inl z.1⟩, fun Φ hΦ => ⟨hF, ?_⟩⟩
    refine (((hasDerivAt_id' t).fun_mul hl.self_of_nhds.2).fun_add (hΦ.const_mul (f ^ 2 * (b ^ 2 + -(4 * a * c)) * 2⁻¹))).congr_deriv ?_
    ring

/-- Rubi 4.17.3.0, 3.5 #17, over ℝ. -/
theorem rule17_v2fractional_real : rule17.HoldsFX rule17.heads .real :=
  ⟨by simp [Supported, rule17.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have L := LogCalc.realWith E
    have C := RootCalc.real E
    have R := RootEdge.realWith E
    simp [rule17, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
    obtain ⟨h, a0, c0, f0⟩ := hcs
    have hl := (eventually_eventually_nhds.2 hF).mono fun v w =>
      deriv_ln_root_even C L R h a0 c0 f0 (w.mono fun _ w => w.1) w.self_of_nhds.2
    refine ⟨by filter_upwards [hF, hl] with v w z; exact ⟨w.1, .inl z.1⟩, fun Φ hΦ => ⟨hF, ?_⟩⟩
    refine (((hasDerivAt_id' t).fun_mul hl.self_of_nhds.2).fun_add (hΦ.const_mul (a * c * f ^ 2)).fun_neg).congr_deriv ?_
    ring⟩

/-- Rubi 4.17.3.0, 3.5 #17, off the branch cut. -/
theorem rule17_v2fractional_complex : rule17.HoldsFX rule17.heads .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule17.heads])
    (fun E _ => cutThin_of_varies fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerCalc.complexWith E
      simp [rule17, CondF, DefinedF, evalF, K.pow_two, -eventually_and] at hcs hF ⊢
      obtain ⟨h, a0, c0, f0⟩ := hcs
      refine ⟨hF.mono fun v w => w.1, ?_⟩
      exact varies_root_even h a0 c0 f0 (hF.mono fun v w => ⟨w.1, w.2⟩)) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have L := Toolkit.LogCalc.offLog E
    have C := RootCalc.offLog E
    have R := RootEdge.offLog E
    simp [rule17, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
    obtain ⟨h, a0, c0, f0⟩ := hcs
    have hl := (eventually_eventually_nhds.2 hF).mono fun v w =>
      deriv_ln_root_even C L R h a0 c0 f0 (w.mono fun _ w => w.1) w.self_of_nhds.2
    refine ⟨by filter_upwards [hF, hl] with v w z; exact ⟨w.1, .inl z.1⟩, fun Φ hΦ => ⟨hF, ?_⟩⟩
    refine (((hasDerivAt_id' t).fun_mul hl.self_of_nhds.2).fun_add (hΦ.const_mul (a * c * f ^ 2)).fun_neg).congr_deriv ?_
    ring

/-- RUBI 3.5 #10, over ℝ. -/
theorem rule17_listRule10_v2fractional_real : rule17_listRule10.HoldsFX rule17_listRule10.heads .real :=
  ⟨by simp [Supported, rule17_listRule10.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have L := LogCalc.realWith E
    have C := RootCalc.real E
    have R := RootEdge.realWith E
    simp [rule17_listRule10, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
    obtain ⟨h, a0, c0, f0⟩ := hcs
    have hl := (eventually_eventually_nhds.2 hF).mono fun v w =>
      deriv_ln_root_even C L R h a0 c0 f0 (w.mono fun _ w => w.1) w.self_of_nhds.2
    refine ⟨by filter_upwards [hF, hl] with v w z; exact ⟨w.1, .inl z.1⟩, fun Φ hΦ => ⟨hF, ?_⟩⟩
    refine (((hasDerivAt_id' t).fun_mul hl.self_of_nhds.2).fun_add (hΦ.const_mul (a * c * f ^ 2)).fun_neg).congr_deriv ?_
    ring⟩

/-- RUBI 3.5 #10, off the branch cut. -/
theorem rule17_listRule10_v2fractional_complex : rule17_listRule10.HoldsFX rule17_listRule10.heads .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule17_listRule10.heads])
    (fun E _ => cutThin_of_varies fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerCalc.complexWith E
      simp [rule17_listRule10, CondF, DefinedF, evalF, K.pow_two, -eventually_and] at hcs hF ⊢
      obtain ⟨h, a0, c0, f0⟩ := hcs
      refine ⟨hF.mono fun v w => w.1, ?_⟩
      exact varies_root_even h a0 c0 f0 (hF.mono fun v w => ⟨w.1, w.2⟩)) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have L := Toolkit.LogCalc.offLog E
    have C := RootCalc.offLog E
    have R := RootEdge.offLog E
    simp [rule17_listRule10, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
    obtain ⟨h, a0, c0, f0⟩ := hcs
    have hl := (eventually_eventually_nhds.2 hF).mono fun v w =>
      deriv_ln_root_even C L R h a0 c0 f0 (w.mono fun _ w => w.1) w.self_of_nhds.2
    refine ⟨by filter_upwards [hF, hl] with v w z; exact ⟨w.1, .inl z.1⟩, fun Φ hΦ => ⟨hF, ?_⟩⟩
    refine (((hasDerivAt_id' t).fun_mul hl.self_of_nhds.2).fun_add (hΦ.const_mul (a * c * f ^ 2)).fun_neg).congr_deriv ?_
    ring

/-- RUBI 3.5 #11, over ℝ. -/
theorem rule18_v2fractional_real : rule18.HoldsFX rule18.heads .real :=
  ⟨by simp [Supported, rule18.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have L := LogCalc.realWith E
    have C := RootCalc.real E
    have R := RootEdge.realWith E
    simp [rule18, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m at *
    obtain ⟨h, hD, m1, f0, g0⟩ := hcs
    have hl := (eventually_eventually_nhds.2 hF).mono fun v w =>
      deriv_ln_root C L R h hD f0 (w.mono fun _ w => w.2.1) w.self_of_nhds.2.2
    have m0 : m + 1 ≠ 0 := fun h => m1 (eq_neg_of_add_eq_zero_left h)
    have shift : ∀ v, (PowerExt.realWith E).powDefined (g * v) m → (PowerExt.realWith E).powDefined (g * v) (m + 1) := fun v h => by
      simpa using K.shift_defined _ _ 1 h
    have w := hF.self_of_nhds
    have h1 : (PowerExt.realWith E).pow (g * t) (m + 1) = (PowerExt.realWith E).pow (g * t) m * (g * t) := by
      simpa using K.pow_add_int _ m 1 (K.ne_zero _ _ w.1)
    have hS : HasDerivAt (fun v => (PowerExt.realWith E).pow (g * v) (m + 1)) (g * (m + 1) * (PowerExt.realWith E).pow (g * t) m) t := by
      have h2 := K.hasDerivAt_affine (a := 0) (b := g) (t := t) (p := m + 1) (by simpa using shift t w.1)
      have t0 := right_ne_zero_of_mul (K.ne_zero _ _ w.1)
      simp only [zero_add] at h2
      refine h2.congr_deriv ?_
      rw [h1]
      field_simp
    refine ⟨by filter_upwards [hF, hl] with v w z; exact ⟨shift v w.1, w.2.1, .inl z.1⟩, fun Φ hΦ =>
      ⟨hF.mono fun v w => by have z := shift v w.1; tauto, ?_⟩⟩
    have h4 := hl.self_of_nhds.1
    refine (((hS.fun_mul hl.self_of_nhds.2).mul_const (g * (m + 1))⁻¹).fun_add (hΦ.const_mul (f ^ 2 * (b ^ 2 + -(4 * a * c)) * (2 * g * (m + 1))⁻¹))).congr_deriv ?_
    rw [h1]
    generalize hM : (2 * d * e + -(b * f ^ 2)) * (a + b * t + c * t ^ 2) + -(f * (b * d + -(2 * a * e) + (2 * c * d + -(b * e)) * t) * (Interp.real.withExt E).root (a + b * t + c * t ^ 2) 2) = M at *
    field_simp
    ring⟩

/-- RUBI 3.5 #11, off the branch cut. -/
theorem rule18_v2fractional_complex : rule18.HoldsFX rule18.heads .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule18.heads])
    (fun E _ => cutThin_of_varies fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerCalc.complexWith E
      simp [rule18, CondF, DefinedF, evalF, K.pow_two, -eventually_and] at hcs hF ⊢
      obtain ⟨h, hD, m1, f0, g0⟩ := hcs
      refine ⟨hF.mono fun v w => w.2.1, ?_⟩
      exact varies_root h hD f0 (hF.mono fun v w => ⟨w.2.1, w.2.2⟩)) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have L := Toolkit.LogCalc.offLog E
    have C := RootCalc.offLog E
    have R := RootEdge.offLog E
    simp [rule18, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m at *
    obtain ⟨h, hD, m1, f0, g0⟩ := hcs
    have hl := (eventually_eventually_nhds.2 hF).mono fun v w =>
      deriv_ln_root C L R h hD f0 (w.mono fun _ w => w.2.1) w.self_of_nhds.2.2
    have m0 : m + 1 ≠ 0 := fun h => m1 (eq_neg_of_add_eq_zero_left h)
    have shift : ∀ v, (offLogPower E).powDefined (g * v) m → (offLogPower E).powDefined (g * v) (m + 1) := fun v h => by
      simpa using K.shift_defined _ _ 1 h
    have w := hF.self_of_nhds
    have h1 : (offLogPower E).pow (g * t) (m + 1) = (offLogPower E).pow (g * t) m * (g * t) := by
      simpa using K.pow_add_int _ m 1 (K.ne_zero _ _ w.1)
    have hS : HasDerivAt (fun v => (offLogPower E).pow (g * v) (m + 1)) (g * (m + 1) * (offLogPower E).pow (g * t) m) t := by
      have h2 := K.hasDerivAt_affine (a := 0) (b := g) (t := t) (p := m + 1) (by simpa using shift t w.1)
      have t0 := right_ne_zero_of_mul (K.ne_zero _ _ w.1)
      simp only [zero_add] at h2
      refine h2.congr_deriv ?_
      rw [h1]
      field_simp
    refine ⟨by filter_upwards [hF, hl] with v w z; exact ⟨shift v w.1, w.2.1, .inl z.1⟩, fun Φ hΦ =>
      ⟨hF.mono fun v w => by have z := shift v w.1; tauto, ?_⟩⟩
    have h4 := hl.self_of_nhds.1
    refine (((hS.fun_mul hl.self_of_nhds.2).mul_const (g * (m + 1))⁻¹).fun_add (hΦ.const_mul (f ^ 2 * (b ^ 2 + -(4 * a * c)) * (2 * g * (m + 1))⁻¹))).congr_deriv ?_
    rw [h1]
    generalize hM : (2 * d * e + -(b * f ^ 2)) * (a + b * t + c * t ^ 2) + -(f * (b * d + -(2 * a * e) + (2 * c * d + -(b * e)) * t) * (offLog E).root (a + b * t + c * t ^ 2) 2) = M at *
    field_simp
    ring

/-- Rubi 4.17.3.0, 3.5 #19, over ℝ. -/
theorem rule19_v2fractional_real : rule19.HoldsFX rule19.heads .real :=
  ⟨by simp [Supported, rule19.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have L := LogCalc.realWith E
    have C := RootCalc.real E
    have R := RootEdge.realWith E
    simp [rule19, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m at *
    obtain ⟨h, m1, a0, c0, f0, g0⟩ := hcs
    have hl := (eventually_eventually_nhds.2 hF).mono fun v w =>
      deriv_ln_root_even C L R h a0 c0 f0 (w.mono fun _ w => w.2.1) w.self_of_nhds.2.2
    have m0 : m + 1 ≠ 0 := fun h => m1 (eq_neg_of_add_eq_zero_left h)
    have shift : ∀ v, (PowerExt.realWith E).powDefined (g * v) m → (PowerExt.realWith E).powDefined (g * v) (m + 1) := fun v h => by
      simpa using K.shift_defined _ _ 1 h
    have w := hF.self_of_nhds
    have h1 : (PowerExt.realWith E).pow (g * t) (m + 1) = (PowerExt.realWith E).pow (g * t) m * (g * t) := by
      simpa using K.pow_add_int _ m 1 (K.ne_zero _ _ w.1)
    have hS : HasDerivAt (fun v => (PowerExt.realWith E).pow (g * v) (m + 1)) (g * (m + 1) * (PowerExt.realWith E).pow (g * t) m) t := by
      have h2 := K.hasDerivAt_affine (a := 0) (b := g) (t := t) (p := m + 1) (by simpa using shift t w.1)
      have t0 := right_ne_zero_of_mul (K.ne_zero _ _ w.1)
      simp only [zero_add] at h2
      refine h2.congr_deriv ?_
      rw [h1]
      field_simp
    refine ⟨by filter_upwards [hF, hl] with v w z; exact ⟨shift v w.1, w.2.1, .inl z.1⟩, fun Φ hΦ =>
      ⟨hF.mono fun v w => by have z := shift v w.1; tauto, ?_⟩⟩
    have h4 := hl.self_of_nhds.1
    refine (((hS.fun_mul hl.self_of_nhds.2).mul_const (g * (m + 1))⁻¹).fun_add (hΦ.const_mul (a * c * f ^ 2 * (g * (m + 1))⁻¹)).fun_neg).congr_deriv ?_
    rw [h1]
    generalize hM : d * e * (a + c * t ^ 2) + f * (a * e + -(c * d * t)) * (Interp.real.withExt E).root (a + c * t ^ 2) 2 = M at *
    field_simp
    ring⟩

/-- Rubi 4.17.3.0, 3.5 #19, off the branch cut. -/
theorem rule19_v2fractional_complex : rule19.HoldsFX rule19.heads .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule19.heads])
    (fun E _ => cutThin_of_varies fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerCalc.complexWith E
      simp [rule19, CondF, DefinedF, evalF, K.pow_two, -eventually_and] at hcs hF ⊢
      obtain ⟨h, m1, a0, c0, f0, g0⟩ := hcs
      refine ⟨hF.mono fun v w => w.2.1, ?_⟩
      exact varies_root_even h a0 c0 f0 (hF.mono fun v w => ⟨w.2.1, w.2.2⟩)) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have L := Toolkit.LogCalc.offLog E
    have C := RootCalc.offLog E
    have R := RootEdge.offLog E
    simp [rule19, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m at *
    obtain ⟨h, m1, a0, c0, f0, g0⟩ := hcs
    have hl := (eventually_eventually_nhds.2 hF).mono fun v w =>
      deriv_ln_root_even C L R h a0 c0 f0 (w.mono fun _ w => w.2.1) w.self_of_nhds.2.2
    have m0 : m + 1 ≠ 0 := fun h => m1 (eq_neg_of_add_eq_zero_left h)
    have shift : ∀ v, (offLogPower E).powDefined (g * v) m → (offLogPower E).powDefined (g * v) (m + 1) := fun v h => by
      simpa using K.shift_defined _ _ 1 h
    have w := hF.self_of_nhds
    have h1 : (offLogPower E).pow (g * t) (m + 1) = (offLogPower E).pow (g * t) m * (g * t) := by
      simpa using K.pow_add_int _ m 1 (K.ne_zero _ _ w.1)
    have hS : HasDerivAt (fun v => (offLogPower E).pow (g * v) (m + 1)) (g * (m + 1) * (offLogPower E).pow (g * t) m) t := by
      have h2 := K.hasDerivAt_affine (a := 0) (b := g) (t := t) (p := m + 1) (by simpa using shift t w.1)
      have t0 := right_ne_zero_of_mul (K.ne_zero _ _ w.1)
      simp only [zero_add] at h2
      refine h2.congr_deriv ?_
      rw [h1]
      field_simp
    refine ⟨by filter_upwards [hF, hl] with v w z; exact ⟨shift v w.1, w.2.1, .inl z.1⟩, fun Φ hΦ =>
      ⟨hF.mono fun v w => by have z := shift v w.1; tauto, ?_⟩⟩
    have h4 := hl.self_of_nhds.1
    refine (((hS.fun_mul hl.self_of_nhds.2).mul_const (g * (m + 1))⁻¹).fun_add (hΦ.const_mul (a * c * f ^ 2 * (g * (m + 1))⁻¹)).fun_neg).congr_deriv ?_
    rw [h1]
    generalize hM : d * e * (a + c * t ^ 2) + f * (a * e + -(c * d * t)) * (offLog E).root (a + c * t ^ 2) 2 = M at *
    field_simp
    ring

/-- RUBI 3.5 #12, over ℝ. -/
theorem rule19_listRule12_v2fractional_real : rule19_listRule12.HoldsFX rule19_listRule12.heads .real :=
  ⟨by simp [Supported, rule19_listRule12.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have L := LogCalc.realWith E
    have C := RootCalc.real E
    have R := RootEdge.realWith E
    simp [rule19_listRule12, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m at *
    obtain ⟨h, m1, a0, c0, f0, g0⟩ := hcs
    have hl := (eventually_eventually_nhds.2 hF).mono fun v w =>
      deriv_ln_root_even C L R h a0 c0 f0 (w.mono fun _ w => w.2.1) w.self_of_nhds.2.2
    have m0 : m + 1 ≠ 0 := fun h => m1 (eq_neg_of_add_eq_zero_left h)
    have shift : ∀ v, (PowerExt.realWith E).powDefined (g * v) m → (PowerExt.realWith E).powDefined (g * v) (m + 1) := fun v h => by
      simpa using K.shift_defined _ _ 1 h
    have w := hF.self_of_nhds
    have h1 : (PowerExt.realWith E).pow (g * t) (m + 1) = (PowerExt.realWith E).pow (g * t) m * (g * t) := by
      simpa using K.pow_add_int _ m 1 (K.ne_zero _ _ w.1)
    have hS : HasDerivAt (fun v => (PowerExt.realWith E).pow (g * v) (m + 1)) (g * (m + 1) * (PowerExt.realWith E).pow (g * t) m) t := by
      have h2 := K.hasDerivAt_affine (a := 0) (b := g) (t := t) (p := m + 1) (by simpa using shift t w.1)
      have t0 := right_ne_zero_of_mul (K.ne_zero _ _ w.1)
      simp only [zero_add] at h2
      refine h2.congr_deriv ?_
      rw [h1]
      field_simp
    refine ⟨by filter_upwards [hF, hl] with v w z; exact ⟨shift v w.1, w.2.1, .inl z.1⟩, fun Φ hΦ =>
      ⟨hF.mono fun v w => by have z := shift v w.1; tauto, ?_⟩⟩
    have h4 := hl.self_of_nhds.1
    refine (((hS.fun_mul hl.self_of_nhds.2).mul_const (g * (m + 1))⁻¹).fun_add (hΦ.const_mul (a * c * f ^ 2 * (g * (m + 1))⁻¹)).fun_neg).congr_deriv ?_
    rw [h1]
    generalize hM : d * e * (a + c * t ^ 2) + f * (a * e + -(c * d * t)) * (Interp.real.withExt E).root (a + c * t ^ 2) 2 = M at *
    field_simp
    ring⟩

/-- RUBI 3.5 #12, off the branch cut. -/
theorem rule19_listRule12_v2fractional_complex : rule19_listRule12.HoldsFX rule19_listRule12.heads .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule19_listRule12.heads])
    (fun E _ => cutThin_of_varies fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerCalc.complexWith E
      simp [rule19_listRule12, CondF, DefinedF, evalF, K.pow_two, -eventually_and] at hcs hF ⊢
      obtain ⟨h, m1, a0, c0, f0, g0⟩ := hcs
      refine ⟨hF.mono fun v w => w.2.1, ?_⟩
      exact varies_root_even h a0 c0 f0 (hF.mono fun v w => ⟨w.2.1, w.2.2⟩)) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have L := Toolkit.LogCalc.offLog E
    have C := RootCalc.offLog E
    have R := RootEdge.offLog E
    simp [rule19_listRule12, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m at *
    obtain ⟨h, m1, a0, c0, f0, g0⟩ := hcs
    have hl := (eventually_eventually_nhds.2 hF).mono fun v w =>
      deriv_ln_root_even C L R h a0 c0 f0 (w.mono fun _ w => w.2.1) w.self_of_nhds.2.2
    have m0 : m + 1 ≠ 0 := fun h => m1 (eq_neg_of_add_eq_zero_left h)
    have shift : ∀ v, (offLogPower E).powDefined (g * v) m → (offLogPower E).powDefined (g * v) (m + 1) := fun v h => by
      simpa using K.shift_defined _ _ 1 h
    have w := hF.self_of_nhds
    have h1 : (offLogPower E).pow (g * t) (m + 1) = (offLogPower E).pow (g * t) m * (g * t) := by
      simpa using K.pow_add_int _ m 1 (K.ne_zero _ _ w.1)
    have hS : HasDerivAt (fun v => (offLogPower E).pow (g * v) (m + 1)) (g * (m + 1) * (offLogPower E).pow (g * t) m) t := by
      have h2 := K.hasDerivAt_affine (a := 0) (b := g) (t := t) (p := m + 1) (by simpa using shift t w.1)
      have t0 := right_ne_zero_of_mul (K.ne_zero _ _ w.1)
      simp only [zero_add] at h2
      refine h2.congr_deriv ?_
      rw [h1]
      field_simp
    refine ⟨by filter_upwards [hF, hl] with v w z; exact ⟨shift v w.1, w.2.1, .inl z.1⟩, fun Φ hΦ =>
      ⟨hF.mono fun v w => by have z := shift v w.1; tauto, ?_⟩⟩
    have h4 := hl.self_of_nhds.1
    refine (((hS.fun_mul hl.self_of_nhds.2).mul_const (g * (m + 1))⁻¹).fun_add (hΦ.const_mul (a * c * f ^ 2 * (g * (m + 1))⁻¹)).fun_neg).congr_deriv ?_
    rw [h1]
    generalize hM : d * e * (a + c * t ^ 2) + f * (a * e + -(c * d * t)) * (offLog E).root (a + c * t ^ 2) 2 = M at *
    field_simp
    ring

end OSR.Rubi.S3_5
