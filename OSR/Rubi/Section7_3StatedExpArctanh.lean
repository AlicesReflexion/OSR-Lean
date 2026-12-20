module

public import OSR.FractionalPower.InverseFunctions
public import OSR.Rubi.Stated.Section7_3_3List
public import OSR.Rubi.Stated.Section7_3_6

@[expose] public section

/-! # RUBI section 7.3: `exp (n artanh (a x))`, mechanically stated rules

Proofs over `ℝ` under `fractional_powers/1` of rules stated in `OSR/Rubi/Stated/`. Where `artanh u`
  is
defined, `exp (n artanh u) = (1 + u) ^ (n / 2) (1 - u) ^ (-n / 2)` with both bases positive. -/

namespace OSR.Rubi.Section7_3StatedExpArctanh

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

private theorem pow_r (u p : ℝ) : PowerExt.real.pow u p = u ^ p := rfl
private theorem def_r (u p : ℝ) :
    PowerExt.real.powDefined u p ↔ 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k := Iff.rfl
private theorem exp_r (u : ℝ) : Interp.real.exp u = Real.exp u := rfl
private theorem at_r (u : ℝ) : Interp.real.fn .arctanh u = Real.artanh u := rfl
private theorem atd_r (u : ℝ) : Interp.real.fnDefined .arctanh u ↔ -1 < u ∧ u < 1 := Iff.rfl
private theorem lt_r (u v : ℝ) : Interp.real.lt u v ↔ u < v := Iff.rfl

/-- `exp (n artanh u)` as a product of powers of `1 + u` and `1 - u`. -/
private theorem exp_artanh {u : ℝ} (n : ℝ) (h1 : 0 < 1 + u) (h2 : 0 < 1 + -u) :
    Real.exp (n * Real.artanh u) = (1 + u) ^ (n * 2⁻¹) * ((1 + -u) ^ (n * 2⁻¹))⁻¹ := by
  have e : Real.artanh u = (Real.log (1 + u) - Real.log (1 + -u)) * 2⁻¹ := by
    rw [Real.artanh, Real.log_sqrt (by rw [sub_eq_add_neg]; positivity), sub_eq_add_neg,
      Real.log_div h1.ne' h2.ne']
    ring
  rw [e, Real.rpow_def_of_pos h1, Real.rpow_def_of_pos h2, ← Real.exp_neg, ← Real.exp_add]
  congr 1
  ring

private theorem pos_of {u : ℝ} (h : -1 < u ∧ u < 1) : 0 < 1 + u ∧ 0 < 1 + -u :=
  ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem sq_fac (a x : ℝ) : 1 + -(a ^ 2 * x ^ 2) = (1 + a * x) * (1 + -(a * x)) := by ring

private theorem mul_pw {c w p : ℝ} (hc : (∃ k : ℤ, p = k) ∨ 0 < c) (hw : 0 < w) :
    (c * w) ^ p = c ^ p * w ^ p := by
  rcases hc with ⟨k, rfl⟩ | hc
  · simp only [Real.rpow_intCast, mul_zpow]
  · exact Real.mul_rpow hc.le hw.le

/-- 7.3.3 #4: `exp (n artanh (a x))` is `(1 + a x)^(n/2) (1 - a x)^(-n/2)`. -/
theorem rubi733r4Expo_holdsF_real : Rubi.Section7_3_3List.rubi733r4Expo.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    Rubi.Section7_3_3List.rubi733r4Expo.conditions
    Rubi.Section7_3_3List.rubi733r4Expo.body Rubi.Section7_3_3List.rubi733r4Expo.result
      Rubi.Section7_3_3List.rubi733r4Expo.integrals
  intro env hcs t hF
  simp [Rubi.Section7_3_3List.rubi733r4Expo, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  simp only [pow_r, def_r, exp_r, at_r, atd_r] at *
  obtain ⟨h1, hu⟩ := hF
  have hp := hu.mono fun x h => pos_of h
  refine ⟨⟨⟨h1, hp.mono fun x h => Or.inl h.1⟩, hp.mono fun x h => Or.inl h.2,
    hp.mono fun x h => Or.inl (Real.rpow_pos_of_pos h.2 _).ne'⟩, fun Φ h => ?_⟩
  obtain ⟨s, r⟩ := hp.self_of_nhds
  refine h.congr_deriv ?_
  rw [exp_artanh n s r]
  ring

/-- 7.3.6 #4: `exp (n artanh (a x))` is `(1 + a x)^(n/2) (1 - a x)^(-n/2)`. -/
theorem r736c4_holdsF_real : Rubi.Section7_3_6.r736c4.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_3_6.r736c4.conditions
    Rubi.Section7_3_6.r736c4.body Rubi.Section7_3_6.r736c4.result Rubi.Section7_3_6.r736c4.integrals
  intro env hcs t hF
  simp [Rubi.Section7_3_6.r736c4, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  simp only [pow_r, def_r, exp_r, at_r, atd_r] at *
  obtain ⟨h1, hu⟩ := hF
  have hp := hu.mono fun x h => pos_of h
  refine ⟨⟨⟨h1, hp.mono fun x h => Or.inl h.1⟩, hp.mono fun x h => Or.inl h.2,
    hp.mono fun x h => Or.inl (Real.rpow_pos_of_pos h.2 _).ne'⟩, fun Φ h => ?_⟩
  obtain ⟨s, r⟩ := hp.self_of_nhds
  refine h.congr_deriv ?_
  rw [exp_artanh n s r]
  ring

/-- 7.3.6 #3: `exp (n artanh (a x))` is `(1 + a x)^(n/2) (1 - a x)^(-n/2)`. -/
theorem rubi733r3Expo_holdsF_real : Rubi.Section7_3_6.rubi733r3Expo.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_3_6.rubi733r3Expo.conditions
    Rubi.Section7_3_6.rubi733r3Expo.body Rubi.Section7_3_6.rubi733r3Expo.result
      Rubi.Section7_3_6.rubi733r3Expo.integrals
  intro env hcs t hF
  simp [Rubi.Section7_3_6.rubi733r3Expo, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "n" = n at *
  simp only [K.pow_neg_one] at *
  simp only [pow_r, def_r, exp_r, at_r, atd_r] at *
  have hu := hF
  have hp := hu.mono fun x h => pos_of h
  refine ⟨⟨hp.mono fun x h => Or.inl h.1, hp.mono fun x h => Or.inl h.2,
    hp.mono fun x h => Or.inl (Real.rpow_pos_of_pos h.2 _).ne'⟩, fun Φ h => ?_⟩
  obtain ⟨s, r⟩ := hp.self_of_nhds
  refine h.congr_deriv ?_
  rw [exp_artanh n s r]

/-- 7.3.6 #8: `exp (n artanh (a x))` is `(1 + a x)^(n/2) (1 - a x)^(-n/2)`. -/
theorem rubi733r8_holdsF_real : Rubi.Section7_3_6.rubi733r8.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_3_6.rubi733r8.conditions
    Rubi.Section7_3_6.rubi733r8.body Rubi.Section7_3_6.rubi733r8.result
      Rubi.Section7_3_6.rubi733r8.integrals
  intro env hcs t hF
  simp [Rubi.Section7_3_6.rubi733r8, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "u" = u at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, exp_r, at_r, atd_r, lt_r] at *
  obtain ⟨h1, hu⟩ := hF
  have hp := hu.mono fun x h => pos_of h
  refine ⟨⟨⟨h1, hp.mono fun x h => Or.inl h.1⟩, hp.mono fun x h => Or.inl h.2,
    hp.mono fun x h => Or.inl (Real.rpow_pos_of_pos h.2 _).ne'⟩, fun Φ h => ?_⟩
  obtain ⟨s, r⟩ := hp.self_of_nhds
  refine h.congr_deriv ?_
  rw [exp_artanh n s r]
  ring

/-- 7.3.6 #11: `exp (n artanh (a x))` is `(1 + a x)^(n/2) (1 - a x)^(-n/2)`. -/
theorem rubi733r11_holdsF_real : Rubi.Section7_3_6.rubi733r11.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_3_6.rubi733r11.conditions
    Rubi.Section7_3_6.rubi733r11.body Rubi.Section7_3_6.rubi733r11.result
      Rubi.Section7_3_6.rubi733r11.integrals
  intro env hcs t hF
  simp [Rubi.Section7_3_6.rubi733r11, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "u" = u at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, exp_r, at_r, atd_r, lt_r] at *
  obtain ⟨h1, hu⟩ := hF
  have hp := hu.mono fun x h => pos_of h
  refine ⟨⟨⟨h1, hp.mono fun x h => Or.inl h.1⟩, hp.mono fun x h => Or.inl h.2,
    hp.mono fun x h => Or.inl (Real.rpow_pos_of_pos h.2 _).ne'⟩, fun Φ h => ?_⟩
  obtain ⟨s, r⟩ := hp.self_of_nhds
  refine h.congr_deriv ?_
  rw [exp_artanh n s r]
  ring

/-- 7.3.6 #16: `(c + d x²)^p exp (n artanh (a x))` with `d = -a² c`. -/
theorem rubi733r16Expo_holdsF_real : Rubi.Section7_3_6.rubi733r16Expo.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    Rubi.Section7_3_6.rubi733r16Expo.conditions
    Rubi.Section7_3_6.rubi733r16Expo.body Rubi.Section7_3_6.rubi733r16Expo.result
      Rubi.Section7_3_6.rubi733r16Expo.integrals
  intro env hcs t hF
  simp [Rubi.Section7_3_6.rubi733r16Expo, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, exp_r, at_r, atd_r, lt_r] at *
  obtain ⟨h2, hu⟩ := hF
  obtain ⟨hcd, hc, -, -, -⟩ := hcs
  have hi : ∃ k : ℤ, p = k := hc.imp fun k h => (Interp.real.toInt?_eq _ _).1 h
  have hc' : (∃ k : ℤ, p = k) ∨ 0 < c := Or.inl hi
  have hp := hu.mono fun x h => pos_of h
  have hd : d = -(a ^ 2 * c) := by linarith
  have fac : ∀ x, c + d * x ^ 2 = c * ((1 + a * x) * (1 + -(a * x))) := by
    intro x
    rw [hd]
    ring
  simp only [fac] at h2
  have c0 : c ≠ 0 := by
    have h := K.ne_zero _ _ h2.self_of_nhds
    exact left_ne_zero_of_mul h
  refine ⟨⟨hp.mono fun x h => Or.inl (by rw [sq_fac]; exact mul_pos h.1 h.2), hp.mono fun x h =>
    Or.inl h.1⟩, fun Φ h => ⟨?_, ?_⟩⟩
  · exact hc'.elim (fun h => Or.inr ⟨c0, h⟩) Or.inl
  obtain ⟨s, r⟩ := hp.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [exp_artanh n s r, fac, mul_pw hc' (mul_pos s r), sq_fac, Real.mul_rpow s.le r.le,
    Real.mul_rpow s.le r.le]
  have en : ∀ w : ℝ, 0 < w → w ^ n = w ^ (n * 2⁻¹) * w ^ (n * 2⁻¹) := fun w hw => by
    rw [← Real.rpow_add hw]
    congr 1
    ring
  rw [en _ s]
  have s1 := (Real.rpow_pos_of_pos s (n * 2⁻¹)).ne'
  have r1 := (Real.rpow_pos_of_pos r (n * 2⁻¹)).ne'
  simp only [Real.rpow_add s, Real.rpow_add r, Real.rpow_neg s.le, Real.rpow_neg r.le]
  generalize (1 + a * t) ^ (n * 2⁻¹) = A at *
  generalize (1 + -(a * t)) ^ (n * 2⁻¹) = B at *
  field_simp

/-- 7.3.6 #17: `(c + d x²)^p exp (n artanh (a x))` with `d = -a² c`. -/
theorem rubi733r17Expo_holdsF_real : Rubi.Section7_3_6.rubi733r17Expo.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    Rubi.Section7_3_6.rubi733r17Expo.conditions
    Rubi.Section7_3_6.rubi733r17Expo.body Rubi.Section7_3_6.rubi733r17Expo.result
      Rubi.Section7_3_6.rubi733r17Expo.integrals
  intro env hcs t hF
  simp [Rubi.Section7_3_6.rubi733r17Expo, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, exp_r, at_r, atd_r, lt_r] at *
  obtain ⟨h2, hu⟩ := hF
  obtain ⟨hcd, hc, -, -, -⟩ := hcs
  have hi : ∃ k : ℤ, p = k := hc.imp fun k h => (Interp.real.toInt?_eq _ _).1 h
  have hc' : (∃ k : ℤ, p = k) ∨ 0 < c := Or.inl hi
  have hp := hu.mono fun x h => pos_of h
  have hd : d = -(a ^ 2 * c) := by linarith
  have fac : ∀ x, c + d * x ^ 2 = c * ((1 + a * x) * (1 + -(a * x))) := by
    intro x
    rw [hd]
    ring
  simp only [fac] at h2
  have c0 : c ≠ 0 := by
    have h := K.ne_zero _ _ h2.self_of_nhds
    exact left_ne_zero_of_mul h
  refine ⟨⟨hp.mono fun x h => Or.inl (by rw [sq_fac]; exact mul_pos h.1 h.2), hp.mono fun x h =>
    Or.inl h.2, hp.mono fun x h => Or.inl (Real.rpow_pos_of_pos h.2 _).ne'⟩, fun Φ h => ⟨?_, ?_⟩⟩
  · exact hc'.elim (fun h => Or.inr ⟨c0, h⟩) Or.inl
  obtain ⟨s, r⟩ := hp.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [exp_artanh n s r, fac, mul_pw hc' (mul_pos s r), sq_fac, Real.mul_rpow s.le r.le,
    Real.mul_rpow s.le r.le]
  have en : ∀ w : ℝ, 0 < w → w ^ n = w ^ (n * 2⁻¹) * w ^ (n * 2⁻¹) := fun w hw => by
    rw [← Real.rpow_add hw]
    congr 1
    ring
  rw [en _ r]
  have s1 := (Real.rpow_pos_of_pos s (n * 2⁻¹)).ne'
  have r1 := (Real.rpow_pos_of_pos r (n * 2⁻¹)).ne'
  simp only [Real.rpow_add s, Real.rpow_add r]
  generalize (1 + a * t) ^ (n * 2⁻¹) = A at *
  generalize (1 + -(a * t)) ^ (n * 2⁻¹) = B at *
  field_simp

/-- 7.3.6 #26: `(c + d x²)^p exp (n artanh (a x))` with `d = -a² c`. -/
theorem rubi733r26_holdsF_real : Rubi.Section7_3_6.rubi733r26.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_3_6.rubi733r26.conditions
    Rubi.Section7_3_6.rubi733r26.body Rubi.Section7_3_6.rubi733r26.result
      Rubi.Section7_3_6.rubi733r26.integrals
  intro env hcs t hF
  simp [Rubi.Section7_3_6.rubi733r26, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, exp_r, at_r, atd_r, lt_r] at *
  obtain ⟨⟨h1, h2⟩, hu⟩ := hF
  obtain ⟨hcd, hc, -, -, -⟩ := hcs
  have hc' : (∃ k : ℤ, p = k) ∨ 0 < c :=
    hc.imp (fun h => h.imp fun k h => (Interp.real.toInt?_eq _ _).1 h) id
  have hp := hu.mono fun x h => pos_of h
  have hd : d = -(a ^ 2 * c) := by linarith
  have fac : ∀ x, c + d * x ^ 2 = c * ((1 + a * x) * (1 + -(a * x))) := by
    intro x
    rw [hd]
    ring
  simp only [fac] at h2
  have c0 : c ≠ 0 := by
    have h := K.ne_zero _ _ h2.self_of_nhds
    exact left_ne_zero_of_mul h
  refine ⟨⟨⟨h1, hp.mono fun x h => Or.inl (by rw [sq_fac]; exact mul_pos h.1 h.2)⟩, hp.mono fun x h
    => Or.inl h.1⟩, fun Φ h => ⟨?_, ?_⟩⟩
  · exact hc'.elim (fun h => Or.inr ⟨c0, h⟩) Or.inl
  obtain ⟨s, r⟩ := hp.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [exp_artanh n s r, fac, mul_pw hc' (mul_pos s r), sq_fac, Real.mul_rpow s.le r.le,
    Real.mul_rpow s.le r.le]
  have en : ∀ w : ℝ, 0 < w → w ^ n = w ^ (n * 2⁻¹) * w ^ (n * 2⁻¹) := fun w hw => by
    rw [← Real.rpow_add hw]
    congr 1
    ring
  rw [en _ s]
  have s1 := (Real.rpow_pos_of_pos s (n * 2⁻¹)).ne'
  have r1 := (Real.rpow_pos_of_pos r (n * 2⁻¹)).ne'
  simp only [Real.rpow_add s, Real.rpow_add r, Real.rpow_neg s.le, Real.rpow_neg r.le]
  generalize (1 + a * t) ^ (n * 2⁻¹) = A at *
  generalize (1 + -(a * t)) ^ (n * 2⁻¹) = B at *
  field_simp

/-- 7.3.6 #27: `(c + d x²)^p exp (n artanh (a x))` with `d = -a² c`. -/
theorem rubi733r27_holdsF_real : Rubi.Section7_3_6.rubi733r27.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_3_6.rubi733r27.conditions
    Rubi.Section7_3_6.rubi733r27.body Rubi.Section7_3_6.rubi733r27.result
      Rubi.Section7_3_6.rubi733r27.integrals
  intro env hcs t hF
  simp [Rubi.Section7_3_6.rubi733r27, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, exp_r, at_r, atd_r, lt_r] at *
  obtain ⟨⟨h1, h2⟩, hu⟩ := hF
  obtain ⟨hcd, hc, -, -, -⟩ := hcs
  have hc' : (∃ k : ℤ, p = k) ∨ 0 < c :=
    hc.imp (fun h => h.imp fun k h => (Interp.real.toInt?_eq _ _).1 h) id
  have hp := hu.mono fun x h => pos_of h
  have hd : d = -(a ^ 2 * c) := by linarith
  have fac : ∀ x, c + d * x ^ 2 = c * ((1 + a * x) * (1 + -(a * x))) := by
    intro x
    rw [hd]
    ring
  simp only [fac] at h2
  have c0 : c ≠ 0 := by
    have h := K.ne_zero _ _ h2.self_of_nhds
    exact left_ne_zero_of_mul h
  refine ⟨⟨⟨h1, hp.mono fun x h => Or.inl (by rw [sq_fac]; exact mul_pos h.1 h.2)⟩, hp.mono fun x h
    => Or.inl h.2, hp.mono fun x h => Or.inl (Real.rpow_pos_of_pos h.2 _).ne'⟩, fun Φ h => ⟨?_, ?_⟩⟩
  · exact hc'.elim (fun h => Or.inr ⟨c0, h⟩) Or.inl
  obtain ⟨s, r⟩ := hp.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [exp_artanh n s r, fac, mul_pw hc' (mul_pos s r), sq_fac, Real.mul_rpow s.le r.le,
    Real.mul_rpow s.le r.le]
  have en : ∀ w : ℝ, 0 < w → w ^ n = w ^ (n * 2⁻¹) * w ^ (n * 2⁻¹) := fun w hw => by
    rw [← Real.rpow_add hw]
    congr 1
    ring
  rw [en _ r]
  have s1 := (Real.rpow_pos_of_pos s (n * 2⁻¹)).ne'
  have r1 := (Real.rpow_pos_of_pos r (n * 2⁻¹)).ne'
  simp only [Real.rpow_add s, Real.rpow_add r]
  generalize (1 + a * t) ^ (n * 2⁻¹) = A at *
  generalize (1 + -(a * t)) ^ (n * 2⁻¹) = B at *
  field_simp

/-- 7.3.6 #19: no point qualifies, since `c + d x² ≤ 0` and `p` is not an integer. -/
theorem rubi733r19Expo_holdsF_real : Rubi.Section7_3_6.rubi733r19Expo.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    Rubi.Section7_3_6.rubi733r19Expo.conditions
    Rubi.Section7_3_6.rubi733r19Expo.body Rubi.Section7_3_6.rubi733r19Expo.result
      Rubi.Section7_3_6.rubi733r19Expo.integrals
  intro env hcs t hF
  simp [Rubi.Section7_3_6.rubi733r19Expo, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, exp_r, at_r, atd_r, lt_r] at *
  obtain ⟨h2, hu⟩ := hF
  exfalso
  obtain ⟨hcd, hni, hc, -, -⟩ := hcs
  have hp := hu.mono fun x h => pos_of h
  have hd : d = -(a ^ 2 * c) := by linarith
  have fac : ∀ x, c + d * x ^ 2 = c * ((1 + a * x) * (1 + -(a * x))) := by
    intro x
    rw [hd]
    ring
  simp only [fac] at h2
  obtain ⟨s, r⟩ := hp.self_of_nhds
  rcases h2.self_of_nhds with h | ⟨-, k, hk⟩
  · have hw := mul_pos s r
    rcases hc with hc | hc
    · exact absurd h (by nlinarith)
    · simp [← hc] at h
  · exact hni k ((Interp.real.toInt?_eq _ _).2 hk)

/-- 7.3.6 #20: no point qualifies, since `c + d x² ≤ 0` and `p` is not an integer. -/
theorem rubi733r20Expo_holdsF_real : Rubi.Section7_3_6.rubi733r20Expo.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    Rubi.Section7_3_6.rubi733r20Expo.conditions
    Rubi.Section7_3_6.rubi733r20Expo.body Rubi.Section7_3_6.rubi733r20Expo.result
      Rubi.Section7_3_6.rubi733r20Expo.integrals
  intro env hcs t hF
  simp [Rubi.Section7_3_6.rubi733r20Expo, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, exp_r, at_r, atd_r, lt_r] at *
  obtain ⟨h2, hu⟩ := hF
  exfalso
  obtain ⟨hcd, hni, hc, -, -⟩ := hcs
  have hp := hu.mono fun x h => pos_of h
  have hd : d = -(a ^ 2 * c) := by linarith
  have fac : ∀ x, c + d * x ^ 2 = c * ((1 + a * x) * (1 + -(a * x))) := by
    intro x
    rw [hd]
    ring
  simp only [fac] at h2
  obtain ⟨s, r⟩ := hp.self_of_nhds
  rcases h2.self_of_nhds with h | ⟨-, k, hk⟩
  · have hw := mul_pos s r
    rcases hc with hc | hc
    · exact absurd h (by nlinarith)
    · simp [← hc] at h
  · exact hni k ((Interp.real.toInt?_eq _ _).2 hk)

/-- 7.3.6 #29: no point qualifies, since `c + d x² ≤ 0` and `p` is not an integer. -/
theorem rubi733r29_holdsF_real : Rubi.Section7_3_6.rubi733r29.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_3_6.rubi733r29.conditions
    Rubi.Section7_3_6.rubi733r29.body Rubi.Section7_3_6.rubi733r29.result
      Rubi.Section7_3_6.rubi733r29.integrals
  intro env hcs t hF
  simp [Rubi.Section7_3_6.rubi733r29, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, exp_r, at_r, atd_r, lt_r] at *
  obtain ⟨⟨h1, h2⟩, hu⟩ := hF
  exfalso
  obtain ⟨hcd, hni, hc, -, -⟩ := hcs
  have hp := hu.mono fun x h => pos_of h
  have hd : d = -(a ^ 2 * c) := by linarith
  have fac : ∀ x, c + d * x ^ 2 = c * ((1 + a * x) * (1 + -(a * x))) := by
    intro x
    rw [hd]
    ring
  simp only [fac] at h2
  obtain ⟨s, r⟩ := hp.self_of_nhds
  rcases h2.self_of_nhds with h | ⟨-, k, hk⟩
  · have hw := mul_pos s r
    rcases hc with hc | hc
    · exact absurd h (by nlinarith)
    · simp [← hc] at h
  · exact hni k ((Interp.real.toInt?_eq _ _).2 hk)

/-- 7.3.6 #30: no point qualifies, since `c + d x² ≤ 0` and `p` is not an integer. -/
theorem rubi733r30_holdsF_real : Rubi.Section7_3_6.rubi733r30.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_3_6.rubi733r30.conditions
    Rubi.Section7_3_6.rubi733r30.body Rubi.Section7_3_6.rubi733r30.result
      Rubi.Section7_3_6.rubi733r30.integrals
  intro env hcs t hF
  simp [Rubi.Section7_3_6.rubi733r30, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, exp_r, at_r, atd_r, lt_r] at *
  obtain ⟨⟨h1, h2⟩, hu⟩ := hF
  exfalso
  obtain ⟨hcd, hni, hc, -, -⟩ := hcs
  have hp := hu.mono fun x h => pos_of h
  have hd : d = -(a ^ 2 * c) := by linarith
  have fac : ∀ x, c + d * x ^ 2 = c * ((1 + a * x) * (1 + -(a * x))) := by
    intro x
    rw [hd]
    ring
  simp only [fac] at h2
  obtain ⟨s, r⟩ := hp.self_of_nhds
  rcases h2.self_of_nhds with h | ⟨-, k, hk⟩
  · have hw := mul_pos s r
    rcases hc with hc | hc
    · exact absurd h (by nlinarith)
    · simp [← hc] at h
  · exact hni k ((Interp.real.toInt?_eq _ _).2 hk)

/-- Where `artanh (a x)⁻¹` is defined, `(a x)² > 1`. -/
private theorem inv_sq {a x : ℝ} (h0 : a * x ≠ 0) (h : -1 < (a * x)⁻¹ ∧ (a * x)⁻¹ < 1) :
    0 < (a * x) ^ 2 - 1 := by
  have h1 : (a * x)⁻¹ ^ 2 < 1 := by nlinarith [h.1, h.2]
  have h2 : 0 < (a * x) ^ 2 := by positivity
  have h3 : (a * x)⁻¹ ^ 2 * (a * x) ^ 2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ h0, one_pow]
  nlinarith

private theorem ne_of_inv {a x : ℝ} (h : ¬a = 0 ∧ ¬x = 0 ∨
    (0 < a * x ∨ a * x ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k)) : a * x ≠ 0 :=
  h.elim (fun h => mul_ne_zero h.1 h.2) fun h => h.elim (fun h => h.ne') fun h => h.1

private theorem exp_inv_d {a t : ℝ} (n : ℝ) (h0 : a * t ≠ 0)
    (h : -1 < (a * t)⁻¹ ∧ (a * t)⁻¹ < 1) :
    HasDerivAt (fun v => Real.exp (n * Real.artanh (a * v)⁻¹))
      (Real.exp (n * Real.artanh (a * t)⁻¹) * (-(n * a) * ((a * t) ^ 2 - 1)⁻¹)) t := by
  have hi : HasDerivAt (fun v => (a * v)⁻¹) (-a / (a * t) ^ 2) t := by
    simpa using ((hasDerivAt_id' t).const_mul a).fun_inv h0
  have hb := InvCalc.real.arctanh _ h
  have hd := ((hb.comp t hi).const_mul n).exp
  refine hd.congr_deriv ?_
  have h2 := (inv_sq h0 h).ne'
  have h3 := InvCalc.real.arctanh_ne _ h
  change Real.exp (n * Real.artanh (a * t)⁻¹) * _ = _
  generalize Real.artanh (a * t)⁻¹ = X
  congr 1
  generalize a * t = w at *
  have e : 1 - w⁻¹ ^ 2 = (w ^ 2 - 1) * (w ^ 2)⁻¹ := by field_simp
  rw [e]
  field_simp

private theorem three_half {y : ℝ} (h : 0 ≤ y) : y ^ (3 * 2⁻¹ : ℝ) = Real.sqrt y ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h]
  norm_num

private theorem not_int {n : ℝ} (h : ∀ x : ℤ, ¬Interp.real.toInt? n = some x) (k : ℤ) : n ≠ k :=
  fun e => h k ((Interp.real.toInt?_eq _ _).2 e)

/-- 7.3.3 #52: `exp (n artanh (1/(a x))) (c + d x)^(n/2)` with `d = -a c`. -/
theorem rubi733r52_holdsF_real : Rubi.Section7_3_3List.rubi733r52.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivHoldsUnderF Interp.real PowerExt.real "x"
    Rubi.Section7_3_3List.rubi733r52.conditions
    Rubi.Section7_3_3List.rubi733r52.body Rubi.Section7_3_3List.rubi733r52.result
  intro env hcs t hF
  simp [Rubi.Section7_3_3List.rubi733r52, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  simp only [pow_r, def_r, exp_r, at_r, atd_r] at *
  obtain ⟨h1, h2, hu⟩ := hF
  obtain ⟨hcd, hpn, hn⟩ := hcs
  have hw := ne_of_inv h2.self_of_nhds
  have a0 : a ≠ 0 := left_ne_zero_of_mul hw
  have p1 : p + 1 ≠ 0 := by
    intro h0
    refine not_int hn (-1) ?_
    push_cast
    linarith
  have hq := inv_sq hw hu.self_of_nhds
  have b0 : c + d * t ≠ 0 := K.ne_zero _ _ h1.self_of_nhds
  refine ⟨⟨⟨h1, h2, hu⟩, Or.inl ⟨a0, p1⟩⟩, ?_⟩
  have e1 := K.hasDerivAt_comp' (f := fun v => c + d * v) h1.self_of_nhds
    (((hasDerivAt_id' t).const_mul d).const_add c)
  simp only [pow_r] at e1
  refine (((((((hasDerivAt_id' t).const_mul a).const_add 1).fun_mul e1).fun_mul
    (exp_inv_d n hw hu.self_of_nhds))).mul_const _).congr_deriv ?_
  generalize Real.exp (n * Real.artanh (a * t)⁻¹) = X
  generalize (c + d * t) ^ p = W
  have hd : d = -(a * c) := by linarith
  have hn2 : n = 2 * p := by linarith
  subst hd hn2
  have c0 : c ≠ 0 := by
    rintro rfl
    simp at b0
  have q1 : a * t - 1 ≠ 0 := by
    intro h
    apply b0
    linear_combination -c * h
  have q2 : a * t + 1 ≠ 0 := by
    intro h
    have : (a * t) ^ 2 - 1 = 0 := by linear_combination (a * t - 1) * h
    exact hq.ne' this
  have q3 : (a * t) ^ 2 - 1 = (a * t - 1) * (a * t + 1) := by ring
  have q4 : c + -(a * c) * t = -c * (a * t - 1) := by ring
  rw [q3, q4]
  field_simp
  ring

/-- 7.3.6 #56: `exp (n artanh (1/(a x))) (c + d x)^(n/2)` with `d = -a c`. -/
theorem r736c56_holdsF_real : Rubi.Section7_3_6.r736c56.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivHoldsUnderF Interp.real PowerExt.real "x" Rubi.Section7_3_6.r736c56.conditions
    Rubi.Section7_3_6.r736c56.body Rubi.Section7_3_6.r736c56.result
  intro env hcs t hF
  simp [Rubi.Section7_3_6.r736c56, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  simp only [pow_r, def_r, exp_r, at_r, atd_r] at *
  obtain ⟨h1, h2, hu⟩ := hF
  obtain ⟨hcd, hn, hpn⟩ := hcs
  have hw := ne_of_inv h2.self_of_nhds
  have a0 : a ≠ 0 := left_ne_zero_of_mul hw
  have p1 : p + 1 ≠ 0 := by
    intro h0
    refine not_int hn (-1) ?_
    push_cast
    linarith
  have hq := inv_sq hw hu.self_of_nhds
  have b0 : c + d * t ≠ 0 := K.ne_zero _ _ h1.self_of_nhds
  refine ⟨⟨⟨h1, h2, hu⟩, Or.inl ⟨a0, p1⟩⟩, ?_⟩
  have e1 := K.hasDerivAt_comp' (f := fun v => c + d * v) h1.self_of_nhds
    (((hasDerivAt_id' t).const_mul d).const_add c)
  simp only [pow_r] at e1
  refine (((((((hasDerivAt_id' t).const_mul a).const_add 1).fun_mul e1).fun_mul
    (exp_inv_d n hw hu.self_of_nhds))).mul_const _).congr_deriv ?_
  generalize Real.exp (n * Real.artanh (a * t)⁻¹) = X
  generalize (c + d * t) ^ p = W
  have hd : d = -(a * c) := by linarith
  have hn2 : n = 2 * p := by linarith
  subst hd hn2
  have c0 : c ≠ 0 := by
    rintro rfl
    simp at b0
  have q1 : a * t - 1 ≠ 0 := by
    intro h
    apply b0
    linear_combination -c * h
  have q2 : a * t + 1 ≠ 0 := by
    intro h
    have : (a * t) ^ 2 - 1 = 0 := by linear_combination (a * t - 1) * h
    exact hq.ne' this
  have q3 : (a * t) ^ 2 - 1 = (a * t - 1) * (a * t + 1) := by ring
  have q4 : c + -(a * c) * t = -c * (a * t - 1) := by ring
  rw [q3, q4]
  field_simp
  ring

/-- 7.3.6 #61: `exp (n artanh (1/(a x))) / (c + d x²)` with `d = -a² c`. -/
theorem rubi733r61_holdsF_real : Rubi.Section7_3_6.rubi733r61.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivHoldsUnderF Interp.real PowerExt.real "x" Rubi.Section7_3_6.rubi733r61.conditions
    Rubi.Section7_3_6.rubi733r61.body Rubi.Section7_3_6.rubi733r61.result
  intro env hcs t hF
  simp [Rubi.Section7_3_6.rubi733r61, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [def_r, exp_r, at_r, atd_r] at *
  obtain ⟨⟨h2, hu⟩, h3⟩ := hF
  obtain ⟨hcd, hn⟩ := hcs
  have hw := ne_of_inv h2.self_of_nhds
  have a0 : a ≠ 0 := left_ne_zero_of_mul hw
  have hq := inv_sq hw hu.self_of_nhds
  have hd : d = -(a ^ 2 * c) := by linarith
  have n0 : n ≠ 0 := by
    rintro rfl
    exact not_int hn 0 (by simp)
  have b0 : c + d * t ^ 2 ≠ 0 := h3.self_of_nhds.elim id (K.ne_zero _ _)
  have c0 : c ≠ 0 := by
    rintro rfl
    simp [hd] at b0
  refine ⟨⟨⟨h2, hu⟩, Or.inl ⟨⟨a0, c0⟩, n0⟩⟩, ?_⟩
  refine ((exp_inv_d n hw hu.self_of_nhds).mul_const _).congr_deriv ?_
  generalize Real.exp (n * Real.artanh (a * t)⁻¹) = X
  have q : c + d * t ^ 2 = -c * ((a * t) ^ 2 - 1) := by
    rw [hd]
    ring
  rw [q]
  have q0 := hq.ne'
  generalize (a * t) ^ 2 - 1 = Q at *
  field_simp

/-- 7.3.6 #62: `exp (n artanh (1/(a x))) / (c + d x²)^(3/2)` with `d = -a² c`. -/
theorem rubi733r62_holdsF_real : Rubi.Section7_3_6.rubi733r62.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivHoldsUnderF Interp.real PowerExt.real "x" Rubi.Section7_3_6.rubi733r62.conditions
    Rubi.Section7_3_6.rubi733r62.body Rubi.Section7_3_6.rubi733r62.result
  intro env hcs t hF
  simp [Rubi.Section7_3_6.rubi733r62, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, exp_r, at_r, atd_r] at *
  obtain ⟨⟨h2, hu⟩, h3, h4⟩ := hF
  obtain ⟨hcd, hn⟩ := hcs
  have hw := ne_of_inv h2.self_of_nhds
  have a0 : a ≠ 0 := left_ne_zero_of_mul hw
  have hq := inv_sq hw hu.self_of_nhds
  have hd : d = -(a ^ 2 * c) := by linarith
  have n1 : n ^ 2 + -1 ≠ 0 := by
    intro h
    have h' : (n - 1) * (n + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h' with h | h
    · exact not_int hn 1 (by push_cast; linarith)
    · exact not_int hn (-1) (by push_cast; linarith)
  have hni : ∀ k : ℤ, (3 * 2⁻¹ : ℝ) ≠ k := by
    intro k h
    have h' : (3 : ℝ) = ((2 * k : ℤ) : ℝ) := by
      push_cast
      linarith
    have h'' : (3 : ℤ) = 2 * k := by exact_mod_cast h'
    omega
  have hpos : ∀ᶠ x in 𝓝 t, 0 < c + d * x ^ 2 := by
    filter_upwards [h3] with x h
    rcases h with ⟨k, hk, -⟩ | h | ⟨-, k, hk⟩
    · exact absurd ((Interp.real.toInt?_eq _ _).1 hk) (hni k)
    · exact h
    · exact absurd hk (hni k)
  have b0 := hpos.self_of_nhds
  have c0 : c ≠ 0 := by
    rintro rfl
    simp [hd] at b0
  have two : Interp.real.toInt? 2 = some 2 := (Interp.real.toInt?_eq _ _).2 (by norm_num)
  refine ⟨⟨⟨h2, hu⟩, hpos.mono fun x h => ⟨two, h.le⟩,
    hpos.mono fun x h => Or.inl ⟨⟨⟨a0, c0⟩, n1⟩, (Real.sqrt_pos.2 h).ne'⟩⟩, ?_⟩
  change HasDerivAt (fun v => (n + -(a * v)) * Real.exp (n * Real.artanh (a * v)⁻¹) *
    (a * c * (n ^ 2 + -1) * Real.sqrt (c + d * v ^ 2))⁻¹) _ t
  have r0 := Real.sqrt_pos.2 b0
  have r2 := Real.sq_sqrt b0.le
  have hs := (((((hasDerivAt_id' t).fun_pow 2).const_mul d).const_add c)).sqrt b0.ne'
  have hb : HasDerivAt (fun v : ℝ => (n + -(a * v))) (-a) t := by
    simpa using (((hasDerivAt_id' t).const_mul a).fun_neg).const_add n
  refine ((hb.fun_mul (exp_inv_d n hw hu.self_of_nhds)).fun_mul
    ((hs.const_mul (a * c * (n ^ 2 + -1))).fun_inv
      (mul_ne_zero (mul_ne_zero (mul_ne_zero a0 c0) n1) r0.ne'))).congr_deriv ?_
  have e3 := three_half b0.le
  rw [e3]
  generalize Real.exp (n * Real.artanh (a * t)⁻¹) = X
  have q : c + d * t ^ 2 = -c * ((a * t) ^ 2 - 1) := by
    rw [hd]
    ring
  have q0 := hq.ne'
  have r1 := r0.ne'
  generalize Real.sqrt (c + d * t ^ 2) = R at *
  have q5 : (a * t) ^ 2 - 1 = -(R ^ 2 * c⁻¹) := by
    rw [r2, q]
    field_simp
  rw [q5]
  subst hd
  field_simp
  first
    | grind

/-- 7.3.6 #64: `x exp (n artanh (1/(a x))) / (c + d x²)^(3/2)` with `d = -a² c`. -/
theorem rubi733r64_holdsF_real : Rubi.Section7_3_6.rubi733r64.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivHoldsUnderF Interp.real PowerExt.real "x" Rubi.Section7_3_6.rubi733r64.conditions
    Rubi.Section7_3_6.rubi733r64.body Rubi.Section7_3_6.rubi733r64.result
  intro env hcs t hF
  simp [Rubi.Section7_3_6.rubi733r64, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, exp_r, at_r, atd_r] at *
  obtain ⟨⟨h2, hu⟩, h3, h4⟩ := hF
  obtain ⟨hcd, hn⟩ := hcs
  have hw := ne_of_inv h2.self_of_nhds
  have a0 : a ≠ 0 := left_ne_zero_of_mul hw
  have hq := inv_sq hw hu.self_of_nhds
  have hd : d = -(a ^ 2 * c) := by linarith
  have n1 : n ^ 2 + -1 ≠ 0 := by
    intro h
    have h' : (n - 1) * (n + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h' with h | h
    · exact not_int hn 1 (by push_cast; linarith)
    · exact not_int hn (-1) (by push_cast; linarith)
  have hni : ∀ k : ℤ, (3 * 2⁻¹ : ℝ) ≠ k := by
    intro k h
    have h' : (3 : ℝ) = ((2 * k : ℤ) : ℝ) := by
      push_cast
      linarith
    have h'' : (3 : ℤ) = 2 * k := by exact_mod_cast h'
    omega
  have hpos : ∀ᶠ x in 𝓝 t, 0 < c + d * x ^ 2 := by
    filter_upwards [h3] with x h
    rcases h with ⟨k, hk, -⟩ | h | ⟨-, k, hk⟩
    · exact absurd ((Interp.real.toInt?_eq _ _).1 hk) (hni k)
    · exact h
    · exact absurd hk (hni k)
  have b0 := hpos.self_of_nhds
  have c0 : c ≠ 0 := by
    rintro rfl
    simp [hd] at b0
  have two : Interp.real.toInt? 2 = some 2 := (Interp.real.toInt?_eq _ _).2 (by norm_num)
  refine ⟨⟨⟨h2, hu⟩, hpos.mono fun x h => ⟨two, h.le⟩,
    hpos.mono fun x h => Or.inl ⟨⟨⟨pow_ne_zero 2 a0, c0⟩, n1⟩, (Real.sqrt_pos.2 h).ne'⟩⟩, ?_⟩
  change HasDerivAt (fun v => (a * n * v + -1) * Real.exp (n * Real.artanh (a * v)⁻¹) *
    (a ^ 2 * c * (n ^ 2 + -1) * Real.sqrt (c + d * v ^ 2))⁻¹) _ t
  have r0 := Real.sqrt_pos.2 b0
  have r2 := Real.sq_sqrt b0.le
  have hs := (((((hasDerivAt_id' t).fun_pow 2).const_mul d).const_add c)).sqrt b0.ne'
  have hb : HasDerivAt (fun v : ℝ => (a * n * v + -1)) (a * n) t := by
    simpa using ((hasDerivAt_id' t).const_mul (a * n)).add_const (-1)
  refine ((hb.fun_mul (exp_inv_d n hw hu.self_of_nhds)).fun_mul
    ((hs.const_mul (a ^ 2 * c * (n ^ 2 + -1))).fun_inv
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 a0) c0) n1) r0.ne'))).congr_deriv ?_
  have e3 := three_half b0.le
  rw [e3]
  generalize Real.exp (n * Real.artanh (a * t)⁻¹) = X
  have q : c + d * t ^ 2 = -c * ((a * t) ^ 2 - 1) := by
    rw [hd]
    ring
  have q0 := hq.ne'
  have r1 := r0.ne'
  generalize Real.sqrt (c + d * t ^ 2) = R at *
  have q5 : (a * t) ^ 2 - 1 = -(R ^ 2 * c⁻¹) := by
    rw [r2, q]
    field_simp
  rw [q5]
  subst hd
  field_simp
  first
    | grind

/-- 7.3.3 #2: `exp (n artanh (a x))` is `(1 + a x)^(n/2) (1 - a x)^(-n/2)`. -/
theorem rubi733r2Expo_holdsF_real : Rubi.Section7_3_3List.rubi733r2Expo.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    Rubi.Section7_3_3List.rubi733r2Expo.conditions
    Rubi.Section7_3_3List.rubi733r2Expo.body Rubi.Section7_3_3List.rubi733r2Expo.result
      Rubi.Section7_3_3List.rubi733r2Expo.integrals
  intro env hcs t hF
  simp [Rubi.Section7_3_3List.rubi733r2Expo, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, exp_r, at_r, atd_r] at *
  obtain ⟨h1, hu⟩ := hF
  have hp := hu.mono fun x h => pos_of h
  have hq : ∀ᶠ x in 𝓝 t, 0 < 1 + -(a ^ 2 * x ^ 2) :=
    hp.mono fun x h => by
      rw [sq_fac]
      exact mul_pos h.1 h.2
  have two : Interp.real.toInt? 2 = some 2 := (Interp.real.toInt?_eq _ _).2 (by norm_num)
  refine ⟨⟨⟨h1, hp.mono fun x h => Or.inl h.1⟩, ⟨hp.mono fun x h => Or.inl h.2,
    hq.mono fun x h => ⟨two, h.le⟩⟩, ?_⟩, fun Φ h => ?_⟩
  · filter_upwards [hp, hq] with x h h'
    exact Or.inl ⟨(Real.rpow_pos_of_pos h.2 _).ne', (Real.sqrt_pos.2 h').ne'⟩
  obtain ⟨s, r⟩ := hp.self_of_nhds
  refine h.congr_deriv ?_
  change _ * (_ * Real.sqrt _)⁻¹ = _
  have e1 : (n + 1) * 2⁻¹ = n * 2⁻¹ + 1 / 2 := by ring
  have e2 : n * 2⁻¹ = (n + -1) * 2⁻¹ + 1 / 2 := by ring
  rw [exp_artanh n s r, sq_fac, Real.sqrt_mul s.le, e1, Real.rpow_add s, ← Real.sqrt_eq_rpow]
  have e3 : (1 + -(a * t)) ^ (n * 2⁻¹) =
      (1 + -(a * t)) ^ ((n + -1) * 2⁻¹) * Real.sqrt (1 + -(a * t)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add r, ← e2]
  rw [e3]
  have s1 := (Real.sqrt_pos.2 s).ne'
  have r1 := (Real.sqrt_pos.2 r).ne'
  have r2 := (Real.rpow_pos_of_pos r ((n + -1) * 2⁻¹)).ne'
  generalize (1 + -(a * t)) ^ ((n + -1) * 2⁻¹) = A at *
  generalize (1 + a * t) ^ (n * 2⁻¹) = B at *
  generalize Real.sqrt (1 + a * t) = C at *
  generalize Real.sqrt (1 + -(a * t)) = D at *
  field_simp

/-- 7.3.6 #10: `1 ± a x` is `±a x (1 ± 1/(a x))`, with the integer power `n/2`. -/
theorem rubi733r10Expo_holdsF_real : Rubi.Section7_3_6.rubi733r10Expo.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    Rubi.Section7_3_6.rubi733r10Expo.conditions
    Rubi.Section7_3_6.rubi733r10Expo.body Rubi.Section7_3_6.rubi733r10Expo.result
      Rubi.Section7_3_6.rubi733r10Expo.integrals
  intro env hcs t hF
  simp [Rubi.Section7_3_6.rubi733r10Expo, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "u" = u at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, exp_r, at_r, atd_r, lt_r] at *
  obtain ⟨⟨h0, h1⟩, hu⟩ := hF
  obtain ⟨hcd, hni, ⟨k, hk⟩, hc⟩ := hcs
  have hk := (Interp.real.toInt?_eq _ _).1 hk
  have c0 : c ≠ 0 := hc.ne'
  have a0 : a ≠ 0 := by
    rintro rfl
    have : c ^ 2 = 0 := by linarith
    exact c0 (pow_eq_zero_iff two_ne_zero |>.1 this)
  have hx : ∀ᶠ x in 𝓝 t, x ≠ 0 := h0.mono fun x h => h.elim id fun h => h.elim (fun h => h.ne')
    fun h => h.1
  have hp := hu.mono fun x h => pos_of h
  have e0 : ∀ x, x ≠ 0 → c + d * x⁻¹ = c * (1 + d * (c * x)⁻¹) := by
    intro x h
    field_simp
  have hw : ∀ᶠ x in 𝓝 t, 0 < 1 + d * (c * x)⁻¹ := by
    filter_upwards [h1, hx] with x h h'
    have h := h.resolve_right fun h => h.2.elim fun k hk =>
      hni k ((Interp.real.toInt?_eq _ _).2 hk)
    rw [e0 x h'] at h
    exact pos_of_mul_pos_right h hc.le
  have es : ∀ x, x ≠ 0 → 1 + (a * x)⁻¹ = (1 + a * x) * (a * x)⁻¹ := by
    intro x h
    field_simp
    ring
  have er : ∀ x, x ≠ 0 → 1 + -(a * x)⁻¹ = -1 * ((1 + -(a * x)) * (a * x)⁻¹) := by
    intro x h
    field_simp
    ring
  have hs : ∀ᶠ x in 𝓝 t, 1 + (a * x)⁻¹ ≠ 0 := by
    filter_upwards [hx, hp] with x h h'
    rw [es x h]
    exact mul_ne_zero h'.1.ne' (inv_ne_zero (mul_ne_zero a0 h))
  have hr : ∀ᶠ x in 𝓝 t, 1 + -(a * x)⁻¹ ≠ 0 := by
    filter_upwards [hx, hp] with x h h'
    rw [er x h]
    exact mul_ne_zero (by norm_num) (mul_ne_zero h'.2.ne' (inv_ne_zero (mul_ne_zero a0 h)))
  have ha : ∀ᶠ x in 𝓝 t, ¬a = 0 ∧ ¬x = 0 ∨ (0 < a * x ∨ a * x ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k) :=
    hx.mono fun x h => Or.inl ⟨a0, h⟩
  refine ⟨⟨⟨⟨hx.mono fun x h => Or.inl ⟨c0, h⟩, hw.mono fun x h => Or.inl h⟩, ha,
    hs.mono fun x h => Or.inr ⟨h, k, hk⟩⟩, ⟨ha, hr.mono fun x h => Or.inr ⟨h, k, hk⟩⟩,
    hr.mono fun x h => Or.inl ?_⟩, fun Φ h => ⟨⟨Or.inr ⟨by norm_num, k, hk⟩, Or.inl hc⟩, ?_⟩⟩
  · rw [hk, Real.rpow_intCast]
    exact zpow_ne_zero _ h
  obtain ⟨s, r⟩ := hp.self_of_nhds
  have t0 := hx.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [exp_artanh n s r, e0 t t0, Real.mul_rpow hc.le hw.self_of_nhds.le, es t t0, er t t0]
  simp only [hk, Real.rpow_intCast, mul_zpow]
  have s1 := zpow_ne_zero k s.ne'
  have r1 := zpow_ne_zero k r.ne'
  have w1 := zpow_ne_zero k (inv_ne_zero (mul_ne_zero a0 t0))
  have m1 := zpow_ne_zero k (show (-1 : ℝ) ≠ 0 by norm_num)
  generalize (1 + a * t) ^ k = A at *
  generalize (1 + -(a * t)) ^ k = B at *
  generalize (a * t)⁻¹ ^ k = C at *
  generalize (-1 : ℝ) ^ k = D at *
  generalize (1 + d * (c * t)⁻¹) ^ p = E
  generalize c ^ p = G
  field_simp

/-- 7.3.6 #36: no point qualifies, since `c + d/x² < 0` and `p` is not an integer. -/
theorem rubi733r36_holdsF_real : Rubi.Section7_3_6.rubi733r36.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_3_6.rubi733r36.conditions
    Rubi.Section7_3_6.rubi733r36.body Rubi.Section7_3_6.rubi733r36.result
      Rubi.Section7_3_6.rubi733r36.integrals
  intro env hcs t hF
  simp [Rubi.Section7_3_6.rubi733r36, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "u" = u at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, exp_r, at_r, atd_r, lt_r] at *
  obtain ⟨⟨h0, h1⟩, hu⟩ := hF
  exfalso
  obtain ⟨hcd, hni, -, hc⟩ := hcs
  have t2 : t ^ 2 ≠ 0 := h0.self_of_nhds.elim id fun h => h.elim (fun h => h.ne') fun h => h.1
  have h := h1.self_of_nhds.resolve_right fun h => h.2.elim fun k hk =>
    hni k ((Interp.real.toInt?_eq _ _).2 hk)
  have hu := hu.self_of_nhds
  have h2 : (a * t) ^ 2 < 1 := by nlinarith [hu.1, hu.2]
  have t3 : 0 < t ^ 2 := lt_of_le_of_ne (sq_nonneg t) (Ne.symm t2)
  have h3 : 0 < c * t ^ 2 + d := by
    have := mul_pos h t3
    have e : (c + d * (t ^ 2)⁻¹) * t ^ 2 = c * t ^ 2 + d := by
      rw [add_mul, mul_assoc, inv_mul_cancel₀ t2, mul_one]
    rwa [e] at this
  have h4 : 0 ≤ a ^ 2 := sq_nonneg a
  have h5 : a ^ 2 * (c * t ^ 2 + d) = c * ((a * t) ^ 2 - 1) := by linear_combination hcd
  have h6 : c * ((a * t) ^ 2 - 1) < 0 := mul_neg_of_pos_of_neg hc (by linarith)
  have h7 := mul_nonneg h4 h3.le
  linarith

/-- 7.3.3 #53: `c + d x` is `d x (1 + c/(d x))`, with `p` an integer. -/
theorem rubi733r53_holdsF_real : Rubi.Section7_3_3List.rubi733r53.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    Rubi.Section7_3_3List.rubi733r53.conditions
    Rubi.Section7_3_3List.rubi733r53.body Rubi.Section7_3_3List.rubi733r53.result
      Rubi.Section7_3_3List.rubi733r53.integrals
  intro env hcs t hF
  simp [Rubi.Section7_3_3List.rubi733r53, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "u" = u at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, exp_r, at_r, atd_r] at *
  obtain ⟨h1, h2, hu⟩ := hF
  obtain ⟨hcd, -, k, hk⟩ := hcs
  have hk := (Interp.real.toInt?_eq _ _).1 hk
  subst hk
  have hw := h2.mono fun x h => ne_of_inv h
  have a0 : a ≠ 0 := left_ne_zero_of_mul hw.self_of_nhds
  have hx : ∀ᶠ x in 𝓝 t, x ≠ 0 := hw.mono fun x h => right_ne_zero_of_mul h
  have hb : ∀ᶠ x in 𝓝 t, c + d * x ≠ 0 := h1.mono fun x h => K.ne_zero _ _ h
  have d0 : d ≠ 0 := by
    rintro rfl
    have h : a ^ 2 * c ^ 2 = 0 := by linarith
    have hc : c = 0 := by simpa [a0] using h
    exact hb.self_of_nhds (by rw [hc]; ring)
  have e0 : ∀ x, x ≠ 0 → c + d * x = d * (x * (1 + c * (d * x)⁻¹)) := by
    intro x h
    field_simp
    ring
  refine ⟨⟨⟨hx.mono fun x h => Or.inr ⟨h, k, rfl⟩, hx.mono fun x h => Or.inl ⟨d0, h⟩, ?_⟩,
    h2, hu⟩, fun Φ h => ⟨Or.inr ⟨d0, k, rfl⟩, ?_⟩⟩
  · filter_upwards [hx, hb] with x h h'
    rw [e0 x h] at h'
    exact Or.inr ⟨right_ne_zero_of_mul (right_ne_zero_of_mul h'), k, rfl⟩
  refine (h.const_mul _).congr_deriv ?_
  rw [e0 t hx.self_of_nhds]
  simp only [Real.rpow_intCast, mul_zpow]
  ring

/-- 7.3.6 #69: `c + d x²` is `d x² (1 - 1/(a x)²)`, with `p` an integer. -/
theorem rubi733r69_holdsF_real : Rubi.Section7_3_6.rubi733r69.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_3_6.rubi733r69.conditions
    Rubi.Section7_3_6.rubi733r69.body Rubi.Section7_3_6.rubi733r69.result
      Rubi.Section7_3_6.rubi733r69.integrals
  intro env hcs t hF
  simp [Rubi.Section7_3_6.rubi733r69, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "u" = u at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, exp_r, at_r, atd_r] at *
  obtain ⟨h1, h2, hu⟩ := hF
  obtain ⟨hcd, -, k, hk⟩ := hcs
  have hk := (Interp.real.toInt?_eq _ _).1 hk
  subst hk
  have hw := h2.mono fun x h => ne_of_inv h
  have a0 : a ≠ 0 := left_ne_zero_of_mul hw.self_of_nhds
  have hx : ∀ᶠ x in 𝓝 t, x ≠ 0 := hw.mono fun x h => right_ne_zero_of_mul h
  have hb : ∀ᶠ x in 𝓝 t, c + d * x ^ 2 ≠ 0 := h1.mono fun x h => K.ne_zero _ _ h
  have hd : d = -(a ^ 2 * c) := by linarith
  have d0 : d ≠ 0 := by
    intro h0
    have hc : c = 0 := by simpa [a0, h0] using hd
    exact hb.self_of_nhds (by rw [hc, h0]; ring)
  have e0 : ∀ x, x ≠ 0 → c + d * x ^ 2 = d * (x ^ 2 * (1 + -(a ^ 2 * x ^ 2)⁻¹)) := by
    intro x h
    rw [hd]
    field_simp
    ring
  have i1 : 2 * (k : ℝ) = ((2 * k : ℤ) : ℝ) := by
    push_cast
    ring
  refine ⟨⟨⟨hx.mono fun x h => Or.inr ⟨h, 2 * k, i1⟩,
    hx.mono fun x h => Or.inl ⟨pow_ne_zero 2 a0, pow_ne_zero 2 h⟩, ?_⟩, h2, hu⟩,
    fun Φ h => ⟨Or.inr ⟨d0, k, rfl⟩, ?_⟩⟩
  · filter_upwards [hx, hb] with x h h'
    rw [e0 x h] at h'
    exact Or.inr ⟨right_ne_zero_of_mul (right_ne_zero_of_mul h'), k, rfl⟩
  refine (h.const_mul _).congr_deriv ?_
  rw [e0 t hx.self_of_nhds, i1]
  simp only [Real.rpow_intCast, mul_zpow, zpow_mul]
  norm_cast
  ring

/-- 7.3.6 #71: powers of `1 + 1/(a x)` and `1 - 1/(a x)` collected into integer powers. -/
theorem rubi733r71_holdsF_real : Rubi.Section7_3_6.rubi733r71.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Rubi.Section7_3_6.rubi733r71.conditions
    Rubi.Section7_3_6.rubi733r71.body Rubi.Section7_3_6.rubi733r71.result
      Rubi.Section7_3_6.rubi733r71.integrals
  intro env hcs t hF
  simp [Rubi.Section7_3_6.rubi733r71, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "u" = u at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, exp_r, at_r, atd_r, lt_r] at *
  obtain ⟨⟨h0, h1⟩, h2, hu⟩ := hF
  obtain ⟨hcd, -, hc, ⟨k, hk⟩, j, hj⟩ := hcs
  have hk := (Interp.real.toInt?_eq _ _).1 hk
  have hj := (Interp.real.toInt?_eq _ _).1 hj
  have hc' : (∃ k : ℤ, p = k) ∨ 0 < c :=
    hc.imp (fun h => h.imp fun k h => (Interp.real.toInt?_eq _ _).1 h) id
  have hw := h2.mono fun x h => ne_of_inv h
  have a0 : a ≠ 0 := left_ne_zero_of_mul hw.self_of_nhds
  have hx : ∀ᶠ x in 𝓝 t, x ≠ 0 := hw.mono fun x h => right_ne_zero_of_mul h
  have hi : p + -(n * 2⁻¹) = ((k - j : ℤ) : ℝ) := by
    push_cast
    linarith
  have hp := hu.mono fun x h => pos_of h
  have e0 : ∀ x, x ≠ 0 → c + d * (x ^ 2)⁻¹ = c * ((1 + (a * x)⁻¹) * (1 + -(a * x)⁻¹)) := by
    intro x h
    have hc : c = -(a ^ 2 * d) := by linarith
    rw [hc]
    field_simp
    ring
  have es : ∀ x, x ≠ 0 → 1 + a * x = a * x * (1 + (a * x)⁻¹) := by
    intro x h
    field_simp
    ring
  have er : ∀ x, x ≠ 0 → -1 + a * x = a * x * (1 + -(a * x)⁻¹) := by
    intro x h
    field_simp
    ring
  have c0 : c ≠ 0 := by
    have h := K.ne_zero _ _ h1.self_of_nhds
    rw [e0 t hx.self_of_nhds] at h
    exact left_ne_zero_of_mul h
  refine ⟨⟨⟨⟨hx.mono fun x h => Or.inr ⟨h, k, hk⟩, hx.mono fun x h => Or.inl ?_⟩, ?_⟩, ?_⟩,
    fun Φ h => ⟨⟨hc'.elim (fun h => Or.inr ⟨c0, h⟩) Or.inl, Or.inr ⟨a0, k, hk⟩, Or.inl ?_⟩, ?_⟩⟩
  · rw [hk, Real.rpow_intCast]
    exact zpow_ne_zero _ h
  · filter_upwards [hx, hp] with x h h'
    rw [er x h]
    exact Or.inr ⟨mul_ne_zero (mul_ne_zero a0 h) h'.2.ne', k - j, hi⟩
  · filter_upwards [hx, hp] with x h h'
    rw [es x h]
    exact Or.inr ⟨mul_ne_zero (mul_ne_zero a0 h) h'.1.ne', j, hj⟩
  · rw [hk, Real.rpow_intCast]
    exact zpow_ne_zero _ a0
  obtain ⟨s, r⟩ := hp.self_of_nhds
  have t0 := hx.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  have b1 : (1 + (a * t)⁻¹) ^ p * (1 + (a * t)⁻¹) ^ (n * 2⁻¹) = (1 + (a * t)⁻¹) ^ j := by
    rw [← Real.rpow_add s, hj, Real.rpow_intCast]
  have b2 : (1 + -(a * t)⁻¹) ^ p * ((1 + -(a * t)⁻¹) ^ (n * 2⁻¹))⁻¹ =
      (1 + -(a * t)⁻¹) ^ (k - j) := by
    rw [← Real.rpow_neg r.le, ← Real.rpow_add r, hi, Real.rpow_intCast]
  rw [exp_artanh n s r, e0 t t0, mul_pw hc' (mul_pos s r), Real.mul_rpow s.le r.le, es t t0,
    er t t0, hk, hi, hj]
  simp only [Real.rpow_intCast, mul_zpow]
  rw [← b1, ← b2]
  have a1 := zpow_ne_zero k a0
  have t1 := zpow_ne_zero k t0
  have a2 := zpow_ne_zero j a0
  have t2 := zpow_ne_zero j t0
  rw [zpow_sub₀ a0, zpow_sub₀ t0]
  field_simp

/-- 7.3.6 #66: `x² (c + d x²)^p exp (n artanh (1/(a x)))` with `n² + 2 (p + 1) = 0`. -/
theorem rubi733r66_holdsF_real : Rubi.Section7_3_6.rubi733r66.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivHoldsUnderF Interp.real PowerExt.real "x" Rubi.Section7_3_6.rubi733r66.conditions
    Rubi.Section7_3_6.rubi733r66.body Rubi.Section7_3_6.rubi733r66.result
  intro env hcs t hF
  simp [Rubi.Section7_3_6.rubi733r66, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [pow_r, def_r, exp_r, at_r, atd_r] at *
  obtain ⟨h1, h2, hu⟩ := hF
  obtain ⟨hcd, hn, hnp, hn1⟩ := hcs
  have hw := ne_of_inv h2.self_of_nhds
  have a0 : a ≠ 0 := left_ne_zero_of_mul hw
  have hq := inv_sq hw hu.self_of_nhds
  have hd : d = -(a ^ 2 * c) := by linarith
  have n0 : n ≠ 0 := by
    rintro rfl
    exact not_int hn 0 (by simp)
  have n1 : n ^ 2 + -1 ≠ 0 := fun h => hn1 (by linarith)
  have b0 : c + d * t ^ 2 ≠ 0 := K.ne_zero _ _ h1.self_of_nhds
  have c0 : c ≠ 0 := by
    rintro rfl
    simp [hd] at b0
  have a3 : a ^ (3 : ℝ) = a ^ 3 := by exact_mod_cast Real.rpow_natCast a 3
  rw [a3]
  have h1' : ∀ᶠ x in 𝓝 t, PowerExt.real.powDefined (c + d * x ^ 2) (p + 1) :=
    h1.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨h1', h2, hu⟩, Or.inl ⟨⟨⟨pow_ne_zero 3 a0, c0⟩, pow_ne_zero 2 n0⟩, n1⟩⟩, ?_⟩
  have e1 := K.hasDerivAt_comp' (f := fun v => c + d * v ^ 2) h1'.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul d).const_add c)
  have e2 := K.pow_add_one p b0
  simp only [pow_r] at e1 e2
  refine ((((((hasDerivAt_id' t).const_mul (2 * (p + 1) * a)).fun_neg).add_const (-n)).fun_mul
    e1).fun_mul (exp_inv_d n hw hu.self_of_nhds)).mul_const _ |>.congr_deriv ?_
  rw [e2]
  generalize Real.exp (n * Real.artanh (a * t)⁻¹) = X
  generalize (c + d * t ^ 2) ^ p = W
  have q : c + d * t ^ 2 = -c * ((a * t) ^ 2 - 1) := by
    rw [hd]
    ring
  have q0 := hq.ne'
  have hp : p = -(n ^ 2 * 2⁻¹) - 1 := by linarith
  rw [q]
  have q1 : a ^ 2 * t ^ 2 - 1 ≠ 0 := by rwa [mul_pow] at q0
  rw [mul_pow]
  subst hd hp
  generalize hQ : a ^ 2 * t ^ 2 - 1 = Q at *
  have hQ' : a ^ 2 * t ^ 2 = Q + 1 := by linarith
  field_simp
  grind

end OSR.Rubi.Section7_3StatedExpArctanh
