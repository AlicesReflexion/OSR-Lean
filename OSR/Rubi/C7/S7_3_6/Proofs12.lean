module

public import OSR.Rubi.C7.S7_3_6.Stated
public import OSR.Toolkit.ExponentialArctanh
public import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.6: powers of `c - a² c x²` times `exp(n arctanh(a x))` or `exp(n arctanh(1/(a x)))` -/

namespace OSR.Rubi.S7_3_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule13_exponent_holdsF [CharZero 𝕜] (F : FunLaws I P) :
    AntiderivHoldsUnderF I P "x" rule13_exponent.conditions rule13_exponent.body rule13_exponent.result := by
  have L := F.toLaws
  refine L.antideriv_near fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule13_exponent] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have hd := hc.1
  obtain ⟨hA, h1, _⟩ := ht
  obtain ⟨hr, u0, e1⟩ := L.pow_three_halves_of h1
  have r0 := L.root_ne hr u0
  have c0 : env "c" ≠ 0 := fun h => u0 (by have := hc.1; rw [h] at this ⊢; linear_combination t ^ 2 * this)
  have a0 : env "a" ≠ 0 := by tauto
  have m0 : env "n" ^ 2 + -1 * 1 ≠ 0 := fun h => hc.2.1 (by linear_combination h)
  have H := (L.deriv_linear_root_exp (n := env "n") (env "n") (-1 * env "a") (hasDerivAt_arctanh_quadratic F.inverse hd hA u0) hr u0).const_mul ((env "a" * env "c" * (env "n" ^ 2 + -1 * 1))⁻¹)
  refine ⟨_, _, H, ?_, hF.mono fun v hv => ⟨?_, by simp only [mul_inv]; ring⟩⟩
  rotate_left
  · obtain ⟨hA, h1, _⟩ := hv
    obtain ⟨hr, u0, e1⟩ := L.pow_three_halves_of h1
    have r0 := L.root_ne hr u0
    refine ⟨hA, hr, ?_⟩
    repeat' apply mul_ne_zero
    all_goals assumption
  · clear H
    simp only [e1]
    generalize I.root (env "c" + env "d" * t ^ 2) 2 = r at *
    generalize I.exp _ = E
    obtain hd' : env "d" = -(env "a" ^ 2 * env "c") := by linear_combination hd
    generalize eU : env "c" + env "d" * t ^ 2 = u at u0 ⊢
    generalize em : env "n" ^ 2 + -1 * 1 = m at m0 ⊢
    field_simp
    rw [← eU, ← em, hd']
    ring

theorem rule13_exponent_v2fractional_real : CRule.HoldsFX rule13_exponent.heads rule13_exponent .real :=
  ⟨by simp [Supported, rule13_exponent.heads], fun E _ => rule13_exponent_holdsF (FunLaws.realWith E)⟩

theorem rule13_exponent_v2fractional_complex : CRule.HoldsFX rule13_exponent.heads rule13_exponent .complex :=
  ⟨by simp [Supported, rule13_exponent.heads], fun E _ => rule13_exponent_holdsF (FunLaws.complexWith E)⟩

theorem rule15_exponent_holdsF [CharZero 𝕜] (F : FunLaws I P) :
    AntiderivHoldsUnderF I P "x" rule15_exponent.conditions rule15_exponent.body rule15_exponent.result := by
  have L := F.toLaws
  refine L.antideriv_near fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule15_exponent] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have hd := hc.1
  obtain ⟨hA, u0⟩ := ht
  have c0 : env "c" ≠ 0 := fun h => u0 (by have := hc.1; rw [h] at this ⊢; linear_combination t ^ 2 * this)
  have a0 : env "a" ≠ 0 := by tauto
  have n0 : env "n" ≠ 0 := by tauto
  have H := (L.deriv_exp_mul (n := env "n") (hasDerivAt_arctanh_quadratic F.inverse hd hA u0)).const_mul ((env "a" * env "c" * env "n")⁻¹)
  refine ⟨_, _, H, ?_, hF.mono fun v hv => ⟨?_, by simp only [mul_inv]; ring⟩⟩
  rotate_left
  · refine ⟨hv.1, ?_⟩
    repeat' apply mul_ne_zero
    all_goals assumption
  · clear H
    generalize I.exp _ = E
    obtain hd' : env "d" = -(env "a" ^ 2 * env "c") := by linear_combination hd
    generalize eU : env "c" + env "d" * t ^ 2 = u at u0 ⊢
    field_simp

theorem rule15_exponent_v2fractional_real : CRule.HoldsFX rule15_exponent.heads rule15_exponent .real :=
  ⟨by simp [Supported, rule15_exponent.heads], fun E _ => rule15_exponent_holdsF (FunLaws.realWith E)⟩

theorem rule15_exponent_v2fractional_complex : CRule.HoldsFX rule15_exponent.heads rule15_exponent .complex :=
  ⟨by simp [Supported, rule15_exponent.heads], fun E _ => rule15_exponent_holdsF (FunLaws.complexWith E)⟩

theorem rule22_exponent_holdsF [CharZero 𝕜] (F : FunLaws I P) :
    AntiderivHoldsUnderF I P "x" rule22_exponent.conditions rule22_exponent.body rule22_exponent.result := by
  have L := F.toLaws
  refine L.antideriv_near fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule22_exponent] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have hd := hc.1
  obtain ⟨hA, h1, _⟩ := ht
  obtain ⟨hr, u0, e1⟩ := L.pow_three_halves_of h1
  have r0 := L.root_ne hr u0
  have c0 : env "c" ≠ 0 := fun h => u0 (by have := hc.1; rw [h] at this ⊢; linear_combination t ^ 2 * this)
  have d0 : env "d" ≠ 0 := by tauto
  have a0 : env "a" ≠ 0 := fun h => d0 (by have := hd; rw [h] at this; linear_combination this)
  have m0 : env "n" ^ 2 + -1 * 1 ≠ 0 := fun h => hc.2.1 (by linear_combination h)
  have H := (L.deriv_linear_root_exp (n := env "n") 1 (-1 * env "a" * env "n") (hasDerivAt_arctanh_quadratic F.inverse hd hA u0) hr u0).const_mul ((env "d" * (env "n" ^ 2 + -1 * 1))⁻¹)
  refine ⟨_, _, H, ?_, hF.mono fun v hv => ⟨?_, by simp only [mul_inv]; ring⟩⟩
  rotate_left
  · obtain ⟨hA, h1, _⟩ := hv
    obtain ⟨hr, u0, e1⟩ := L.pow_three_halves_of h1
    have r0 := L.root_ne hr u0
    refine ⟨hA, hr, ?_⟩
    repeat' apply mul_ne_zero
    all_goals assumption
  · clear H
    simp only [e1]
    generalize I.root (env "c" + env "d" * t ^ 2) 2 = r at *
    generalize I.exp _ = E
    obtain hd' : env "d" = -(env "a" ^ 2 * env "c") := by linear_combination hd
    generalize eU : env "c" + env "d" * t ^ 2 = u at u0 ⊢
    generalize em : env "n" ^ 2 + -1 * 1 = m at m0 ⊢
    field_simp
    rw [← eU, ← em, hd']
    ring

theorem rule22_exponent_v2fractional_real : CRule.HoldsFX rule22_exponent.heads rule22_exponent .real :=
  ⟨by simp [Supported, rule22_exponent.heads], fun E _ => rule22_exponent_holdsF (FunLaws.realWith E)⟩

theorem rule22_exponent_v2fractional_complex : CRule.HoldsFX rule22_exponent.heads rule22_exponent .complex :=
  ⟨by simp [Supported, rule22_exponent.heads], fun E _ => rule22_exponent_holdsF (FunLaws.complexWith E)⟩

theorem rule25_holdsF [CharZero 𝕜] (F : FunLaws I P) :
    AntiderivHoldsUnderF I P "x" rule25.conditions rule25.body rule25.result := by
  have L := F.toLaws
  refine L.antideriv_near fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule25] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have hd := hc.1
  obtain ⟨hp, hA⟩ := ht
  have u0 := L.pow.ne_zero _ _ hp
  have hp1 : ∀ u, P.powDefined u (env "p") → P.powDefined u (env "p" + 1) := fun u h =>
    L.pow.defined_of_eq 1 h (by push_cast; ring)
  have c0 : env "c" ≠ 0 := fun h => u0 (by have := hc.1; rw [h] at this ⊢; linear_combination t ^ 2 * this)
  have d0 : env "d" ≠ 0 := by tauto
  have a0 : env "a" ≠ 0 := fun h => d0 (by have := hd; rw [h] at this; linear_combination this)
  have m0 : env "n" ^ 2 + -1 * 1 ≠ 0 := fun h => hc.2.2.1 (by linear_combination h)
  have n0 : env "n" ≠ 0 := by tauto
  have hq : 2 * (env "p" + 1) = -env "n" ^ 2 := by linear_combination hc.2.1
  have H := (L.deriv_linear_pow_exp (n := env "n") 1 (-1 * env "a" * env "n") (hasDerivAt_arctanh_quadratic F.inverse hd hA u0) hp).const_mul ((env "a" * env "d" * env "n" * (env "n" ^ 2 + -1 * 1))⁻¹)
  refine ⟨_, _, H, ?_, hF.mono fun v hv => ⟨?_, by simp only [mul_inv]; ring⟩⟩
  rotate_left
  · refine ⟨⟨hp1 _ hv.1, hv.2⟩, ?_⟩
    repeat' apply mul_ne_zero
    all_goals assumption
  · clear H
    simp only [hq]
    generalize P.pow (env "c" + env "d" * t ^ 2) (env "p") = Q
    generalize I.exp _ = E
    obtain hd' : env "d" = -(env "a" ^ 2 * env "c") := by linear_combination hd
    generalize eU : env "c" + env "d" * t ^ 2 = u at u0 ⊢
    generalize em : env "n" ^ 2 + -1 * 1 = m at m0 ⊢
    field_simp
    rw [← eU, ← em, hd']
    ring

theorem rule25_v2fractional_real : CRule.HoldsFX rule25.heads rule25 .real :=
  ⟨by simp [Supported, rule25.heads], fun E _ => rule25_holdsF (FunLaws.realWith E)⟩

theorem rule25_v2fractional_complex : CRule.HoldsFX rule25.heads rule25 .complex :=
  ⟨by simp [Supported, rule25.heads], fun E _ => rule25_holdsF (FunLaws.complexWith E)⟩

theorem rule67_holdsF [CharZero 𝕜] (F : FunLaws I P) :
    AntiderivHoldsUnderF I P "x" rule67.conditions rule67.body rule67.result := by
  have L := F.toLaws
  refine L.antideriv_near fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule67] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have hd := hc.1
  obtain ⟨⟨w0, hA⟩, u0⟩ := ht
  have c0 : env "c" ≠ 0 := fun h => u0 (by have := hc.1; rw [h] at this ⊢; linear_combination t ^ 2 * this)
  have a0 := left_ne_zero_of_mul w0
  have n0 : env "n" ≠ 0 := by tauto
  have H := (L.deriv_exp_mul (n := env "n") (hasDerivAt_arctanh_inv_quadratic F.inverse hd w0 hA u0)).const_mul ((env "a" * env "c" * env "n")⁻¹)
  refine ⟨_, _, H, ?_, hF.mono fun v hv => ⟨?_, by simp only [mul_inv]; ring⟩⟩
  rotate_left
  · refine ⟨hv.1, ?_⟩
    repeat' apply mul_ne_zero
    all_goals assumption
  · clear H
    generalize I.exp _ = E
    obtain hd' : env "d" = -(env "a" ^ 2 * env "c") := by linear_combination hd
    generalize eU : env "c" + env "d" * t ^ 2 = u at u0 ⊢
    field_simp

theorem rule67_v2fractional_real : CRule.HoldsFX rule67.heads rule67 .real :=
  ⟨by simp [Supported, rule67.heads], fun E _ => rule67_holdsF (FunLaws.realWith E)⟩

theorem rule67_v2fractional_complex : CRule.HoldsFX rule67.heads rule67 .complex :=
  ⟨by simp [Supported, rule67.heads], fun E _ => rule67_holdsF (FunLaws.complexWith E)⟩

theorem rule68_holdsF [CharZero 𝕜] (F : FunLaws I P) :
    AntiderivHoldsUnderF I P "x" rule68.conditions rule68.body rule68.result := by
  have L := F.toLaws
  refine L.antideriv_near fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule68] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have hd := hc.1
  obtain ⟨⟨w0, hA⟩, h1, _⟩ := ht
  obtain ⟨hr, u0, e1⟩ := L.pow_three_halves_of h1
  have r0 := L.root_ne hr u0
  have c0 : env "c" ≠ 0 := fun h => u0 (by have := hc.1; rw [h] at this ⊢; linear_combination t ^ 2 * this)
  have a0 := left_ne_zero_of_mul w0
  have m0 : env "n" ^ 2 + -1 * 1 ≠ 0 := fun h => hc.2 (by linear_combination h)
  have H := (L.deriv_linear_root_exp (n := env "n") (env "n") (-1 * env "a") (hasDerivAt_arctanh_inv_quadratic F.inverse hd w0 hA u0) hr u0).const_mul ((env "a" * env "c" * (env "n" ^ 2 + -1 * 1))⁻¹)
  refine ⟨_, _, H, ?_, hF.mono fun v hv => ⟨?_, by simp only [mul_inv]; ring⟩⟩
  rotate_left
  · obtain ⟨⟨w0, hA⟩, h1, _⟩ := hv
    obtain ⟨hr, u0, e1⟩ := L.pow_three_halves_of h1
    have r0 := L.root_ne hr u0
    refine ⟨⟨w0, hA⟩, hr, ?_⟩
    repeat' apply mul_ne_zero
    all_goals assumption
  · clear H
    simp only [e1]
    generalize I.root (env "c" + env "d" * t ^ 2) 2 = r at *
    generalize I.exp _ = E
    obtain hd' : env "d" = -(env "a" ^ 2 * env "c") := by linear_combination hd
    generalize eU : env "c" + env "d" * t ^ 2 = u at u0 ⊢
    generalize em : env "n" ^ 2 + -1 * 1 = m at m0 ⊢
    field_simp
    rw [← eU, ← em, hd']
    ring

theorem rule68_v2fractional_real : CRule.HoldsFX rule68.heads rule68 .real :=
  ⟨by simp [Supported, rule68.heads], fun E _ => rule68_holdsF (FunLaws.realWith E)⟩

theorem rule68_v2fractional_complex : CRule.HoldsFX rule68.heads rule68 .complex :=
  ⟨by simp [Supported, rule68.heads], fun E _ => rule68_holdsF (FunLaws.complexWith E)⟩

theorem rule70_holdsF [CharZero 𝕜] (F : FunLaws I P) :
    AntiderivHoldsUnderF I P "x" rule70.conditions rule70.body rule70.result := by
  have L := F.toLaws
  refine L.antideriv_near fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule70] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have hd := hc.1
  obtain ⟨⟨w0, hA⟩, h1, _⟩ := ht
  obtain ⟨hr, u0, e1⟩ := L.pow_three_halves_of h1
  have r0 := L.root_ne hr u0
  have c0 : env "c" ≠ 0 := fun h => u0 (by have := hc.1; rw [h] at this ⊢; linear_combination t ^ 2 * this)
  have a0 := left_ne_zero_of_mul w0
  have m0 : env "n" ^ 2 + -1 * 1 ≠ 0 := fun h => hc.2 (by linear_combination h)
  have H := (L.deriv_linear_root_exp (n := env "n") 1 (-1 * env "a" * env "n") (hasDerivAt_arctanh_inv_quadratic F.inverse hd w0 hA u0) hr u0).const_mul ((-1 * (env "a" ^ 2 * env "c" * (env "n" ^ 2 + -1 * 1))⁻¹))
  refine ⟨_, _, H, ?_, hF.mono fun v hv => ⟨?_, by simp only [mul_inv]; ring⟩⟩
  rotate_left
  · obtain ⟨⟨w0, hA⟩, h1, _⟩ := hv
    obtain ⟨hr, u0, e1⟩ := L.pow_three_halves_of h1
    have r0 := L.root_ne hr u0
    refine ⟨⟨w0, hA⟩, hr, ?_⟩
    repeat' apply mul_ne_zero
    all_goals first | assumption | exact pow_ne_zero _ a0
  · clear H
    simp only [e1]
    generalize I.root (env "c" + env "d" * t ^ 2) 2 = r at *
    generalize I.exp _ = E
    obtain hd' : env "d" = -(env "a" ^ 2 * env "c") := by linear_combination hd
    generalize eU : env "c" + env "d" * t ^ 2 = u at u0 ⊢
    generalize em : env "n" ^ 2 + -1 * 1 = m at m0 ⊢
    field_simp
    rw [← eU, ← em, hd']
    ring

theorem rule70_v2fractional_real : CRule.HoldsFX rule70.heads rule70 .real :=
  ⟨by simp [Supported, rule70.heads], fun E _ => rule70_holdsF (FunLaws.realWith E)⟩

theorem rule70_v2fractional_complex : CRule.HoldsFX rule70.heads rule70 .complex :=
  ⟨by simp [Supported, rule70.heads], fun E _ => rule70_holdsF (FunLaws.complexWith E)⟩

theorem rule72_holdsF [CharZero 𝕜] (F : FunLaws I P) :
    AntiderivHoldsUnderF I P "x" rule72.conditions rule72.body rule72.result := by
  have L := F.toLaws
  refine L.antideriv_near fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule72] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have hd := hc.1
  obtain ⟨hp, ⟨w0, hA⟩⟩ := ht
  have u0 := L.pow.ne_zero _ _ hp
  have hp1 : ∀ u, P.powDefined u (env "p") → P.powDefined u (env "p" + 1) := fun u h =>
    L.pow.defined_of_eq 1 h (by push_cast; ring)
  have c0 : env "c" ≠ 0 := fun h => u0 (by have := hc.1; rw [h] at this ⊢; linear_combination t ^ 2 * this)
  have a0 := left_ne_zero_of_mul w0
  have m0 : env "n" ^ 2 + -1 * 1 ≠ 0 := fun h => hc.2.2.1 (by linear_combination h)
  have n0 : env "n" ≠ 0 := by tauto
  have hq : 2 * (env "p" + 1) = -env "n" ^ 2 := by linear_combination hc.2.1
  have H := (L.deriv_linear_pow_exp (n := env "n") (env "n") (2 * (env "p" + 1) * env "a") (hasDerivAt_arctanh_inv_quadratic F.inverse hd w0 hA u0) hp).const_mul ((-1 * (env "a" ^ 3 * env "c" * env "n" ^ 2 * (env "n" ^ 2 + -1 * 1))⁻¹))
  refine ⟨_, _, H, ?_, hF.mono fun v hv => ⟨?_, by simp only [mul_inv]; ring⟩⟩
  rotate_left
  · refine ⟨⟨hp1 _ hv.1, hv.2⟩, ?_⟩
    repeat' apply mul_ne_zero
    all_goals first | assumption | exact pow_ne_zero _ ‹_›
  · clear H
    simp only [hq]
    generalize P.pow (env "c" + env "d" * t ^ 2) (env "p") = Q
    generalize I.exp _ = E
    obtain hd' : env "d" = -(env "a" ^ 2 * env "c") := by linear_combination hd
    generalize eU : env "c" + env "d" * t ^ 2 = u at u0 ⊢
    generalize em : env "n" ^ 2 + -1 * 1 = m at m0 ⊢
    field_simp
    rw [← eU, ← em, hd']
    ring

theorem rule72_v2fractional_real : CRule.HoldsFX rule72.heads rule72 .real :=
  ⟨by simp [Supported, rule72.heads], fun E _ => rule72_holdsF (FunLaws.realWith E)⟩

theorem rule72_v2fractional_complex : CRule.HoldsFX rule72.heads rule72 .complex :=
  ⟨by simp [Supported, rule72.heads], fun E _ => rule72_holdsF (FunLaws.complexWith E)⟩

/-- `(c + d x)^p = (c - a c x)^p` and `exp(2 p arctanh(1/(a x)))`: their product is a constant times `(1 + a x)^p`. -/
theorem rule56_holdsF [CharZero 𝕜] (F : FunLaws I P) :
    AntiderivHoldsUnderF I P "x" rule56.conditions rule56.body rule56.result := by
  have L := F.toLaws
  refine L.antideriv_near fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule56] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨hd, hn, hp1⟩ := hc
  obtain ⟨hp, w0, hA⟩ := ht
  have u0 := L.pow.ne_zero _ _ hp
  have a0 := left_ne_zero_of_mul w0
  have c0 : env "c" ≠ 0 := fun h => u0 (by rw [h] at hd ⊢; linear_combination t * hd)
  have m0 : env "p" + 1 ≠ 0 := fun h => hp1 (by linear_combination h)
  have hd' : env "d" = -(env "a" * env "c") := by linear_combination hd
  have hn' : env "n" = 2 * env "p" := by rw [hn]; field_simp
  have dY := (F.inverse.arctanh_at _ hA).comp t ((by simpa using (hasDerivAt_id' t).const_mul (env "a") :
    HasDerivAt (fun v => env "a" * v) (env "a") t).fun_inv w0)
  have dl : HasDerivAt (fun v => 1 + env "a" * v) (env "a") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "a")).const_add 1
  have du : HasDerivAt (fun v => env "c" + env "d" * v) (env "d") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  have H := ((dl.fun_mul (L.deriv_pow du (.inr hp))).fun_mul (L.deriv_exp_mul (n := env "n") dY)).mul_const
    (env "a" * (env "p" + 1))⁻¹
  refine ⟨_, _, H, ?_, hF.mono fun v hv => ⟨⟨hv, mul_ne_zero a0 m0⟩, rfl⟩⟩
  have e1 : P.pow (env "c" + env "d" * t) (env "p" + -1) =
      P.pow (env "c" + env "d" * t) (env "p") * (env "c" + env "d" * t)⁻¹ := by
    simpa using L.pow.pow_eq (p := env "p") (q := env "p" + -1) (-1) u0 (by push_cast; ring)
  have h1 := F.inverse.arctanh_ne _ hA
  have e2 : 1 + -(env "a" * t)⁻¹ ^ 2 = (env "a" * t + 1) * (env "a" * t + -1) * ((env "a" * t) ^ 2)⁻¹ := by
    generalize env "a" * t = w at w0 ⊢
    field_simp
    ring
  rw [show 1 - (env "a" * t)⁻¹ ^ 2 = 1 + -(env "a" * t)⁻¹ ^ 2 by ring, e2] at h1
  have z0 := left_ne_zero_of_mul h1
  have z1 := left_ne_zero_of_mul z0
  have z2 := right_ne_zero_of_mul z0
  have e3 : env "c" + env "d" * t = -(env "c" * (env "a" * t + -1)) := by rw [hd']; ring
  clear H
  simp only [e1, e2, Function.comp_apply]
  generalize P.pow _ (env "p") = Q
  generalize I.exp _ = E
  rw [e3, hd', hn']
  generalize env "a" * t = w at w0 z1 z2 ⊢
  field_simp
  ring

theorem rule56_v2fractional_real : CRule.HoldsFX rule56.heads rule56 .real :=
  ⟨by simp [Supported, rule56.heads], fun E _ => rule56_holdsF (FunLaws.realWith E)⟩

theorem rule56_v2fractional_complex : CRule.HoldsFX rule56.heads rule56 .complex :=
  ⟨by simp [Supported, rule56.heads], fun E _ => rule56_holdsF (FunLaws.complexWith E)⟩

end OSR.Rubi.S7_3_6
