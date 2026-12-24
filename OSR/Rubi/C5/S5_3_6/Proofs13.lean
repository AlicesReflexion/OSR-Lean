module

public import OSR.HeadSemantics
public import OSR.Rubi.C5.S5_3_6.Stated2
public import OSR.Toolkit.ExponentialPowerQuadratic
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.CutResultLaws
public import OSR.Toolkit.ReductionTwoIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.6: powers of `c + a² c x²` times `exp(n arctan(a x))` or `exp(n arccot(a x))` -/

namespace OSR.Rubi.S5_3_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule11_holdsF [CharZero 𝕜] (L : Laws I P) (A : ArctanCalc I) :
    AntiderivHoldsUnderF I P "x" rule11.conditions rule11.body rule11.result := by
  refine L.antideriv_near fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule11] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have hd := hc.1
  obtain ⟨hA, h1, _⟩ := ht
  obtain ⟨hr, u0, e1⟩ := L.pow_three_halves_of h1
  have r0 := L.root_ne hr u0
  have a0 : env "a" ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := by tauto
  have m0 : env "n" ^ 2 + 1 ≠ 0 := by tauto
  have H := (L.deriv_linear_root_exp (n := env "n") (env "n") (env "a") (hasDerivAt_arctan_quadratic A hd hA u0) hr u0).const_mul (env "a" * env "c" * (env "n" ^ 2 + 1))⁻¹
  refine ⟨_, _, H, ?_, hF.mono fun v hv => ⟨?_, by simp only [mul_inv]; ring⟩⟩
  rotate_left
  · obtain ⟨hA, h1, _⟩ := hv
    obtain ⟨hr, u0, e1⟩ := L.pow_three_halves_of h1
    have r0 := L.root_ne hr u0
    refine ⟨hA, hr, ?_⟩
    repeat' apply mul_ne_zero
    all_goals first | assumption | exact two_ne_zero | exact pow_ne_zero _ a0
  · clear H
    simp only [e1]
    generalize I.root (env "c" + env "d" * t ^ 2) 2 = r at *
    generalize I.exp _ = E
    generalize eU : env "c" + env "d" * t ^ 2 = u at u0 ⊢
    field_simp
    rw [← eU, hd]
    ring

theorem rule11_v2fractional_real : CRule.HoldsFX rule11.heads rule11 .real :=
  ⟨by simp [Supported, rule11.heads], fun E _ => rule11_holdsF (.realWith E) (ArctanCalc.realWith E)⟩

/-- Off the branch cut of the inverse tangent. -/
theorem rule11_v2fractional_complex : CRule.HoldsFX rule11.heads rule11 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule11.heads]) (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule11_holdsF (Laws.offLog E) (ArctanCalc.offLog E)

theorem rule12_holdsF [CharZero 𝕜] (L : Laws I P) (A : ArctanCalc I) :
    AntiderivRecHoldsF I P "x" rule12.conditions rule12.body rule12.result rule12.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule12] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have hd := hc.1
  obtain ⟨hp, hA⟩ := ht
  have u0 := L.pow.ne_zero _ _ hp
  have hp1 : ∀ u, P.powDefined u (env "p") → P.powDefined u (env "p" + 1) := fun u h =>
    L.pow.defined_of_eq 1 h (by push_cast; ring)
  have e1 : P.pow (env "c" + env "d" * t ^ 2) (env "p" + 1) =
      P.pow (env "c" + env "d" * t ^ 2) (env "p") * (env "c" + env "d" * t ^ 2) := by
    simpa using L.pow.pow_eq (p := env "p") (q := env "p" + 1) 1 u0 (by push_cast; ring)
  have a0 : env "a" ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := by tauto
  have m0 : env "n" ^ 2 + 4 * (env "p" + 1) ^ 2 ≠ 0 := by tauto
  have H := (L.deriv_linear_pow_exp (n := env "n") (env "n") (-1 * 2 * env "a" * (env "p" + 1)) (hasDerivAt_arctan_quadratic A hd hA u0) hp).const_mul (env "a" * env "c" * (env "n" ^ 2 + 4 * (env "p" + 1) ^ 2))⁻¹
  refine ⟨_, fun _ => 2 * (env "p" + 1) * (2 * env "p" + 3) * (env "c" * (env "n" ^ 2 + 4 * (env "p" + 1) ^ 2))⁻¹, _, fun v z => by ring, H, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · tauto
  · have := hp1 _ hp
    repeat' apply And.intro
    all_goals first | assumption | skip
    all_goals repeat' apply mul_ne_zero
    all_goals first | assumption | exact two_ne_zero | exact pow_ne_zero _ a0
  · clear H
    simp only [e1]
    generalize P.pow (env "c" + env "d" * t ^ 2) (env "p") = Q
    generalize I.exp _ = E
    generalize eU : env "c" + env "d" * t ^ 2 = u at u0 ⊢
    field_simp
    rw [← eU, hd]
    ring

theorem rule12_v2fractional_real : CRule.HoldsFX rule12.heads rule12 .real :=
  ⟨by simp [Supported, rule12.heads], fun E _ => rule12_holdsF (.realWith E) (ArctanCalc.realWith E)⟩

/-- Off the branch cut of the inverse tangent. -/
theorem rule12_v2fractional_complex : CRule.HoldsFX rule12.heads rule12 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule12.heads]) (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule12_holdsF (Laws.offLog E) (ArctanCalc.offLog E)

theorem rule19_holdsF [CharZero 𝕜] (L : Laws I P) (A : ArctanCalc I) :
    AntiderivHoldsUnderF I P "x" rule19.conditions rule19.body rule19.result := by
  refine L.antideriv_near fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule19] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have hd := hc.1
  obtain ⟨hA, h1, _⟩ := ht
  obtain ⟨hr, u0, e1⟩ := L.pow_three_halves_of h1
  have r0 := L.root_ne hr u0
  have d0 : env "d" ≠ 0 := by tauto
  have a0 : env "a" ≠ 0 := fun h => d0 (by rw [hd, h]; ring)
  have c0 : env "c" ≠ 0 := fun h => d0 (by rw [hd, h]; ring)
  have m0 : env "n" ^ 2 + 1 ≠ 0 := by tauto
  have H := (L.deriv_linear_root_exp (n := env "n") 1 (-1 * env "a" * env "n") (hasDerivAt_arctan_quadratic A hd hA u0) hr u0).const_mul (-1 * (env "d" * (env "n" ^ 2 + 1))⁻¹)
  refine ⟨_, _, H, ?_, hF.mono fun v hv => ⟨?_, by simp only [mul_inv]; ring⟩⟩
  rotate_left
  · obtain ⟨hA, h1, _⟩ := hv
    obtain ⟨hr, u0, e1⟩ := L.pow_three_halves_of h1
    have r0 := L.root_ne hr u0
    refine ⟨hA, hr, ?_⟩
    repeat' apply mul_ne_zero
    all_goals first | assumption | exact two_ne_zero | exact pow_ne_zero _ a0
  · clear H
    simp only [e1]
    generalize I.root (env "c" + env "d" * t ^ 2) 2 = r at *
    generalize I.exp _ = E
    generalize eU : env "c" + env "d" * t ^ 2 = u at u0 ⊢
    field_simp
    rw [← eU, hd]
    ring

theorem rule19_v2fractional_real : CRule.HoldsFX rule19.heads rule19 .real :=
  ⟨by simp [Supported, rule19.heads], fun E _ => rule19_holdsF (.realWith E) (ArctanCalc.realWith E)⟩

/-- Off the branch cut of the inverse tangent. -/
theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule19.heads]) (fun E _ => cutThin_of_nonzero "a" (cutThin_of_moves (by decide))
      fun env h0 _ v hv e he => by
        obtain rfl := List.mem_singleton.1 he
        refine ⟨definedF_one_add_sq ((definedF_within _ (by decide)).1 hv), ?_⟩
        rw [((Laws.complexWith E).read _ _).1]
        read_rule
        rw [(Function.update_of_ne (by decide) v env).trans h0, zero_mul]
        simp)
    fun E _ => rule19_holdsF (Laws.offLog E) (ArctanCalc.offLog E)

theorem rule20_holdsF [CharZero 𝕜] (L : Laws I P) (A : ArctanCalc I) :
    AntiderivRecHoldsF I P "x" rule20.conditions rule20.body rule20.result rule20.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule20] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have hd := hc.1
  obtain ⟨hp, hA⟩ := ht
  have u0 := L.pow.ne_zero _ _ hp
  have hp1 : ∀ u, P.powDefined u (env "p") → P.powDefined u (env "p" + 1) := fun u h =>
    L.pow.defined_of_eq 1 h (by push_cast; ring)
  have e1 : P.pow (env "c" + env "d" * t ^ 2) (env "p" + 1) =
      P.pow (env "c" + env "d" * t ^ 2) (env "p") * (env "c" + env "d" * t ^ 2) := by
    simpa using L.pow.pow_eq (p := env "p") (q := env "p" + 1) 1 u0 (by push_cast; ring)
  have d0 : env "d" ≠ 0 := by tauto
  have a0 : env "a" ≠ 0 := fun h => d0 (by rw [hd, h]; ring)
  have c0 : env "c" ≠ 0 := fun h => d0 (by rw [hd, h]; ring)
  have m0 : env "p" + 1 ≠ 0 := by exact fun h => hc.2.1 (by linear_combination h)
  have H := (L.deriv_linear_pow_exp (n := env "n") 1 0 (hasDerivAt_arctan_quadratic A hd hA u0) hp).const_mul (2 * env "d" * (env "p" + 1))⁻¹
  refine ⟨_, fun _ => -1 * env "a" * env "c" * env "n" * (2 * env "d" * (env "p" + 1))⁻¹, _, fun v z => by ring, H, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · tauto
  · have := hp1 _ hp
    repeat' apply And.intro
    all_goals first | assumption | skip
    all_goals repeat' apply mul_ne_zero
    all_goals first | assumption | exact two_ne_zero | exact pow_ne_zero _ a0
  · clear H
    beta_reduce
    generalize P.pow (env "c" + env "d" * t ^ 2) (env "p") = Q
    generalize I.exp _ = E
    generalize eU : env "c" + env "d" * t ^ 2 = u at u0 ⊢
    field_simp
    rw [← eU, hd]
    ring

theorem rule20_v2fractional_real : CRule.HoldsFX rule20.heads rule20 .real :=
  ⟨by simp [Supported, rule20.heads], fun E _ => rule20_holdsF (.realWith E) (ArctanCalc.realWith E)⟩

/-- Off the branch cut of the inverse tangent. -/
theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule20.heads]) (fun E _ => cutThin_of_nonzero "a" (cutThin_of_moves (by decide))
      fun env h0 _ v hv e he => by
        obtain rfl := List.mem_singleton.1 he
        refine ⟨definedF_one_add_sq ((definedF_within _ (by decide)).1 hv), ?_⟩
        rw [((Laws.complexWith E).read _ _).1]
        read_rule
        rw [(Function.update_of_ne (by decide) v env).trans h0, zero_mul]
        simp)
    fun E _ => rule20_holdsF (Laws.offLog E) (ArctanCalc.offLog E)

theorem rule22_holdsF [CharZero 𝕜] (L : Laws I P) (A : ArctanCalc I) :
    AntiderivHoldsUnderF I P "x" rule22.conditions rule22.body rule22.result := by
  refine L.antideriv_near fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule22] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have hd := hc.1
  obtain ⟨hp, hA⟩ := ht
  have u0 := L.pow.ne_zero _ _ hp
  have hp1 : ∀ u, P.powDefined u (env "p") → P.powDefined u (env "p" + 1) := fun u h =>
    L.pow.defined_of_eq 1 h (by push_cast; ring)
  have e1 : P.pow (env "c" + env "d" * t ^ 2) (env "p" + 1) =
      P.pow (env "c" + env "d" * t ^ 2) (env "p") * (env "c" + env "d" * t ^ 2) := by
    simpa using L.pow.pow_eq (p := env "p") (q := env "p" + 1) 1 u0 (by push_cast; ring)
  have d0 : env "d" ≠ 0 := by tauto
  have a0 : env "a" ≠ 0 := fun h => d0 (by rw [hd, h]; ring)
  have c0 : env "c" ≠ 0 := fun h => d0 (by rw [hd, h]; ring)
  have m0 : env "n" ^ 2 + 1 ≠ 0 := by tauto
  have n0 : env "n" ≠ 0 := by tauto
  have hq : 2 * (env "p" + 1) = env "n" ^ 2 := by linear_combination -hc.2.1
  have H := (L.deriv_linear_pow_exp (n := env "n") 1 (-1 * env "a" * env "n") (hasDerivAt_arctan_quadratic A hd hA u0) hp).const_mul (-1 * (env "a" * env "d" * env "n" * (env "n" ^ 2 + 1))⁻¹)
  refine ⟨_, _, H, ?_, hF.mono fun v hv => ⟨?_, by simp only [mul_inv]; ring⟩⟩
  rotate_left
  · refine ⟨⟨hp1 _ hv.1, hv.2⟩, ?_⟩
    repeat' apply mul_ne_zero
    all_goals first | assumption | exact two_ne_zero | exact pow_ne_zero _ a0
  · clear H
    simp only [hq]
    generalize P.pow (env "c" + env "d" * t ^ 2) (env "p") = Q
    generalize I.exp _ = E
    generalize eU : env "c" + env "d" * t ^ 2 = u at u0 ⊢
    field_simp
    rw [← eU, hd]
    ring

theorem rule22_v2fractional_real : CRule.HoldsFX rule22.heads rule22 .real :=
  ⟨by simp [Supported, rule22.heads], fun E _ => rule22_holdsF (.realWith E) (ArctanCalc.realWith E)⟩

/-- Off the branch cut of the inverse tangent. -/
theorem rule22_v2fractional_complex : CRule.HoldsFX rule22.heads rule22 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule22.heads]) (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule22_holdsF (Laws.offLog E) (ArctanCalc.offLog E)

theorem rule23_holdsF [CharZero 𝕜] (L : Laws I P) (A : ArctanCalc I) :
    AntiderivRecHoldsF I P "x" rule23.conditions rule23.body rule23.result rule23.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule23] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have hd := hc.1
  obtain ⟨hp, hA⟩ := ht
  have u0 := L.pow.ne_zero _ _ hp
  have hp1 : ∀ u, P.powDefined u (env "p") → P.powDefined u (env "p" + 1) := fun u h =>
    L.pow.defined_of_eq 1 h (by push_cast; ring)
  have e1 : P.pow (env "c" + env "d" * t ^ 2) (env "p" + 1) =
      P.pow (env "c" + env "d" * t ^ 2) (env "p") * (env "c" + env "d" * t ^ 2) := by
    simpa using L.pow.pow_eq (p := env "p") (q := env "p" + 1) 1 u0 (by push_cast; ring)
  have d0 : env "d" ≠ 0 := by tauto
  have a0 : env "a" ≠ 0 := fun h => d0 (by rw [hd, h]; ring)
  have c0 : env "c" ≠ 0 := fun h => d0 (by rw [hd, h]; ring)
  have m0 : env "n" ^ 2 + 4 * (env "p" + 1) ^ 2 ≠ 0 := by tauto
  have H := (L.deriv_linear_pow_exp (n := env "n") (env "n") (-1 * 2 * (env "p" + 1) * env "a") (hasDerivAt_arctan_quadratic A hd hA u0) hp).const_mul (-1 * (env "a" * env "d" * (env "n" ^ 2 + 4 * (env "p" + 1) ^ 2))⁻¹)
  refine ⟨_, fun _ => (env "n" ^ 2 + -1 * 2 * (env "p" + 1)) * (env "d" * (env "n" ^ 2 + 4 * (env "p" + 1) ^ 2))⁻¹, _, fun v z => by ring, H, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · tauto
  · have := hp1 _ hp
    repeat' apply And.intro
    all_goals first | assumption | skip
    all_goals repeat' apply mul_ne_zero
    all_goals first | assumption | exact two_ne_zero | exact pow_ne_zero _ a0
  · clear H
    simp only [e1]
    generalize P.pow (env "c" + env "d" * t ^ 2) (env "p") = Q
    generalize I.exp _ = E
    generalize eU : env "c" + env "d" * t ^ 2 = u at u0 ⊢
    field_simp
    rw [← eU, hd]
    ring

theorem rule23_v2fractional_real : CRule.HoldsFX rule23.heads rule23 .real :=
  ⟨by simp [Supported, rule23.heads], fun E _ => rule23_holdsF (.realWith E) (ArctanCalc.realWith E)⟩

/-- Off the branch cut of the inverse tangent. -/
theorem rule23_v2fractional_complex : CRule.HoldsFX rule23.heads rule23 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule23.heads]) (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule23_holdsF (Laws.offLog E) (ArctanCalc.offLog E)

theorem rule58_holdsF [CharZero 𝕜] (L : Laws I P) (A : ArctanCalc I) :
    AntiderivHoldsUnderF I P "x" rule58.conditions rule58.body rule58.result := by
  refine L.antideriv_near fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule58] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have hd := hc.1
  obtain ⟨⟨w0, hA⟩, h1, _⟩ := ht
  obtain ⟨hr, u0, e1⟩ := L.pow_three_halves_of h1
  have r0 := L.root_ne hr u0
  have a0 : env "a" ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := by tauto
  have m0 : env "n" ^ 2 + 1 ≠ 0 := by tauto
  have H := (L.deriv_linear_root_exp (n := env "n") (env "n") (-1 * env "a") (hasDerivAt_arccot_quadratic A hd w0 hA u0) hr u0).const_mul (-1 * (env "a" * env "c" * (env "n" ^ 2 + 1))⁻¹)
  refine ⟨_, _, H, ?_, hF.mono fun v hv => ⟨?_, by simp only [mul_inv]; ring⟩⟩
  rotate_left
  · obtain ⟨⟨w0, hA⟩, h1, _⟩ := hv
    obtain ⟨hr, u0, e1⟩ := L.pow_three_halves_of h1
    have r0 := L.root_ne hr u0
    refine ⟨⟨w0, hA⟩, hr, ?_⟩
    repeat' apply mul_ne_zero
    all_goals first | assumption | exact two_ne_zero | exact pow_ne_zero _ a0
  · clear H
    simp only [e1]
    generalize I.root (env "c" + env "d" * t ^ 2) 2 = r at *
    generalize I.exp _ = E
    generalize eU : env "c" + env "d" * t ^ 2 = u at u0 ⊢
    field_simp
    rw [← eU, hd]
    ring

theorem rule58_v2fractional_real : CRule.HoldsFX rule58.heads rule58 .real :=
  ⟨by simp [Supported, rule58.heads], fun E _ => rule58_holdsF (.realWith E) (ArctanCalc.realWith E)⟩

/-- Off the branch cut of the inverse cotangent. -/
theorem rule58_v2fractional_complex : CRule.HoldsFX rule58.heads rule58 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule58.heads]) (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule58_holdsF (Laws.offLog E) (ArctanCalc.offLog E)

theorem rule59_holdsF [CharZero 𝕜] (L : Laws I P) (A : ArctanCalc I) :
    AntiderivRecHoldsF I P "x" rule59.conditions rule59.body rule59.result rule59.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule59] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have hd := hc.1
  obtain ⟨hp, ⟨w0, hA⟩⟩ := ht
  have u0 := L.pow.ne_zero _ _ hp
  have hp1 : ∀ u, P.powDefined u (env "p") → P.powDefined u (env "p" + 1) := fun u h =>
    L.pow.defined_of_eq 1 h (by push_cast; ring)
  have e1 : P.pow (env "c" + env "d" * t ^ 2) (env "p" + 1) =
      P.pow (env "c" + env "d" * t ^ 2) (env "p") * (env "c" + env "d" * t ^ 2) := by
    simpa using L.pow.pow_eq (p := env "p") (q := env "p" + 1) 1 u0 (by push_cast; ring)
  have a0 : env "a" ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := by tauto
  have m0 : env "n" ^ 2 + 4 * (env "p" + 1) ^ 2 ≠ 0 := by tauto
  have H := (L.deriv_linear_pow_exp (n := env "n") (env "n") (2 * env "a" * (env "p" + 1)) (hasDerivAt_arccot_quadratic A hd w0 hA u0) hp).const_mul (-1 * (env "a" * env "c" * (env "n" ^ 2 + 4 * (env "p" + 1) ^ 2))⁻¹)
  refine ⟨_, fun _ => 2 * (env "p" + 1) * (2 * env "p" + 3) * (env "c" * (env "n" ^ 2 + 4 * (env "p" + 1) ^ 2))⁻¹, _, fun v z => by ring, H, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · tauto
  · have := hp1 _ hp
    repeat' apply And.intro
    all_goals first | assumption | skip
    all_goals repeat' apply mul_ne_zero
    all_goals first | assumption | exact two_ne_zero | exact pow_ne_zero _ a0
  · clear H
    simp only [e1]
    generalize P.pow (env "c" + env "d" * t ^ 2) (env "p") = Q
    generalize I.exp _ = E
    generalize eU : env "c" + env "d" * t ^ 2 = u at u0 ⊢
    field_simp
    rw [← eU, hd]
    ring

theorem rule59_v2fractional_real : CRule.HoldsFX rule59.heads rule59 .real :=
  ⟨by simp [Supported, rule59.heads], fun E _ => rule59_holdsF (.realWith E) (ArctanCalc.realWith E)⟩

/-- Off the branch cut of the inverse cotangent. -/
theorem rule59_v2fractional_complex : CRule.HoldsFX rule59.heads rule59 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule59.heads]) (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule59_holdsF (Laws.offLog E) (ArctanCalc.offLog E)

theorem rule60_holdsF [CharZero 𝕜] (L : Laws I P) (A : ArctanCalc I) :
    AntiderivHoldsUnderF I P "x" rule60.conditions rule60.body rule60.result := by
  refine L.antideriv_near fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule60] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have hd := hc.1
  obtain ⟨⟨w0, hA⟩, h1, _⟩ := ht
  obtain ⟨hr, u0, e1⟩ := L.pow_three_halves_of h1
  have r0 := L.root_ne hr u0
  have a0 : env "a" ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := by tauto
  have m0 : env "n" ^ 2 + 1 ≠ 0 := by tauto
  have H := (L.deriv_linear_root_exp (n := env "n") 1 (env "a" * env "n") (hasDerivAt_arccot_quadratic A hd w0 hA u0) hr u0).const_mul (-1 * (env "a" ^ 2 * env "c" * (env "n" ^ 2 + 1))⁻¹)
  refine ⟨_, _, H, ?_, hF.mono fun v hv => ⟨?_, by simp only [mul_inv]; ring⟩⟩
  rotate_left
  · obtain ⟨⟨w0, hA⟩, h1, _⟩ := hv
    obtain ⟨hr, u0, e1⟩ := L.pow_three_halves_of h1
    have r0 := L.root_ne hr u0
    refine ⟨⟨w0, hA⟩, hr, ?_⟩
    repeat' apply mul_ne_zero
    all_goals first | assumption | exact two_ne_zero | exact pow_ne_zero _ a0
  · clear H
    simp only [e1]
    generalize I.root (env "c" + env "d" * t ^ 2) 2 = r at *
    generalize I.exp _ = E
    generalize eU : env "c" + env "d" * t ^ 2 = u at u0 ⊢
    field_simp
    rw [← eU, hd]
    ring

theorem rule60_v2fractional_real : CRule.HoldsFX rule60.heads rule60 .real :=
  ⟨by simp [Supported, rule60.heads], fun E _ => rule60_holdsF (.realWith E) (ArctanCalc.realWith E)⟩

/-- Off the branch cut of the inverse cotangent. -/
theorem rule60_v2fractional_complex : CRule.HoldsFX rule60.heads rule60 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule60.heads]) (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule60_holdsF (Laws.offLog E) (ArctanCalc.offLog E)

theorem rule61_holdsF [CharZero 𝕜] (L : Laws I P) (A : ArctanCalc I) :
    AntiderivRecHoldsF I P "x" rule61.conditions rule61.body rule61.result rule61.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule61] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have hd := hc.1
  obtain ⟨hp, ⟨w0, hA⟩⟩ := ht
  have u0 := L.pow.ne_zero _ _ hp
  have hp1 : ∀ u, P.powDefined u (env "p") → P.powDefined u (env "p" + 1) := fun u h =>
    L.pow.defined_of_eq 1 h (by push_cast; ring)
  have e1 : P.pow (env "c" + env "d" * t ^ 2) (env "p" + 1) =
      P.pow (env "c" + env "d" * t ^ 2) (env "p") * (env "c" + env "d" * t ^ 2) := by
    simpa using L.pow.pow_eq (p := env "p") (q := env "p" + 1) 1 u0 (by push_cast; ring)
  have a0 : env "a" ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := by tauto
  have m0 : env "n" ^ 2 + 4 * (env "p" + 1) ^ 2 ≠ 0 := by tauto
  have H := (L.deriv_linear_pow_exp (n := env "n") (2 * (env "p" + 1)) (-1 * env "a" * env "n") (hasDerivAt_arccot_quadratic A hd w0 hA u0) hp).const_mul (env "a" ^ 2 * env "c" * (env "n" ^ 2 + 4 * (env "p" + 1) ^ 2))⁻¹
  refine ⟨_, fun _ => env "n" * (2 * env "p" + 3) * (env "a" * env "c" * (env "n" ^ 2 + 4 * (env "p" + 1) ^ 2))⁻¹, _, fun v z => by ring, H, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · tauto
  · have := hp1 _ hp
    repeat' apply And.intro
    all_goals first | assumption | skip
    all_goals repeat' apply mul_ne_zero
    all_goals first | assumption | exact two_ne_zero | exact pow_ne_zero _ a0
  · clear H
    simp only [e1]
    generalize P.pow (env "c" + env "d" * t ^ 2) (env "p") = Q
    generalize I.exp _ = E
    generalize eU : env "c" + env "d" * t ^ 2 = u at u0 ⊢
    field_simp
    rw [← eU, hd]
    ring

theorem rule61_v2fractional_real : CRule.HoldsFX rule61.heads rule61 .real :=
  ⟨by simp [Supported, rule61.heads], fun E _ => rule61_holdsF (.realWith E) (ArctanCalc.realWith E)⟩

/-- Off the branch cut of the inverse cotangent. -/
theorem rule61_v2fractional_complex : CRule.HoldsFX rule61.heads rule61 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule61.heads]) (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule61_holdsF (Laws.offLog E) (ArctanCalc.offLog E)

theorem rule63_holdsF [CharZero 𝕜] (L : Laws I P) (A : ArctanCalc I) :
    AntiderivRecHoldsF I P "x" rule63.conditions rule63.body rule63.result rule63.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule63] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have hd := hc.1
  obtain ⟨hp, ⟨w0, hA⟩⟩ := ht
  have u0 := L.pow.ne_zero _ _ hp
  have hp1 : ∀ u, P.powDefined u (env "p") → P.powDefined u (env "p" + 1) := fun u h =>
    L.pow.defined_of_eq 1 h (by push_cast; ring)
  have e1 : P.pow (env "c" + env "d" * t ^ 2) (env "p" + 1) =
      P.pow (env "c" + env "d" * t ^ 2) (env "p") * (env "c" + env "d" * t ^ 2) := by
    simpa using L.pow.pow_eq (p := env "p") (q := env "p" + 1) 1 u0 (by push_cast; ring)
  have a0 : env "a" ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := by tauto
  have m0 : env "n" ^ 2 + 4 * (env "p" + 1) ^ 2 ≠ 0 := by tauto
  have H := (L.deriv_linear_pow_exp (n := env "n") (env "n") (2 * (env "p" + 1) * env "a") (hasDerivAt_arccot_quadratic A hd w0 hA u0) hp).const_mul (env "a" ^ 3 * env "c" * (env "n" ^ 2 + 4 * (env "p" + 1) ^ 2))⁻¹
  refine ⟨_, fun _ => (env "n" ^ 2 + -1 * 2 * (env "p" + 1)) * (env "a" ^ 2 * env "c" * (env "n" ^ 2 + 4 * (env "p" + 1) ^ 2))⁻¹, _, fun v z => by ring, H, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · tauto
  · have := hp1 _ hp
    repeat' apply And.intro
    all_goals first | assumption | skip
    all_goals repeat' apply mul_ne_zero
    all_goals first | assumption | exact two_ne_zero | exact pow_ne_zero _ a0
  · clear H
    simp only [e1]
    generalize P.pow (env "c" + env "d" * t ^ 2) (env "p") = Q
    generalize I.exp _ = E
    generalize eU : env "c" + env "d" * t ^ 2 = u at u0 ⊢
    field_simp
    rw [← eU, hd]
    ring

theorem rule63_v2fractional_real : CRule.HoldsFX rule63.heads rule63 .real :=
  ⟨by simp [Supported, rule63.heads], fun E _ => rule63_holdsF (.realWith E) (ArctanCalc.realWith E)⟩

/-- Off the branch cut of the inverse cotangent. -/
theorem rule63_v2fractional_complex : CRule.HoldsFX rule63.heads rule63 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule63.heads]) (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule63_holdsF (Laws.offLog E) (ArctanCalc.offLog E)

end OSR.Rubi.S5_3_6
