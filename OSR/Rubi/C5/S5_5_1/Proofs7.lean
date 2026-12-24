module

public import OSR.HeadSemantics
public import OSR.Rubi.C5.S5_5_1.Stated
public import OSR.Rubi.C5.S5_5_1.Proofs1
public import OSR.Toolkit.InverseSecantSubstitution
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReciprocalQuadratic

@[expose] public section
noncomputable section

/-! # Rubi section 5.5.1: substitution by `1/x` -/

namespace OSR.Rubi.S5_5_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

noncomputable def rule17.heads : List OSR.HeadSem := []

theorem rule17_subst [CharZero 𝕜] (L : Laws I P) (_ : PowerReciprocal P) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule17.conditions rule17.body rule17.result rule17.integrals rule17.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule17] at hc ⊢
  read_rule at hc ⊢
  have hp := hc
  refine ⟨fun v => v⁻¹, fun v => -(v ^ 2)⁻¹, fun v => (-1 : 𝕜), fun _ => by ring, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccos (env "c" * t)⁻¹ := by tauto
  have u0 : env "c" * t ≠ 0 := by tauto
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul u0
  have t2 : ¬t ^ 2 = 0 := pow_ne_zero 2 t0
  have hz : t⁻¹ * (env "c")⁻¹ = (env "c" * t)⁻¹ := by rw [mul_inv, mul_comm]
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have eU : (env "d" + env "e" * t ^ 2) = (env "e" + env "d" * (t ^ 2)⁻¹) * t ^ 2 := by field_simp; ring
  have eE : env "e" + env "d" * t⁻¹ ^ 2 = (env "e" + env "d" * (t ^ 2)⁻¹) := by rw [inv_pow]
  have U0 := L.pow.ne_zero _ _ hU
  have E0 : (env "e" + env "d" * (t ^ 2)⁻¹) ≠ 0 := left_ne_zero_of_mul (eU ▸ U0)
  obtain ⟨k, hk⟩ := hp
  have dE : P.powDefined (env "e" + env "d" * (t ^ 2)⁻¹) (env "p") := hk ▸ L.pow.int_defined _ _ E0
  have pU : P.pow (env "d" + env "e" * t ^ 2) (env "p") = (env "e" + env "d" * (t ^ 2)⁻¹) ^ k * (t ^ k) ^ 2 := by
    rw [hk, L.pow.pow_int, eU, mul_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm k]
  have pE : P.pow (env "e" + env "d" * (t ^ 2)⁻¹) (env "p") = (env "e" + env "d" * (t ^ 2)⁻¹) ^ k := by rw [hk, L.pow.pow_int]
  have hT := zpow_even t0 k
  have he : 2 * (env "p" + 1) = ((2 * k + 2 : ℤ) : 𝕜) := by rw [hk]; push_cast; ring
  have d3 : P.powDefined t⁻¹ (2 * (env "p" + 1)) := he ▸ L.pow.int_defined _ _ (inv_ne_zero t0)
  have e3 : P.pow t⁻¹ (2 * (env "p" + 1)) = (t ^ (2 * k + 2))⁻¹ := by rw [he, L.pow.pow_int, inv_zpow]
  rw [hT] at e3
  have y0 := L.alg.ne_zero _ _ d3
  simp only [hz, eE]
  refine ⟨(hasDerivAt_inv t0), neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 t0)), hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | rw [pU, pE, e3]
    have T0 : t ^ k ≠ 0 := zpow_ne_zero _ t0
    generalize (env "e" + env "d" * (t ^ 2)⁻¹) ^ k = X
    generalize t ^ k = T at *
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)⁻¹) (env "n") = V
    field_simp
  | assumption
  | tauto
  | skip

theorem rule17_v2fractional_real : CRule.HoldsFX rule17.heads rule17 .real :=
  ⟨by simp [Supported, rule17.heads], fun E _ => rule17_subst (.realWith E) (.realWith E) openMaps_real⟩

theorem rule17_v2fractional_complex : CRule.HoldsFX rule17.heads rule17 .complex :=
  ⟨by simp [Supported, rule17.heads], fun E _ => rule17_subst (.complexWith E) (.complexWith E) openMaps_complex⟩

noncomputable def rule18.heads : List OSR.HeadSem := []

theorem rule18_subst [CharZero 𝕜] (L : Laws I P) (_ : PowerReciprocal P) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule18.conditions rule18.body rule18.result rule18.integrals rule18.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule18] at hc ⊢
  read_rule at hc ⊢
  have hp := hc
  refine ⟨fun v => v⁻¹, fun v => -(v ^ 2)⁻¹, fun v => (-1 : 𝕜), fun _ => by ring, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsin (env "c" * t)⁻¹ := by tauto
  have u0 : env "c" * t ≠ 0 := by tauto
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul u0
  have t2 : ¬t ^ 2 = 0 := pow_ne_zero 2 t0
  have hz : t⁻¹ * (env "c")⁻¹ = (env "c" * t)⁻¹ := by rw [mul_inv, mul_comm]
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have eU : (env "d" + env "e" * t ^ 2) = (env "e" + env "d" * (t ^ 2)⁻¹) * t ^ 2 := by field_simp; ring
  have eE : env "e" + env "d" * t⁻¹ ^ 2 = (env "e" + env "d" * (t ^ 2)⁻¹) := by rw [inv_pow]
  have U0 := L.pow.ne_zero _ _ hU
  have E0 : (env "e" + env "d" * (t ^ 2)⁻¹) ≠ 0 := left_ne_zero_of_mul (eU ▸ U0)
  obtain ⟨k, hk⟩ := hp
  have dE : P.powDefined (env "e" + env "d" * (t ^ 2)⁻¹) (env "p") := hk ▸ L.pow.int_defined _ _ E0
  have pU : P.pow (env "d" + env "e" * t ^ 2) (env "p") = (env "e" + env "d" * (t ^ 2)⁻¹) ^ k * (t ^ k) ^ 2 := by
    rw [hk, L.pow.pow_int, eU, mul_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm k]
  have pE : P.pow (env "e" + env "d" * (t ^ 2)⁻¹) (env "p") = (env "e" + env "d" * (t ^ 2)⁻¹) ^ k := by rw [hk, L.pow.pow_int]
  have hT := zpow_even t0 k
  have he : 2 * (env "p" + 1) = ((2 * k + 2 : ℤ) : 𝕜) := by rw [hk]; push_cast; ring
  have d3 : P.powDefined t⁻¹ (2 * (env "p" + 1)) := he ▸ L.pow.int_defined _ _ (inv_ne_zero t0)
  have e3 : P.pow t⁻¹ (2 * (env "p" + 1)) = (t ^ (2 * k + 2))⁻¹ := by rw [he, L.pow.pow_int, inv_zpow]
  rw [hT] at e3
  have y0 := L.alg.ne_zero _ _ d3
  simp only [hz, eE]
  refine ⟨(hasDerivAt_inv t0), neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 t0)), hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | rw [pU, pE, e3]
    have T0 : t ^ k ≠ 0 := zpow_ne_zero _ t0
    generalize (env "e" + env "d" * (t ^ 2)⁻¹) ^ k = X
    generalize t ^ k = T at *
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)⁻¹) (env "n") = V
    field_simp
  | assumption
  | tauto
  | skip

theorem rule18_v2fractional_real : CRule.HoldsFX rule18.heads rule18 .real :=
  ⟨by simp [Supported, rule18.heads], fun E _ => rule18_subst (.realWith E) (.realWith E) openMaps_real⟩

theorem rule18_v2fractional_complex : CRule.HoldsFX rule18.heads rule18 .complex :=
  ⟨by simp [Supported, rule18.heads], fun E _ => rule18_subst (.complexWith E) (.complexWith E) openMaps_complex⟩

noncomputable def rule27.heads : List OSR.HeadSem := []

theorem rule27_subst [CharZero 𝕜] (L : Laws I P) (R : PowerReciprocal P) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule27.conditions rule27.body rule27.result rule27.integrals rule27.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule27] at hc ⊢
  read_rule at hc ⊢
  have hp := hc
  refine ⟨fun v => v⁻¹, fun v => -(v ^ 2)⁻¹, fun v => (-1 : 𝕜), fun _ => by ring, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccos (env "c" * t)⁻¹ := by tauto
  have u0 : env "c" * t ≠ 0 := by tauto
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul u0
  have t2 : ¬t ^ 2 = 0 := pow_ne_zero 2 t0
  have hz : t⁻¹ * (env "c")⁻¹ = (env "c" * t)⁻¹ := by rw [mul_inv, mul_comm]
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have eU : (env "d" + env "e" * t ^ 2) = (env "e" + env "d" * (t ^ 2)⁻¹) * t ^ 2 := by field_simp; ring
  have eE : env "e" + env "d" * t⁻¹ ^ 2 = (env "e" + env "d" * (t ^ 2)⁻¹) := by rw [inv_pow]
  have U0 := L.pow.ne_zero _ _ hU
  have E0 : (env "e" + env "d" * (t ^ 2)⁻¹) ≠ 0 := left_ne_zero_of_mul (eU ▸ U0)
  obtain ⟨k, hk⟩ := hp
  have dE : P.powDefined (env "e" + env "d" * (t ^ 2)⁻¹) (env "p") := hk ▸ L.pow.int_defined _ _ E0
  have pU : P.pow (env "d" + env "e" * t ^ 2) (env "p") = (env "e" + env "d" * (t ^ 2)⁻¹) ^ k * (t ^ k) ^ 2 := by
    rw [hk, L.pow.pow_int, eU, mul_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm k]
  have pE : P.pow (env "e" + env "d" * (t ^ 2)⁻¹) (env "p") = (env "e" + env "d" * (t ^ 2)⁻¹) ^ k := by rw [hk, L.pow.pow_int]
  have hT := zpow_even t0 k
  have he : 2 * (env "p" + 1) = ((2 * k + 2 : ℤ) : 𝕜) := by rw [hk]; push_cast; ring
  have dm : P.powDefined t (env "m") := by tauto
  have M0' := L.alg.ne_zero _ _ dm
  have d1 := L.pow.shift_defined t (env "m") (2 * k + 2) dm
  have e1 := L.pow.pow_add_int t (env "m") (2 * k + 2) t0
  obtain ⟨d2, e2⟩ := L.opposite d1 rfl
  obtain ⟨d3, e3⟩ := R _ _ d2
  rw [e2, e1, hT] at e3
  rw [neg_neg, ← he] at d3 e3
  have y0 := L.alg.ne_zero _ _ d3
  simp only [hz, eE]
  refine ⟨(hasDerivAt_inv t0), neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 t0)), hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | rw [pU, pE, e3]
    have T0 : t ^ k ≠ 0 := zpow_ne_zero _ t0
    generalize (env "e" + env "d" * (t ^ 2)⁻¹) ^ k = X
    generalize t ^ k = T at *
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)⁻¹) (env "n") = V
    generalize P.pow t (env "m") = M at *
    have M0 : M ≠ 0 := M0'
    field_simp
  | assumption
  | tauto
  | skip

theorem rule27_v2fractional_real : CRule.HoldsFX rule27.heads rule27 .real :=
  ⟨by simp [Supported, rule27.heads], fun E _ => rule27_subst (.realWith E) (.realWith E) openMaps_real⟩

theorem rule27_v2fractional_complex : CRule.HoldsFX rule27.heads rule27 .complex :=
  ⟨by simp [Supported, rule27.heads], fun E _ => rule27_subst (.complexWith E) (.complexWith E) openMaps_complex⟩

noncomputable def rule28.heads : List OSR.HeadSem := []

theorem rule28_subst [CharZero 𝕜] (L : Laws I P) (R : PowerReciprocal P) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule28.conditions rule28.body rule28.result rule28.integrals rule28.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule28] at hc ⊢
  read_rule at hc ⊢
  have hp := hc
  refine ⟨fun v => v⁻¹, fun v => -(v ^ 2)⁻¹, fun v => (-1 : 𝕜), fun _ => by ring, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsin (env "c" * t)⁻¹ := by tauto
  have u0 : env "c" * t ≠ 0 := by tauto
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul u0
  have t2 : ¬t ^ 2 = 0 := pow_ne_zero 2 t0
  have hz : t⁻¹ * (env "c")⁻¹ = (env "c" * t)⁻¹ := by rw [mul_inv, mul_comm]
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have eU : (env "d" + env "e" * t ^ 2) = (env "e" + env "d" * (t ^ 2)⁻¹) * t ^ 2 := by field_simp; ring
  have eE : env "e" + env "d" * t⁻¹ ^ 2 = (env "e" + env "d" * (t ^ 2)⁻¹) := by rw [inv_pow]
  have U0 := L.pow.ne_zero _ _ hU
  have E0 : (env "e" + env "d" * (t ^ 2)⁻¹) ≠ 0 := left_ne_zero_of_mul (eU ▸ U0)
  obtain ⟨k, hk⟩ := hp
  have dE : P.powDefined (env "e" + env "d" * (t ^ 2)⁻¹) (env "p") := hk ▸ L.pow.int_defined _ _ E0
  have pU : P.pow (env "d" + env "e" * t ^ 2) (env "p") = (env "e" + env "d" * (t ^ 2)⁻¹) ^ k * (t ^ k) ^ 2 := by
    rw [hk, L.pow.pow_int, eU, mul_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm k]
  have pE : P.pow (env "e" + env "d" * (t ^ 2)⁻¹) (env "p") = (env "e" + env "d" * (t ^ 2)⁻¹) ^ k := by rw [hk, L.pow.pow_int]
  have hT := zpow_even t0 k
  have he : 2 * (env "p" + 1) = ((2 * k + 2 : ℤ) : 𝕜) := by rw [hk]; push_cast; ring
  have dm : P.powDefined t (env "m") := by tauto
  have M0' := L.alg.ne_zero _ _ dm
  have d1 := L.pow.shift_defined t (env "m") (2 * k + 2) dm
  have e1 := L.pow.pow_add_int t (env "m") (2 * k + 2) t0
  obtain ⟨d2, e2⟩ := L.opposite d1 rfl
  obtain ⟨d3, e3⟩ := R _ _ d2
  rw [e2, e1, hT] at e3
  rw [neg_neg, ← he] at d3 e3
  have y0 := L.alg.ne_zero _ _ d3
  simp only [hz, eE]
  refine ⟨(hasDerivAt_inv t0), neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 t0)), hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | rw [pU, pE, e3]
    have T0 : t ^ k ≠ 0 := zpow_ne_zero _ t0
    generalize (env "e" + env "d" * (t ^ 2)⁻¹) ^ k = X
    generalize t ^ k = T at *
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)⁻¹) (env "n") = V
    generalize P.pow t (env "m") = M at *
    have M0 : M ≠ 0 := M0'
    field_simp
  | assumption
  | tauto
  | skip

theorem rule28_v2fractional_real : CRule.HoldsFX rule28.heads rule28 .real :=
  ⟨by simp [Supported, rule28.heads], fun E _ => rule28_subst (.realWith E) (.realWith E) openMaps_real⟩

theorem rule28_v2fractional_complex : CRule.HoldsFX rule28.heads rule28 .complex :=
  ⟨by simp [Supported, rule28.heads], fun E _ => rule28_subst (.complexWith E) (.complexWith E) openMaps_complex⟩

noncomputable def rule19.heads : List OSR.HeadSem := []

theorem rule19_subst [CharZero 𝕜] (L : Laws I P) (_ : PowerReciprocal P) (hM : OpenMaps 𝕜) (rr : RootReciprocal I) :
    AntiderivSubstHoldsF I P "x" rule19.conditions rule19.body rule19.result rule19.integrals rule19.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule19] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨-, -, -, hp, he0, hd0, -⟩ := hc
  refine ⟨fun v => v⁻¹, fun v => -(v ^ 2)⁻¹, fun v => -1 * I.root (v ^ 2) 2 * v⁻¹, fun _ => by ring, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccos (env "c" * t)⁻¹ := by tauto
  have u0 : env "c" * t ≠ 0 := by tauto
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul u0
  have t2 : ¬t ^ 2 = 0 := pow_ne_zero 2 t0
  have hz : t⁻¹ * (env "c")⁻¹ = (env "c" * t)⁻¹ := by rw [mul_inv, mul_comm]
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have eU : (env "d" + env "e" * t ^ 2) = (env "e" + env "d" * (t ^ 2)⁻¹) * t ^ 2 := by field_simp; ring
  have eE : env "e" + env "d" * t⁻¹ ^ 2 = (env "e" + env "d" * (t ^ 2)⁻¹) := by rw [inv_pow]
  have U0 := L.pow.ne_zero _ _ hU
  have E0 : (env "e" + env "d" * (t ^ 2)⁻¹) ≠ 0 := left_ne_zero_of_mul (eU ▸ U0)
  obtain ⟨k, hk⟩ := hp
  have rU : RootOK I (env "d" + env "e" * t ^ 2) := ⟨L.root_of_half _ _ k hU (by linear_combination hk), U0⟩
  obtain ⟨rS, rE, hR⟩ := rr _ _ _ he0 hd0 rU
  have hj : env "p" = ((k - 1 : ℤ) : 𝕜) + 2⁻¹ := by
    have h2 : (2⁻¹ : 𝕜) + 2⁻¹ = 1 := by norm_num
    push_cast
    linear_combination hk - h2
  have dE : P.powDefined (env "e" + env "d" * (t ^ 2)⁻¹) (env "p") := L.root_pow _ _ rE.1 rE.2
  obtain ⟨-, -, pU⟩ := L.pow_int_half hj rU
  obtain ⟨-, r0, pE⟩ := L.pow_int_half hj rE
  have eU2 : (env "d" + env "e" * t ^ 2) ^ (k - 1) = (env "e" + env "d" * (t ^ 2)⁻¹) ^ (k - 1) * (t ^ (k - 1)) ^ 2 := by
    rw [eU, mul_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm (k - 1)]
  rw [eU2] at pU
  have hT := zpow_odd_cube t0 k
  have he : 2 * (env "p" + 1) = ((2 * k + 1 : ℤ) : 𝕜) := by
    push_cast
    have h2 : (2 : 𝕜) * 2⁻¹ = 1 := by norm_num
    linear_combination 2 * hk - h2
  have d3 : P.powDefined t⁻¹ (2 * (env "p" + 1)) := he ▸ L.pow.int_defined _ _ (inv_ne_zero t0)
  have e3 : P.pow t⁻¹ (2 * (env "p" + 1)) = (t ^ (2 * k + 1))⁻¹ := by rw [he, L.pow.pow_int, inv_zpow]
  rw [hT] at e3
  have y0 := L.alg.ne_zero _ _ d3
  simp only [hz, eE]
  have q1 := rE.1
  have q2 := rU.1
  have q3 := rS.1
  refine ⟨(hasDerivAt_inv t0), neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 t0)), L.square_root_factor t0 rS.1, ?_⟩
  repeat' apply And.intro
  all_goals first
  | rw [pU, pE, e3, hR]
    have T0 : t ^ (k - 1) ≠ 0 := zpow_ne_zero _ t0
    generalize I.root (env "e" + env "d" * (t ^ 2)⁻¹) 2 = r at *
    generalize (env "e" + env "d" * (t ^ 2)⁻¹) ^ (k - 1) = X
    generalize t ^ (k - 1) = T at *
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)⁻¹) (env "n") = V
    field_simp
  | assumption
  | tauto
  | skip

theorem rule19_v2fractional_real : CRule.HoldsFX rule19.heads rule19 .real :=
  ⟨by simp [Supported, rule19.heads], fun E _ => rule19_subst (.realWith E) (.realWith E) openMaps_real (.real E)⟩

theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex :=
  ⟨by simp [Supported, rule19.heads], fun E _ => rule19_subst (.complexWith E) (.complexWith E) openMaps_complex (.complex E)⟩

noncomputable def rule20.heads : List OSR.HeadSem := []

theorem rule20_subst [CharZero 𝕜] (L : Laws I P) (_ : PowerReciprocal P) (hM : OpenMaps 𝕜) (rr : RootReciprocal I) :
    AntiderivSubstHoldsF I P "x" rule20.conditions rule20.body rule20.result rule20.integrals rule20.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule20] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨-, -, -, hp, he0, hd0, -⟩ := hc
  refine ⟨fun v => v⁻¹, fun v => -(v ^ 2)⁻¹, fun v => -1 * I.root (v ^ 2) 2 * v⁻¹, fun _ => by ring, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsin (env "c" * t)⁻¹ := by tauto
  have u0 : env "c" * t ≠ 0 := by tauto
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul u0
  have t2 : ¬t ^ 2 = 0 := pow_ne_zero 2 t0
  have hz : t⁻¹ * (env "c")⁻¹ = (env "c" * t)⁻¹ := by rw [mul_inv, mul_comm]
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have eU : (env "d" + env "e" * t ^ 2) = (env "e" + env "d" * (t ^ 2)⁻¹) * t ^ 2 := by field_simp; ring
  have eE : env "e" + env "d" * t⁻¹ ^ 2 = (env "e" + env "d" * (t ^ 2)⁻¹) := by rw [inv_pow]
  have U0 := L.pow.ne_zero _ _ hU
  have E0 : (env "e" + env "d" * (t ^ 2)⁻¹) ≠ 0 := left_ne_zero_of_mul (eU ▸ U0)
  obtain ⟨k, hk⟩ := hp
  have rU : RootOK I (env "d" + env "e" * t ^ 2) := ⟨L.root_of_half _ _ k hU (by linear_combination hk), U0⟩
  obtain ⟨rS, rE, hR⟩ := rr _ _ _ he0 hd0 rU
  have hj : env "p" = ((k - 1 : ℤ) : 𝕜) + 2⁻¹ := by
    have h2 : (2⁻¹ : 𝕜) + 2⁻¹ = 1 := by norm_num
    push_cast
    linear_combination hk - h2
  have dE : P.powDefined (env "e" + env "d" * (t ^ 2)⁻¹) (env "p") := L.root_pow _ _ rE.1 rE.2
  obtain ⟨-, -, pU⟩ := L.pow_int_half hj rU
  obtain ⟨-, r0, pE⟩ := L.pow_int_half hj rE
  have eU2 : (env "d" + env "e" * t ^ 2) ^ (k - 1) = (env "e" + env "d" * (t ^ 2)⁻¹) ^ (k - 1) * (t ^ (k - 1)) ^ 2 := by
    rw [eU, mul_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm (k - 1)]
  rw [eU2] at pU
  have hT := zpow_odd_cube t0 k
  have he : 2 * (env "p" + 1) = ((2 * k + 1 : ℤ) : 𝕜) := by
    push_cast
    have h2 : (2 : 𝕜) * 2⁻¹ = 1 := by norm_num
    linear_combination 2 * hk - h2
  have d3 : P.powDefined t⁻¹ (2 * (env "p" + 1)) := he ▸ L.pow.int_defined _ _ (inv_ne_zero t0)
  have e3 : P.pow t⁻¹ (2 * (env "p" + 1)) = (t ^ (2 * k + 1))⁻¹ := by rw [he, L.pow.pow_int, inv_zpow]
  rw [hT] at e3
  have y0 := L.alg.ne_zero _ _ d3
  simp only [hz, eE]
  have q1 := rE.1
  have q2 := rU.1
  have q3 := rS.1
  refine ⟨(hasDerivAt_inv t0), neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 t0)), L.square_root_factor t0 rS.1, ?_⟩
  repeat' apply And.intro
  all_goals first
  | rw [pU, pE, e3, hR]
    have T0 : t ^ (k - 1) ≠ 0 := zpow_ne_zero _ t0
    generalize I.root (env "e" + env "d" * (t ^ 2)⁻¹) 2 = r at *
    generalize (env "e" + env "d" * (t ^ 2)⁻¹) ^ (k - 1) = X
    generalize t ^ (k - 1) = T at *
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)⁻¹) (env "n") = V
    field_simp
  | assumption
  | tauto
  | skip

theorem rule20_v2fractional_real : CRule.HoldsFX rule20.heads rule20 .real :=
  ⟨by simp [Supported, rule20.heads], fun E _ => rule20_subst (.realWith E) (.realWith E) openMaps_real (.real E)⟩

theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  ⟨by simp [Supported, rule20.heads], fun E _ => rule20_subst (.complexWith E) (.complexWith E) openMaps_complex (.complex E)⟩

noncomputable def rule29.heads : List OSR.HeadSem := []

theorem rule29_subst [CharZero 𝕜] (L : Laws I P) (R : PowerReciprocal P) (hM : OpenMaps 𝕜) (rr : RootReciprocal I) :
    AntiderivSubstHoldsF I P "x" rule29.conditions rule29.body rule29.result rule29.integrals rule29.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule29] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨hp, he0, hd0⟩ := hc
  refine ⟨fun v => v⁻¹, fun v => -(v ^ 2)⁻¹, fun v => -1 * I.root (v ^ 2) 2 * v⁻¹, fun _ => by ring, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccos (env "c" * t)⁻¹ := by tauto
  have u0 : env "c" * t ≠ 0 := by tauto
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul u0
  have t2 : ¬t ^ 2 = 0 := pow_ne_zero 2 t0
  have hz : t⁻¹ * (env "c")⁻¹ = (env "c" * t)⁻¹ := by rw [mul_inv, mul_comm]
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have eU : (env "d" + env "e" * t ^ 2) = (env "e" + env "d" * (t ^ 2)⁻¹) * t ^ 2 := by field_simp; ring
  have eE : env "e" + env "d" * t⁻¹ ^ 2 = (env "e" + env "d" * (t ^ 2)⁻¹) := by rw [inv_pow]
  have U0 := L.pow.ne_zero _ _ hU
  have E0 : (env "e" + env "d" * (t ^ 2)⁻¹) ≠ 0 := left_ne_zero_of_mul (eU ▸ U0)
  obtain ⟨k, hk⟩ := hp
  have rU : RootOK I (env "d" + env "e" * t ^ 2) := ⟨L.root_of_half _ _ k hU (by linear_combination hk), U0⟩
  obtain ⟨rS, rE, hR⟩ := rr _ _ _ he0 hd0 rU
  have hj : env "p" = ((k - 1 : ℤ) : 𝕜) + 2⁻¹ := by
    have h2 : (2⁻¹ : 𝕜) + 2⁻¹ = 1 := by norm_num
    push_cast
    linear_combination hk - h2
  have dE : P.powDefined (env "e" + env "d" * (t ^ 2)⁻¹) (env "p") := L.root_pow _ _ rE.1 rE.2
  obtain ⟨-, -, pU⟩ := L.pow_int_half hj rU
  obtain ⟨-, r0, pE⟩ := L.pow_int_half hj rE
  have eU2 : (env "d" + env "e" * t ^ 2) ^ (k - 1) = (env "e" + env "d" * (t ^ 2)⁻¹) ^ (k - 1) * (t ^ (k - 1)) ^ 2 := by
    rw [eU, mul_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm (k - 1)]
  rw [eU2] at pU
  have hT := zpow_odd_cube t0 k
  have he : 2 * (env "p" + 1) = ((2 * k + 1 : ℤ) : 𝕜) := by
    push_cast
    have h2 : (2 : 𝕜) * 2⁻¹ = 1 := by norm_num
    linear_combination 2 * hk - h2
  have dm : P.powDefined t (env "m") := by tauto
  have M0' := L.alg.ne_zero _ _ dm
  have d1 := L.pow.shift_defined t (env "m") (2 * k + 1) dm
  have e1 := L.pow.pow_add_int t (env "m") (2 * k + 1) t0
  obtain ⟨d2, e2⟩ := L.opposite d1 rfl
  obtain ⟨d3, e3⟩ := R _ _ d2
  rw [e2, e1, hT] at e3
  rw [neg_neg, ← he] at d3 e3
  have y0 := L.alg.ne_zero _ _ d3
  simp only [hz, eE]
  have q1 := rE.1
  have q2 := rU.1
  have q3 := rS.1
  refine ⟨(hasDerivAt_inv t0), neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 t0)), L.square_root_factor t0 rS.1, ?_⟩
  repeat' apply And.intro
  all_goals first
  | rw [pU, pE, e3, hR]
    have T0 : t ^ (k - 1) ≠ 0 := zpow_ne_zero _ t0
    generalize I.root (env "e" + env "d" * (t ^ 2)⁻¹) 2 = r at *
    generalize (env "e" + env "d" * (t ^ 2)⁻¹) ^ (k - 1) = X
    generalize t ^ (k - 1) = T at *
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)⁻¹) (env "n") = V
    generalize P.pow t (env "m") = M at *
    have M0 : M ≠ 0 := M0'
    field_simp
  | assumption
  | tauto
  | skip

theorem rule29_v2fractional_real : CRule.HoldsFX rule29.heads rule29 .real :=
  ⟨by simp [Supported, rule29.heads], fun E _ => rule29_subst (.realWith E) (.realWith E) openMaps_real (.real E)⟩

theorem rule29_v2fractional_complex : CRule.HoldsFX rule29.heads rule29 .complex :=
  ⟨by simp [Supported, rule29.heads], fun E _ => rule29_subst (.complexWith E) (.complexWith E) openMaps_complex (.complex E)⟩

noncomputable def rule30.heads : List OSR.HeadSem := []

theorem rule30_subst [CharZero 𝕜] (L : Laws I P) (R : PowerReciprocal P) (hM : OpenMaps 𝕜) (rr : RootReciprocal I) :
    AntiderivSubstHoldsF I P "x" rule30.conditions rule30.body rule30.result rule30.integrals rule30.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule30] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨hp, he0, hd0⟩ := hc
  refine ⟨fun v => v⁻¹, fun v => -(v ^ 2)⁻¹, fun v => -1 * I.root (v ^ 2) 2 * v⁻¹, fun _ => by ring, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsin (env "c" * t)⁻¹ := by tauto
  have u0 : env "c" * t ≠ 0 := by tauto
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul u0
  have t2 : ¬t ^ 2 = 0 := pow_ne_zero 2 t0
  have hz : t⁻¹ * (env "c")⁻¹ = (env "c" * t)⁻¹ := by rw [mul_inv, mul_comm]
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have eU : (env "d" + env "e" * t ^ 2) = (env "e" + env "d" * (t ^ 2)⁻¹) * t ^ 2 := by field_simp; ring
  have eE : env "e" + env "d" * t⁻¹ ^ 2 = (env "e" + env "d" * (t ^ 2)⁻¹) := by rw [inv_pow]
  have U0 := L.pow.ne_zero _ _ hU
  have E0 : (env "e" + env "d" * (t ^ 2)⁻¹) ≠ 0 := left_ne_zero_of_mul (eU ▸ U0)
  obtain ⟨k, hk⟩ := hp
  have rU : RootOK I (env "d" + env "e" * t ^ 2) := ⟨L.root_of_half _ _ k hU (by linear_combination hk), U0⟩
  obtain ⟨rS, rE, hR⟩ := rr _ _ _ he0 hd0 rU
  have hj : env "p" = ((k - 1 : ℤ) : 𝕜) + 2⁻¹ := by
    have h2 : (2⁻¹ : 𝕜) + 2⁻¹ = 1 := by norm_num
    push_cast
    linear_combination hk - h2
  have dE : P.powDefined (env "e" + env "d" * (t ^ 2)⁻¹) (env "p") := L.root_pow _ _ rE.1 rE.2
  obtain ⟨-, -, pU⟩ := L.pow_int_half hj rU
  obtain ⟨-, r0, pE⟩ := L.pow_int_half hj rE
  have eU2 : (env "d" + env "e" * t ^ 2) ^ (k - 1) = (env "e" + env "d" * (t ^ 2)⁻¹) ^ (k - 1) * (t ^ (k - 1)) ^ 2 := by
    rw [eU, mul_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm (k - 1)]
  rw [eU2] at pU
  have hT := zpow_odd_cube t0 k
  have he : 2 * (env "p" + 1) = ((2 * k + 1 : ℤ) : 𝕜) := by
    push_cast
    have h2 : (2 : 𝕜) * 2⁻¹ = 1 := by norm_num
    linear_combination 2 * hk - h2
  have dm : P.powDefined t (env "m") := by tauto
  have M0' := L.alg.ne_zero _ _ dm
  have d1 := L.pow.shift_defined t (env "m") (2 * k + 1) dm
  have e1 := L.pow.pow_add_int t (env "m") (2 * k + 1) t0
  obtain ⟨d2, e2⟩ := L.opposite d1 rfl
  obtain ⟨d3, e3⟩ := R _ _ d2
  rw [e2, e1, hT] at e3
  rw [neg_neg, ← he] at d3 e3
  have y0 := L.alg.ne_zero _ _ d3
  simp only [hz, eE]
  have q1 := rE.1
  have q2 := rU.1
  have q3 := rS.1
  refine ⟨(hasDerivAt_inv t0), neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 t0)), L.square_root_factor t0 rS.1, ?_⟩
  repeat' apply And.intro
  all_goals first
  | rw [pU, pE, e3, hR]
    have T0 : t ^ (k - 1) ≠ 0 := zpow_ne_zero _ t0
    generalize I.root (env "e" + env "d" * (t ^ 2)⁻¹) 2 = r at *
    generalize (env "e" + env "d" * (t ^ 2)⁻¹) ^ (k - 1) = X
    generalize t ^ (k - 1) = T at *
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)⁻¹) (env "n") = V
    generalize P.pow t (env "m") = M at *
    have M0 : M ≠ 0 := M0'
    field_simp
  | assumption
  | tauto
  | skip

theorem rule30_v2fractional_real : CRule.HoldsFX rule30.heads rule30 .real :=
  ⟨by simp [Supported, rule30.heads], fun E _ => rule30_subst (.realWith E) (.realWith E) openMaps_real (.real E)⟩

theorem rule30_v2fractional_complex : CRule.HoldsFX rule30.heads rule30 .complex :=
  ⟨by simp [Supported, rule30.heads], fun E _ => rule30_subst (.complexWith E) (.complexWith E) openMaps_complex (.complex E)⟩

end

end OSR.Rubi.S5_5_1
