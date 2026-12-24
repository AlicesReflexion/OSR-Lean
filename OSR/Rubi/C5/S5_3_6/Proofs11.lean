module

public import OSR.HeadSemantics
public import OSR.Rubi.C5.S5_3_6.Stated
public import OSR.Toolkit.InverseSecantSubstitution
public import OSR.Toolkit.IntegerPowerProducts
public import OSR.Toolkit.InverseTangentValues
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.6: substitution by the inverse tangent -/

namespace OSR.Rubi.S5_3_6

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule64_subst [CharZero 𝕜] (L : Laws I P) (V : ArctanValues I) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule64.conditions rule64.body rule64.result rule64.integrals rule64.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule64] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, ⟨k, hk⟩, ⟨j, hj⟩, c0⟩ := hc
  refine ⟨fun v => I.arctan ((env "a" * v)⁻¹), fun v => (1 + ((env "a" * v)⁻¹) ^ 2)⁻¹ * (-(env "a") / (env "a" * v) ^ 2), fun _ => -1 * P.pow (env "c") (env "p") * (P.pow (env "a") (env "m" + 1))⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.arctanDefined ((env "a" * t)⁻¹) := by tauto
  have u0 : env "a" * t ≠ 0 := by tauto
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have h1 : HasDerivAt (fun v => env "a" * v) (env "a") t := by simpa using (hasDerivAt_id' t).const_mul (env "a")
  have hu : HasDerivAt (fun v => (env "a" * v)⁻¹) (-(env "a") / (env "a" * t) ^ 2) t := h1.fun_inv u0
  have hr := V.root _ hf
  have r1 := V.ne _ hf
  have r0 := L.root_ne hr r1
  have s2 := L.root_sq _ hr
  have hd := (V.arctan _ hf).comp t hu
  have a1 := V.sin _ hf
  have a2 := V.cos _ hf
  set s := I.root (1 + ((env "a" * t)⁻¹) ^ 2) 2 with hs0
  have eU : env "c" + env "d" * t ^ 2 = env "c" * ((env "a" * t) ^ 2 * s ^ 2) := by
    rw [s2, he]
    field_simp
    ring
  have hU : P.powDefined (env "c" + env "d" * t ^ 2) (env "p") := by tauto
  have U0 := L.pow.ne_zero _ _ hU
  have D0 : env "c" ≠ 0 := fun h => U0 (by rw [eU, h, zero_mul])
  have T0 : t ^ k ≠ 0 := zpow_ne_zero _ t0
  have C0 : (env "a") ^ k ≠ 0 := zpow_ne_zero _ c0
  have pt : P.pow t (env "m") = t ^ k := by rw [hk, L.pow.pow_int]
  have pc : P.pow (env "a") (env "m" + 1) = (env "a") ^ k * env "a" := by
    rw [show env "m" + 1 = ((k + 1 : ℤ) : 𝕜) by rw [hk]; push_cast; ring, L.pow.pow_int, zpow_add_one₀ c0]
  have dc : P.powDefined (env "a") (env "m" + 1) := by
    rw [show env "m" + 1 = ((k + 1 : ℤ) : 𝕜) by rw [hk]; push_cast; ring]
    exact L.pow.int_defined _ _ c0
  have pU : P.pow (env "c" + env "d" * t ^ 2) (env "p") = P.pow (env "c") (env "p") * (((env "a") ^ j * t ^ j) ^ 2 * (s ^ j) ^ 2) := by
    rw [hj, L.pow.pow_int, L.pow.pow_int, eU, mul_zpow, zpow_mul_sq_mul_sq]
  have eN : env "m" + 2 * (env "p" + 1) = ((k + 2 * j + 2 : ℤ) : 𝕜) := by
    rw [hk, hj]
    push_cast
    ring
  have D1 : P.pow (env "c") (env "p") ≠ 0 := L.alg.ne_zero _ _ (hj ▸ L.pow.int_defined _ _ D0)
  have dD : P.powDefined (env "c") (env "p") := hj ▸ L.pow.int_defined _ _ D0
  have zN : ∀ z : 𝕜, z ≠ 0 → z ^ (k + 2 * j + 2) = z ^ k * (z ^ j) ^ 2 * z ^ 2 := fun z z0 =>
    zpow_add_two_mul_add z0 k j 2
  have kc : I.fnDefined .cot (I.arctan ((env "a" * t)⁻¹)) := L.fn.cot_of _ (by rw [a1]; exact mul_ne_zero (inv_ne_zero u0) (inv_ne_zero r0))
  have ec : I.fn .cot (I.arctan ((env "a" * t)⁻¹)) = env "a" * t := by
    rw [L.fn.cot_eq, a1, a2]
    field_simp
  have dS : P.powDefined (env "a" * t) (env "m" + 2 * (env "p" + 1)) := eN ▸ L.pow.int_defined _ _ u0
  have pS : P.pow (env "a" * t) (env "m" + 2 * (env "p" + 1)) = (env "a") ^ k * t ^ k * ((env "a") ^ j * t ^ j) ^ 2 * (env "a" * t) ^ 2 := by
    rw [eN, L.pow.pow_int, zN _ u0]
    simp only [mul_zpow, mul_pow]
  have e2 : 2 * (env "p" + 1) = ((2 * j + 2 : ℤ) : 𝕜) := by
    rw [hj]
    push_cast
    ring
  have dC : P.powDefined (s⁻¹) (2 * (env "p" + 1)) := e2 ▸ L.pow.int_defined _ _ (inv_ne_zero r0)
  have pC : P.pow (s⁻¹) (2 * (env "p" + 1)) = ((s ^ j) ^ 2 * s ^ 2)⁻¹ := by rw [e2, L.pow.pow_int, inv_zpow, zpow_even r0]
  have y1 := L.alg.ne_zero _ _ dC
  have y2 := L.alg.ne_zero _ _ dc
  simp only [ec, a2, pU, pt, pc, pC, pS] at y1 y2 ⊢
  refine ⟨hd, mul_ne_zero (inv_ne_zero r1) (div_ne_zero (neg_ne_zero.2 c0) (pow_ne_zero 2 u0)), hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | (beta_reduce
     rw [← s2]
     generalize P.pow (env "c") (env "p") = X at *
     have J1 : (env "a") ^ j ≠ 0 := zpow_ne_zero _ c0
     have J2 : t ^ j ≠ 0 := zpow_ne_zero _ t0
     have J3 : s ^ j ≠ 0 := zpow_ne_zero _ r0
     have J4 : s ^ k ≠ 0 := zpow_ne_zero _ r0
     generalize t ^ k = Z1 at *
     generalize (env "a") ^ k = Z2 at *
     generalize s ^ k = Z3 at *
     generalize s ^ j = Z4 at *
     generalize (env "a") ^ j = Z5 at *
     generalize t ^ j = Z6 at *
     field_simp)
  | assumption
  | tauto

theorem rule64_v2fractional_real : CRule.HoldsFX rule64.heads rule64 .real :=
  ⟨by simp [Supported, rule64.heads], fun E _ => rule64_subst (.realWith E) (.realWith E) openMaps_real⟩

/-- Off the branch cut of `arctan`, over ℂ. -/
theorem rule64_v2fractional_complex : CRule.HoldsFX rule64.heads rule64 .complex :=
  holdsFX_offCut_subst (by decide) (by simp [Supported, rule64.heads])
    (fun E _ => cutThin_arctan_inv (by decide) (by decide)) fun E _ =>
      rule64_subst (.offLog E) (.offLog E) openMaps_complex

end

end OSR.Rubi.S5_3_6
