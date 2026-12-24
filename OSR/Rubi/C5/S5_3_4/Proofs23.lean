module

public import OSR.HeadSemantics
public import OSR.Rubi.C5.S5_3_4.Stated
public import OSR.Toolkit.InverseSecantSubstitution
public import OSR.Toolkit.IntegerPowerProducts
public import OSR.Toolkit.InverseTangentValues
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: substitution by the inverse tangent -/

namespace OSR.Rubi.S5_3_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

noncomputable def rule93.heads : List OSR.HeadSem := []

theorem rule93_subst [CharZero 𝕜] (L : Laws I P) (V : ArctanValues I) (hM : OpenMaps 𝕜)
    (hs : ∀ d u p, I.lt 0 d → P.powDefined u p → P.powDefined (d * u) p) :
    AntiderivSubstHoldsF I P "x" rule93.conditions rule93.body rule93.result rule93.integrals rule93.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule93] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, d0, c0⟩ := hc
  refine ⟨fun v => I.arctan (env "c" * v), fun v => (1 + (env "c" * v) ^ 2)⁻¹ * env "c", fun _ => 1 * (I.root (env "d") 2)⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.arctanDefined (env "c" * t) := by tauto
  have w0 : I.rootDefined (env "d" + env "e" * t ^ 2) 2 ∧ ¬t * I.root (env "d" + env "e" * t ^ 2) 2 = 0 := by tauto
  have t0 : t ≠ 0 := left_ne_zero_of_mul w0.2
  have u0 : env "c" * t ≠ 0 := mul_ne_zero c0 t0
  have h1 : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have hu := h1
  have hr := V.root _ hf
  have r1 := V.ne _ hf
  have r0 := L.root_ne hr r1
  have s2 := L.root_sq _ hr
  have hd := (V.arctan _ hf).comp t hu
  have a1 := V.sin _ hf
  have a2 := V.cos _ hf
  set s := I.root (1 + (env "c" * t) ^ 2) 2 with hs0
  have eU : env "d" + env "e" * t ^ 2 = env "d" * s ^ 2 := by
    rw [s2, he]
    ring
  have hz : RootOK I (1 + (env "c" * t) ^ 2) := ⟨hr, r1⟩
  have hrs : ∀ {z}, RootOK I z → I.rootDefined (env "d") 2 ∧ I.root (env "d") 2 ≠ 0 ∧
      I.root (env "d" * z) 2 = I.root (env "d") 2 * I.root z 2 := fun {z} hz => by
    have d5 : env "d" ≠ 0 := fun h => by
      have h2 : P.powDefined (env "d" + env "e" * t ^ 2) 2⁻¹ := L.root_pow _ _ w0.1 (L.of_root_ne w0.1 (right_ne_zero_of_mul w0.2))
      exact L.pow.ne_zero _ _ h2 (by rw [he, h]; ring)
    obtain ⟨p1, p2, p3⟩ := L.pow_scale hs (u := z) (p := 2⁻¹) d5 (.inr d0) (L.root_pow _ _ hz.1 hz.2)
    have r2 := L.root_of_half _ _ 1 p1 (by norm_num)
    refine ⟨r2, L.root_ne r2 d5, ?_⟩
    rw [L.pow_half _ (mul_ne_zero d5 hz.2), L.pow_half _ d5, L.pow_half _ hz.2] at p3
    exact p3
  obtain ⟨d1, d2, d3⟩ := hrs hz
  have k1 := L.fn.csc_of (I.arctan (env "c" * t)) (by rw [a1]; exact mul_ne_zero u0 (inv_ne_zero r0))
  have k2 := L.fn.csc_eq (I.arctan (env "c" * t))
  rw [a1] at k2
  have eR : I.root (env "d" + env "e" * t ^ 2) 2 = I.root (env "d") 2 * s := by
    rw [show env "d" + env "e" * t ^ 2 = env "d" * (1 + (env "c" * t) ^ 2) by rw [he]; ring, d3]
  simp only [k2, eR]
  have d4 : ¬I.root (env "d") 2 = 0 := d2
  refine ⟨hd, mul_ne_zero (inv_ne_zero r1) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | (beta_reduce
     rw [← s2]
     field_simp)
  | assumption
  | tauto

theorem rule93_v2fractional_real : CRule.HoldsFX rule93.heads rule93 .real :=
  ⟨by simp [Supported, rule93.heads], fun E _ => rule93_subst (.realWith E) (.realWith E) openMaps_real powDefined_scale_real⟩

/-- On the branch cut of `arctan(c x)` the integrand has no value, since `d + e x²` is a negative real
number there. -/
theorem rule93_v2fractional_complex : CRule.HoldsFX rule93.heads rule93 .complex :=
  ⟨by simp [Supported, rule93.heads], fun E _ => by
    refine antiderivSubstHoldsF_uncut (es := [.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2))]) ?_
      (antiderivSubstHoldsF_offCut (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (rule93_subst (.offLog E) (.offLog E) openMaps_complex powDefined_scale_offLog))
    intro env v hc hF
    have L := Laws.complexWith E
    refine (definedF_cutAway_complex _ _).2 ⟨hF, fun e' he' => ?_⟩
    obtain rfl := List.mem_singleton.1 he'
    have hc' := L.conds hc
    have h0 := (L.read _ _).2.1 hF
    simp only [rule93] at hc' h0
    read_rule at hc' h0
    obtain ⟨he, d0, c0⟩ := hc'
    have w0 : (Interp.complex.withExt E).rootDefined (env "d" + env "e" * v ^ 2) 2 ∧
        ¬v * (Interp.complex.withExt E).root (env "d" + env "e" * v ^ 2) 2 = 0 := by tauto
    have h1 : RootOK (Interp.complex.withExt E) (env "d" + env "e" * v ^ 2) := ⟨w0.1, L.of_root_ne w0.1 (right_ne_zero_of_mul w0.2)⟩
    have h2 : 0 < (env "d").re := d0.2.2
    have h3 : env "d" = ((env "d").re : ℂ) := Complex.ext rfl (by have h : (env "d").im = 0 := d0.2.1; simpa using h)
    have h4 := rootOK_complex.1 h1
    have h5 : env "d" + env "e" * v ^ 2 = env "d" * (1 + (env "c" * v) ^ 2) := by rw [he]; ring
    refine ⟨by simp [DefinedF, evalF], ?_⟩
    rw [h5, h3] at h4
    have h6 : 1 + (env "c" * v) ^ 2 ∈ Complex.slitPlane := by
      rcases h4 with h4 | h4
      · exact .inl ((mul_pos_iff_of_pos_left h2).1 (by simpa using h4))
      · exact .inr (right_ne_zero_of_mul (a := (env "d").re) (by simpa using h4))
    simpa [evalF, L.pow.pow_two, rule93] using h6⟩

theorem rule107_subst [CharZero 𝕜] (L : Laws I P) (V : ArctanValues I) (hM : OpenMaps 𝕜)
    (hs : ∀ d u p, I.lt 0 d → P.powDefined u p → P.powDefined (d * u) p) :
    AntiderivSubstHoldsF I P "x" rule107.conditions rule107.body rule107.result rule107.integrals rule107.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule107] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, ⟨k, hk⟩, ⟨j, hj⟩, hq, c0⟩ := hc
  refine ⟨fun v => I.arctan (env "c" * v), fun v => (1 + (env "c" * v) ^ 2)⁻¹ * env "c", fun _ => P.pow (env "d") (env "q") * (P.pow (env "c") (env "m" + 1))⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.arctanDefined (env "c" * t) := by tauto
  have dm : P.powDefined t (env "m") := by tauto
  have t0 : t ≠ 0 := L.pow.ne_zero _ _ dm
  have u0 : env "c" * t ≠ 0 := mul_ne_zero c0 t0
  have h1 : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have hu := h1
  have hr := V.root _ hf
  have r1 := V.ne _ hf
  have r0 := L.root_ne hr r1
  have s2 := L.root_sq _ hr
  have hd := (V.arctan _ hf).comp t hu
  have a1 := V.sin _ hf
  have a2 := V.cos _ hf
  set s := I.root (1 + (env "c" * t) ^ 2) 2 with hs0
  have eU : env "d" + env "e" * t ^ 2 = env "d" * s ^ 2 := by
    rw [s2, he]
    ring
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "q") := by tauto
  have U0 := L.pow.ne_zero _ _ hU
  have D0 : env "d" ≠ 0 := fun h => U0 (by rw [eU, h, zero_mul])
  have T0 : t ^ k ≠ 0 := zpow_ne_zero _ t0
  have C0 : (env "c") ^ k ≠ 0 := zpow_ne_zero _ c0
  have pt : P.pow t (env "m") = t ^ k := by rw [hk, L.pow.pow_int]
  have pc : P.pow (env "c") (env "m" + 1) = (env "c") ^ k * env "c" := by
    rw [show env "m" + 1 = ((k + 1 : ℤ) : 𝕜) by rw [hk]; push_cast; ring, L.pow.pow_int, zpow_add_one₀ c0]
  have dc : P.powDefined (env "c") (env "m" + 1) := by
    rw [show env "m" + 1 = ((k + 1 : ℤ) : 𝕜) by rw [hk]; push_cast; ring]
    exact L.pow.int_defined _ _ c0
  have hM2 : 2 * env "q" = ((j - 1 - k : ℤ) : 𝕜) := by
    push_cast
    linear_combination hj - hk
  obtain ⟨z1, z2⟩ := L.pow_int_or_half hM2 (⟨hr, r1⟩ : RootOK I (1 + (env "c" * t) ^ 2))
  rw [← hs0] at z2
  obtain ⟨d1, d2, d3⟩ := L.pow_scale hs D0 hq z1
  have pU : P.pow (env "d" + env "e" * t ^ 2) (env "q") = P.pow (env "d") (env "q") * s ^ (j - 1 - k) := by
    rw [← z2, ← d3, eU, s2]
  have eN : env "m" + 2 * (env "q" + 1) = ((j + 1 : ℤ) : 𝕜) := by
    push_cast
    linear_combination hj
  have pC : P.pow (s⁻¹) (env "m" + 2 * (env "q" + 1)) = (s ^ j * s)⁻¹ := by
    rw [eN, L.pow.pow_int, inv_zpow, zpow_add_one₀ r0]
  have pS : P.pow (env "c" * t * s⁻¹) (env "m") = (env "c") ^ k * t ^ k * (s ^ k)⁻¹ := by
    rw [hk, L.pow.pow_int, mul_zpow, mul_zpow, inv_zpow]
  have dC : P.powDefined (s⁻¹) (env "m" + 2 * (env "q" + 1)) := eN ▸ L.pow.int_defined _ _ (inv_ne_zero r0)
  have dS : P.powDefined (env "c" * t * s⁻¹) (env "m") := hk ▸ L.pow.int_defined _ _ (mul_ne_zero u0 (inv_ne_zero r0))
  have eM : s ^ (j - 1 - k) = s ^ j * s⁻¹ * (s ^ k)⁻¹ := by
    rw [zpow_sub₀ r0, zpow_sub_one₀ r0, div_eq_mul_inv]
  rw [eM] at pU
  have y1 := L.alg.ne_zero _ _ dC
  have y2 := L.alg.ne_zero _ _ dc
  have S1 : s ^ j ≠ 0 := zpow_ne_zero _ r0
  have S2 : s ^ k ≠ 0 := zpow_ne_zero _ r0
  simp only [a1, a2, pU, pt, pc, pC, pS] at y1 y2 ⊢
  have D1 := L.alg.ne_zero _ _ d1
  refine ⟨hd, mul_ne_zero (inv_ne_zero r1) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | (beta_reduce
     rw [← s2]
     generalize P.pow (env "d") (env "q") = X at *
     generalize t ^ k = Z1 at *
     generalize (env "c") ^ k = Z2 at *
     generalize s ^ k = Z3 at *
     generalize s ^ j = Z4 at *
     field_simp)
  | assumption
  | tauto

theorem rule107_v2fractional_real : CRule.HoldsFX rule107.heads rule107 .real :=
  ⟨by simp [Supported, rule107.heads], fun E _ => rule107_subst (.realWith E) (.realWith E) openMaps_real powDefined_scale_real⟩

/-- Off the branch cut of `arctan`, over ℂ. -/
theorem rule107_v2fractional_complex : CRule.HoldsFX rule107.heads rule107 .complex :=
  holdsFX_offCut_subst (by decide) (by simp [Supported, rule107.heads])
    (fun E _ => cutThin_arctan (by decide) (by decide)) fun E _ =>
      rule107_subst (.offLog E) (.offLog E) openMaps_complex powDefined_scale_offLog

theorem rule109_subst [CharZero 𝕜] (L : Laws I P) (V : ArctanValues I) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule109.conditions rule109.body rule109.result rule109.integrals rule109.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule109] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, ⟨k, hk⟩, ⟨j, hj⟩, c0⟩ := hc
  refine ⟨fun v => I.arctan ((env "c" * v)⁻¹), fun v => (1 + ((env "c" * v)⁻¹) ^ 2)⁻¹ * (-(env "c") / (env "c" * v) ^ 2), fun _ => -1 * P.pow (env "d") (env "q") * (P.pow (env "c") (env "m" + 1))⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.arctanDefined ((env "c" * t)⁻¹) := by tauto
  have u0 : env "c" * t ≠ 0 := by tauto
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have h1 : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have hu : HasDerivAt (fun v => (env "c" * v)⁻¹) (-(env "c") / (env "c" * t) ^ 2) t := h1.fun_inv u0
  have hr := V.root _ hf
  have r1 := V.ne _ hf
  have r0 := L.root_ne hr r1
  have s2 := L.root_sq _ hr
  have hd := (V.arctan _ hf).comp t hu
  have a1 := V.sin _ hf
  have a2 := V.cos _ hf
  set s := I.root (1 + ((env "c" * t)⁻¹) ^ 2) 2 with hs0
  have eU : env "d" + env "e" * t ^ 2 = env "d" * ((env "c" * t) ^ 2 * s ^ 2) := by
    rw [s2, he]
    field_simp
    ring
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "q") := by tauto
  have U0 := L.pow.ne_zero _ _ hU
  have D0 : env "d" ≠ 0 := fun h => U0 (by rw [eU, h, zero_mul])
  have T0 : t ^ k ≠ 0 := zpow_ne_zero _ t0
  have C0 : (env "c") ^ k ≠ 0 := zpow_ne_zero _ c0
  have pt : P.pow t (env "m") = t ^ k := by rw [hk, L.pow.pow_int]
  have pc : P.pow (env "c") (env "m" + 1) = (env "c") ^ k * env "c" := by
    rw [show env "m" + 1 = ((k + 1 : ℤ) : 𝕜) by rw [hk]; push_cast; ring, L.pow.pow_int, zpow_add_one₀ c0]
  have dc : P.powDefined (env "c") (env "m" + 1) := by
    rw [show env "m" + 1 = ((k + 1 : ℤ) : 𝕜) by rw [hk]; push_cast; ring]
    exact L.pow.int_defined _ _ c0
  have pU : P.pow (env "d" + env "e" * t ^ 2) (env "q") = P.pow (env "d") (env "q") * (((env "c") ^ j * t ^ j) ^ 2 * (s ^ j) ^ 2) := by
    rw [hj, L.pow.pow_int, L.pow.pow_int, eU, mul_zpow, zpow_mul_sq_mul_sq]
  have eN : env "m" + 2 * (env "q" + 1) = ((k + 2 * j + 2 : ℤ) : 𝕜) := by
    rw [hk, hj]
    push_cast
    ring
  have D1 : P.pow (env "d") (env "q") ≠ 0 := L.alg.ne_zero _ _ (hj ▸ L.pow.int_defined _ _ D0)
  have dD : P.powDefined (env "d") (env "q") := hj ▸ L.pow.int_defined _ _ D0
  have zN : ∀ z : 𝕜, z ≠ 0 → z ^ (k + 2 * j + 2) = z ^ k * (z ^ j) ^ 2 * z ^ 2 := fun z z0 =>
    zpow_add_two_mul_add z0 k j 2
  have dS : P.powDefined ((env "c" * t)⁻¹ * s⁻¹) (env "m" + 2 * (env "q" + 1)) := eN ▸ L.pow.int_defined _ _ (mul_ne_zero (inv_ne_zero u0) (inv_ne_zero r0))
  have pS : P.pow ((env "c" * t)⁻¹ * s⁻¹) (env "m" + 2 * (env "q" + 1)) = ((env "c") ^ k * t ^ k * ((env "c") ^ j * t ^ j) ^ 2 * (env "c" * t) ^ 2 *
      (s ^ k * (s ^ j) ^ 2 * s ^ 2))⁻¹ := by
    rw [eN, L.pow.pow_int, ← mul_inv, inv_zpow, zN _ (mul_ne_zero u0 r0)]
    simp only [mul_zpow, mul_pow]
    ring
  have dC : P.powDefined (s⁻¹) (env "m") := hk ▸ L.pow.int_defined _ _ (inv_ne_zero r0)
  have pC : P.pow (s⁻¹) (env "m") = (s ^ k)⁻¹ := by rw [hk, L.pow.pow_int, inv_zpow]
  have y1 := L.alg.ne_zero _ _ dS
  have y2 := L.alg.ne_zero _ _ dc
  simp only [a1, a2, pU, pt, pc, pC, pS] at y1 y2 ⊢
  refine ⟨hd, mul_ne_zero (inv_ne_zero r1) (div_ne_zero (neg_ne_zero.2 c0) (pow_ne_zero 2 u0)), hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | (beta_reduce
     rw [← s2]
     generalize P.pow (env "d") (env "q") = X at *
     have J1 : (env "c") ^ j ≠ 0 := zpow_ne_zero _ c0
     have J2 : t ^ j ≠ 0 := zpow_ne_zero _ t0
     have J3 : s ^ j ≠ 0 := zpow_ne_zero _ r0
     have J4 : s ^ k ≠ 0 := zpow_ne_zero _ r0
     generalize t ^ k = Z1 at *
     generalize (env "c") ^ k = Z2 at *
     generalize s ^ k = Z3 at *
     generalize s ^ j = Z4 at *
     generalize (env "c") ^ j = Z5 at *
     generalize t ^ j = Z6 at *
     field_simp)
  | assumption
  | tauto

theorem rule109_v2fractional_real : CRule.HoldsFX rule109.heads rule109 .real :=
  ⟨by simp [Supported, rule109.heads], fun E _ => rule109_subst (.realWith E) (.realWith E) openMaps_real⟩

/-- Off the branch cut of `arctan`, over ℂ. -/
theorem rule109_v2fractional_complex : CRule.HoldsFX rule109.heads rule109 .complex :=
  holdsFX_offCut_subst (by decide) (by simp [Supported, rule109.heads])
    (fun E _ => cutThin_arctan_inv (by decide) (by decide)) fun E _ =>
      rule109_subst (.offLog E) (.offLog E) openMaps_complex

theorem rule110_subst [CharZero 𝕜] (L : Laws I P) (V : ArctanValues I) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule110.conditions rule110.body rule110.result rule110.integrals rule110.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule110] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, ⟨k, hk⟩, ⟨j, hj⟩, c0⟩ := hc
  refine ⟨fun v => I.arctan ((env "c" * v)⁻¹), fun v => (1 + ((env "c" * v)⁻¹) ^ 2)⁻¹ * (-(env "c") / (env "c" * v) ^ 2), fun v => -1 * P.pow (env "d") (env "q" + 1 * 2⁻¹) * v * I.root ((1 + env "c" ^ 2 * v ^ 2) * (env "c" ^ 2 * v ^ 2)⁻¹) 2 * (P.pow (env "c") (env "m") * I.root (env "d" + env "e" * v ^ 2) 2)⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.arctanDefined ((env "c" * t)⁻¹) := by tauto
  have u0 : env "c" * t ≠ 0 := by tauto
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have h1 : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have hu : HasDerivAt (fun v => (env "c" * v)⁻¹) (-(env "c") / (env "c" * t) ^ 2) t := h1.fun_inv u0
  have hr := V.root _ hf
  have r1 := V.ne _ hf
  have r0 := L.root_ne hr r1
  have s2 := L.root_sq _ hr
  have hd := (V.arctan _ hf).comp t hu
  have a1 := V.sin _ hf
  have a2 := V.cos _ hf
  set s := I.root (1 + ((env "c" * t)⁻¹) ^ 2) 2 with hs0
  have eU : env "d" + env "e" * t ^ 2 = env "d" * ((env "c" * t) ^ 2 * s ^ 2) := by
    rw [s2, he]
    field_simp
    ring
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "q") := by tauto
  have U0 := L.pow.ne_zero _ _ hU
  have D0 : env "d" ≠ 0 := fun h => U0 (by rw [eU, h, zero_mul])
  have T0 : t ^ k ≠ 0 := zpow_ne_zero _ t0
  have C0 : (env "c") ^ k ≠ 0 := zpow_ne_zero _ c0
  have pt : P.pow t (env "m") = t ^ k := by rw [hk, L.pow.pow_int]
  have pc : P.pow (env "c") (env "m" + 1) = (env "c") ^ k * env "c" := by
    rw [show env "m" + 1 = ((k + 1 : ℤ) : 𝕜) by rw [hk]; push_cast; ring, L.pow.pow_int, zpow_add_one₀ c0]
  have dc : P.powDefined (env "c") (env "m" + 1) := by
    rw [show env "m" + 1 = ((k + 1 : ℤ) : 𝕜) by rw [hk]; push_cast; ring]
    exact L.pow.int_defined _ _ c0
  have hq2 : env "q" = ((j - 1 : ℤ) : 𝕜) + 2⁻¹ := by
    have h2 : (2⁻¹ : 𝕜) + 2⁻¹ = 1 := by norm_num
    push_cast
    linear_combination hj - h2
  have rU : RootOK I (env "d" + env "e" * t ^ 2) := ⟨L.root_of_half _ _ j hU (by linear_combination hj), U0⟩
  have rU3 := rU.1
  have rU1 := L.root_ne rU.1 U0
  have rU2 := L.root_sq _ rU.1
  have pU : P.pow (env "d" + env "e" * t ^ 2) (env "q") = (env "d") ^ (j - 1) * (((env "c") ^ (j - 1) * t ^ (j - 1)) ^ 2 * (s ^ (j - 1)) ^ 2) * I.root (env "d" + env "e" * t ^ 2) 2 := by
    rw [(L.pow_int_half hq2 rU).2.2, eU, mul_zpow, zpow_mul_sq_mul_sq]
  have eN : env "m" + 2 * (env "q" + 1) = ((k + 2 * (j - 1) + 3 : ℤ) : 𝕜) := by
    push_cast at hq2 ⊢
    have h2 : (2 : 𝕜) * 2⁻¹ = 1 := by norm_num
    linear_combination hk + 2 * hq2 + h2
  have zN : ∀ z : 𝕜, z ≠ 0 → z ^ (k + 2 * (j - 1) + 3) = z ^ k * (z ^ (j - 1)) ^ 2 * z ^ 3 := fun z z0 =>
    zpow_add_two_mul_add z0 k (j - 1) 3
  have dS : P.powDefined ((env "c" * t)⁻¹ * s⁻¹) (env "m" + 2 * (env "q" + 1)) := eN ▸ L.pow.int_defined _ _ (mul_ne_zero (inv_ne_zero u0) (inv_ne_zero r0))
  have pS : P.pow ((env "c" * t)⁻¹ * s⁻¹) (env "m" + 2 * (env "q" + 1)) = ((env "c") ^ k * t ^ k * ((env "c") ^ (j - 1) * t ^ (j - 1)) ^ 2 * (env "c" * t) ^ 3 *
      (s ^ k * (s ^ (j - 1)) ^ 2 * s ^ 3))⁻¹ := by
    rw [eN, L.pow.pow_int, ← mul_inv, inv_zpow, zN _ (mul_ne_zero u0 r0)]
    simp only [mul_zpow, mul_pow]
    ring
  have dC : P.powDefined (s⁻¹) (env "m") := hk ▸ L.pow.int_defined _ _ (inv_ne_zero r0)
  have pC : P.pow (s⁻¹) (env "m") = (s ^ k)⁻¹ := by rw [hk, L.pow.pow_int, inv_zpow]
  have y1 := L.alg.ne_zero _ _ dS
  have eS : (1 + env "c" ^ 2 * t ^ 2) * (env "c" ^ 2 * t ^ 2)⁻¹ = 1 + ((env "c" * t)⁻¹) ^ 2 := by
    field_simp
    ring
  have pd : P.pow (env "d") (env "q" + 1 * 2⁻¹) = (env "d") ^ (j - 1) * env "d" := by
    rw [show env "q" + 1 * 2⁻¹ = ((j : ℤ) : 𝕜) by linear_combination hj, L.pow.pow_int, ← zpow_add_one₀ D0, sub_add_cancel]
  have dd : P.powDefined (env "d") (env "q" + 1 * 2⁻¹) := by
    rw [show env "q" + 1 * 2⁻¹ = ((j : ℤ) : 𝕜) by linear_combination hj]
    exact L.pow.int_defined _ _ D0
  have pm : P.pow (env "c") (env "m") = (env "c") ^ k := by rw [hk, L.pow.pow_int]
  have dm2 : P.powDefined (env "c") (env "m") := hk ▸ L.pow.int_defined _ _ c0
  have qm : ¬P.pow (env "c") (env "m") * I.root (env "d" + env "e" * t ^ 2) 2 = 0 := mul_ne_zero (pm ▸ C0) rU1
  have qt : ¬env "c" ^ 2 * t ^ 2 = 0 := mul_ne_zero (pow_ne_zero 2 c0) (pow_ne_zero 2 t0)
  have hφ := (L.reciprocal_ratio c0 t0 (by rw [eS]; exact ⟨hr, r1⟩) rU he).const_mul (-1 * P.pow (env "d") (env "q" + 1 * 2⁻¹) * (P.pow (env "c") (env "m"))⁻¹)
  replace hφ : HasDerivAt (fun v => -1 * P.pow (env "d") (env "q" + 1 * 2⁻¹) * v * I.root ((1 + env "c" ^ 2 * v ^ 2) * (env "c" ^ 2 * v ^ 2)⁻¹) 2 * (P.pow (env "c") (env "m") * I.root (env "d" + env "e" * v ^ 2) 2)⁻¹) 0 t := (hφ.congr_deriv (mul_zero _)).congr_of_eventuallyEq (.of_forall fun v => by
    simp only [mul_inv]
    ring)
  have hr2 := (by rw [eS]; exact ⟨hr, r1⟩ : RootOK I ((1 + env "c" ^ 2 * t ^ 2) * (env "c" ^ 2 * t ^ 2)⁻¹))
  have hr3 := hr2.1
  simp only [a1, a2, pU, pt, pC, pS] at y1 ⊢
  refine ⟨hd, mul_ne_zero (inv_ne_zero r1) (div_ne_zero (neg_ne_zero.2 c0) (pow_ne_zero 2 u0)), hφ, ?_⟩
  repeat' apply And.intro
  all_goals first
  | (beta_reduce
     rw [← s2]
     rw [eS, ← hs0, pd, pm]
     have x1 : I.root (env "d" + env "e" * t ^ 2) 2 ^ 2 = env "d" * ((env "c" * t) ^ 2 * s ^ 2) := rU2.trans eU
     generalize I.root (env "d" + env "e" * t ^ 2) 2 = r at *
     have J1 : (env "c") ^ (j - 1) ≠ 0 := zpow_ne_zero _ c0
     have J2 : t ^ (j - 1) ≠ 0 := zpow_ne_zero _ t0
     have J3 : s ^ (j - 1) ≠ 0 := zpow_ne_zero _ r0
     have J4 : s ^ k ≠ 0 := zpow_ne_zero _ r0
     field_simp
     rw [x1]
     ring)
  | assumption
  | tauto

theorem rule110_v2fractional_real : CRule.HoldsFX rule110.heads rule110 .real :=
  ⟨by simp [Supported, rule110.heads], fun E _ => rule110_subst (.realWith E) (.realWith E) openMaps_real⟩

/-- Off the branch cut of `arctan`, over ℂ. -/
theorem rule110_v2fractional_complex : CRule.HoldsFX rule110.heads rule110 .complex :=
  holdsFX_offCut_subst (by decide) (by simp [Supported, rule110.heads])
    (fun E _ => cutThin_arctan_inv (by decide) (by decide)) fun E _ =>
      rule110_subst (.offLog E) (.offLog E) openMaps_complex

end

end OSR.Rubi.S5_3_4
