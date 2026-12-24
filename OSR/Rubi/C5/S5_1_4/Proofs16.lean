module

public import OSR.HeadSemantics
public import OSR.Rubi.C5.S5_1_4.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionBoundaryTerm
public import OSR.Toolkit.WeightedInverseFunction

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.4: substitution by the inverse sine and cosine

For `s = arcsin(u)`: `sin s = u`, `cos s = √(1 - u²)`, and `s' = u'/√(1 - u²)`, over ℝ and over ℂ. -/

namespace OSR.Rubi.S5_1_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

noncomputable def rule1.heads : List OSR.HeadSem := []

theorem rule1_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (V : InvValues I)
    (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals rule1.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule1] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, c0⟩ := hc
  refine ⟨fun v => I.fn .arcsin (env "c" * v), fun v => (I.root (1 - (env "c" * v) ^ 2) 2)⁻¹ * env "c", fun _ => -(env "e")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsin (env "c" * t) := by tauto
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have hg := hf
  have hNf : ∀ᶠ v in 𝓝 t, I.fnDefined .arcsin (env "c" * v) := hN.mono fun v hv => by tauto
  have z0 := ic.arcsin_ne _ _ t (hN.mono fun v hv => (by tauto : I.fnDefined .arcsin (env "c" * v))) hu c0
  have hr := ic.arcsin_root _ hg
  have r0 := ic.root_ne hr z0
  have hd := (ic.arcsin _ hg z0).comp t hu
  have a1 := V.sin_arcsin _ hf
  have a2 := V.cos_arcsin _ hf
  have eY : env "d" + env "e" * t ^ 2 = env "d" * I.root (1 - (env "c" * t) ^ 2) 2 ^ 2 := by
    rw [ic.root_sq _ hr]
    linear_combination t ^ 2 * he
  have w0 : ¬env "d" + env "e" * t ^ 2 = 0 := by tauto
  have d0 : env "d" ≠ 0 := fun h => w0 (by rw [eY, h, zero_mul])
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := by linear_combination he
  have e0 : env "e" ≠ 0 := he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 c0)) d0
  have k1 := L.fn.tan_of (I.fn .arcsin (env "c" * t)) (by rw [a2]; exact r0)
  have k2 := L.fn.tan_eq (I.fn .arcsin (env "c" * t))
  simp only [k2, eY, a1, a2]
  refine ⟨hd, mul_ne_zero (inv_ne_zero r0) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (clear hd hu
     generalize I.root _ 2 = s at *
     simp only [he1]
     field_simp)

theorem rule1_v2fractional_real : CRule.HoldsFX rule1.heads rule1 .real :=
  ⟨by simp [Supported, rule1.heads], fun E _ => rule1_subst (.realWith E) (InvCalc.realWith E) (InvValues.realWith E)
    openMaps_real⟩

theorem rule1_v2fractional_complex : CRule.HoldsFX rule1.heads rule1 .complex :=
  ⟨by simp [Supported, rule1.heads], fun E _ => rule1_subst (.complexWith E) (InvCalc.complexWith E) (InvValues.complexWith E)
    openMaps_complex⟩

noncomputable def rule2.heads : List OSR.HeadSem := []

theorem rule2_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (V : InvValues I)
    (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule2.conditions rule2.body rule2.result rule2.integrals rule2.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule2] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, c0⟩ := hc
  refine ⟨fun v => I.fn .arccos (env "c" * v), fun v => -(I.root (1 - (env "c" * v) ^ 2) 2)⁻¹ * env "c", fun _ => (env "e")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccos (env "c" * t) := by tauto
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have hg := (ic.arccos_iff _).1 hf
  have hNf : ∀ᶠ v in 𝓝 t, I.fnDefined .arccos (env "c" * v) := hN.mono fun v hv => by tauto
  have z0 := ic.arcsin_ne _ _ t (hN.mono fun v hv => (ic.arccos_iff _).1 (by tauto)) hu c0
  have hr := ic.arcsin_root _ hg
  have r0 := ic.root_ne hr z0
  have hd := (ic.arccos _ hg z0).comp t hu
  have a1 := V.cos_arccos _ hf
  have a2 := V.sin_arccos _ hf
  have eY : env "d" + env "e" * t ^ 2 = env "d" * I.root (1 - (env "c" * t) ^ 2) 2 ^ 2 := by
    rw [ic.root_sq _ hr]
    linear_combination t ^ 2 * he
  have w0 : ¬env "d" + env "e" * t ^ 2 = 0 := by tauto
  have d0 : env "d" ≠ 0 := fun h => w0 (by rw [eY, h, zero_mul])
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := by linear_combination he
  have e0 : env "e" ≠ 0 := he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 c0)) d0
  have k1 := L.fn.cot_of (I.fn .arccos (env "c" * t)) (by rw [a2]; exact r0)
  have k2 := L.fn.cot_eq (I.fn .arccos (env "c" * t))
  simp only [k2, eY, a1, a2]
  refine ⟨hd, mul_ne_zero (neg_ne_zero.2 (inv_ne_zero r0)) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (clear hd hu
     generalize I.root _ 2 = s at *
     simp only [he1]
     field_simp)

theorem rule2_v2fractional_real : CRule.HoldsFX rule2.heads rule2 .real :=
  ⟨by simp [Supported, rule2.heads], fun E _ => rule2_subst (.realWith E) (InvCalc.realWith E) (InvValues.realWith E)
    openMaps_real⟩

theorem rule2_v2fractional_complex : CRule.HoldsFX rule2.heads rule2 .complex :=
  ⟨by simp [Supported, rule2.heads], fun E _ => rule2_subst (.complexWith E) (InvCalc.complexWith E) (InvValues.complexWith E)
    openMaps_complex⟩

noncomputable def rule6_source.heads : List OSR.HeadSem := []

theorem rule6_source_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (V : InvValues I)
    (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule6_source.conditions rule6_source.body rule6_source.result rule6_source.integrals rule6_source.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule6_source] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, c0⟩ := hc
  refine ⟨fun v => I.fn .arccos (env "c" * v), fun v => -(I.root (1 - (env "c" * v) ^ 2) 2)⁻¹ * env "c", fun _ => -(env "d")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccos (env "c" * t) := by tauto
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have hg := (ic.arccos_iff _).1 hf
  have hNf : ∀ᶠ v in 𝓝 t, I.fnDefined .arccos (env "c" * v) := hN.mono fun v hv => by tauto
  have z0 := ic.arcsin_ne _ _ t (hN.mono fun v hv => (ic.arccos_iff _).1 (by tauto)) hu c0
  have hr := ic.arcsin_root _ hg
  have r0 := ic.root_ne hr z0
  have hd := (ic.arccos _ hg z0).comp t hu
  have a1 := V.cos_arccos _ hf
  have a2 := V.sin_arccos _ hf
  have eY : env "d" + env "e" * t ^ 2 = env "d" * I.root (1 - (env "c" * t) ^ 2) 2 ^ 2 := by
    rw [ic.root_sq _ hr]
    linear_combination t ^ 2 * he
  have w0 : ¬t * (env "d" + env "e" * t ^ 2) = 0 := by tauto
  have t0 : t ≠ 0 := left_ne_zero_of_mul w0
  have d0 : env "d" ≠ 0 := fun h => right_ne_zero_of_mul w0 (by rw [eY, h, zero_mul])
  have k3 : ¬(env "c" * t) * I.root (1 - (env "c" * t) ^ 2) 2 = 0 := mul_ne_zero (mul_ne_zero c0 t0) r0
  simp only [a1, a2, eY]
  refine ⟨hd, mul_ne_zero (neg_ne_zero.2 (inv_ne_zero r0)) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (clear hd hu
     generalize I.root _ 2 = s at *
     field_simp)

theorem rule6_source_v2fractional_real : CRule.HoldsFX rule6_source.heads rule6_source .real :=
  ⟨by simp [Supported, rule6_source.heads], fun E _ => rule6_source_subst (.realWith E) (InvCalc.realWith E) (InvValues.realWith E)
    openMaps_real⟩

theorem rule6_source_v2fractional_complex : CRule.HoldsFX rule6_source.heads rule6_source .complex :=
  ⟨by simp [Supported, rule6_source.heads], fun E _ => rule6_source_subst (.complexWith E) (InvCalc.complexWith E) (InvValues.complexWith E)
    openMaps_complex⟩

noncomputable def rule41.heads : List OSR.HeadSem := []

theorem rule41_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (V : InvValues I) (R : PowersOfRoots I P)
    (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule41.conditions rule41.body rule41.result rule41.integrals rule41.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule41] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, hm, c0⟩ := hc
  refine ⟨fun v => I.fn .arcsin (env "c" * v), fun v => (I.root (1 - (env "c" * v) ^ 2) 2)⁻¹ * env "c",
    fun v => (P.pow (env "c") (env "m" + 1))⁻¹ * (I.root (1 + -1 * env "c" ^ 2 * v ^ 2) 2 * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹), fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsin (env "c" * t) := by tauto
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have hg := hf
  have hNf : ∀ᶠ v in 𝓝 t, I.fnDefined .arcsin (env "c" * v) := hN.mono fun v hv => by tauto
  have z0 := ic.arcsin_ne _ _ t (hN.mono fun v hv => (by tauto : I.fnDefined .arcsin (env "c" * v))) hu c0
  have hr := ic.arcsin_root _ hg
  have r0 := ic.root_ne hr z0
  have hd := (ic.arcsin _ hg z0).comp t hu
  have a1 := V.sin_arcsin _ hf
  have a2 := V.cos_arcsin _ hf
  have hx : P.powDefined t (env "m") := by tauto
  obtain ⟨x1, x2, x3⟩ := R.scale L hm c0 hx (rfl : env "m" + 1 = _)
  have x4 := L.alg.ne_zero _ _ x2
  have eQ : 1 + -1 * env "c" ^ 2 * t ^ 2 = (1 - (env "c" * t) ^ 2) := by ring
  have hy : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := by tauto
  have Y1 : I.root (env "d" + env "e" * t ^ 2) 2 ≠ 0 := by tauto
  have Y0 := ic.radicand_ne hy Y1
  have H := InverseWeight.arcsin (a := 1) (b := 0) L ic he hNf Y0 (by simp)
  simp only [x3, eQ, a1]
  refine ⟨hd, mul_ne_zero (inv_ne_zero r0) c0, ((H.factor_root_inv hy).const_mul _).congr_deriv (mul_zero _), ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (clear hd hu
     generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") = N at *
     generalize P.pow t (env "m") = X at *
     generalize P.pow (env "c") (env "m" + 1) = K at *
     generalize I.root (1 - (env "c" * t) ^ 2) 2 = s at *
     generalize I.root (env "d" + env "e" * t ^ 2) 2 = s1 at *
     field_simp)

theorem rule41_v2fractional_real : CRule.HoldsFX rule41.heads rule41 .real :=
  ⟨by simp [Supported, rule41.heads], fun E _ => rule41_subst (.realWith E) (InvCalc.realWith E) (InvValues.realWith E) (.realWith E)
    openMaps_real⟩

theorem rule41_v2fractional_complex : CRule.HoldsFX rule41.heads rule41 .complex :=
  ⟨by simp [Supported, rule41.heads], fun E _ => rule41_subst (.complexWith E) (InvCalc.complexWith E) (InvValues.complexWith E) (.complexWith E)
    openMaps_complex⟩

noncomputable def rule42.heads : List OSR.HeadSem := []

theorem rule42_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (V : InvValues I) (R : PowersOfRoots I P)
    (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule42.conditions rule42.body rule42.result rule42.integrals rule42.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule42] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, hm, c0⟩ := hc
  refine ⟨fun v => I.fn .arccos (env "c" * v), fun v => -(I.root (1 - (env "c" * v) ^ 2) 2)⁻¹ * env "c",
    fun v => -(P.pow (env "c") (env "m" + 1))⁻¹ * (I.root (1 + -1 * env "c" ^ 2 * v ^ 2) 2 * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹), fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccos (env "c" * t) := by tauto
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have hg := (ic.arccos_iff _).1 hf
  have hNf : ∀ᶠ v in 𝓝 t, I.fnDefined .arccos (env "c" * v) := hN.mono fun v hv => by tauto
  have z0 := ic.arcsin_ne _ _ t (hN.mono fun v hv => (ic.arccos_iff _).1 (by tauto)) hu c0
  have hr := ic.arcsin_root _ hg
  have r0 := ic.root_ne hr z0
  have hd := (ic.arccos _ hg z0).comp t hu
  have a1 := V.cos_arccos _ hf
  have a2 := V.sin_arccos _ hf
  have hx : P.powDefined t (env "m") := by tauto
  obtain ⟨x1, x2, x3⟩ := R.scale L hm c0 hx (rfl : env "m" + 1 = _)
  have x4 := L.alg.ne_zero _ _ x2
  have eQ : 1 + -1 * env "c" ^ 2 * t ^ 2 = (1 - (env "c" * t) ^ 2) := by ring
  have hy : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := by tauto
  have Y1 : I.root (env "d" + env "e" * t ^ 2) 2 ≠ 0 := by tauto
  have Y0 := ic.radicand_ne hy Y1
  have H := InverseWeight.arccos (a := 1) (b := 0) L ic he hNf Y0 (by simp)
  simp only [x3, eQ, a1]
  refine ⟨hd, mul_ne_zero (neg_ne_zero.2 (inv_ne_zero r0)) c0, ((H.factor_root_inv hy).const_mul _).congr_deriv (mul_zero _), ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (clear hd hu
     generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") = N at *
     generalize P.pow t (env "m") = X at *
     generalize P.pow (env "c") (env "m" + 1) = K at *
     generalize I.root (1 - (env "c" * t) ^ 2) 2 = s at *
     generalize I.root (env "d" + env "e" * t ^ 2) 2 = s1 at *
     field_simp)

theorem rule42_v2fractional_real : CRule.HoldsFX rule42.heads rule42 .real :=
  ⟨by simp [Supported, rule42.heads], fun E _ => rule42_subst (.realWith E) (InvCalc.realWith E) (InvValues.realWith E) (.realWith E)
    openMaps_real⟩

theorem rule42_v2fractional_complex : CRule.HoldsFX rule42.heads rule42 .complex :=
  ⟨by simp [Supported, rule42.heads], fun E _ => rule42_subst (.complexWith E) (InvCalc.complexWith E) (InvValues.complexWith E) (.complexWith E)
    openMaps_complex⟩

noncomputable def rule47.heads : List OSR.HeadSem := []

theorem rule47_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (V : InvValues I) (R : PowersOfRoots I P)
    (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule47.conditions rule47.body rule47.result rule47.integrals rule47.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule47] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, hm, b0, c0⟩ := hc
  refine ⟨fun v => env "a" + env "b" * I.fn .arcsin (env "c" * v), fun v => env "b" * ((I.root (1 - (env "c" * v) ^ 2) 2)⁻¹ * env "c"),
    fun v => (env "b" * P.pow (env "c") (env "m" + 1))⁻¹ * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsin (env "c" * t) := by tauto
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have hg := hf
  have hNf : ∀ᶠ v in 𝓝 t, I.fnDefined .arcsin (env "c" * v) := hN.mono fun v hv => by tauto
  have z0 := ic.arcsin_ne _ _ t (hN.mono fun v hv => (by tauto : I.fnDefined .arcsin (env "c" * v))) hu c0
  have hr := ic.arcsin_root _ hg
  have r0 := ic.root_ne hr z0
  have hd := (ic.arcsin _ hg z0).comp t hu |>.const_mul (env "b") |>.const_add (env "a")
  have a1 := V.sin_arcsin _ hf
  have a2 := V.cos_arcsin _ hf
  have hx : P.powDefined t (env "m") := by tauto
  obtain ⟨x1, x2, x3⟩ := R.scale L hm c0 hx (rfl : env "m" + 1 = _)
  have x4 := L.alg.ne_zero _ _ x2
  have eQ : 1 + -1 * env "c" ^ 2 * t ^ 2 = (1 - (env "c" * t) ^ 2) := by ring
  have e0 : -1 * env "a" * (env "b")⁻¹ + (env "a" + env "b" * I.fn .arcsin (env "c" * t)) * (env "b")⁻¹ = I.fn .arcsin (env "c" * t) := by
    field_simp
    ring
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have Y0 := L.pow.ne_zero _ _ hy
  have H := InverseWeight.arcsin (a := 1) (b := 0) L ic he hNf Y0 (by simp)
  have hq := H.pow_all (env "p")
  rw [eQ] at hq
  have E0 := L.alg.ne_zero _ _ hq
  obtain ⟨c1, c2⟩ := R.two_mul_add_one L hr z0 (rfl : 2 * env "p" + 1 = _)
  simp only [e0, c2, x3, eQ, a1, a2]
  refine ⟨hd, mul_ne_zero b0 (mul_ne_zero (inv_ne_zero r0) c0), ((H.factor hy).const_mul _).congr_deriv (mul_zero _), ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (simp only [mul_eq_zero]; tauto)
  | (clear hd hu
     generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") = N at *
     generalize P.pow t (env "m") = X at *
     generalize P.pow (env "c") (env "m" + 1) = K at *
     generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = D at *
     generalize P.pow (1 - (env "c" * t) ^ 2) (env "p") = E1 at *
     generalize I.root (1 - (env "c" * t) ^ 2) 2 = s at *
     field_simp)

theorem rule47_v2fractional_real : CRule.HoldsFX rule47.heads rule47 .real :=
  ⟨by simp [Supported, rule47.heads], fun E _ => rule47_subst (.realWith E) (InvCalc.realWith E) (InvValues.realWith E) (.realWith E)
    openMaps_real⟩

theorem rule47_v2fractional_complex : CRule.HoldsFX rule47.heads rule47 .complex :=
  ⟨by simp [Supported, rule47.heads], fun E _ => rule47_subst (.complexWith E) (InvCalc.complexWith E) (InvValues.complexWith E) (.complexWith E)
    openMaps_complex⟩

noncomputable def rule48.heads : List OSR.HeadSem := []

theorem rule48_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (V : InvValues I) (R : PowersOfRoots I P)
    (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule48.conditions rule48.body rule48.result rule48.integrals rule48.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule48] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, hm, b0, c0⟩ := hc
  refine ⟨fun v => env "a" + env "b" * I.fn .arccos (env "c" * v), fun v => env "b" * (-(I.root (1 - (env "c" * v) ^ 2) 2)⁻¹ * env "c"),
    fun v => -(env "b" * P.pow (env "c") (env "m" + 1))⁻¹ * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccos (env "c" * t) := by tauto
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have hg := (ic.arccos_iff _).1 hf
  have hNf : ∀ᶠ v in 𝓝 t, I.fnDefined .arccos (env "c" * v) := hN.mono fun v hv => by tauto
  have z0 := ic.arcsin_ne _ _ t (hN.mono fun v hv => (ic.arccos_iff _).1 (by tauto)) hu c0
  have hr := ic.arcsin_root _ hg
  have r0 := ic.root_ne hr z0
  have hd := (ic.arccos _ hg z0).comp t hu |>.const_mul (env "b") |>.const_add (env "a")
  have a1 := V.cos_arccos _ hf
  have a2 := V.sin_arccos _ hf
  have hx : P.powDefined t (env "m") := by tauto
  obtain ⟨x1, x2, x3⟩ := R.scale L hm c0 hx (rfl : env "m" + 1 = _)
  have x4 := L.alg.ne_zero _ _ x2
  have eQ : 1 + -1 * env "c" ^ 2 * t ^ 2 = (1 - (env "c" * t) ^ 2) := by ring
  have e0 : -1 * env "a" * (env "b")⁻¹ + (env "a" + env "b" * I.fn .arccos (env "c" * t)) * (env "b")⁻¹ = I.fn .arccos (env "c" * t) := by
    field_simp
    ring
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have Y0 := L.pow.ne_zero _ _ hy
  have H := InverseWeight.arccos (a := 1) (b := 0) L ic he hNf Y0 (by simp)
  have hq := H.pow_all (env "p")
  rw [eQ] at hq
  have E0 := L.alg.ne_zero _ _ hq
  obtain ⟨c1, c2⟩ := R.two_mul_add_one L hr z0 (rfl : 2 * env "p" + 1 = _)
  simp only [e0, c2, x3, eQ, a1, a2]
  refine ⟨hd, mul_ne_zero b0 (mul_ne_zero (neg_ne_zero.2 (inv_ne_zero r0)) c0), ((H.factor hy).const_mul _).congr_deriv (mul_zero _), ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (simp only [mul_eq_zero]; tauto)
  | (clear hd hu
     generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") = N at *
     generalize P.pow t (env "m") = X at *
     generalize P.pow (env "c") (env "m" + 1) = K at *
     generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = D at *
     generalize P.pow (1 - (env "c" * t) ^ 2) (env "p") = E1 at *
     generalize I.root (1 - (env "c" * t) ^ 2) 2 = s at *
     field_simp)

theorem rule48_v2fractional_real : CRule.HoldsFX rule48.heads rule48 .real :=
  ⟨by simp [Supported, rule48.heads], fun E _ => rule48_subst (.realWith E) (InvCalc.realWith E) (InvValues.realWith E) (.realWith E)
    openMaps_real⟩

theorem rule48_v2fractional_complex : CRule.HoldsFX rule48.heads rule48 .complex :=
  ⟨by simp [Supported, rule48.heads], fun E _ => rule48_subst (.complexWith E) (InvCalc.complexWith E) (InvValues.complexWith E) (.complexWith E)
    openMaps_complex⟩

end

end OSR.Rubi.S5_1_4
