module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_1_5.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionBoundaryTerm

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.5: substitution by `arcsinh`

For `s = arcsinh(u)`: `sinh s = u`, `cosh s = √(1 + u²)`, and `s' = u'/√(1 + u²)`, over ℝ and over ℂ. -/

namespace OSR.Rubi.S7_1_5

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

noncomputable def rule1.heads : List OSR.HeadSem := []

theorem rule1_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (V : InvValues I) (R : PowersOfRoots I P)
    (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals rule1.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule1] at hc ⊢
  read_rule at hc ⊢
  have c0 := hc
  refine ⟨fun v => I.fn .arcsinh (env "c" * v), fun v => (I.root (1 + (env "c" * v) ^ 2) 2)⁻¹ * (env "c"),
    fun v => 1, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨hr, z0⟩ := ic.arcsinh_root _ hf
  have r0 := ic.root_ne hr z0
  have rs := ic.root_sq _ hr
  have hd := (ic.arcsinh _ hf).comp t hu
  have a1 := V.sinh_arcsinh _ hf
  have a2 := V.cosh_arcsinh _ hf
  have w0 : ¬env "d" + env "e" * t = 0 := by tauto
  have e1 : env "c" * env "d" + env "e" * (env "c" * t) = env "c" * (env "d" + env "e" * t) := by ring
  have k3 : ¬env "c" * (env "d" + env "e" * t) = 0 := mul_ne_zero c0 w0
  simp only [e1, a1, a2]
  refine ⟨hd, mul_ne_zero (inv_ne_zero r0) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | (simp only [mul_eq_zero]; tauto)
  | (clear hd hu
     generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = N at *
     generalize I.root (1 + (env "c" * t) ^ 2) 2 = s at *
     generalize env "d" + env "e" * t = w at *
     field_simp)

theorem rule1_v2fractional_real : CRule.HoldsFX rule1.heads rule1 .real :=
  ⟨by simp [Supported, rule1.heads], fun E _ => rule1_subst (.realWith E) (InvCalc.realWith E) (InvValues.realWith E)
    (.realWith E) openMaps_real⟩

theorem rule1_v2fractional_complex : CRule.HoldsFX rule1.heads rule1 .complex :=
  ⟨by simp [Supported, rule1.heads], fun E _ => rule1_subst (.complexWith E) (InvCalc.complexWith E) (InvValues.complexWith E)
    (.complexWith E) openMaps_complex⟩

noncomputable def rule4.heads : List OSR.HeadSem := []

theorem rule4_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (V : InvValues I) (R : PowersOfRoots I P)
    (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals rule4.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule4] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨hm, c0⟩ := hc
  refine ⟨fun v => I.fn .arcsinh (env "c" * v), fun v => (I.root (1 + (env "c" * v) ^ 2) 2)⁻¹ * (env "c"),
    fun v => (P.pow (env "c") (env "m" + 1))⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨hr, z0⟩ := ic.arcsinh_root _ hf
  have r0 := ic.root_ne hr z0
  have rs := ic.root_sq _ hr
  have hd := (ic.arcsinh _ hf).comp t hu
  have a1 := V.sinh_arcsinh _ hf
  have a2 := V.cosh_arcsinh _ hf
  have hz : P.powDefined (env "d" + env "e" * t) (env "m") := by tauto
  obtain ⟨x1, x2, x3⟩ := R.scale L hm c0 hz (rfl : env "m" + 1 = _)
  have x4 := L.alg.ne_zero _ _ x2
  have e1 : env "c" * env "d" + env "e" * (env "c" * t) = env "c" * (env "d" + env "e" * t) := by ring
  simp only [e1, x3, a1, a2]
  refine ⟨hd, mul_ne_zero (inv_ne_zero r0) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | (simp only [mul_eq_zero]; tauto)
  | (clear hd hu
     generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = N at *
     generalize P.pow (env "d" + env "e" * t) (env "m") = X at *
     generalize P.pow (env "c") (env "m" + 1) = K at *
     generalize I.root (1 + (env "c" * t) ^ 2) 2 = s at *
     field_simp)

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨by simp [Supported, rule4.heads], fun E _ => rule4_subst (.realWith E) (InvCalc.realWith E) (InvValues.realWith E)
    (.realWith E) openMaps_real⟩

theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨by simp [Supported, rule4.heads], fun E _ => rule4_subst (.complexWith E) (InvCalc.complexWith E) (InvValues.complexWith E)
    (.complexWith E) openMaps_complex⟩

noncomputable def rule18.heads : List OSR.HeadSem := []

theorem rule18_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (V : InvValues I) (R : PowersOfRoots I P)
    (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule18.conditions rule18.body rule18.result rule18.integrals rule18.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule18] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, hd0, hm, c0⟩ := hc
  refine ⟨fun v => I.fn .arcsinh (env "c" * v), fun v => (I.root (1 + (env "c" * v) ^ 2) 2)⁻¹ * (env "c"),
    fun v => (P.pow (env "c") (env "m" + 1) * I.root (env "d") 2)⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨hr, z0⟩ := ic.arcsinh_root _ hf
  have r0 := ic.root_ne hr z0
  have rs := ic.root_sq _ hr
  have hd := (ic.arcsinh _ hf).comp t hu
  have a1 := V.sinh_arcsinh _ hf
  have a2 := V.cosh_arcsinh _ hf
  have hz : P.powDefined (env "f" + env "g" * t) (env "m") := by tauto
  obtain ⟨x1, x2, x3⟩ := R.scale L hm c0 hz (rfl : env "m" + 1 = _)
  have x4 := L.alg.ne_zero _ _ x2
  have e1 : env "c" * env "f" + env "g" * (env "c" * t) = env "c" * (env "f" + env "g" * t) := by ring
  obtain ⟨d1, d0⟩ := L.root_of_pos _ hd0
  have d2 := ic.root_ne d1 d0
  have hy : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := by tauto
  have eY : env "d" + env "e" * t ^ 2 = env "d" * (1 + (env "c" * t) ^ 2) := by
    rw [he]
    ring
  have eR : I.root (env "d" + env "e" * t ^ 2) 2 = I.root (env "d") 2 * I.root (1 + (env "c" * t) ^ 2) 2 := by
    have Y0 : env "d" * (1 + (env "c" * t) ^ 2) ≠ 0 := mul_ne_zero d0 z0
    rw [eY] at hy ⊢
    rw [← L.pow_half _ Y0, ← L.pow_half _ d0, ← L.pow_half _ z0]
    exact (L.alg.mul_base _ _ _ (.inr hd0) (L.root_pow _ _ hy Y0) (L.root_pow _ _ hr z0)).2
  simp only [eR, e1, x3, a1, a2]
  refine ⟨hd, mul_ne_zero (inv_ne_zero r0) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | (simp only [mul_eq_zero]; tauto)
  | (clear hd hu
     generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = N at *
     generalize P.pow (env "f" + env "g" * t) (env "m") = X at *
     generalize P.pow (env "c") (env "m" + 1) = K at *
     generalize I.root (1 + (env "c" * t) ^ 2) 2 = s at *
     generalize I.root (env "d") 2 = s1 at *
     field_simp)

theorem rule18_v2fractional_real : CRule.HoldsFX rule18.heads rule18 .real :=
  ⟨by simp [Supported, rule18.heads], fun E _ => rule18_subst (.realWith E) (InvCalc.realWith E) (InvValues.realWith E)
    (.realWith E) openMaps_real⟩

theorem rule18_v2fractional_complex : CRule.HoldsFX rule18.heads rule18 .complex :=
  ⟨by simp [Supported, rule18.heads], fun E _ => rule18_subst (.complexWith E) (InvCalc.complexWith E) (InvValues.complexWith E)
    (.complexWith E) openMaps_complex⟩

end

end OSR.Rubi.S7_1_5
