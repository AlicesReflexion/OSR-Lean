module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_1_3.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionBoundaryTerm
public import OSR.Toolkit.WeightedInverseFunction

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.3: substitution by `arcsinh`

For `s = arcsinh(u)`: `sinh s = u`, `cosh s = √(1 + u²)`, and `s' = u'/√(1 + u²)`, over ℝ and over ℂ. -/

namespace OSR.Rubi.S7_1_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

noncomputable def rule9.heads : List OSR.HeadSem := []

theorem rule9_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (V : InvValues I) (R : PowersOfRoots I P)
    (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule9.conditions rule9.body rule9.result rule9.integrals rule9.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule9] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, c0⟩ := hc
  refine ⟨fun v => I.fn .arcsinh (env "c" * v), fun v => (I.root (1 + (env "c" * v) ^ 2) 2)⁻¹ * (env "c"),
    fun v => (env "c" * env "d")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨hr, z0⟩ := ic.arcsinh_root _ hf
  have r0 := ic.root_ne hr z0
  have rs := ic.root_sq _ hr
  have hd := (ic.arcsinh _ hf).comp t hu
  have a1 := V.sinh_arcsinh _ hf
  have a2 := V.cosh_arcsinh _ hf
  have eY : env "d" + env "e" * t ^ 2 = env "d" * I.root (1 + (env "c" * t) ^ 2) 2 ^ 2 := by
    rw [rs, he]
    ring
  have w0 : ¬env "d" + env "e" * t ^ 2 = 0 := by tauto
  have d0 : env "d" ≠ 0 := fun h => w0 (by rw [eY, h, zero_mul])
  have k1 := L.fn.sech_of (I.fn .arcsinh (env "c" * t)) (by rw [a2]; exact r0)
  have k2 := L.fn.sech_eq (I.fn .arcsinh (env "c" * t))
  simp only [k2, eY, a1, a2]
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
     field_simp)

theorem rule9_v2fractional_real : CRule.HoldsFX rule9.heads rule9 .real :=
  ⟨by simp [Supported, rule9.heads], fun E _ => rule9_subst (.realWith E) (InvCalc.realWith E) (InvValues.realWith E)
    (.realWith E) openMaps_real⟩

theorem rule9_v2fractional_complex : CRule.HoldsFX rule9.heads rule9 .complex :=
  ⟨by simp [Supported, rule9.heads], fun E _ => rule9_subst (.complexWith E) (InvCalc.complexWith E) (InvValues.complexWith E)
    (.complexWith E) openMaps_complex⟩

noncomputable def rule12.heads : List OSR.HeadSem := []

theorem rule12_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (V : InvValues I) (R : PowersOfRoots I P)
    (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule12.conditions rule12.body rule12.result rule12.integrals rule12.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule12] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, b0, c0⟩ := hc
  refine ⟨fun v => env "a" + env "b" * I.fn .arcsinh (env "c" * v), fun v => env "b" * ((I.root (1 + (env "c" * v) ^ 2) 2)⁻¹ * (env "c")),
    fun v => (env "b" * env "c")⁻¹ * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨hr, z0⟩ := ic.arcsinh_root _ hf
  have r0 := ic.root_ne hr z0
  have rs := ic.root_sq _ hr
  have hd := ((ic.arcsinh _ hf).comp t hu).const_mul (env "b") |>.const_add (env "a")
  have a1 := V.sinh_arcsinh _ hf
  have a2 := V.cosh_arcsinh _ hf
  have e0 : -1 * env "a" * (env "b")⁻¹ + (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) * (env "b")⁻¹ = I.fn .arcsinh (env "c" * t) := by
    field_simp
    ring
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have Y0 := L.pow.ne_zero _ _ hy
  have H := InverseWeight.arcsinh (a := 1) (b := 0) L ic he hf Y0 (by simp)
  have eQ : 1 + env "c" ^ 2 * t ^ 2 = (1 + (env "c" * t) ^ 2) := by ring
  have hq := H.pow_all (env "p")
  rw [eQ] at hq
  have E0 := L.alg.ne_zero _ _ hq
  obtain ⟨c1, c2⟩ := R.two_mul_add_one L hr z0 (rfl : 2 * env "p" + 1 = _)
  simp only [e0, c2, eQ, a1, a2]
  refine ⟨hd, mul_ne_zero b0 (mul_ne_zero (inv_ne_zero r0) c0), ((H.factor hy).const_mul _).congr_deriv (mul_zero _), ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | (simp only [mul_eq_zero]; tauto)
  | (clear hd hu
     generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = N at *
     generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = D at *
     generalize P.pow (1 + (env "c" * t) ^ 2) (env "p") = E1 at *
     generalize I.root (1 + (env "c" * t) ^ 2) 2 = s at *
     field_simp)

theorem rule12_v2fractional_real : CRule.HoldsFX rule12.heads rule12 .real :=
  ⟨by simp [Supported, rule12.heads], fun E _ => rule12_subst (.realWith E) (InvCalc.realWith E) (InvValues.realWith E)
    (.realWith E) openMaps_real⟩

theorem rule12_v2fractional_complex : CRule.HoldsFX rule12.heads rule12 .complex :=
  ⟨by simp [Supported, rule12.heads], fun E _ => rule12_subst (.complexWith E) (InvCalc.complexWith E) (InvValues.complexWith E)
    (.complexWith E) openMaps_complex⟩

end

end OSR.Rubi.S7_1_3
