module

public import OSR.HeadSemantics
public import OSR.Rubi.C5.S5_1_2.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionBoundaryTerm
public import OSR.Toolkit.WeightedInverseFunction

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.2: substitution by the inverse cosine -/

namespace OSR.Rubi.S5_1_2

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

noncomputable def rule4_source.heads : List OSR.HeadSem := []

theorem rule4_source_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (V : InvValues I) (F : FunCalc I)
    (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule4_source.conditions rule4_source.body rule4_source.result rule4_source.integrals rule4_source.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule4_source] at hc ⊢
  read_rule at hc ⊢
  have c0 := hc
  refine ⟨fun v => I.fn .arccos (env "c" * v), fun v => -(I.root (1 - (env "c" * v) ^ 2) 2)⁻¹ * env "c", fun _ => -1, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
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
  have t0 : t ≠ 0 := by tauto
  have k1 : I.cos (I.fn .arccos (env "c" * t)) ≠ 0 := by rw [a1]; exact mul_ne_zero c0 t0
  have k2 := F.tan_of _ k1
  simp only [F.tan_eq, a1, a2]
  refine ⟨hd, mul_ne_zero (neg_ne_zero.2 (inv_ne_zero r0)) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (clear hd hu
     generalize I.root _ 2 = s at *
     field_simp)

theorem rule4_source_v2fractional_real : CRule.HoldsFX rule4_source.heads rule4_source .real :=
  ⟨by simp [Supported, rule4_source.heads], fun E _ => rule4_source_subst (.realWith E) (InvCalc.realWith E) (InvValues.realWith E) (FunCalc.realWith E)
    openMaps_real⟩

theorem rule4_source_v2fractional_complex : CRule.HoldsFX rule4_source.heads rule4_source .complex :=
  ⟨by simp [Supported, rule4_source.heads], fun E _ => rule4_source_subst (.complexWith E) (InvCalc.complexWith E) (InvValues.complexWith E) (FunCalc.complexWith E)
    openMaps_complex⟩

end

end OSR.Rubi.S5_1_2
