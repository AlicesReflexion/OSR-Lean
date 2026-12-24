module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_2_5.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ProductsOfRoots
public import OSR.Toolkit.WeightedArccosh

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.5: substitution by `arccosh`

For `s = arccosh(u)`: `cosh s = u`, `sinh s = √(u - 1) √(u + 1)`, and `s' = u'/(√(u - 1) √(u + 1))`, over ℝ and over ℂ. -/

namespace OSR.Rubi.S7_2_5

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

noncomputable def rule1_source.heads : List OSR.HeadSem := []

theorem rule1_source_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (cc : CoshCalc I) (V : CoshValues I)
    (R : PowersOfRoots I P) (S : ProductsOfRoots I P) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule1_source.conditions rule1_source.body rule1_source.result rule1_source.integrals rule1_source.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule1_source] at hc ⊢
  read_rule at hc ⊢
  refine ⟨fun v => I.fn .arccosh (env "c" * v), fun v => ((I.root (-1 + (env "c" * v)) 2)⁻¹ * (I.root (1 + (env "c" * v)) 2)⁻¹ * (env "c")),
    fun v => 1, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccosh (env "c" * t) := by tauto
  have hNN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hN.mono fun v hv => by tauto
  have c0 : env "c" ≠ 0 := fun h => cc.zero (by simpa [h] using hf)
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have B0 := cc.ne _ _ _ hNN hu c0
  obtain ⟨g1, g2, A0⟩ := cc.root _ hf
  have rA := L.root_ne g2 A0
  have rB := L.root_ne g1 B0
  have sA := L.root_sq _ g2
  have sB := L.root_sq _ g1
  have hd := (cc.arccosh _ hf B0).comp t hu
  have a1 := V.sinh_arccosh _ hf
  have a2 := V.cosh_arccosh _ hf
  have w0 : ¬env "d" + env "e" * t = 0 := by tauto
  have e1 : env "c" * env "d" + env "e" * (env "c" * t) = env "c" * (env "d" + env "e" * t) := by ring
  have k3 : ¬env "c" * (env "d" + env "e" * t) = 0 := mul_ne_zero c0 w0
  simp only [e1, a1, a2]
  refine ⟨hd, mul_ne_zero (mul_ne_zero (inv_ne_zero rB) (inv_ne_zero rA)) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | (simp only [mul_eq_zero]; tauto)
  | tauto
  | (clear hd hu hN hNN ht
     generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = N at *
     generalize env "d" + env "e" * t = w at *
     generalize I.root (1 + env "c" * t) 2 = A at *
     generalize I.root (-1 + env "c" * t) 2 = B at *
     field_simp)

theorem rule1_source_v2fractional_real : CRule.HoldsFX rule1_source.heads rule1_source .real :=
  ⟨by simp [Supported, rule1_source.heads], fun E _ => rule1_source_subst (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E)
    ⟨CoshValues.real.cosh_arccosh, CoshValues.real.sinh_arccosh⟩ (.realWith E) (.realWith E) openMaps_real⟩

theorem rule1_source_v2fractional_complex : CRule.HoldsFX rule1_source.heads rule1_source .complex :=
  ⟨by simp [Supported, rule1_source.heads], fun E _ => rule1_source_subst (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)
    ⟨CoshValues.complex.cosh_arccosh, CoshValues.complex.sinh_arccosh⟩ (.complexWith E) (.complexWith E) openMaps_complex⟩

noncomputable def rule4.heads : List OSR.HeadSem := []

theorem rule4_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (cc : CoshCalc I) (V : CoshValues I)
    (R : PowersOfRoots I P) (S : ProductsOfRoots I P) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals rule4.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule4] at hc ⊢
  read_rule at hc ⊢
  have hm := hc
  refine ⟨fun v => I.fn .arccosh (env "c" * v), fun v => ((I.root (-1 + (env "c" * v)) 2)⁻¹ * (I.root (1 + (env "c" * v)) 2)⁻¹ * (env "c")),
    fun v => (P.pow (env "c") (env "m" + 1))⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccosh (env "c" * t) := by tauto
  have hNN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hN.mono fun v hv => by tauto
  have c0 : env "c" ≠ 0 := fun h => cc.zero (by simpa [h] using hf)
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have B0 := cc.ne _ _ _ hNN hu c0
  obtain ⟨g1, g2, A0⟩ := cc.root _ hf
  have rA := L.root_ne g2 A0
  have rB := L.root_ne g1 B0
  have sA := L.root_sq _ g2
  have sB := L.root_sq _ g1
  have hd := (cc.arccosh _ hf B0).comp t hu
  have a1 := V.sinh_arccosh _ hf
  have a2 := V.cosh_arccosh _ hf
  have hz : P.powDefined (env "d" + env "e" * t) (env "m") := by tauto
  obtain ⟨x1, x2, x3⟩ := R.scale L hm c0 hz (rfl : env "m" + 1 = _)
  have x4 := L.alg.ne_zero _ _ x2
  have e1 : env "c" * env "d" + env "e" * (env "c" * t) = env "c" * (env "d" + env "e" * t) := by ring
  simp only [e1, x3, a1, a2]
  refine ⟨hd, mul_ne_zero (mul_ne_zero (inv_ne_zero rB) (inv_ne_zero rA)) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | (simp only [mul_eq_zero]; tauto)
  | tauto
  | (clear hd hu hN hNN ht
     generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = N at *
     generalize P.pow (env "d" + env "e" * t) (env "m") = X at *
     generalize P.pow (env "c") (env "m" + 1) = K at *
     generalize I.root (1 + env "c" * t) 2 = A at *
     generalize I.root (-1 + env "c" * t) 2 = B at *
     field_simp)

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨by simp [Supported, rule4.heads], fun E _ => rule4_subst (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E)
    ⟨CoshValues.real.cosh_arccosh, CoshValues.real.sinh_arccosh⟩ (.realWith E) (.realWith E) openMaps_real⟩

theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨by simp [Supported, rule4.heads], fun E _ => rule4_subst (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)
    ⟨CoshValues.complex.cosh_arccosh, CoshValues.complex.sinh_arccosh⟩ (.complexWith E) (.complexWith E) openMaps_complex⟩

noncomputable def rule20.heads : List OSR.HeadSem := []

theorem rule20_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (cc : CoshCalc I) (V : CoshValues I)
    (R : PowersOfRoots I P) (S : ProductsOfRoots I P) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule20.conditions rule20.body rule20.result rule20.integrals rule20.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule20] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨h₁, h₂, p1, p2, hm⟩ := hc
  refine ⟨fun v => I.fn .arccosh (env "c" * v), fun v => ((I.root (-1 + (env "c" * v)) 2)⁻¹ * (I.root (1 + (env "c" * v)) 2)⁻¹ * (env "c")),
    fun v => (P.pow (env "c") (env "m" + 1) * I.root (-1 * env "d1" * env "d2") 2)⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccosh (env "c" * t) := by tauto
  have hNN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hN.mono fun v hv => by tauto
  have c0 : env "c" ≠ 0 := fun h => cc.zero (by simpa [h] using hf)
  replace h₁ : env "e1" = env "c" * env "d1" := by linear_combination h₁
  replace h₂ : env "e2" = -1 * env "c" * env "d2" := by linear_combination h₂
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have B0 := cc.ne _ _ _ hNN hu c0
  obtain ⟨g1, g2, A0⟩ := cc.root _ hf
  have rA := L.root_ne g2 A0
  have rB := L.root_ne g1 B0
  have sA := L.root_sq _ g2
  have sB := L.root_sq _ g1
  have hd := (cc.arccosh _ hf B0).comp t hu
  have a1 := V.sinh_arccosh _ hf
  have a2 := V.cosh_arccosh _ hf
  have hz : P.powDefined (env "f" + env "g" * t) (env "m") := by tauto
  obtain ⟨x1, x2, x3⟩ := R.scale L hm c0 hz (rfl : env "m" + 1 = _)
  have x4 := L.alg.ne_zero _ _ x2
  have e1 : env "c" * env "f" + env "g" * (env "c" * t) = env "c" * (env "f" + env "g" * t) := by ring
  have hr : I.rootDefined (env "d1" + env "e1" * t) 2 := by tauto
  have hr2 : I.rootDefined (env "d2" + env "e2" * t) 2 := by tauto
  obtain ⟨p3, p4⟩ := S.neg_mul_pos _ _ p1 p2
  obtain ⟨q1, q2, q3⟩ := split_root_const L p1 p3 p4 hr hr2 (by rw [h₁]; ring) (by rw [h₂]; ring) g2 g1 A0 B0
  simp only [q3, e1, x3, a2]
  refine ⟨hd, mul_ne_zero (mul_ne_zero (inv_ne_zero rB) (inv_ne_zero rA)) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | (simp only [mul_eq_zero]; tauto)
  | tauto
  | (clear hd hu hN hNN ht
     generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = N at *
     generalize P.pow (env "f" + env "g" * t) (env "m") = X at *
     generalize P.pow (env "c") (env "m" + 1) = K at *
     generalize I.root (-1 * env "d1" * env "d2") 2 = s1 at *
     generalize I.root (1 + env "c" * t) 2 = A at *
     generalize I.root (-1 + env "c" * t) 2 = B at *
     field_simp)

theorem rule20_v2fractional_real : CRule.HoldsFX rule20.heads rule20 .real :=
  ⟨by simp [Supported, rule20.heads], fun E _ => rule20_subst (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E)
    ⟨CoshValues.real.cosh_arccosh, CoshValues.real.sinh_arccosh⟩ (.realWith E) (.realWith E) openMaps_real⟩

theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  ⟨by simp [Supported, rule20.heads], fun E _ => rule20_subst (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)
    ⟨CoshValues.complex.cosh_arccosh, CoshValues.complex.sinh_arccosh⟩ (.complexWith E) (.complexWith E) openMaps_complex⟩

end

end OSR.Rubi.S7_2_5
