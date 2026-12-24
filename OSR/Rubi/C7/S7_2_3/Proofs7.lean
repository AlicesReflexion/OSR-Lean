module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_2_3.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ProductsOfRoots
public import OSR.Toolkit.WeightedArccosh

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.3: substitution by `arccosh`

For `s = arccosh(u)`: `cosh s = u`, `sinh s = √(u - 1) √(u + 1)`, and `s' = u'/(√(u - 1) √(u + 1))`, over ℝ and over ℂ. -/

namespace OSR.Rubi.S7_2_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

noncomputable def rule16_source.heads : List OSR.HeadSem := []

theorem rule16_source_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (cc : CoshCalc I) (V : CoshValues I)
    (R : PowersOfRoots I P) (S : ProductsOfRoots I P) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule16_source.conditions rule16_source.body rule16_source.result rule16_source.integrals rule16_source.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule16_source] at hc ⊢
  read_rule at hc ⊢
  have he := hc
  refine ⟨fun v => I.fn .arccosh (env "c" * v), fun v => ((I.root (-1 + (env "c" * v)) 2)⁻¹ * (I.root (1 + (env "c" * v)) 2)⁻¹ * (env "c")),
    fun v => -1 * (env "c" * env "d")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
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
  have eY : env "d" + env "e" * t ^ 2 = -(env "d" * (I.root (1 + env "c" * t) 2 ^ 2 * I.root (-1 + env "c" * t) 2 ^ 2)) := by
    rw [sA, sB]
    linear_combination t ^ 2 * he
  have w0 : ¬env "d" + env "e" * t ^ 2 = 0 := by tauto
  have d0 : env "d" ≠ 0 := fun h => w0 (by rw [eY, h]; ring)
  have k1 := L.fn.csch_of (I.fn .arccosh (env "c" * t)) (by rw [a1]; exact mul_ne_zero rB rA)
  have k2 := L.fn.csch_eq (I.fn .arccosh (env "c" * t))
  simp only [k2, eY, a1]
  refine ⟨hd, mul_ne_zero (mul_ne_zero (inv_ne_zero rB) (inv_ne_zero rA)) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | exact L.fn.csch_def _ (by rw [a1]; exact mul_ne_zero rB rA)
  | (simp only [mul_eq_zero]; tauto)
  | tauto
  | (clear hd hu hN hNN ht
     generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = N at *
     generalize I.root (1 + env "c" * t) 2 = A at *
     generalize I.root (-1 + env "c" * t) 2 = B at *
     field_simp)

theorem rule16_source_v2fractional_real : CRule.HoldsFX rule16_source.heads rule16_source .real :=
  ⟨by simp [Supported, rule16_source.heads], fun E _ => rule16_source_subst (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E)
    ⟨CoshValues.real.cosh_arccosh, CoshValues.real.sinh_arccosh⟩ (.realWith E) (.realWith E) openMaps_real⟩

theorem rule16_source_v2fractional_complex : CRule.HoldsFX rule16_source.heads rule16_source .complex :=
  ⟨by simp [Supported, rule16_source.heads], fun E _ => rule16_source_subst (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)
    ⟨CoshValues.complex.cosh_arccosh, CoshValues.complex.sinh_arccosh⟩ (.complexWith E) (.complexWith E) openMaps_complex⟩

noncomputable def rule19.heads : List OSR.HeadSem := []

theorem rule19_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (cc : CoshCalc I) (V : CoshValues I)
    (R : PowersOfRoots I P) (S : ProductsOfRoots I P) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule19.conditions rule19.body rule19.result rule19.integrals rule19.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule19] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, b0⟩ := hc
  refine ⟨fun v => env "a" + env "b" * I.fn .arccosh (env "c" * v), fun v => env "b" * ((I.root (-1 + (env "c" * v)) 2)⁻¹ * (I.root (1 + (env "c" * v)) 2)⁻¹ * (env "c")),
    fun v => (env "b" * env "c")⁻¹ * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + env "c" * v) (env "p") * P.pow (-1 + env "c" * v) (env "p"))⁻¹), fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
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
  have hd := ((cc.arccosh _ hf B0).comp t hu).const_mul (env "b") |>.const_add (env "a")
  have a1 := V.sinh_arccosh _ hf
  have a2 := V.cosh_arccosh _ hf
  have e0 : -1 * env "a" * (env "b")⁻¹ + (env "a" + env "b" * I.fn .arccosh (env "c" * t)) * (env "b")⁻¹ = I.fn .arccosh (env "c" * t) := by
    field_simp
    ring
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have Y0 := L.pow.ne_zero _ _ hy
  have H := CoshWeight.quadratic (a := 1) (b := 0) L cc c0 hNN he Y0 (by simp)
  obtain ⟨h1, -⟩ := cc.factors L c0 hNN
  have E1 := L.alg.ne_zero _ _ (h1 (env "p")).1
  have E2 := L.alg.ne_zero _ _ (h1 (env "p")).2
  obtain ⟨c1, c2⟩ := S.two_mul_add_one R L g1 g2 B0 A0 (rfl : 2 * env "p" + 1 = _)
  simp only [e0, c2, a1]
  refine ⟨hd, mul_ne_zero b0 (mul_ne_zero (mul_ne_zero (inv_ne_zero rB) (inv_ne_zero rA)) c0), ((H.factor hy).const_mul _).congr_deriv (mul_zero _), ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | exact (h1 _).1
  | exact (h1 _).2
  | (simp only [mul_eq_zero]; tauto)
  | tauto
  | (clear hd hu hN hNN ht
     generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = N at *
     generalize P.pow (1 + env "c" * t) (env "p") = E1 at *
     generalize P.pow (-1 + env "c" * t) (env "p") = E2 at *
     generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = D at *
     generalize I.root (1 + env "c" * t) 2 = A at *
     generalize I.root (-1 + env "c" * t) 2 = B at *
     field_simp)

theorem rule19_v2fractional_real : CRule.HoldsFX rule19.heads rule19 .real :=
  ⟨by simp [Supported, rule19.heads], fun E _ => rule19_subst (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E)
    ⟨CoshValues.real.cosh_arccosh, CoshValues.real.sinh_arccosh⟩ (.realWith E) (.realWith E) openMaps_real⟩

theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex :=
  ⟨by simp [Supported, rule19.heads], fun E _ => rule19_subst (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)
    ⟨CoshValues.complex.cosh_arccosh, CoshValues.complex.sinh_arccosh⟩ (.complexWith E) (.complexWith E) openMaps_complex⟩

noncomputable def rule20.heads : List OSR.HeadSem := []

theorem rule20_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (cc : CoshCalc I) (V : CoshValues I)
    (R : PowersOfRoots I P) (S : ProductsOfRoots I P) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule20.conditions rule20.body rule20.result rule20.integrals rule20.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule20] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨h₁, h₂, b0⟩ := hc
  refine ⟨fun v => env "a" + env "b" * I.fn .arccosh (env "c" * v), fun v => env "b" * ((I.root (-1 + (env "c" * v)) 2)⁻¹ * (I.root (1 + (env "c" * v)) 2)⁻¹ * (env "c")),
    fun v => (env "b" * env "c")⁻¹ * (P.pow (env "d1" + env "e1" * v) (env "p") * P.pow (env "d2" + env "e2" * v) (env "p") * (P.pow (1 + env "c" * v) (env "p") * P.pow (-1 + env "c" * v) (env "p"))⁻¹), fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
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
  have hd := ((cc.arccosh _ hf B0).comp t hu).const_mul (env "b") |>.const_add (env "a")
  have a1 := V.sinh_arccosh _ hf
  have a2 := V.cosh_arccosh _ hf
  have e0 : -1 * env "a" * (env "b")⁻¹ + (env "a" + env "b" * I.fn .arccosh (env "c" * t)) * (env "b")⁻¹ = I.fn .arccosh (env "c" * t) := by
    field_simp
    ring
  have hy : P.powDefined (env "d1" + env "e1" * t) (env "p") := by tauto
  have hy2 : P.powDefined (env "d2" + env "e2" * t) (env "p") := by tauto
  have H := CoshWeight.split (a := 1) (b := 0) L cc c0 hNN h₁ h₂ (L.pow.ne_zero _ _ hy) (L.pow.ne_zero _ _ hy2) (by simp)
  obtain ⟨h1, -⟩ := cc.factors L c0 hNN
  have E1 := L.alg.ne_zero _ _ (h1 (env "p")).1
  have E2 := L.alg.ne_zero _ _ (h1 (env "p")).2
  obtain ⟨c1, c2⟩ := S.two_mul_add_one R L g1 g2 B0 A0 (rfl : 2 * env "p" + 1 = _)
  simp only [e0, c2, a1]
  refine ⟨hd, mul_ne_zero b0 (mul_ne_zero (mul_ne_zero (inv_ne_zero rB) (inv_ne_zero rA)) c0), ((H.factor ⟨hy, hy2⟩).const_mul _).congr_deriv (mul_zero _), ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | exact (h1 _).1
  | exact (h1 _).2
  | (simp only [mul_eq_zero]; tauto)
  | tauto
  | (clear hd hu hN hNN ht
     generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = N at *
     generalize P.pow (1 + env "c" * t) (env "p") = E1 at *
     generalize P.pow (-1 + env "c" * t) (env "p") = E2 at *
     generalize P.pow (env "d1" + env "e1" * t) (env "p") = D at *
     generalize P.pow (env "d2" + env "e2" * t) (env "p") = D2 at *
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

end OSR.Rubi.S7_2_3
