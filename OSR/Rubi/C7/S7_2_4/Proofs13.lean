module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_2_4.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ProductsOfRoots
public import OSR.Toolkit.WeightedArccosh

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.4: substitution by `arccosh`

For `s = arccosh(u)`: `cosh s = u`, `sinh s = √(u - 1) √(u + 1)`, and `s' = u'/(√(u - 1) √(u + 1))`, over ℝ and over ℂ. -/

namespace OSR.Rubi.S7_2_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

noncomputable def rule2_source.heads : List OSR.HeadSem := []

theorem rule2_source_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (cc : CoshCalc I) (V : CoshValues I)
    (R : PowersOfRoots I P) (S : ProductsOfRoots I P) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule2_source.conditions rule2_source.body rule2_source.result rule2_source.integrals rule2_source.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule2_source] at hc ⊢
  read_rule at hc ⊢
  have he := hc
  refine ⟨fun v => I.fn .arccosh (env "c" * v), fun v => ((I.root (-1 + (env "c" * v)) 2)⁻¹ * (I.root (1 + (env "c" * v)) 2)⁻¹ * (env "c")),
    fun v => (env "e")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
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
  have kk : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he
  have w0 : ¬env "d" + env "e" * t ^ 2 = 0 := by tauto
  have d0 : env "d" ≠ 0 := fun h => w0 (by rw [eY, h]; ring)
  have e0 : env "e" ≠ 0 := by
    rw [kk]
    exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 c0) d0)
  have k1 := L.fn.coth_of (I.fn .arccosh (env "c" * t)) (by rw [a1]; exact mul_ne_zero rB rA)
  have k2 := L.fn.coth_eq (I.fn .arccosh (env "c" * t))
  simp only [k2, eY, a1, a2]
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
     simp only [kk]
     generalize I.root (1 + env "c" * t) 2 = A at *
     generalize I.root (-1 + env "c" * t) 2 = B at *
     field_simp)

theorem rule2_source_v2fractional_real : CRule.HoldsFX rule2_source.heads rule2_source .real :=
  ⟨by simp [Supported, rule2_source.heads], fun E _ => rule2_source_subst (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E)
    ⟨CoshValues.real.cosh_arccosh, CoshValues.real.sinh_arccosh⟩ (.realWith E) (.realWith E) openMaps_real⟩

theorem rule2_source_v2fractional_complex : CRule.HoldsFX rule2_source.heads rule2_source .complex :=
  ⟨by simp [Supported, rule2_source.heads], fun E _ => rule2_source_subst (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)
    ⟨CoshValues.complex.cosh_arccosh, CoshValues.complex.sinh_arccosh⟩ (.complexWith E) (.complexWith E) openMaps_complex⟩

noncomputable def rule5_source.heads : List OSR.HeadSem := []

theorem rule5_source_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (cc : CoshCalc I) (V : CoshValues I)
    (R : PowersOfRoots I P) (S : ProductsOfRoots I P) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule5_source.conditions rule5_source.body rule5_source.result rule5_source.integrals rule5_source.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule5_source] at hc ⊢
  read_rule at hc ⊢
  have he := hc
  refine ⟨fun v => I.fn .arccosh (env "c" * v), fun v => ((I.root (-1 + (env "c" * v)) 2)⁻¹ * (I.root (1 + (env "c" * v)) 2)⁻¹ * (env "c")),
    fun v => -(env "d")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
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
  have w0 : ¬t * (env "d" + env "e" * t ^ 2) = 0 := by tauto
  have t0 : t ≠ 0 := left_ne_zero_of_mul w0
  have d0 : env "d" ≠ 0 := fun h => right_ne_zero_of_mul w0 (by rw [eY, h]; ring)
  have k3 : ¬env "c" * t * (I.root (-1 + env "c" * t) 2 * I.root (1 + env "c" * t) 2) = 0 := mul_ne_zero (mul_ne_zero c0 t0) (mul_ne_zero rB rA)
  simp only [eY, a1, a2]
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
     generalize I.root (1 + env "c" * t) 2 = A at *
     generalize I.root (-1 + env "c" * t) 2 = B at *
     field_simp)

theorem rule5_source_v2fractional_real : CRule.HoldsFX rule5_source.heads rule5_source .real :=
  ⟨by simp [Supported, rule5_source.heads], fun E _ => rule5_source_subst (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E)
    ⟨CoshValues.real.cosh_arccosh, CoshValues.real.sinh_arccosh⟩ (.realWith E) (.realWith E) openMaps_real⟩

theorem rule5_source_v2fractional_complex : CRule.HoldsFX rule5_source.heads rule5_source .complex :=
  ⟨by simp [Supported, rule5_source.heads], fun E _ => rule5_source_subst (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)
    ⟨CoshValues.complex.cosh_arccosh, CoshValues.complex.sinh_arccosh⟩ (.complexWith E) (.complexWith E) openMaps_complex⟩

noncomputable def rule39_source.heads : List OSR.HeadSem := []

theorem rule39_source_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (cc : CoshCalc I) (V : CoshValues I)
    (R : PowersOfRoots I P) (S : ProductsOfRoots I P) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule39_source.conditions rule39_source.body rule39_source.result rule39_source.integrals rule39_source.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule39_source] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, hm⟩ := hc
  refine ⟨fun v => I.fn .arccosh (env "c" * v), fun v => ((I.root (-1 + (env "c" * v)) 2)⁻¹ * (I.root (1 + (env "c" * v)) 2)⁻¹ * (env "c")),
    fun v => (P.pow (env "c") (env "m" + 1))⁻¹ * ((I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2) * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹), fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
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
  have hx : P.powDefined t (env "m") := by tauto
  obtain ⟨x1, x2, x3⟩ := R.scale L hm c0 hx (rfl : env "m" + 1 = _)
  have x4 := L.alg.ne_zero _ _ x2
  have hr : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := by tauto
  have Y1 : I.root (env "d" + env "e" * t ^ 2) 2 ≠ 0 := by tauto
  have Y0 := ic.radicand_ne hr Y1
  have sR := quadratic_root_slope cc ic L c0 hNN he hr Y0
  have sS := cc.root_slope ic L c0 hNN
  simp only [x3, a2]
  refine ⟨hd, mul_ne_zero (mul_ne_zero (inv_ne_zero rB) (inv_ne_zero rA)) c0, (((sS.mul sR.inv).deriv_zero (by ring)).const_mul _).congr_deriv (mul_zero _), ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | (simp only [mul_eq_zero]; tauto)
  | tauto
  | (clear hd hu hN hNN ht
     generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = N at *
     generalize P.pow t (env "m") = X at *
     generalize P.pow (env "c") (env "m" + 1) = K at *
     generalize I.root (env "d" + env "e" * t ^ 2) 2 = s1 at *
     generalize I.root (1 + env "c" * t) 2 = A at *
     generalize I.root (-1 + env "c" * t) 2 = B at *
     field_simp)

theorem rule39_source_v2fractional_real : CRule.HoldsFX rule39_source.heads rule39_source .real :=
  ⟨by simp [Supported, rule39_source.heads], fun E _ => rule39_source_subst (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E)
    ⟨CoshValues.real.cosh_arccosh, CoshValues.real.sinh_arccosh⟩ (.realWith E) (.realWith E) openMaps_real⟩

theorem rule39_source_v2fractional_complex : CRule.HoldsFX rule39_source.heads rule39_source .complex :=
  ⟨by simp [Supported, rule39_source.heads], fun E _ => rule39_source_subst (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)
    ⟨CoshValues.complex.cosh_arccosh, CoshValues.complex.sinh_arccosh⟩ (.complexWith E) (.complexWith E) openMaps_complex⟩

noncomputable def rule40_source.heads : List OSR.HeadSem := []

theorem rule40_source_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (cc : CoshCalc I) (V : CoshValues I)
    (R : PowersOfRoots I P) (S : ProductsOfRoots I P) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule40_source.conditions rule40_source.body rule40_source.result rule40_source.integrals rule40_source.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule40_source] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨h₁, h₂, hm⟩ := hc
  refine ⟨fun v => I.fn .arccosh (env "c" * v), fun v => ((I.root (-1 + (env "c" * v)) 2)⁻¹ * (I.root (1 + (env "c" * v)) 2)⁻¹ * (env "c")),
    fun v => (P.pow (env "c") (env "m" + 1))⁻¹ * ((I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2) * (I.root (env "d1" + env "e1" * v) 2 * I.root (env "d2" + env "e2" * v) 2)⁻¹), fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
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
  have hx : P.powDefined t (env "m") := by tauto
  obtain ⟨x1, x2, x3⟩ := R.scale L hm c0 hx (rfl : env "m" + 1 = _)
  have x4 := L.alg.ne_zero _ _ x2
  have hr : I.rootDefined (env "d1" + env "e1" * t) 2 := by tauto
  have hr2 : I.rootDefined (env "d2" + env "e2" * t) 2 := by tauto
  have Y1 : I.root (env "d1" + env "e1" * t) 2 * I.root (env "d2" + env "e2" * t) 2 ≠ 0 := by tauto
  have Z1 := left_ne_zero_of_mul Y1
  have Z2 := right_ne_zero_of_mul Y1
  have sR := split_root_slope cc ic L c0 hNN h₁ h₂ hr hr2 (ic.radicand_ne hr Z1) (ic.radicand_ne hr2 Z2)
  have sS := cc.root_slope ic L c0 hNN
  simp only [x3, a2]
  refine ⟨hd, mul_ne_zero (mul_ne_zero (inv_ne_zero rB) (inv_ne_zero rA)) c0, (((sS.mul sR.inv).deriv_zero (by ring)).const_mul _).congr_deriv (mul_zero _), ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | (simp only [mul_eq_zero]; tauto)
  | tauto
  | (clear hd hu hN hNN ht
     generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = N at *
     generalize P.pow t (env "m") = X at *
     generalize P.pow (env "c") (env "m" + 1) = K at *
     generalize I.root (env "d1" + env "e1" * t) 2 = s1 at *
     generalize I.root (env "d2" + env "e2" * t) 2 = s2 at *
     generalize I.root (1 + env "c" * t) 2 = A at *
     generalize I.root (-1 + env "c" * t) 2 = B at *
     field_simp)

theorem rule40_source_v2fractional_real : CRule.HoldsFX rule40_source.heads rule40_source .real :=
  ⟨by simp [Supported, rule40_source.heads], fun E _ => rule40_source_subst (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E)
    ⟨CoshValues.real.cosh_arccosh, CoshValues.real.sinh_arccosh⟩ (.realWith E) (.realWith E) openMaps_real⟩

theorem rule40_source_v2fractional_complex : CRule.HoldsFX rule40_source.heads rule40_source .complex :=
  ⟨by simp [Supported, rule40_source.heads], fun E _ => rule40_source_subst (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)
    ⟨CoshValues.complex.cosh_arccosh, CoshValues.complex.sinh_arccosh⟩ (.complexWith E) (.complexWith E) openMaps_complex⟩

noncomputable def rule45.heads : List OSR.HeadSem := []

theorem rule45_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (cc : CoshCalc I) (V : CoshValues I)
    (R : PowersOfRoots I P) (S : ProductsOfRoots I P) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule45.conditions rule45.body rule45.result rule45.integrals rule45.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule45] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, hm, b0⟩ := hc
  refine ⟨fun v => env "a" + env "b" * I.fn .arccosh (env "c" * v), fun v => env "b" * ((I.root (-1 + (env "c" * v)) 2)⁻¹ * (I.root (1 + (env "c" * v)) 2)⁻¹ * (env "c")),
    fun v => (env "b" * P.pow (env "c") (env "m" + 1))⁻¹ * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + env "c" * v) (env "p") * P.pow (-1 + env "c" * v) (env "p"))⁻¹), fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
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
  have hx : P.powDefined t (env "m") := by tauto
  obtain ⟨x1, x2, x3⟩ := R.scale L hm c0 hx (rfl : env "m" + 1 = _)
  have x4 := L.alg.ne_zero _ _ x2
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have Y0 := L.pow.ne_zero _ _ hy
  have H := CoshWeight.quadratic (a := 1) (b := 0) L cc c0 hNN he Y0 (by simp)
  obtain ⟨h1, -⟩ := cc.factors L c0 hNN
  have E1 := L.alg.ne_zero _ _ (h1 (env "p")).1
  have E2 := L.alg.ne_zero _ _ (h1 (env "p")).2
  obtain ⟨c1, c2⟩ := S.two_mul_add_one R L g1 g2 B0 A0 (rfl : 2 * env "p" + 1 = _)
  simp only [e0, c2, x3, a1, a2]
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
     generalize P.pow t (env "m") = X at *
     generalize P.pow (env "c") (env "m" + 1) = K at *
     generalize P.pow (1 + env "c" * t) (env "p") = E1 at *
     generalize P.pow (-1 + env "c" * t) (env "p") = E2 at *
     generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = D at *
     generalize I.root (1 + env "c" * t) 2 = A at *
     generalize I.root (-1 + env "c" * t) 2 = B at *
     field_simp)

theorem rule45_v2fractional_real : CRule.HoldsFX rule45.heads rule45 .real :=
  ⟨by simp [Supported, rule45.heads], fun E _ => rule45_subst (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E)
    ⟨CoshValues.real.cosh_arccosh, CoshValues.real.sinh_arccosh⟩ (.realWith E) (.realWith E) openMaps_real⟩

theorem rule45_v2fractional_complex : CRule.HoldsFX rule45.heads rule45 .complex :=
  ⟨by simp [Supported, rule45.heads], fun E _ => rule45_subst (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)
    ⟨CoshValues.complex.cosh_arccosh, CoshValues.complex.sinh_arccosh⟩ (.complexWith E) (.complexWith E) openMaps_complex⟩

noncomputable def rule46.heads : List OSR.HeadSem := []

theorem rule46_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (cc : CoshCalc I) (V : CoshValues I)
    (R : PowersOfRoots I P) (S : ProductsOfRoots I P) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule46.conditions rule46.body rule46.result rule46.integrals rule46.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule46] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨h₁, h₂, hm, b0⟩ := hc
  refine ⟨fun v => env "a" + env "b" * I.fn .arccosh (env "c" * v), fun v => env "b" * ((I.root (-1 + (env "c" * v)) 2)⁻¹ * (I.root (1 + (env "c" * v)) 2)⁻¹ * (env "c")),
    fun v => (env "b" * P.pow (env "c") (env "m" + 1))⁻¹ * (P.pow (env "d1" + env "e1" * v) (env "p") * P.pow (env "d2" + env "e2" * v) (env "p") * (P.pow (1 + env "c" * v) (env "p") * P.pow (-1 + env "c" * v) (env "p"))⁻¹), fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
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
  have hx : P.powDefined t (env "m") := by tauto
  obtain ⟨x1, x2, x3⟩ := R.scale L hm c0 hx (rfl : env "m" + 1 = _)
  have x4 := L.alg.ne_zero _ _ x2
  have hy : P.powDefined (env "d1" + env "e1" * t) (env "p") := by tauto
  have hy2 : P.powDefined (env "d2" + env "e2" * t) (env "p") := by tauto
  have H := CoshWeight.split (a := 1) (b := 0) L cc c0 hNN h₁ h₂ (L.pow.ne_zero _ _ hy) (L.pow.ne_zero _ _ hy2) (by simp)
  obtain ⟨h1, -⟩ := cc.factors L c0 hNN
  have E1 := L.alg.ne_zero _ _ (h1 (env "p")).1
  have E2 := L.alg.ne_zero _ _ (h1 (env "p")).2
  obtain ⟨c1, c2⟩ := S.two_mul_add_one R L g1 g2 B0 A0 (rfl : 2 * env "p" + 1 = _)
  simp only [e0, c2, x3, a1, a2]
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
     generalize P.pow t (env "m") = X at *
     generalize P.pow (env "c") (env "m" + 1) = K at *
     generalize P.pow (1 + env "c" * t) (env "p") = E1 at *
     generalize P.pow (-1 + env "c" * t) (env "p") = E2 at *
     generalize P.pow (env "d1" + env "e1" * t) (env "p") = D at *
     generalize P.pow (env "d2" + env "e2" * t) (env "p") = D2 at *
     generalize I.root (1 + env "c" * t) 2 = A at *
     generalize I.root (-1 + env "c" * t) 2 = B at *
     field_simp)

theorem rule46_v2fractional_real : CRule.HoldsFX rule46.heads rule46 .real :=
  ⟨by simp [Supported, rule46.heads], fun E _ => rule46_subst (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E)
    ⟨CoshValues.real.cosh_arccosh, CoshValues.real.sinh_arccosh⟩ (.realWith E) (.realWith E) openMaps_real⟩

theorem rule46_v2fractional_complex : CRule.HoldsFX rule46.heads rule46 .complex :=
  ⟨by simp [Supported, rule46.heads], fun E _ => rule46_subst (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)
    ⟨CoshValues.complex.cosh_arccosh, CoshValues.complex.sinh_arccosh⟩ (.complexWith E) (.complexWith E) openMaps_complex⟩

end

end OSR.Rubi.S7_2_4
