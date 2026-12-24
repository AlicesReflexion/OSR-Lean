module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_2_6.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ProductsOfRoots
public import OSR.Toolkit.WeightedArccosh

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.6: substitution by `arccosh`

For `s = arccosh(u)`: `cosh s = u`, `sinh s = √(u - 1) √(u + 1)`, and `s' = u'/(√(u - 1) √(u + 1))`, over ℝ and over ℂ. -/

namespace OSR.Rubi.S7_2_6

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

noncomputable def rule17.heads : List OSR.HeadSem := []

theorem rule17_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (cc : CoshCalc I) (V : CoshValues I)
    (R : PowersOfRoots I P) (S : ProductsOfRoots I P) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule17.conditions rule17.body rule17.result rule17.integrals rule17.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule17] at hc ⊢
  read_rule at hc ⊢
  have p0 := hc
  refine ⟨fun v => I.fn .arccosh (env "a" * P.pow v (env "p")), fun v => ((I.root (-1 + (env "a" * P.pow v (env "p"))) 2)⁻¹ * (I.root (1 + (env "a" * P.pow v (env "p"))) 2)⁻¹ * (env "a" * (env "p" * P.pow v (env "p" + -1) * 1))),
    fun v => (env "p")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccosh (env "a" * P.pow t (env "p")) := by tauto
  have hNN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "a" * P.pow v (env "p")) := hN.mono fun v hv => by tauto
  have a0 : env "a" ≠ 0 := fun h => cc.zero (by simpa [h] using hf)
  have hp : P.powDefined t (env "p") := by tauto
  have t0 : t ≠ 0 := L.pow.ne_zero _ _ hp
  have v0 := L.alg.ne_zero _ _ hp
  have e1 := L.pow.pow_add_int t (env "p") (-1) t0
  simp only [Int.cast_neg, Int.cast_one, zpow_neg, zpow_one] at e1
  have du0 : env "a" * (env "p" * P.pow t (env "p" + -1) * 1) ≠ 0 := by
    rw [e1]
    exact mul_ne_zero a0 (mul_ne_zero (mul_ne_zero p0 (mul_ne_zero v0 (inv_ne_zero t0))) one_ne_zero)
  have hu : HasDerivAt (fun v => env "a" * P.pow v (env "p")) (env "a" * (env "p" * P.pow t (env "p" + -1) * 1)) t :=
    (L.deriv_pow (hasDerivAt_id' t) (.inr hp)).const_mul (env "a")
  have B0 := cc.ne _ _ _ hNN hu du0
  obtain ⟨g1, g2, A0⟩ := cc.root _ hf
  have rA := L.root_ne g2 A0
  have rB := L.root_ne g1 B0
  have sA := L.root_sq _ g2
  have sB := L.root_sq _ g1
  have hd := (cc.arccosh _ hf B0).comp t hu
  have a1 := V.sinh_arccosh _ hf
  have a2 := V.cosh_arccosh _ hf
  have u0 : env "a" * P.pow t (env "p") ≠ 0 := mul_ne_zero a0 v0
  have k1 := L.fn.tanh_of (I.fn .arccosh (env "a" * P.pow t (env "p"))) (by rw [a2]; exact u0)
  have k2 := L.fn.tanh_eq (I.fn .arccosh (env "a" * P.pow t (env "p")))
  simp only [k2, a1, a2]
  refine ⟨hd, mul_ne_zero (mul_ne_zero (inv_ne_zero rB) (inv_ne_zero rA)) du0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | (simp only [mul_eq_zero]; tauto)
  | tauto
  | (clear hd hu hN hNN ht
     clear du0
     rw [e1]
     generalize P.pow t (env "p") = X at *
     generalize I.root (1 + (env "a" * P.pow t (env "p"))) 2 = A at *
     generalize I.root (-1 + (env "a" * P.pow t (env "p"))) 2 = B at *
     field_simp)

theorem rule17_v2fractional_real : CRule.HoldsFX rule17.heads rule17 .real :=
  ⟨by simp [Supported, rule17.heads], fun E _ => rule17_subst (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E)
    ⟨CoshValues.real.cosh_arccosh, CoshValues.real.sinh_arccosh⟩ (.realWith E) (.realWith E) openMaps_real⟩

theorem rule17_v2fractional_complex : CRule.HoldsFX rule17.heads rule17 .complex :=
  ⟨by simp [Supported, rule17.heads], fun E _ => rule17_subst (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)
    ⟨CoshValues.complex.cosh_arccosh, CoshValues.complex.sinh_arccosh⟩ (.complexWith E) (.complexWith E) openMaps_complex⟩

noncomputable def rule20.heads : List OSR.HeadSem := []

theorem rule20_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (cc : CoshCalc I) (V : CoshValues I)
    (R : PowersOfRoots I P) (S : ProductsOfRoots I P) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule20.conditions rule20.body rule20.result rule20.integrals rule20.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule20] at hc ⊢
  read_rule at hc ⊢
  have b0 := hc
  refine ⟨fun v => I.fn .arccosh (env "a" + env "b" * v), fun v => ((I.root (-1 + (env "a" + env "b" * v)) 2)⁻¹ * (I.root (1 + (env "a" + env "b" * v)) 2)⁻¹ * (env "b")),
    fun v => (env "b")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccosh (env "a" + env "b" * t) := by tauto
  have hNN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "a" + env "b" * v) := hN.mono fun v hv => by tauto
  have hu : HasDerivAt (fun v => env "a" + env "b" * v) (env "b") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")
  have B0 := cc.ne _ _ _ hNN hu b0
  obtain ⟨g1, g2, A0⟩ := cc.root _ hf
  have rA := L.root_ne g2 A0
  have rB := L.root_ne g1 B0
  have sA := L.root_sq _ g2
  have sB := L.root_sq _ g1
  have hd := (cc.arccosh _ hf B0).comp t hu
  have a1 := V.sinh_arccosh _ hf
  have a2 := V.cosh_arccosh _ hf
  simp only [a1]
  refine ⟨hd, mul_ne_zero (mul_ne_zero (inv_ne_zero rB) (inv_ne_zero rA)) b0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | (simp only [mul_eq_zero]; tauto)
  | tauto
  | (clear hd hu hN hNN ht
     generalize I.root (1 + (env "a" + env "b" * t)) 2 = A at *
     generalize I.root (-1 + (env "a" + env "b" * t)) 2 = B at *
     field_simp)

theorem rule20_v2fractional_real : CRule.HoldsFX rule20.heads rule20 .real :=
  ⟨by simp [Supported, rule20.heads], fun E _ => rule20_subst (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E)
    ⟨CoshValues.real.cosh_arccosh, CoshValues.real.sinh_arccosh⟩ (.realWith E) (.realWith E) openMaps_real⟩

theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  ⟨by simp [Supported, rule20.heads], fun E _ => rule20_subst (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)
    ⟨CoshValues.complex.cosh_arccosh, CoshValues.complex.sinh_arccosh⟩ (.complexWith E) (.complexWith E) openMaps_complex⟩

noncomputable def rule21.heads : List OSR.HeadSem := []

theorem rule21_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (cc : CoshCalc I) (V : CoshValues I)
    (R : PowersOfRoots I P) (S : ProductsOfRoots I P) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule21.conditions rule21.body rule21.result rule21.integrals rule21.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule21] at hc ⊢
  read_rule at hc ⊢
  have b0 := hc
  refine ⟨fun v => I.fn .arccosh (env "a" + env "b" * v), fun v => ((I.root (-1 + (env "a" + env "b" * v)) 2)⁻¹ * (I.root (1 + (env "a" + env "b" * v)) 2)⁻¹ * (env "b")),
    fun v => (env "b")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccosh (env "a" + env "b" * t) := by tauto
  have hNN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "a" + env "b" * v) := hN.mono fun v hv => by tauto
  have hu : HasDerivAt (fun v => env "a" + env "b" * v) (env "b") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")
  have B0 := cc.ne _ _ _ hNN hu b0
  obtain ⟨g1, g2, A0⟩ := cc.root _ hf
  have rA := L.root_ne g2 A0
  have rB := L.root_ne g1 B0
  have sA := L.root_sq _ g2
  have sB := L.root_sq _ g1
  have hd := (cc.arccosh _ hf B0).comp t hu
  have a1 := V.sinh_arccosh _ hf
  have a2 := V.cosh_arccosh _ hf
  have e1 : -1 * env "a" * (env "b")⁻¹ + (env "a" + env "b" * t) * (env "b")⁻¹ = t := by
    field_simp
    ring
  simp only [e1, a1, a2]
  refine ⟨hd, mul_ne_zero (mul_ne_zero (inv_ne_zero rB) (inv_ne_zero rA)) b0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | (simp only [mul_eq_zero]; tauto)
  | tauto
  | (clear hd hu hN hNN ht
     generalize I.root (1 + (env "a" + env "b" * t)) 2 = A at *
     generalize I.root (-1 + (env "a" + env "b" * t)) 2 = B at *
     field_simp)

theorem rule21_v2fractional_real : CRule.HoldsFX rule21.heads rule21 .real :=
  ⟨by simp [Supported, rule21.heads], fun E _ => rule21_subst (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E)
    ⟨CoshValues.real.cosh_arccosh, CoshValues.real.sinh_arccosh⟩ (.realWith E) (.realWith E) openMaps_real⟩

theorem rule21_v2fractional_complex : CRule.HoldsFX rule21.heads rule21 .complex :=
  ⟨by simp [Supported, rule21.heads], fun E _ => rule21_subst (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)
    ⟨CoshValues.complex.cosh_arccosh, CoshValues.complex.sinh_arccosh⟩ (.complexWith E) (.complexWith E) openMaps_complex⟩

noncomputable def rule19.heads : List OSR.HeadSem := []

theorem rule19_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (cc : CoshCalc I) (hM : OpenMaps 𝕜)
    (h1 : I.fn .arccosh (I.root 1 2) = 0) :
    AntiderivSubstHoldsF I P "x" rule19.conditions rule19.body rule19.result rule19.integrals rule19.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule19] at hc ⊢
  read_rule at hc ⊢
  have b0 := hc
  refine ⟨fun v => I.root (1 + env "b" * v ^ 2) 2,
    fun v => 2⁻¹ * (I.root (1 + env "b" * v ^ 2) 2)⁻¹ * (env "b" * (2 * v)),
    fun v => I.root (-1 + I.root (1 + env "b" * v ^ 2) 2) 2 * I.root (1 + I.root (1 + env "b" * v ^ 2) 2) 2 *
      (env "b" * v)⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccosh (I.root (1 + env "b" * t ^ 2) 2) := by tauto
  have hNN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (I.root (1 + env "b" * v ^ 2) 2) := hN.mono fun v hv => by tauto
  have hw : P.powDefined (I.fn .arccosh (I.root (1 + env "b" * t ^ 2) 2)) (env "n") := by tauto
  have hr : I.rootDefined (1 + env "b" * t ^ 2) 2 := by tauto
  have r0 : I.root (1 + env "b" * t ^ 2) 2 ≠ 0 := by tauto
  have t0 : t ≠ 0 := fun h => L.pow.ne_zero _ _ hw (by
    rw [h, show 1 + env "b" * (0 : 𝕜) ^ 2 = 1 by ring]
    exact h1)
  have rs := ic.root_sq _ hr
  have hu : HasDerivAt (fun v => 1 + env "b" * v ^ 2) (env "b" * (2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul (env "b")).const_add 1
  have hd := root_comp ic hu hr (ic.radicand_ne hr r0)
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have B0 := cc.ne _ _ _ hNN hd (by
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero h2) (inv_ne_zero r0)) (mul_ne_zero b0 (mul_ne_zero h2 t0)))
  obtain ⟨g1, g2, A0⟩ := cc.root _ hf
  have rA := L.root_ne g2 A0
  have rB := L.root_ne g1 B0
  have sA := L.root_sq _ g2
  have sB := L.root_sq _ g1
  have dA := root_comp ic (hd.const_add 1) g2 A0
  have dB := root_comp ic (hd.const_add (-1)) g1 B0
  have dx : HasDerivAt (fun v => (env "b" * v)⁻¹) (-(env "b") * ((env "b" * t) ^ 2)⁻¹) t := by
    exact ((hasDerivAt_inv (mul_ne_zero b0 t0)).comp t ((hasDerivAt_id' t).const_mul (env "b"))).congr_deriv (by ring)
  refine ⟨hd, mul_ne_zero (mul_ne_zero (inv_ne_zero h2) (inv_ne_zero r0)) (mul_ne_zero b0 (mul_ne_zero h2 t0)),
    ((dB.fun_mul dA).fun_mul dx).congr_deriv ?_, ?_⟩
  · beta_reduce
    clear hN hNN ht dA dB dx hd hu
    generalize I.root (1 + env "b" * t ^ 2) 2 = s at *
    generalize I.root (1 + s) 2 = A at *
    generalize I.root (-1 + s) 2 = B at *
    have k : A ^ 2 * B ^ 2 = env "b" * t ^ 2 := by
      rw [sA, sB]
      linear_combination rs
    field_simp
    linear_combination (env "b" * t ^ 2) * (sA + sB) - 2 * s * k
  repeat' apply And.intro
  all_goals first
  | assumption
  | (simp only [mul_eq_zero]; tauto)
  | tauto
  | (clear hN hNN ht dA dB dx hd hu
     generalize P.pow (I.fn .arccosh (I.root (1 + env "b" * t ^ 2) 2)) (env "n") = N at *
     field_simp)

theorem rule19_v2fractional_real : CRule.HoldsFX rule19.heads rule19 .real :=
  ⟨by simp [Supported, rule19.heads], fun E _ => rule19_subst (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E)
    openMaps_real (by
      change Real.arcosh √1 = 0
      simp)⟩

theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex :=
  ⟨by simp [Supported, rule19.heads], fun E _ => rule19_subst (.complexWith E) (InvCalc.complexWith E)
    (CoshCalc.complexWith E) openMaps_complex (by
      change FnC.arccosh ((1 : ℂ) ^ (2⁻¹ : ℂ)) = 0
      simp [FnC.arccosh, FnC.sqrt])⟩

end

end OSR.Rubi.S7_2_6
