module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_5_2.Stated
public import OSR.Toolkit.InverseHyperbolicSecant
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 7.5.2: substitution by the inverse function of `1/(c + d x)` -/

namespace OSR.Rubi.S7_5_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule11_subst (L : Laws I P) (ic : InvCalc I) (hc' : CoshCalc I) (V : CoshValues I) (hM : OpenMaps 𝕜)
    (hs : ∀ d u p, I.lt 0 d → P.powDefined u p → P.powDefined (d * u) p) :
    AntiderivSubstHoldsF I P "x" rule11.conditions rule11.body rule11.result rule11.integrals rule11.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule11] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨d0, hm⟩ := hc
  refine ⟨fun v => I.fn .arccosh (env "c" + env "d" * v)⁻¹,
    fun v => (-1) * (env "d" * ((I.root (-1 + (env "c" + env "d" * v)⁻¹) 2 * I.root (1 + (env "c" + env "d" * v)⁻¹) 2) * (env "c" + env "d" * v) ^ 2)⁻¹),
    fun _ => (-1 * (P.pow (env "d") (env "m" + 1))⁻¹), fun _ => rfl, fun _ _ => rfl, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccosh (env "c" + env "d" * t)⁻¹ := by tauto
  have u0 : env "c" + env "d" * t ≠ 0 := by tauto
  have hu : HasDerivAt (fun v => env "c" + env "d" * v) (env "d") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  obtain ⟨s0, hd⟩ := hc'.arccosh_inverse ic hu d0 u0 (hN.mono fun v hv => by tauto)
  obtain ⟨a1, a2, a3, a4⟩ := V.sech_arccosh L.fn u0 hf
  obtain ⟨p1, p2, p3⟩ := L.pow_scale hs d0 hm (by tauto : P.powDefined (env "e" + env "f" * t) (env "m"))
  obtain ⟨p4, p5⟩ := L.pow_succ_exponent p1
  have c1 := L.alg.ne_zero _ _ p1
  have c2 := mul_ne_zero c1 d0
  have e1 : env "d" * env "e" + -1 * env "c" * env "f" + env "f" * (env "c" + env "d" * t) =
      env "d" * (env "e" + env "f" * t) := by ring
  simp only [a3, a4, p5, e1, p3]
  refine ⟨hd, mul_ne_zero (neg_ne_zero.2 one_ne_zero) (mul_ne_zero d0 (inv_ne_zero (mul_ne_zero s0 (pow_ne_zero 2 u0)))),
    hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · generalize I.root (-1 + _) 2 * I.root _ 2 = s at *
    generalize env "c" + env "d" * t = u at *
    field_simp
  all_goals
    repeat' apply And.intro
    all_goals tauto

theorem rule11_v2fractional_real : CRule.HoldsFX rule11.heads rule11 .real :=
  ⟨by simp [Supported, rule11.heads], fun E _ => rule11_subst (.realWith E) (InvCalc.realWith E) (CoshCalc.realWith E) (CoshValues.realWith E) openMaps_real powDefined_scale_real⟩

theorem rule11_v2fractional_complex : CRule.HoldsFX rule11.heads rule11 .complex :=
  ⟨by simp [Supported, rule11.heads], fun E _ => rule11_subst (.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E) (CoshValues.complexWith E) openMaps_complex powDefined_scale_complex⟩

theorem rule12_subst (L : Laws I P) (ic : InvCalc I) (V : InvValues I) (hM : OpenMaps 𝕜)
    (hs : ∀ d u p, I.lt 0 d → P.powDefined u p → P.powDefined (d * u) p) :
    AntiderivSubstHoldsF I P "x" rule12.conditions rule12.body rule12.result rule12.integrals rule12.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule12] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨d0, hm⟩ := hc
  refine ⟨fun v => I.fn .arcsinh (env "c" + env "d" * v)⁻¹,
    fun v => (-1) * (env "d" * (I.root (1 + (env "c" + env "d" * v)⁻¹ ^ 2) 2 * (env "c" + env "d" * v) ^ 2)⁻¹),
    fun _ => (-1 * (P.pow (env "d") (env "m" + 1))⁻¹), fun _ => rfl, fun _ _ => rfl, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsinh (env "c" + env "d" * t)⁻¹ := by tauto
  have u0 : env "c" + env "d" * t ≠ 0 := by tauto
  have hu : HasDerivAt (fun v => env "c" + env "d" * v) (env "d") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  obtain ⟨s0, hd⟩ := ic.arcsinh_inverse hu u0 hf
  obtain ⟨a1, a2, a3, a4⟩ := V.csch_arcsinh L.fn u0 hf
  obtain ⟨p1, p2, p3⟩ := L.pow_scale hs d0 hm (by tauto : P.powDefined (env "e" + env "f" * t) (env "m"))
  obtain ⟨p4, p5⟩ := L.pow_succ_exponent p1
  have c1 := L.alg.ne_zero _ _ p1
  have c2 := mul_ne_zero c1 d0
  have e1 : env "d" * env "e" + -1 * env "c" * env "f" + env "f" * (env "c" + env "d" * t) =
      env "d" * (env "e" + env "f" * t) := by ring
  simp only [a3, a4, p5, e1, p3]
  refine ⟨hd, mul_ne_zero (neg_ne_zero.2 one_ne_zero) (mul_ne_zero d0 (inv_ne_zero (mul_ne_zero s0 (pow_ne_zero 2 u0)))),
    hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · generalize I.root _ 2 = s at *
    generalize env "c" + env "d" * t = u at *
    field_simp
  all_goals
    repeat' apply And.intro
    all_goals tauto

theorem rule12_v2fractional_real : CRule.HoldsFX rule12.heads rule12 .real :=
  ⟨by simp [Supported, rule12.heads], fun E _ => rule12_subst (.realWith E) (InvCalc.realWith E) (InvValues.realWith E) openMaps_real powDefined_scale_real⟩

theorem rule12_v2fractional_complex : CRule.HoldsFX rule12.heads rule12 .complex :=
  ⟨by simp [Supported, rule12.heads], fun E _ => rule12_subst (.complexWith E) (InvCalc.complexWith E) (InvValues.complexWith E) openMaps_complex powDefined_scale_complex⟩

end OSR.Rubi.S7_5_2
