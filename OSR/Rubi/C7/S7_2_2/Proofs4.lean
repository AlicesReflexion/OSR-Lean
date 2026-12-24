module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_2_2.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionBoundaryTerm
public import OSR.Toolkit.WeightedArccosh

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.2: a term outside the integral and a substitution by `a + b arccosh(c x)`

The power of `a + b arccosh(c x)` rises by 1. Over ℝ and over ℂ. -/

namespace OSR.Rubi.S7_2_2

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule4_boundary [CharZero 𝕜] (L : Laws I P) (cc : CoshCalc I) (ic : InvCalc I) (V : CoshValues I)
    (R : PowersOfRoots I P) (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals rule4.substs := by
  refine L.subst_openMap_boundary hM fun env hc => ?_
  simp only [rule4] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨hm, hn, b0⟩ := hc
  refine ⟨fun v => env "a" + env "b" * I.fn .arccosh (env "c" * v),
    fun v => env "b" * ((I.root (-1 + env "c" * v) 2)⁻¹ * (I.root (1 + env "c" * v) 2)⁻¹ * env "c"),
    fun v => (env "b" ^ 2 * P.pow (env "c") (env "m" + 1) * (env "n" + 1))⁻¹,
    fun v => P.pow v (env "m") * (I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2) *
      P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n" + 1) * (env "b" * env "c" * (env "n" + 1))⁻¹,
    fun v => P.pow v (env "m") * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n") -
      (env "b" ^ 2 * P.pow (env "c") (env "m" + 1) * (env "n" + 1))⁻¹ *
        (P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n" + 1) *
          P.pow (env "c" * v) (env "m" + -1 * 1) * (env "m" + -1 * (env "m" + 1) * (env "c" * v) ^ 2) *
          (env "b" * ((I.root (-1 + env "c" * v) 2)⁻¹ * (I.root (1 + env "c" * v) 2)⁻¹ * env "c"))),
    fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccosh (env "c" * t) := by tauto
  have hNN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hN.mono fun v hv => by tauto
  have hx : P.powDefined t (env "m") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") := by tauto
  have c0 : env "c" ≠ 0 := fun h => cc.zero (by simpa [h] using hf)
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by
    simpa using (hasDerivAt_id' t).const_mul (env "c")
  have B0 := cc.ne _ _ _ hNN hu c0
  obtain ⟨g1, g2, A0⟩ := cc.root _ hf
  have rA := L.root_ne g2 A0
  have rB := L.root_ne g1 B0
  have sA := L.root_sq _ g2
  have sB := L.root_sq _ g1
  have t0 := L.pow.ne_zero _ _ hx
  have w0 := L.pow.ne_zero _ _ hw
  have hd := (((cc.arccosh _ hf B0).comp t hu).const_mul (env "b")).const_add (env "a")
  have a2 := V.cosh_arccosh _ hf
  have e0 : -1 * env "a" * (env "b")⁻¹ + (env "a" + env "b" * I.fn .arccosh (env "c" * t)) * (env "b")⁻¹ =
      I.fn .arccosh (env "c" * t) := by
    field_simp
    ring
  obtain ⟨x1, x2, x3⟩ := R.scale L hm c0 hx (rfl : env "m" + 1 = _)
  have x4 := L.alg.ne_zero _ _ x2
  obtain ⟨x5, x6⟩ := InverseWeight.shift L x1 (-1) (by push_cast; ring : env "m" + -1 * 1 = _)
  obtain ⟨w1, w2⟩ := InverseWeight.shift L hw 1 (by push_cast; ring : env "n" + 1 = _)
  have sS := cc.root_slope ic L c0 hNN
  have H := CoshWeight.quadratic (d := 1) (e := -env "c" ^ 2) L cc c0 hNN (by ring)
    (by
      rw [show 1 + -env "c" ^ 2 * t ^ 2 = -((1 + env "c" * t) * (-1 + env "c" * t)) by ring]
      exact neg_ne_zero.2 (mul_ne_zero A0 B0)) w0
  have hp := L.deriv_pow (hasDerivAt_id' t) (.inr hx)
  have xe := L.pow.pow_add_int t (env "m") (-1) t0
  simp only [Int.cast_neg, Int.cast_one, zpow_neg, zpow_one] at xe
  have D := (H.term_free (hp.fun_mul sS.2) hw 1 (by push_cast; ring : env "n" + 1 = _)).mul_const
    (env "b" * env "c" * (env "n" + 1))⁻¹
  simp only [e0, a2]
  refine ⟨hd, mul_ne_zero b0 (mul_ne_zero (mul_ne_zero (inv_ne_zero rB) (inv_ne_zero rA)) c0), hasDerivAt_const _ _,
    D.congr_deriv ?_, ?_⟩
  · clear D hd hp hN hNN ht sS H
    beta_reduce
    simp only [xe, x6, x3, w2, zpow_neg, zpow_one]
    have X0 := L.alg.ne_zero _ _ hx
    generalize P.pow t (env "m") = X at *
    generalize P.pow (env "c") (env "m" + 1) = K at *
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = N at *
    generalize env "a" + env "b" * I.fn .arccosh (env "c" * t) = W at *
    generalize I.root (1 + env "c" * t) 2 = A at *
    generalize I.root (-1 + env "c" * t) 2 = B at *
    field_simp
    simp only [sA, sB]
    ring
  repeat' apply And.intro
  all_goals first
  | assumption
  | exact L.fn.cosh_def _
  | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)
  | tauto
  | ring

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨by simp [Supported, rule4.heads], fun E _ => rule4_boundary (.realWith E) (CoshCalc.realWith E) (InvCalc.realWith E)
    ⟨CoshValues.real.cosh_arccosh, CoshValues.real.sinh_arccosh⟩ (.realWith E) openMaps_real⟩

theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨by simp [Supported, rule4.heads], fun E _ => rule4_boundary (.complexWith E) (CoshCalc.complexWith E)
    (InvCalc.complexWith E) ⟨CoshValues.complex.cosh_arccosh, CoshValues.complex.sinh_arccosh⟩ (.complexWith E) openMaps_complex⟩

end

end OSR.Rubi.S7_2_2
