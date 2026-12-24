module

public import OSR.HeadSemantics
public import OSR.Rubi.C5.S5_1_5.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.SubstitutionBoundaryTerm
public import OSR.Toolkit.WeightedInverseFunction

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.5: half-integer powers of `d + e x²`, and substitution by the inverse sine and cosine -/

namespace OSR.Rubi.S5_1_5

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- 5.1.5 #17: a square root taken out of the power. -/
theorem rule29_linear [CharZero 𝕜] (L : Laws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    AntiderivRecHoldsF I P "x" rule29.conditions rule29.body rule29.result rule29.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule29] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [withHoles, ite_true]
  read_rule
  generalize env "f" = f, env "g" = g, env "m" = m, env "d" = d, env "e" = e, env "p" = p, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  have hD : P.powDefined (d + e * x ^ 2) p := by tauto
  have hr := H _ _ hD hc
  have h0 := L.pow.ne_zero _ _ hD
  have hn := L.root_ne hr h0
  obtain ⟨a1, a2⟩ := L.alg.add _ p (-(2⁻¹)) hD (L.root_pow _ (-(2⁻¹)) hr h0)
  have hs := L.pow_half _ h0
  have hi : P.pow (d + e * x ^ 2) (-(2⁻¹)) = (I.root (d + e * x ^ 2) 2)⁻¹ := by
    rw [← hs]
    simpa using (L.alg.mul_int _ 2⁻¹ (-1) (L.root_pow _ 2⁻¹ hr h0)).2
  simp only [neg_mul, one_mul, mul_one, a2, hi]
  refine ⟨by tauto, ?_⟩
  generalize I.root (d + e * x ^ 2) 2 = r at *
  field_simp

theorem rule29_fractional_real : rule29.HoldsF .real := rule29_linear Laws.real root_of_not_int_real

theorem rule29_fractional_complex : rule29.HoldsF .complex := rule29_linear Laws.complex root_of_not_int_complex

/-- 5.1.5 #18: a square root taken out of the power. -/
theorem rule30_linear [CharZero 𝕜] (L : Laws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    AntiderivRecHoldsF I P "x" rule30.conditions rule30.body rule30.result rule30.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule30] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [withHoles, ite_true]
  read_rule
  generalize env "f" = f, env "g" = g, env "m" = m, env "d" = d, env "e" = e, env "p" = p, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  have hD : P.powDefined (d + e * x ^ 2) p := by tauto
  have hr := H _ _ hD hc
  have h0 := L.pow.ne_zero _ _ hD
  have hn := L.root_ne hr h0
  obtain ⟨a1, a2⟩ := L.alg.add _ p (-(2⁻¹)) hD (L.root_pow _ (-(2⁻¹)) hr h0)
  have hs := L.pow_half _ h0
  have hi : P.pow (d + e * x ^ 2) (-(2⁻¹)) = (I.root (d + e * x ^ 2) 2)⁻¹ := by
    rw [← hs]
    simpa using (L.alg.mul_int _ 2⁻¹ (-1) (L.root_pow _ 2⁻¹ hr h0)).2
  simp only [neg_mul, one_mul, mul_one, a2, hi]
  refine ⟨by tauto, ?_⟩
  generalize I.root (d + e * x ^ 2) 2 = r at *
  field_simp

theorem rule30_fractional_real : rule30.HoldsF .real := rule30_linear Laws.real root_of_not_int_real

theorem rule30_fractional_complex : rule30.HoldsF .complex := rule30_linear Laws.complex root_of_not_int_complex

/-- 5.1.5 #25: a square root taken out of the power. -/
theorem rule37_linear [CharZero 𝕜] (L : Laws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    AntiderivRecHoldsF I P "x" rule37.conditions rule37.body rule37.result rule37.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule37] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [withHoles, ite_true]
  read_rule
  generalize env "f" = f, env "g" = g, env "m" = m, env "d" = d, env "e" = e, env "p" = p, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  have hD : P.powDefined (d + e * x ^ 2) p := by tauto
  have hr := H _ _ hD hc
  have h0 := L.pow.ne_zero _ _ hD
  have hn := L.root_ne hr h0
  obtain ⟨a1, a2⟩ := L.alg.add _ p 2⁻¹ hD (L.root_pow _ 2⁻¹ hr h0)
  rw [one_mul, a2, L.pow_half _ h0]
  refine ⟨by tauto, ?_⟩
  generalize I.root (d + e * x ^ 2) 2 = r at *
  field_simp

theorem rule37_fractional_real : rule37.HoldsF .real := rule37_linear Laws.real root_of_not_int_real

theorem rule37_fractional_complex : rule37.HoldsF .complex := rule37_linear Laws.complex root_of_not_int_complex

/-- 5.1.5 #26: a square root taken out of the power. -/
theorem rule38_linear [CharZero 𝕜] (L : Laws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    AntiderivRecHoldsF I P "x" rule38.conditions rule38.body rule38.result rule38.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule38] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [withHoles, ite_true]
  read_rule
  generalize env "f" = f, env "g" = g, env "m" = m, env "d" = d, env "e" = e, env "p" = p, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  have hD : P.powDefined (d + e * x ^ 2) p := by tauto
  have hr := H _ _ hD hc
  have h0 := L.pow.ne_zero _ _ hD
  have hn := L.root_ne hr h0
  obtain ⟨a1, a2⟩ := L.alg.add _ p 2⁻¹ hD (L.root_pow _ 2⁻¹ hr h0)
  rw [one_mul, a2, L.pow_half _ h0]
  refine ⟨by tauto, ?_⟩
  generalize I.root (d + e * x ^ 2) 2 = r at *
  field_simp

theorem rule38_fractional_real : rule38.HoldsF .real := rule38_linear Laws.real root_of_not_int_real

theorem rule38_fractional_complex : rule38.HoldsF .complex := rule38_linear Laws.complex root_of_not_int_complex

noncomputable def rule35.heads : List OSR.HeadSem := []

theorem rule35_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (V : InvValues I) (R : PowersOfRoots I P) (Sc : ScaleLaws I P)
    (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule35.conditions rule35.body rule35.result rule35.integrals rule35.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule35] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, hm, dp, c0⟩ := hc
  refine ⟨fun v => I.fn .arcsin (env "c" * v), fun v => (I.root (1 - (env "c" * v) ^ 2) 2)⁻¹ * env "c",
    fun _ => 1 * (P.pow (env "c") (env "m" + 1) * I.root (env "d") 2)⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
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
  have hx : P.powDefined (env "f" + env "g" * t) (env "m") := by tauto
  obtain ⟨x1, x2, x3⟩ := R.scale L hm c0 hx (rfl : env "m" + 1 = _)
  have x4 := L.alg.ne_zero _ _ x2
  have eS : env "c" * env "f" + env "g" * (env "c" * t) = env "c" * (env "f" + env "g" * t) := by ring
  obtain ⟨d1, d2⟩ := L.root_of_pos _ dp
  have eQ : env "d" + env "e" * t ^ 2 = env "d" * (1 - (env "c" * t) ^ 2) := by linear_combination t ^ 2 * he
  have eR := Sc.root _ _ dp hr
  simp only [a1, eS, x3, eQ, eR]
  refine ⟨hd, mul_ne_zero (inv_ne_zero r0) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | exact mul_ne_zero x4 (L.root_ne d1 d2)
  | (clear hd hu
     generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") = N at *
     generalize P.pow (env "f" + env "g" * t) (env "m") = X at *
     generalize P.pow (env "c") (env "m" + 1) = K at *
     generalize I.root (1 - (env "c" * t) ^ 2) 2 = s at *
     generalize I.root (env "d") 2 = s1 at *
     field_simp)

theorem rule35_v2fractional_real : CRule.HoldsFX rule35.heads rule35 .real :=
  ⟨by simp [Supported, rule35.heads], fun E _ => rule35_subst (.realWith E) (InvCalc.realWith E) (InvValues.realWith E) (.realWith E) (.realWith E)
    openMaps_real⟩

theorem rule35_v2fractional_complex : CRule.HoldsFX rule35.heads rule35 .complex :=
  ⟨by simp [Supported, rule35.heads], fun E _ => rule35_subst (.complexWith E) (InvCalc.complexWith E) (InvValues.complexWith E) (.complexWith E) (.complexWith E)
    openMaps_complex⟩

noncomputable def rule36.heads : List OSR.HeadSem := []

theorem rule36_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (V : InvValues I) (R : PowersOfRoots I P) (Sc : ScaleLaws I P)
    (hM : OpenMaps 𝕜) :
    AntiderivSubstHoldsF I P "x" rule36.conditions rule36.body rule36.result rule36.integrals rule36.substs := by
  refine L.subst_openMap_near hM fun env hc => ?_
  simp only [rule36] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, hm, dp, c0⟩ := hc
  refine ⟨fun v => I.fn .arccos (env "c" * v), fun v => -(I.root (1 - (env "c" * v) ^ 2) 2)⁻¹ * env "c",
    fun _ => -1 * (P.pow (env "c") (env "m" + 1) * I.root (env "d") 2)⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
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
  have hx : P.powDefined (env "f" + env "g" * t) (env "m") := by tauto
  obtain ⟨x1, x2, x3⟩ := R.scale L hm c0 hx (rfl : env "m" + 1 = _)
  have x4 := L.alg.ne_zero _ _ x2
  have eS : env "c" * env "f" + env "g" * (env "c" * t) = env "c" * (env "f" + env "g" * t) := by ring
  obtain ⟨d1, d2⟩ := L.root_of_pos _ dp
  have eQ : env "d" + env "e" * t ^ 2 = env "d" * (1 - (env "c" * t) ^ 2) := by linear_combination t ^ 2 * he
  have eR := Sc.root _ _ dp hr
  simp only [a1, eS, x3, eQ, eR]
  refine ⟨hd, mul_ne_zero (neg_ne_zero.2 (inv_ne_zero r0)) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | exact mul_ne_zero x4 (L.root_ne d1 d2)
  | (clear hd hu
     generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") = N at *
     generalize P.pow (env "f" + env "g" * t) (env "m") = X at *
     generalize P.pow (env "c") (env "m" + 1) = K at *
     generalize I.root (1 - (env "c" * t) ^ 2) 2 = s at *
     generalize I.root (env "d") 2 = s1 at *
     field_simp)

theorem rule36_v2fractional_real : CRule.HoldsFX rule36.heads rule36 .real :=
  ⟨by simp [Supported, rule36.heads], fun E _ => rule36_subst (.realWith E) (InvCalc.realWith E) (InvValues.realWith E) (.realWith E) (.realWith E)
    openMaps_real⟩

theorem rule36_v2fractional_complex : CRule.HoldsFX rule36.heads rule36 .complex :=
  ⟨by simp [Supported, rule36.heads], fun E _ => rule36_subst (.complexWith E) (InvCalc.complexWith E) (InvValues.complexWith E) (.complexWith E) (.complexWith E)
    openMaps_complex⟩

end

end OSR.Rubi.S5_1_5
