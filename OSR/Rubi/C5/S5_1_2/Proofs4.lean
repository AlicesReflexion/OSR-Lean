module

public import OSR.HeadSemantics
public import OSR.Rubi.C5.S5_1_2.Stated2
public import OSR.Toolkit.InverseSecantSubstitution
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.SubstitutionByParts

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.2: `xᵐ (a + b arcsin(c x))ⁿ`, by parts and with `y = a + b arcsin(c x)` -/

namespace OSR.Rubi.S5_1_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The term outside the integral, with `s = 1` for the inverse sine and `s = -1` for the inverse cosine. -/
theorem hasDerivAt_parts [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) {W : 𝕜 → 𝕜} {a b c m n s t : 𝕜}
    (b0 : b ≠ 0) (c0 : c ≠ 0) (n1 : n + 1 ≠ 0) (hs : s * s = 1)
    (hW : HasDerivAt W (s * c * (I.root (1 - (c * t) ^ 2) 2)⁻¹) t) (z0 : 1 - (c * t) ^ 2 ≠ 0)
    (hr : I.rootDefined (1 - (c * t) ^ 2) 2) (hm : P.powDefined t m) (hn : P.powDefined (a + b * W t) n) :
    HasDerivAt (fun v => s * (P.pow v m * I.root (1 + -1 * c ^ 2 * v ^ 2) 2 * P.pow (a + b * W v) (n + 1) *
      (b * c * (n + 1))⁻¹))
      (P.pow t m * P.pow (a + b * W t) n + s * (P.pow t (m + -1) * P.pow (a + b * W t) (n + 1) *
        (m - (m + 1) * (c * t) ^ 2) * (I.root (1 - (c * t) ^ 2) 2)⁻¹ * (b * c * (n + 1))⁻¹)) t := by
  have K := L.pow
  have e1 : 1 - (c * t) ^ 2 = 1 + -1 * c ^ 2 * t ^ 2 := by ring
  have r2 := ic.root_sq _ hr
  have r0 := ic.root_ne hr z0
  have t0 := K.ne_zero _ _ hm
  have y0 := K.ne_zero _ _ hn
  rw [e1] at z0 hr r0 r2 hW ⊢
  have hn' : P.powDefined (a + b * W t) (n + 1) := K.defined_of_eq 1 hn (by push_cast; ring)
  have d1 := L.deriv_pow (hasDerivAt_id' t) (.inr hm)
  have d2 := (ic.root _ hr z0).comp t (((hasDerivAt_pow 2 t).const_mul (-1 * c ^ 2)).const_add 1)
  have d3 := L.deriv_pow ((hW.const_mul b).const_add a) (.inr hn')
  have p1 : P.pow t m = P.pow t (m + -1) * t := by
    have := K.pow_eq (p := m + -1) (q := m) 1 t0 (by push_cast; ring)
    simpa using this
  have p2 : P.pow (a + b * W t) (n + 1) = P.pow (a + b * W t) n * (a + b * W t) := by
    have := K.pow_eq (p := n) (q := n + 1) 1 y0 (by push_cast; ring)
    simpa using this
  refine ((((d1.fun_mul d2).fun_mul d3).mul_const (b * c * (n + 1))⁻¹).const_mul s).congr_deriv ?_
  simp only [Function.comp, add_neg_cancel_right, Nat.cast_ofNat, Nat.add_one_sub_one, _root_.pow_one, p1, p2]
  clear hW d1 d2 d3
  generalize I.root (1 + -1 * c ^ 2 * t ^ 2) 2 = r at *
  generalize P.pow t (m + -1) = X
  generalize P.pow (a + b * W t) n = Y
  generalize a + b * W t = y at *
  field_simp
  linear_combination s * X * Y * m * y * r2 + X * Y * r * t * c * b * (n + 1) * hs

theorem rule9_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (V : InvValues I) :
    AntiderivSubstHoldsF I P "x" rule9.conditions rule9.body rule9.result rule9.integrals rule9.substs := by
  refine L.subst_near_add fun env hc t hF => ?_
  simp only [rule9, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨⟨k, hk⟩, n1, b0, c0⟩ := hc
  have n1' : env "n" + 1 ≠ 0 := fun h => n1 (by linear_combination h)
  have K := L.pow
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have z0 := ic.arcsin_ne _ _ t (hF.mono fun v hv => hv.2.1) hu c0
  have hF0 := hF.self_of_nhds
  obtain ⟨hm, hA, hn⟩ := hF0
  have hr := ic.arcsin_root _ hA
  have r0 := ic.root_ne hr z0
  have t0 := K.ne_zero _ _ hm
  have hW : HasDerivAt (fun v => I.fn .arcsin (env "c" * v))
      (1 * env "c" * (I.root (1 - (env "c" * t) ^ 2) 2)⁻¹) t :=
    ((ic.arcsin _ hA z0).comp t hu).congr_deriv (by ring)
  have eS : I.sin (-1 * env "a" * (env "b")⁻¹ + (env "a" + env "b" * I.fn .arcsin (env "c" * t)) * (env "b")⁻¹) =
      env "c" * t := by
    rw [show -1 * env "a" * (env "b")⁻¹ + (env "a" + env "b" * I.fn .arcsin (env "c" * t)) * (env "b")⁻¹ =
      I.fn .arcsin (env "c" * t) by field_simp; ring]
    exact V.sin_arcsin _ hA
  have hc1 : P.powDefined (env "c") (env "m" + 1) := by
    have := K.int_defined (env "c") (k + 1) c0
    rwa [show ((k + 1 : ℤ) : 𝕜) = env "m" + 1 by rw [hk]; push_cast; ring] at this
  have ec : P.pow (env "c") (env "m" + 1) = env "c" ^ (k + 1) := by
    rw [← K.pow_int, hk]
    push_cast
    rfl
  have eM : ∀ u, P.pow u (env "m" + -1 * 1) = u ^ (k - 1) := fun u => by
    rw [← K.pow_int, hk]
    congr 1
    push_cast
    ring
  have c1 := zpow_ne_zero (k + 1) c0
  have n2 : ∀ v, P.powDefined v (env "n") → P.powDefined v (env "n" + 1) := fun v h =>
    K.defined_of_eq 1 h (by push_cast; ring)
  refine ⟨_, _, _, _, -1 * 1 * (env "b" ^ 2 * P.pow (env "c") (env "m" + 1) * (env "n" + 1))⁻¹,
    (hW.const_mul (env "b")).const_add (env "a"), hasDerivAt_parts L ic b0 c0 n1' (by ring) hW z0 hr hm hn,
    hF.mono fun v hv => hv.2.1, fun v => rfl, ?_, ?_, hF.mono fun v hv Φ => ⟨?_, by ring⟩⟩
  · have hS : HasDerivAt (fun w => I.sin (-1 * env "a" * (env "b")⁻¹ + w * (env "b")⁻¹)) _
        (env "a" + env "b" * I.fn .arcsin (env "c" * t)) :=
      (L.fn.sin _).comp _ (((hasDerivAt_id' _).mul_const (env "b")⁻¹).const_add _)
    have h1 := hS.continuousAt.eventually_ne (y := 0) (by beta_reduce; rw [eS]; exact mul_ne_zero c0 t0)
    filter_upwards [h1, K.defined_nhds _ _ (n2 _ hn)] with w h2 h3
    refine ⟨h3, ⟨⟨b0, b0⟩, ?_⟩, b0, b0⟩
    have := K.int_defined _ (k - 1) h2
    rwa [show ((k - 1 : ℤ) : 𝕜) = env "m" + -1 * 1 by rw [hk]; push_cast; ring] at this
  · beta_reduce
    rw [eS, eM, ec, show P.pow t (env "m" + -1) = t ^ (k - 1) by rw [← eM, mul_one], mul_zpow,
      show env "c" ^ (k + 1) = env "c" ^ (k - 1) * env "c" ^ 2 by
        rw [← zpow_natCast, ← zpow_add₀ c0]; congr 1; push_cast; ring]
    have c2 := zpow_ne_zero (k - 1) c0
    clear hW
    generalize I.root (1 - (env "c" * t) ^ 2) 2 = r at *
    generalize env "c" ^ (k - 1) = C at *
    field_simp
    ring
  · obtain ⟨h1, h2, h3⟩ := hv
    have h4 := ic.arcsin_root _ h2
    rw [show 1 - (env "c" * v) ^ 2 = 1 + -1 * env "c" ^ 2 * v ^ 2 by ring] at h4
    exact ⟨⟨⟨⟨h1, h4⟩, h2, n2 _ h3⟩, mul_ne_zero (mul_ne_zero b0 c0) n1'⟩, hc1,
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 b0) (by rwa [ec])) n1'⟩

theorem rule9_v2fractional_real : CRule.HoldsFX rule9.heads rule9 .real :=
  ⟨by simp [Supported, rule9.heads], fun E _ => rule9_subst (.realWith E) (InvCalc.realWith E) (InvValues.realWith E)⟩

theorem rule9_v2fractional_complex : CRule.HoldsFX rule9.heads rule9 .complex :=
  ⟨by simp [Supported, rule9.heads], fun E _ =>
    rule9_subst (.complexWith E) (InvCalc.complexWith E) (InvValues.complexWith E)⟩

theorem rule10_subst [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) (V : InvValues I) :
    AntiderivSubstHoldsF I P "x" rule10.conditions rule10.body rule10.result rule10.integrals rule10.substs := by
  refine L.subst_near_add fun env hc t hF => ?_
  simp only [rule10, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨⟨k, hk⟩, n1, b0, c0⟩ := hc
  have n1' : env "n" + 1 ≠ 0 := fun h => n1 (by linear_combination h)
  have K := L.pow
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have z0 := ic.arcsin_ne _ _ t (hF.mono fun v hv => ((ic.arccos_iff _).1 hv.2.1)) hu c0
  have hF0 := hF.self_of_nhds
  obtain ⟨hm, hA, hn⟩ := hF0
  have hr := ic.arcsin_root _ ((ic.arccos_iff _).1 hA)
  have r0 := ic.root_ne hr z0
  have t0 := K.ne_zero _ _ hm
  have hW : HasDerivAt (fun v => I.fn .arccos (env "c" * v))
      ((-1) * env "c" * (I.root (1 - (env "c" * t) ^ 2) 2)⁻¹) t :=
    ((ic.arccos _ ((ic.arccos_iff _).1 hA) z0).comp t hu).congr_deriv (by ring)
  have eS : I.cos (-1 * env "a" * (env "b")⁻¹ + (env "a" + env "b" * I.fn .arccos (env "c" * t)) * (env "b")⁻¹) =
      env "c" * t := by
    rw [show -1 * env "a" * (env "b")⁻¹ + (env "a" + env "b" * I.fn .arccos (env "c" * t)) * (env "b")⁻¹ =
      I.fn .arccos (env "c" * t) by field_simp; ring]
    exact V.cos_arccos _ hA
  have hc1 : P.powDefined (env "c") (env "m" + 1) := by
    have := K.int_defined (env "c") (k + 1) c0
    rwa [show ((k + 1 : ℤ) : 𝕜) = env "m" + 1 by rw [hk]; push_cast; ring] at this
  have ec : P.pow (env "c") (env "m" + 1) = env "c" ^ (k + 1) := by
    rw [← K.pow_int, hk]
    push_cast
    rfl
  have eM : ∀ u, P.pow u (env "m" + -1 * 1) = u ^ (k - 1) := fun u => by
    rw [← K.pow_int, hk]
    congr 1
    push_cast
    ring
  have c1 := zpow_ne_zero (k + 1) c0
  have n2 : ∀ v, P.powDefined v (env "n") → P.powDefined v (env "n" + 1) := fun v h =>
    K.defined_of_eq 1 h (by push_cast; ring)
  refine ⟨_, _, _, _, -1 * 1 * (env "b" ^ 2 * P.pow (env "c") (env "m" + 1) * (env "n" + 1))⁻¹,
    (hW.const_mul (env "b")).const_add (env "a"), hasDerivAt_parts L ic b0 c0 n1' (by ring) hW z0 hr hm hn,
    hF.mono fun v hv => hv.2.1, fun v => rfl, ?_, ?_, hF.mono fun v hv Φ => ⟨?_, by ring⟩⟩
  · have hS : HasDerivAt (fun w => I.cos (-1 * env "a" * (env "b")⁻¹ + w * (env "b")⁻¹)) _
        (env "a" + env "b" * I.fn .arccos (env "c" * t)) :=
      (L.fn.cos _).comp _ (((hasDerivAt_id' _).mul_const (env "b")⁻¹).const_add _)
    have h1 := hS.continuousAt.eventually_ne (y := 0) (by beta_reduce; rw [eS]; exact mul_ne_zero c0 t0)
    filter_upwards [h1, K.defined_nhds _ _ (n2 _ hn)] with w h2 h3
    refine ⟨h3, ⟨⟨b0, b0⟩, ?_⟩, b0, b0⟩
    have := K.int_defined _ (k - 1) h2
    rwa [show ((k - 1 : ℤ) : 𝕜) = env "m" + -1 * 1 by rw [hk]; push_cast; ring] at this
  · beta_reduce
    rw [eS, eM, ec, show P.pow t (env "m" + -1) = t ^ (k - 1) by rw [← eM, mul_one], mul_zpow,
      show env "c" ^ (k + 1) = env "c" ^ (k - 1) * env "c" ^ 2 by
        rw [← zpow_natCast, ← zpow_add₀ c0]; congr 1; push_cast; ring]
    have c2 := zpow_ne_zero (k - 1) c0
    clear hW
    generalize I.root (1 - (env "c" * t) ^ 2) 2 = r at *
    generalize env "c" ^ (k - 1) = C at *
    field_simp
    ring
  · obtain ⟨h1, h2, h3⟩ := hv
    have h4 := ic.arcsin_root _ ((ic.arccos_iff _).1 h2)
    rw [show 1 - (env "c" * v) ^ 2 = 1 + -1 * env "c" ^ 2 * v ^ 2 by ring] at h4
    exact ⟨⟨⟨⟨h1, h4⟩, h2, n2 _ h3⟩, mul_ne_zero (mul_ne_zero b0 c0) n1'⟩, hc1,
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 b0) (by rwa [ec])) n1'⟩

theorem rule10_v2fractional_real : CRule.HoldsFX rule10.heads rule10 .real :=
  ⟨by simp [Supported, rule10.heads], fun E _ => rule10_subst (.realWith E) (InvCalc.realWith E) (InvValues.realWith E)⟩

theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex :=
  ⟨by simp [Supported, rule10.heads], fun E _ =>
    rule10_subst (.complexWith E) (InvCalc.complexWith E) (InvValues.complexWith E)⟩

end OSR.Rubi.S5_1_2
