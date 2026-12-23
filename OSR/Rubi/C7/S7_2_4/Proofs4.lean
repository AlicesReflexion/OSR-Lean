module

public import OSR.Rubi.C7.S7_2_4.Stated3
public import OSR.Toolkit.BranchCuts
public import OSR.Toolkit.Hypergeometric3F2Calc
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.4: the rules with `₃F₂` (core v2 layout, docs/core-v2.md)

The argument `c² x²` of the hypergeometric functions is on their cut `[1, ∞)` where `c x` is a
real number above 1. The integrand has a value there, so over ℂ these points are left out. Over ℝ
`arccosh (c x)` needs `c x ≥ 1`, and there `√(1 - c² x²)` in the results has no value. -/

namespace OSR.Rubi.S7_2_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {T : 𝕜 → 𝕜 → 𝕜} {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

/-- RUBI 7.2.4 #34 where `1 - c² x²` is off the cut of the square root. -/
theorem rule41_near (L : Laws I P) (ic : InvCalc I) (chc : CoshCalc I) (H : Hyp3F2Calc I P T F Off)
    {env : String → 𝕜} {t : 𝕜} (hc : ∀ c ∈ rule41.conditions, CondF I P env c)
    (hF : ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule41.body)
    (hz : ∀ᶠ v in 𝓝 t, I.rootDefined (1 + -(env "c" ^ 2 * v ^ 2)) 2 ∧
      1 + -(env "c" ^ 2 * v ^ 2) ≠ 0) :
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule41.result) ∧
      HasDerivAt (fun v => evalF I P (Function.update env "x" v) rule41.result)
        (evalF I P (Function.update env "x" t) rule41.body) t := by
  have K := L.pow
  simp [rule41, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom, H.head3, K.pow_two,
    K.pow_neg_one, I.toInt?_eq] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m at *
  obtain ⟨he, hm, hf, -, -, hd, -⟩ := hc
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  have hr := chc.mul_near ic h2
  replace hz := eventually_and.1 hz
  have m1 : m + 1 ≠ 0 := fun h => hm (-1) (by push_cast; linear_combination h)
  have m2 : m + 2 ≠ 0 := fun h => hm (-2) (by push_cast; linear_combination h)
  have p1 : ∀ᶠ v in 𝓝 t, P.powDefined (f * v) (m + 1) :=
    h1.mono fun v h => by simpa using K.shift_defined _ _ 1 h
  have p2 : ∀ᶠ v in 𝓝 t, P.powDefined (f * v) (m + 2) :=
    h1.mono fun v h => by simpa using K.shift_defined _ _ 2 h
  have hD := (hz.1.and hz.2).mono fun v h => H.domains hm
    (H.toCutCalc.of_root L (z := c ^ 2 * v ^ 2) (by rw [sub_eq_add_neg]; exact h.1)
      (by rw [sub_eq_add_neg]; exact h.2))
  refine ⟨⟨⟨⟨⟨⟨p1, .inl ⟨hf, m1⟩⟩, hz.1, h3, h4⟩, h2⟩, hD.mono fun v h => h.1⟩,
    ⟨⟨p2, .inl ⟨⟨hf, m1⟩, m2⟩⟩, ⟨hr.1.mono fun v h => h.2, hr.1.mono fun v h => h.1⟩, h3, h4⟩,
    hD.mono fun v h => h.2⟩, ?_⟩
  have hq : ∀ a b : 𝕜, HasDerivAt (fun v => a + b * v ^ 2) (b * (2 * t)) t := fun a b =>
    (((hasDerivAt_pow 2 t).const_mul b).const_add a).congr_deriv (by norm_num)
  have hu := hq 1 (-c ^ 2)
  have hm1 : ∀ a : 𝕜, HasDerivAt (fun v => a + c * v) (c * 1) t := fun a =>
    ((hasDerivAt_id' t).const_mul c).const_add a
  obtain ⟨r2, r1⟩ := hr.1.self_of_nhds
  obtain ⟨n2', n1'⟩ := hr.2.self_of_nhds
  have c1 := ((ic.root _ r1 (ic.radicand_ne r1 n1')).comp t (hm1 1)).continuousAt
  have c2 := ((ic.root _ r2 (ic.radicand_ne r2 n2')).comp t (hm1 (-1))).continuousAt
  have c3 := ((ic.root _ hz.1.self_of_nhds hz.2.self_of_nhds).comp t
    (hu.congr_of_eventuallyEq (f₁ := fun v => 1 + -(c ^ 2 * v ^ 2))
      (.of_forall fun v => by ring))).continuousAt
  have hR := root_ratio ic (u := fun v => 1 + -(c ^ 2 * v ^ 2)) (w := fun v => d + e * v ^ 2)
    (hu.congr_of_eventuallyEq (.of_forall fun v => by ring)) (hq d e) hz.1 h3
    (fun v => by linear_combination v ^ 2 * he) hd hz.2.self_of_nhds
  have hw : ∀ v, d + e * v ^ 2 = d * (1 + -(c ^ 2 * v ^ 2)) := fun v => by
    linear_combination v ^ 2 * he
  have hS : ∀ᶠ v in 𝓝 t, I.root (1 + c * v) 2 * I.root (-1 + c * v) 2 * (I.root (d + e * v ^ 2) 2)⁻¹ =
      I.root (1 + c * t) 2 * I.root (-1 + c * t) 2 * (I.root (d + e * t ^ 2) 2)⁻¹ := by
    have hw0 : d + e * t ^ 2 ≠ 0 := by rw [hw]; exact mul_ne_zero hd hz.2.self_of_nhds
    have c4 : ContinuousAt (fun v => I.root (d + e * v ^ 2) 2) t := by
      have h := ((ic.root _ h3.self_of_nhds hw0).comp t (hq d e)).continuousAt
      exact h
    refine eventually_eq_of_sq (C := -d⁻¹) (g := fun v =>
      I.root (1 + c * v) 2 * I.root (-1 + c * v) 2 * (I.root (d + e * v ^ 2) 2)⁻¹)
      ((c1.mul c2).mul (c4.inv₀ (ic.root_ne h3.self_of_nhds hw0))) ?_ (neg_ne_zero.2 (inv_ne_zero hd))
    filter_upwards [hr.1, h3, hz.2] with v g1 g2 g3
    rw [mul_pow, mul_pow, inv_pow, ic.root_sq _ g1.1, ic.root_sq _ g1.2, ic.root_sq _ g2, hw]
    field_simp
    ring
  have s0 := ic.root_ne hz.1.self_of_nhds hz.2.self_of_nhds
  have s1 := ic.root_sq _ hz.1.self_of_nhds
  have s2 := ic.root_sq _ r1
  have s3 := ic.root_sq _ r2
  have s4 : I.root (1 + c * t) 2 ^ 2 * I.root (-1 + c * t) 2 ^ 2 =
      -I.root (1 + -(c ^ 2 * t ^ 2)) 2 ^ 2 := by rw [s1, s2, s3]; ring
  have s5 : I.root (1 + c * t) 2 * I.root (-1 + c * t) 2 =
      -(I.root (1 + -(c ^ 2 * t ^ 2)) 2 * (I.root (1 + -(c ^ 2 * t ^ 2)) 2 *
        ((I.root (-1 + c * t) 2)⁻¹ * (I.root (1 + c * t) 2)⁻¹))) := by
    field_simp
    linear_combination s4
  have hA := (((chc.arccosh _ h2.self_of_nhds (ic.radicand_ne r2 n2')).comp t
    ((hasDerivAt_id' t).const_mul c)).const_mul b).const_add a
  have h := H.normal_form L (A := fun v => a + b * I.fn .arccosh (c * v))
    (B := b * c * (I.root (1 + -(c ^ 2 * t ^ 2)) 2 *
      ((I.root (-1 + c * t) 2)⁻¹ * (I.root (1 + c * t) 2)⁻¹))) (k := c ^ 2)
    (R := fun v => I.root (1 + -(c ^ 2 * v ^ 2)) 2 * (I.root (d + e * v ^ 2) 2)⁻¹)
    (Q := fun v => b * c * (I.root (1 + c * v) 2 * I.root (-1 + c * v) 2 * (I.root (d + e * v ^ 2) 2)⁻¹))
    hf hm h1.self_of_nhds hz.1.self_of_nhds hz.2.self_of_nhds
    (hA.congr_deriv (by field_simp)) hR (hS.mono fun v h => congrArg (b * c * ·) h)
    (by linear_combination b * c * ((I.root (d + e * t ^ 2) 2)⁻¹) * s5)
  refine (h.congr_of_eventuallyEq (.of_forall fun v => by ring)).congr_deriv ?_
  rw [mul_right_comm (I.root _ 2), mul_inv_cancel₀ s0, one_mul]

theorem rule41_v2fractional_complex : CRule.HoldsFX rule41.heads rule41 .complex :=
  ⟨by simp [Supported, rule41.heads, Heads.hypergeometricPFQ, Heads.hypergeometric2F1], fun E hE =>
    ⟨cutThin_of_varies fun env hcs t _ e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerCalc.complexWith E
      refine ⟨.of_forall fun v => by simp [rule41, DefinedF, evalF], ?_⟩
      refine (((Varies.sq t).const_mul (c := -env "c" ^ 2) (neg_ne_zero.2 (pow_ne_zero 2
        (ne_of_condF hcs "c" (by simp [rule41]))))).const_add 1).congr fun v => ?_
      simp [rule41, evalF, K.pow_two],
    show AntiderivHoldsUnderF _ _ "x" rule41.conditions (cutAway rule41.body rule41.offCutComplex)
      rule41.result from antiderivHoldsUnderF_cutAway half_complex fun env hcs t hF => by
        have K := PowerCalc.complexWith E
        refine rule41_near (Laws.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)
          (.complex (by simp [rule41.heads]) (by simp [rule41.heads]) hE) hcs
          (hF.mono fun v hv => hv.1) (hF.mono fun v hv => ?_)
        have h1 := (hv.2 _ (List.mem_singleton.2 rfl)).2
        simp [rule41, evalF, K.pow_two] at h1
        exact ⟨⟨(intValue?_eq _ _).2 (by norm_num), .inl h1⟩, Complex.slitPlane_ne_zero h1⟩⟩⟩

/-- RUBI 7.2.4 #35 where `1 - c² x²` is off the cut of the square root. -/
theorem rule42_near (L : Laws I P) (ic : InvCalc I) (chc : CoshCalc I) (H : Hyp3F2Calc I P T F Off)
    {env : String → 𝕜} {t : 𝕜} (hc : ∀ c ∈ rule42.conditions, CondF I P env c)
    (hF : ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule42.body)
    (hz : ∀ᶠ v in 𝓝 t, I.rootDefined (1 + -(env "c" ^ 2 * v ^ 2)) 2 ∧
      1 + -(env "c" ^ 2 * v ^ 2) ≠ 0) :
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule42.result) ∧
      HasDerivAt (fun v => evalF I P (Function.update env "x" v) rule42.result)
        (evalF I P (Function.update env "x" t) rule42.body) t := by
  have K := L.pow
  simp [rule42, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom, H.head3, K.pow_two,
    K.pow_neg_one, I.toInt?_eq] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "e1" = e1, env "d2" = d2,
    env "e2" = e2, env "f" = f,
    env "m" = m at *
  obtain ⟨he1, he2, hm, hf, -, -, hd1, -, hd2, -⟩ := hc
  obtain ⟨⟨h1, h2⟩, ⟨h3, h5⟩, h4⟩ := hF
  have hr := chc.mul_near ic h2
  replace hz := eventually_and.1 hz
  have m1 : m + 1 ≠ 0 := fun h => hm (-1) (by push_cast; linear_combination h)
  have m2 : m + 2 ≠ 0 := fun h => hm (-2) (by push_cast; linear_combination h)
  have p1 : ∀ᶠ v in 𝓝 t, P.powDefined (f * v) (m + 1) :=
    h1.mono fun v h => by simpa using K.shift_defined _ _ 1 h
  have p2 : ∀ᶠ v in 𝓝 t, P.powDefined (f * v) (m + 2) :=
    h1.mono fun v h => by simpa using K.shift_defined _ _ 2 h
  have hD := (hz.1.and hz.2).mono fun v h => H.domains hm
    (H.toCutCalc.of_root L (z := c ^ 2 * v ^ 2) (by rw [sub_eq_add_neg]; exact h.1)
      (by rw [sub_eq_add_neg]; exact h.2))
  have hp := h4.mono fun v h => mul_ne_zero_iff.1
    (K.ne_of_closed_neg_one (h.imp (fun h => mul_ne_zero h.1 h.2) id))
  refine ⟨⟨⟨⟨⟨⟨p1, .inl ⟨hf, m1⟩⟩, hz.1, ⟨h3, h5⟩, h4⟩, h2⟩, hD.mono fun v h => h.1⟩,
    ⟨⟨⟨p2, .inl ⟨⟨hf, m1⟩, m2⟩⟩, hr.1.mono fun v h => h.2, h3, hp.mono fun v h => .inl h.1⟩,
      hr.1.mono fun v h => h.1, h5, hp.mono fun v h => .inl h.2⟩, hD.mono fun v h => h.2⟩, ?_⟩
  have hq : ∀ a b : 𝕜, HasDerivAt (fun v => a + b * v ^ 2) (b * (2 * t)) t := fun a b =>
    (((hasDerivAt_pow 2 t).const_mul b).const_add a).congr_deriv (by norm_num)
  have hu := hq 1 (-c ^ 2)
  have hm1 : ∀ a : 𝕜, HasDerivAt (fun v => a + c * v) (c * 1) t := fun a =>
    ((hasDerivAt_id' t).const_mul c).const_add a
  obtain ⟨r2, r1⟩ := hr.1.self_of_nhds
  obtain ⟨n2', n1'⟩ := hr.2.self_of_nhds
  have c1 := ((ic.root _ r1 (ic.radicand_ne r1 n1')).comp t (hm1 1)).continuousAt
  have c2 := ((ic.root _ r2 (ic.radicand_ne r2 n2')).comp t (hm1 (-1))).continuousAt
  have c3 := ((ic.root _ hz.1.self_of_nhds hz.2.self_of_nhds).comp t
    (hu.congr_of_eventuallyEq (f₁ := fun v => 1 + -(c ^ 2 * v ^ 2))
      (.of_forall fun v => by ring))).continuousAt
  have hl : ∀ a b : 𝕜, HasDerivAt (fun v => a + b * v) b t := fun a b =>
    (((hasDerivAt_id' t).const_mul b).const_add a).congr_deriv (by ring)
  have hw1 : ∀ v, d1 + e1 * v = d1 * (1 + c * v) := fun v => by linear_combination v * he1
  have hw2 : ∀ v, d2 + e2 * v = -d2 * (-1 + c * v) := fun v => by linear_combination v * he2
  have k1 : 1 + c * t ≠ 0 := ic.radicand_ne hr.1.self_of_nhds.2 hr.2.self_of_nhds.2
  have k2 : -1 + c * t ≠ 0 := ic.radicand_ne hr.1.self_of_nhds.1 hr.2.self_of_nhds.1
  have hS1 := root_ratio ic (u := fun v => 1 + c * v) (w := fun v => d1 + e1 * v) (hl _ _) (hl _ _)
    (hr.1.mono fun v h => h.2) h3 hw1 hd1 k1
  have hS2 := root_ratio ic (u := fun v => -1 + c * v) (w := fun v => d2 + e2 * v) (hl _ _) (hl _ _)
    (hr.1.mono fun v h => h.1) h5 hw2 (neg_ne_zero.2 hd2) k2
  have hS := (hS1.and hS2).mono fun v h => congrArg₂ (· * ·) h.1 h.2
  have n1 : d1 + e1 * t ≠ 0 := by rw [hw1]; exact mul_ne_zero hd1 k1
  have n2 : d2 + e2 * t ≠ 0 := by rw [hw2]; exact mul_ne_zero (neg_ne_zero.2 hd2) k2
  have hR : ∀ᶠ v in 𝓝 t, I.root (1 + -(c ^ 2 * v ^ 2)) 2 *
      ((I.root (d2 + e2 * v) 2)⁻¹ * (I.root (d1 + e1 * v) 2)⁻¹) =
      I.root (1 + -(c ^ 2 * t ^ 2)) 2 *
      ((I.root (d2 + e2 * t) 2)⁻¹ * (I.root (d1 + e1 * t) 2)⁻¹) := by
    have c4 : ContinuousAt (fun v => I.root (d1 + e1 * v) 2) t := by
      have h := ((ic.root _ h3.self_of_nhds n1).comp t (hl d1 e1)).continuousAt
      exact h
    have c5 : ContinuousAt (fun v => I.root (d2 + e2 * v) 2) t := by
      have h := ((ic.root _ h5.self_of_nhds n2).comp t (hl d2 e2)).continuousAt
      exact h
    refine eventually_eq_of_sq (C := (d1 * d2)⁻¹) (g := fun v => I.root (1 + -(c ^ 2 * v ^ 2)) 2 *
        ((I.root (d2 + e2 * v) 2)⁻¹ * (I.root (d1 + e1 * v) 2)⁻¹))
      (c3.mul ((c5.inv₀ (ic.root_ne h5.self_of_nhds n2)).mul
        (c4.inv₀ (ic.root_ne h3.self_of_nhds n1)))) ?_
      (inv_ne_zero (mul_ne_zero hd1 hd2))
    filter_upwards [hz.1, h3, h5, hz.2] with v g1 g2 g3 g4
    have g5 : 1 + -(c ^ 2 * v ^ 2) = -((1 + c * v) * (-1 + c * v)) := by ring
    have g6 : (1 + c * v) * (-1 + c * v) ≠ 0 := fun h => g4 (by rw [g5, h, neg_zero])
    have g7 := left_ne_zero_of_mul g6
    have g8 := right_ne_zero_of_mul g6
    rw [mul_pow, mul_pow, inv_pow, inv_pow, ic.root_sq _ g1, ic.root_sq _ g2, ic.root_sq _ g3, hw1,
      hw2, g5]
    field_simp
  have s0 := ic.root_ne hz.1.self_of_nhds hz.2.self_of_nhds
  have s1 := ic.root_sq _ hz.1.self_of_nhds
  have s2 := ic.root_sq _ r1
  have s3 := ic.root_sq _ r2
  have s4 : I.root (1 + c * t) 2 ^ 2 * I.root (-1 + c * t) 2 ^ 2 =
      -I.root (1 + -(c ^ 2 * t ^ 2)) 2 ^ 2 := by rw [s1, s2, s3]; ring
  have s5 : I.root (1 + c * t) 2 * I.root (-1 + c * t) 2 =
      -(I.root (1 + -(c ^ 2 * t ^ 2)) 2 * (I.root (1 + -(c ^ 2 * t ^ 2)) 2 *
        ((I.root (-1 + c * t) 2)⁻¹ * (I.root (1 + c * t) 2)⁻¹))) := by
    field_simp
    linear_combination s4
  have hA := (((chc.arccosh _ h2.self_of_nhds (ic.radicand_ne r2 n2')).comp t
    ((hasDerivAt_id' t).const_mul c)).const_mul b).const_add a
  have h := H.normal_form L (A := fun v => a + b * I.fn .arccosh (c * v))
    (B := b * c * (I.root (1 + -(c ^ 2 * t ^ 2)) 2 *
      ((I.root (-1 + c * t) 2)⁻¹ * (I.root (1 + c * t) 2)⁻¹))) (k := c ^ 2)
    (R := fun v => I.root (1 + -(c ^ 2 * v ^ 2)) 2 * ((I.root (d2 + e2 * v) 2)⁻¹ * (I.root (d1 + e1 * v) 2)⁻¹))
    (Q := fun v => b * c * (I.root (1 + c * v) 2 * (I.root (d1 + e1 * v) 2)⁻¹ * (I.root (-1 + c * v) 2 * (I.root (d2 + e2 * v) 2)⁻¹)))
    hf hm h1.self_of_nhds hz.1.self_of_nhds hz.2.self_of_nhds
    (hA.congr_deriv (by field_simp)) hR (hS.mono fun v h => congrArg (b * c * ·) h)
    (by linear_combination b * c * ((I.root (d2 + e2 * t) 2)⁻¹ * (I.root (d1 + e1 * t) 2)⁻¹) * s5)
  refine (h.congr_of_eventuallyEq (.of_forall fun v => by ring)).congr_deriv ?_
  rw [mul_right_comm (I.root _ 2), mul_inv_cancel₀ s0, one_mul]

theorem rule42_v2fractional_complex : CRule.HoldsFX rule42.heads rule42 .complex :=
  ⟨by simp [Supported, rule42.heads, Heads.hypergeometricPFQ, Heads.hypergeometric2F1], fun E hE =>
    ⟨cutThin_of_varies fun env hcs t _ e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerCalc.complexWith E
      refine ⟨.of_forall fun v => by simp [rule42, DefinedF, evalF], ?_⟩
      refine (((Varies.sq t).const_mul (c := -env "c" ^ 2) (neg_ne_zero.2 (pow_ne_zero 2
        (ne_of_condF hcs "c" (by simp [rule42]))))).const_add 1).congr fun v => ?_
      simp [rule42, evalF, K.pow_two],
    show AntiderivHoldsUnderF _ _ "x" rule42.conditions (cutAway rule42.body rule42.offCutComplex)
      rule42.result from antiderivHoldsUnderF_cutAway half_complex fun env hcs t hF => by
        have K := PowerCalc.complexWith E
        refine rule42_near (Laws.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E)
          (.complex (by simp [rule42.heads]) (by simp [rule42.heads]) hE) hcs
          (hF.mono fun v hv => hv.1) (hF.mono fun v hv => ?_)
        have h1 := (hv.2 _ (List.mem_singleton.2 rfl)).2
        simp [rule42, evalF, K.pow_two] at h1
        exact ⟨⟨(intValue?_eq _ _).2 (by norm_num), .inl h1⟩, Complex.slitPlane_ne_zero h1⟩⟩⟩

end OSR.Rubi.S7_2_4
