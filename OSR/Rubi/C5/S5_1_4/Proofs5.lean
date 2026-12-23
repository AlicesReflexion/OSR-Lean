module

public import OSR.Rubi.C5.S5_1_4.Stated3
public import OSR.Toolkit.Hypergeometric3F2Calc
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.4: the rules with `₃F₂` (core v2 layout, docs/core-v2.md)

Where the inverse function has a derivative, `1 - z` for the argument `z` of the hypergeometric
functions is the radicand of a square root that is not 0, so `z` is off their cut `[1, ∞)`. -/

namespace OSR.Rubi.S5_1_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {T : 𝕜 → 𝕜 → 𝕜} {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

/-- RUBI 5.1.4 #37. -/
theorem rule43_holdsF (L : Laws I P) (ic : InvCalc I) (H : Hyp3F2Calc I P T F Off) :
    AntiderivHoldsUnderF I P "x" rule43.conditions rule43.body rule43.result := by
  intro env hc t hF
  have K := L.pow
  simp [rule43, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom, H.head3, K.pow_two,
    K.pow_neg_one, I.toInt?_eq] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m at *
  obtain ⟨he, hm, hf, -, -, hd, -⟩ := hc
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  have hr := ic.arcsin_mul_near h2 (r := fun v => 1 + -(c ^ 2 * v ^ 2)) fun v => by ring
  have h0 := (hr.1.and hr.2).mono fun v h => ic.radicand_ne h.1 h.2
  have m1 : m + 1 ≠ 0 := fun h => hm (-1) (by push_cast; linear_combination h)
  have m2 : m + 2 ≠ 0 := fun h => hm (-2) (by push_cast; linear_combination h)
  have p1 : ∀ᶠ v in 𝓝 t, P.powDefined (f * v) (m + 1) :=
    h1.mono fun v h => by simpa using K.shift_defined _ _ 1 h
  have p2 : ∀ᶠ v in 𝓝 t, P.powDefined (f * v) (m + 2) :=
    h1.mono fun v h => by simpa using K.shift_defined _ _ 2 h
  have hD := (hr.1.and h0).mono fun v h => H.domains hm
    (H.toCutCalc.of_root L (z := c ^ 2 * v ^ 2) (by rw [sub_eq_add_neg]; exact h.1)
      (by rw [sub_eq_add_neg]; exact h.2))
  refine ⟨⟨⟨⟨⟨⟨p1, .inl ⟨hf, m1⟩⟩, hr.1, h3, h4⟩, h2⟩, hD.mono fun v h => h.1⟩,
    ⟨⟨p2, .inl ⟨⟨hf, m1⟩, m2⟩⟩, hr.1, h3, h4⟩, hD.mono fun v h => h.2⟩, ?_⟩
  have hq : ∀ a b : 𝕜, HasDerivAt (fun v => a + b * v ^ 2) (b * (2 * t)) t := fun a b =>
    (((hasDerivAt_pow 2 t).const_mul b).const_add a).congr_deriv (by norm_num)
  have hR := root_ratio ic (u := fun v => 1 + -(c ^ 2 * v ^ 2))
    ((hq 1 (-c ^ 2)).congr_of_eventuallyEq (.of_forall fun v => by ring)) (hq d e) hr.1 h3
    (fun v => by linear_combination v ^ 2 * he) hd h0.self_of_nhds
  have hA := ((((ic.arcsin_at h2.self_of_nhds hr.2.self_of_nhds (by ring)).comp t
    ((hasDerivAt_id' t).const_mul c)).const_mul b).const_add a)
  have h := H.normal_form L (A := fun v => a + b * I.fn .arcsin (c * v)) (B := b * c) (k := c ^ 2)
    (R := fun v => I.root (1 + -(c ^ 2 * v ^ 2)) 2 * (I.root (d + e * v ^ 2) 2)⁻¹)
    (Q := fun v => -(b * c) * (I.root (1 + -(c ^ 2 * v ^ 2)) 2 * (I.root (d + e * v ^ 2) 2)⁻¹))
    hf hm h1.self_of_nhds hr.1.self_of_nhds h0.self_of_nhds
    (hA.congr_deriv (by ring)) hR (hR.mono fun v h => by simp only [h])
    (by ring)
  refine (h.congr_of_eventuallyEq (.of_forall fun v => by ring)).congr_deriv ?_
  rw [mul_right_comm (I.root _ 2), mul_inv_cancel₀ hr.2.self_of_nhds, one_mul]

theorem rule43_v2fractional_real : CRule.HoldsFX rule43.heads rule43 .real :=
  ⟨by simp [Supported, rule43.heads, Heads.hypergeometricPFQ, Heads.hypergeometric2F1], fun E hE =>
    rule43_holdsF (Laws.realWith E) (InvCalc.realWith E)
      (.real (by simp [rule43.heads]) (by simp [rule43.heads]) hE)⟩

theorem rule43_v2fractional_complex : CRule.HoldsFX rule43.heads rule43 .complex :=
  ⟨by simp [Supported, rule43.heads, Heads.hypergeometricPFQ, Heads.hypergeometric2F1], fun E hE =>
    rule43_holdsF (Laws.complexWith E) (InvCalc.complexWith E)
      (.complex (by simp [rule43.heads]) (by simp [rule43.heads]) hE)⟩

/-- RUBI 5.1.4 #38. -/
theorem rule44_holdsF (L : Laws I P) (ic : InvCalc I) (H : Hyp3F2Calc I P T F Off) :
    AntiderivHoldsUnderF I P "x" rule44.conditions rule44.body rule44.result := by
  intro env hc t hF
  have K := L.pow
  simp [rule44, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom, H.head3, K.pow_two,
    K.pow_neg_one, I.toInt?_eq] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m at *
  obtain ⟨he, hm, hf, -, -, hd, -⟩ := hc
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  have hr := ic.arcsin_mul_near (h2.mono fun v h => (ic.arccos_iff _).1 h)
    (r := fun v => 1 + -(c ^ 2 * v ^ 2)) fun v => by ring
  have h0 := (hr.1.and hr.2).mono fun v h => ic.radicand_ne h.1 h.2
  have m1 : m + 1 ≠ 0 := fun h => hm (-1) (by push_cast; linear_combination h)
  have m2 : m + 2 ≠ 0 := fun h => hm (-2) (by push_cast; linear_combination h)
  have p1 : ∀ᶠ v in 𝓝 t, P.powDefined (f * v) (m + 1) :=
    h1.mono fun v h => by simpa using K.shift_defined _ _ 1 h
  have p2 : ∀ᶠ v in 𝓝 t, P.powDefined (f * v) (m + 2) :=
    h1.mono fun v h => by simpa using K.shift_defined _ _ 2 h
  have hD := (hr.1.and h0).mono fun v h => H.domains hm
    (H.toCutCalc.of_root L (z := c ^ 2 * v ^ 2) (by rw [sub_eq_add_neg]; exact h.1)
      (by rw [sub_eq_add_neg]; exact h.2))
  refine ⟨⟨⟨⟨⟨⟨p1, .inl ⟨hf, m1⟩⟩, h2⟩, hr.1, h3, h4⟩, hD.mono fun v h => h.1⟩,
    ⟨⟨p2, .inl ⟨⟨hf, m1⟩, m2⟩⟩, hr.1, h3, h4⟩, hD.mono fun v h => h.2⟩, ?_⟩
  have hq : ∀ a b : 𝕜, HasDerivAt (fun v => a + b * v ^ 2) (b * (2 * t)) t := fun a b =>
    (((hasDerivAt_pow 2 t).const_mul b).const_add a).congr_deriv (by norm_num)
  have hR := root_ratio ic (u := fun v => 1 + -(c ^ 2 * v ^ 2))
    ((hq 1 (-c ^ 2)).congr_of_eventuallyEq (.of_forall fun v => by ring)) (hq d e) hr.1 h3
    (fun v => by linear_combination v ^ 2 * he) hd h0.self_of_nhds
  have hA := ((((ic.arccos_at h2.self_of_nhds hr.2.self_of_nhds (by ring)).comp t
    ((hasDerivAt_id' t).const_mul c)).const_mul b).const_add a)
  have h := H.normal_form L (A := fun v => a + b * I.fn .arccos (c * v)) (B := -(b * c)) (k := c ^ 2)
    (R := fun v => I.root (1 + -(c ^ 2 * v ^ 2)) 2 * (I.root (d + e * v ^ 2) 2)⁻¹)
    (Q := fun v => -(-(b * c)) * (I.root (1 + -(c ^ 2 * v ^ 2)) 2 * (I.root (d + e * v ^ 2) 2)⁻¹))
    hf hm h1.self_of_nhds hr.1.self_of_nhds h0.self_of_nhds
    (hA.congr_deriv (by ring)) hR (hR.mono fun v h => by simp only [h])
    (by ring)
  refine (h.congr_of_eventuallyEq (.of_forall fun v => by ring)).congr_deriv ?_
  rw [mul_right_comm (I.root _ 2), mul_inv_cancel₀ hr.2.self_of_nhds, one_mul]

theorem rule44_v2fractional_real : CRule.HoldsFX rule44.heads rule44 .real :=
  ⟨by simp [Supported, rule44.heads, Heads.hypergeometricPFQ, Heads.hypergeometric2F1], fun E hE =>
    rule44_holdsF (Laws.realWith E) (InvCalc.realWith E)
      (.real (by simp [rule44.heads]) (by simp [rule44.heads]) hE)⟩

theorem rule44_v2fractional_complex : CRule.HoldsFX rule44.heads rule44 .complex :=
  ⟨by simp [Supported, rule44.heads, Heads.hypergeometricPFQ, Heads.hypergeometric2F1], fun E hE =>
    rule44_holdsF (Laws.complexWith E) (InvCalc.complexWith E)
      (.complex (by simp [rule44.heads]) (by simp [rule44.heads]) hE)⟩

end OSR.Rubi.S5_1_4
