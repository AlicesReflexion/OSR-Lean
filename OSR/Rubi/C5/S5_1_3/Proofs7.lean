module

public import OSR.HeadSemantics
public import OSR.Rubi.C5.S5_1_3.Stated
public import OSR.Toolkit.CutResultLaws
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.ReciprocalQuadratic

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.3: `1/(√(d + e x²) (a + b arcsin(c x)))` -/

namespace OSR.Rubi.S5_1_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The facts at a point where the integrand has a value. -/
theorem root_facts (L : Laws I P) {c d e v y : 𝕜} (he : c ^ 2 * d + e = 0) (hr : I.rootDefined (d + e * v ^ 2) 2)
    (h : ¬I.root (d + e * v ^ 2) 2 * y = 0) :
    d + e * v ^ 2 ≠ 0 ∧ 1 - (c * v) ^ 2 ≠ 0 ∧ d ≠ 0 ∧ y ≠ 0 := by
  have h0 := left_ne_zero_of_mul h
  have h1 : d + e * v ^ 2 ≠ 0 := fun h2 => h0 (by
    have h3 := L.root_sq _ hr
    exact pow_eq_zero_iff two_ne_zero |>.1 (h3.trans h2))
  have h2 : d * (1 - (c * v) ^ 2) ≠ 0 := by
    rwa [show d * (1 - (c * v) ^ 2) = d + e * v ^ 2 by linear_combination -v ^ 2 * he]
  exact ⟨h1, right_ne_zero_of_mul h2, left_ne_zero_of_mul h2, right_ne_zero_of_mul h⟩

/-- The derivative of `√(1 - c² x²)/√(d + e x²) ln(a + b W)/(b w)`, where `W' = w/√(1 - c² x²)`. -/
theorem log_over_root [CharZero 𝕜] (L : Laws I P) {g : 𝕜 → 𝕜} {S : 𝕜 → Prop} (G : LogOn g S) {W : 𝕜 → 𝕜}
    {a b c d e w t : 𝕜} (he : c ^ 2 * d + e = 0) (b0 : b ≠ 0) (w0 : w ≠ 0)
    (hW : HasDerivAt W (w * (I.root (1 - (c * t) ^ 2) 2)⁻¹) t) (h1 : I.rootDefined (1 - (c * t) ^ 2) 2)
    (hr : I.rootDefined (d + e * t ^ 2) 2) (hy : ¬I.root (d + e * t ^ 2) 2 * (a + b * W t) = 0)
    (hS : S (a + b * W t)) :
    HasDerivAt (fun v => (b * w)⁻¹ * (I.root (1 + -1 * c ^ 2 * v ^ 2) 2 * (I.root (d + e * v ^ 2) 2)⁻¹) *
      g (a + b * W v)) (I.root (d + e * t ^ 2) 2 * (a + b * W t))⁻¹ t := by
  obtain ⟨u0, z0, d0, y0⟩ := root_facts L he hr hy
  have e1 : 1 - (c * t) ^ 2 = 1 + -1 * c ^ 2 * t ^ 2 := by ring
  have r0 := L.root_ne h1 z0
  have s0 := L.root_ne hr u0
  rw [e1] at z0 r0 h1 hW
  have sZ : SlopeAt (fun v => 1 + -1 * c ^ 2 * v ^ 2) (-(2 * c ^ 2 * t * (1 + -1 * c ^ 2 * t ^ 2)⁻¹)) t :=
    ⟨z0, (((hasDerivAt_pow 2 t).const_mul (-1 * c ^ 2)).const_add 1).congr_deriv (by
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      generalize 1 + -1 * c ^ 2 * t ^ 2 = z at z0 ⊢
      field_simp)⟩
  have sU : SlopeAt (fun v => d + e * v ^ 2) (-(2 * c ^ 2 * t * (1 + -1 * c ^ 2 * t ^ 2)⁻¹)) t :=
    ⟨u0, (((hasDerivAt_pow 2 t).const_mul e).const_add d).congr_deriv (by
      beta_reduce
      rw [show d + e * t ^ 2 = d * (1 + -1 * c ^ 2 * t ^ 2) by linear_combination t ^ 2 * he]
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      generalize 1 + -1 * c ^ 2 * t ^ 2 = z at z0 ⊢
      field_simp
      linear_combination t * he)⟩
  have hφ := ((sZ.root L h1).mul (sU.root L hr).inv).deriv_zero (by ring)
  refine ((hφ.const_mul (b * w)⁻¹).fun_mul (G.comp ((hW.const_mul b).const_add a) hS)).congr_deriv ?_
  generalize I.root (1 + -1 * c ^ 2 * t ^ 2) 2 = r at *
  generalize I.root (d + e * t ^ 2) 2 = s at *
  generalize a + b * W t = y at *
  field_simp
  ring

theorem hasDerivAt_arcsin_mul (ic : InvCalc I) {c t : 𝕜} (h : I.fnDefined .arcsin (c * t))
    (h0 : 1 - (c * t) ^ 2 ≠ 0) :
    HasDerivAt (fun v => I.fn .arcsin (c * v)) (c * (I.root (1 - (c * t) ^ 2) 2)⁻¹) t :=
  ((ic.arcsin _ h h0).comp t (by simpa using (hasDerivAt_id' t).const_mul c)).congr_deriv (by ring)

theorem hasDerivAt_arccos_mul (ic : InvCalc I) {c t : 𝕜} (h : I.fnDefined .arccos (c * t))
    (h0 : 1 - (c * t) ^ 2 ≠ 0) :
    HasDerivAt (fun v => I.fn .arccos (c * v)) (-c * (I.root (1 - (c * t) ^ 2) 2)⁻¹) t :=
  ((ic.arccos _ ((ic.arccos_iff _).1 h) h0).comp t (by simpa using (hasDerivAt_id' t).const_mul c)).congr_deriv
    (by ring)

end

/-- `ln|u|` for `ln(u)`. -/
def rule3_real_form : CRule := {rule3 with
  id := rule3.id ++ "_real_form"
  result := .app2 .mul (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1))))
    (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
      (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e")
      (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))
    (.app1 .ln (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x")))))))}

/-- The heads `rule3_real_form` uses. -/
def rule3_real_form.heads : List OSR.HeadSem := []

/-- The factor `1/(b c √d)` of the printed result is left out. -/
def rule4_corrected : CRule := {rule4 with
  id := rule4.id ++ "_corrected"
  conditions := rule3.conditions
  offCutComplex := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x")))))]
  result := .app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1))))
    (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
      (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e")
      (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))
    (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))))}

/-- The heads `rule4_corrected` uses. -/
def rule4_corrected.heads : List OSR.HeadSem := []

/-- `rule4_corrected` with `ln|u|` for `ln(u)`. -/
def rule4_real_form : CRule := {rule4_corrected with
  id := rule4.id ++ "_real_form"
  result := .app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1))))
    (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
      (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e")
      (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))
    (.app1 .ln (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x")))))))}

/-- The heads `rule4_real_form` uses. -/
def rule4_real_form.heads : List OSR.HeadSem := []

theorem rule3_real_form_v2fractional_real : CRule.HoldsFX rule3_real_form.heads rule3_real_form .real := by
  refine ⟨by simp [Supported, rule3_real_form.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).antideriv_near fun env hc t hF => ?_
  simp only [rule3_real_form, rule3] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨he, b0, c0⟩ := hc
  have L := Laws.realWith E
  have ic := invCalc_realWith E
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF.self_of_nhds
  have k := root_facts L he h1 h3
  refine ⟨_, _, log_over_root L (LogOn.abs E) he b0 c0 (hasDerivAt_arcsin_mul ic h2 k.2.1) (ic.arcsin_root _ h2) h1 h3 k.2.2.2, by ring,
    hF.mono fun v hv => ⟨?_, by simp only [one_mul]⟩⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hv
  have h4 := ic.arcsin_root _ h2
  rw [show 1 - (env "c" * v) ^ 2 = 1 + -1 * env "c" ^ 2 * v ^ 2 by ring] at h4
  exact ⟨⟨mul_ne_zero b0 c0, h4, h1, left_ne_zero_of_mul h3⟩, ⟨h2, absDefined_real _ _⟩,
    (lnDefined_abs_real _ _).2 (right_ne_zero_of_mul h3)⟩

theorem rule3_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule3.conditions
    rule3.body rule3.offCutComplex :=
  cutThin_cons_of_deriv cutThin_nil fun env hc t hF => by
    simp only [rule3, List.not_mem_nil] at hc hF ⊢
    read_rule at hc hF ⊢
    obtain ⟨he, b0, c0⟩ := hc
    have ic := invCalc_complexWith E
    have L := Laws.complexWith E
    refine ⟨fun v => env "b" * (env "c" * ((Interp.complex.withExt E).root (1 - (env "c" * v) ^ 2) 2)⁻¹),
      hF.mono fun v hv => ?_⟩
    obtain ⟨⟨h1, h2⟩, h3⟩ := hv
    have k := root_facts L he h1 h3
    exact ⟨h2, ((hasDerivAt_arcsin_mul ic h2 k.2.1).const_mul (env "b")).const_add (env "a"), mul_ne_zero b0 (mul_ne_zero c0
      (inv_ne_zero (L.root_ne (ic.arcsin_root _ h2) k.2.1)))⟩

/-- Off the branch cut of the logarithm in the result. -/
theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex := by
  refine holdsFX_offCut_near (by decide) (by simp [Supported, rule3.heads]) (fun E _ => rule3_thin E)
    fun E _ env hc t hF => ?_
  simp only [rule3, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨he, b0, c0⟩ := hc
  have L := Laws.offLog E
  have ic : InvCalc (offLog E) := invCalc_offLog E
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, hS⟩ := hF.self_of_nhds
  have k := root_facts L he h1 h3
  refine ⟨_, _, log_over_root L (LogOn.offLog E) he b0 c0 (hasDerivAt_arcsin_mul ic h2 k.2.1) (ic.arcsin_root _ h2) h1 h3 hS, by ring,
    hF.mono fun v hv => ⟨?_, by simp only [one_mul]⟩⟩
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, hS⟩ := hv
  have h4 := ic.arcsin_root _ h2
  rw [show 1 - (env "c" * v) ^ 2 = 1 + -1 * env "c" ^ 2 * v ^ 2 by ring] at h4
  exact ⟨⟨mul_ne_zero b0 c0, h4, h1, left_ne_zero_of_mul h3⟩, h2, hS⟩

theorem rule4_real_form_v2fractional_real : CRule.HoldsFX rule4_real_form.heads rule4_real_form .real := by
  refine ⟨by simp [Supported, rule4_real_form.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).antideriv_near fun env hc t hF => ?_
  simp only [rule4_real_form, rule4_corrected, rule4, rule3] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨he, b0, c0⟩ := hc
  have L := Laws.realWith E
  have ic := invCalc_realWith E
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF.self_of_nhds
  have k := root_facts L he h1 h3
  refine ⟨_, _, log_over_root L (LogOn.abs E) he b0 (neg_ne_zero.2 c0) (hasDerivAt_arccos_mul ic h2 k.2.1) (ic.arcsin_root _ ((ic.arccos_iff _).1 h2)) h1 h3 k.2.2.2, by ring,
    hF.mono fun v hv => ⟨?_, by rw [show env "b" * -env "c" = -(env "b" * env "c") by ring, inv_neg]; ring⟩⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hv
  have h4 := ic.arcsin_root _ ((ic.arccos_iff _).1 h2)
  rw [show 1 - (env "c" * v) ^ 2 = 1 + -1 * env "c" ^ 2 * v ^ 2 by ring] at h4
  exact ⟨⟨mul_ne_zero b0 c0, h4, h1, left_ne_zero_of_mul h3⟩, ⟨h2, absDefined_real _ _⟩,
    (lnDefined_abs_real _ _).2 (right_ne_zero_of_mul h3)⟩

theorem rule4_corrected_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule4_corrected.conditions
    rule4_corrected.body rule4_corrected.offCutComplex :=
  cutThin_cons_of_deriv cutThin_nil fun env hc t hF => by
    simp only [rule4_corrected, rule4, rule3, List.not_mem_nil] at hc hF ⊢
    read_rule at hc hF ⊢
    obtain ⟨he, b0, c0⟩ := hc
    have ic := invCalc_complexWith E
    have L := Laws.complexWith E
    refine ⟨fun v => env "b" * (-env "c" * ((Interp.complex.withExt E).root (1 - (env "c" * v) ^ 2) 2)⁻¹),
      hF.mono fun v hv => ?_⟩
    obtain ⟨⟨h1, h2⟩, h3⟩ := hv
    have k := root_facts L he h1 h3
    exact ⟨h2, ((hasDerivAt_arccos_mul ic h2 k.2.1).const_mul (env "b")).const_add (env "a"), mul_ne_zero b0 (mul_ne_zero (neg_ne_zero.2 c0)
      (inv_ne_zero (L.root_ne (ic.arcsin_root _ ((ic.arccos_iff _).1 h2)) k.2.1)))⟩

/-- Off the branch cut of the logarithm in the result. -/
theorem rule4_corrected_v2fractional_complex : CRule.HoldsFX rule4_corrected.heads rule4_corrected .complex := by
  refine holdsFX_offCut_near (by decide) (by simp [Supported, rule4_corrected.heads]) (fun E _ => rule4_corrected_thin E)
    fun E _ env hc t hF => ?_
  simp only [rule4_corrected, rule4, rule3, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨he, b0, c0⟩ := hc
  have L := Laws.offLog E
  have ic : InvCalc (offLog E) := invCalc_offLog E
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, hS⟩ := hF.self_of_nhds
  have k := root_facts L he h1 h3
  refine ⟨_, _, log_over_root L (LogOn.offLog E) he b0 (neg_ne_zero.2 c0) (hasDerivAt_arccos_mul ic h2 k.2.1) (ic.arcsin_root _ ((ic.arccos_iff _).1 h2)) h1 h3 hS, by ring,
    hF.mono fun v hv => ⟨?_, by rw [show env "b" * -env "c" = -(env "b" * env "c") by ring, inv_neg]; ring⟩⟩
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, hS⟩ := hv
  have h4 := ic.arcsin_root _ ((ic.arccos_iff _).1 h2)
  rw [show 1 - (env "c" * v) ^ 2 = 1 + -1 * env "c" ^ 2 * v ^ 2 by ring] at h4
  exact ⟨⟨mul_ne_zero b0 c0, h4, h1, left_ne_zero_of_mul h3⟩, h2, hS⟩

end OSR.Rubi.S5_1_3
