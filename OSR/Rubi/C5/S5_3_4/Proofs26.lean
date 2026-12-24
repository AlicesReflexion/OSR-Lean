module

public import OSR.HeadSemantics
public import OSR.Rubi.C5.S5_3_4.Stated
public import OSR.Rubi.C5.S5_3_4.Stated4
public import OSR.Toolkit.CutResultLaws

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: `1/((d + e x²) (a + b arctan(c x)))` -/

namespace OSR.Rubi.S5_3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem hasDerivAt_arctan_mul (A : ArctanCalc I) {c t : 𝕜} (h : I.arctanDefined (c * t)) :
    HasDerivAt (fun v => I.arctan (c * v)) (c * (1 + (c * t) ^ 2)⁻¹) t :=
  ((A.arctan _ h).comp t (by simpa using (hasDerivAt_id' t).const_mul c)).congr_deriv (by ring)

theorem hasDerivAt_arctan_mul_inv (A : ArctanCalc I) {c t : 𝕜} (h0 : c * t ≠ 0)
    (h : I.arctanDefined (c * t)⁻¹) :
    1 + (c * t) ^ 2 ≠ 0 ∧ HasDerivAt (fun v => I.arctan (c * v)⁻¹) (-c * (1 + (c * t) ^ 2)⁻¹) t := by
  have h1 := A.ne _ h
  have h2 : 1 + (c * t) ^ 2 ≠ 0 := fun h => h1 (by
    have : (c * t) ^ 2 = -1 := by linear_combination h
    rw [inv_pow, this]
    norm_num)
  have hw : HasDerivAt (fun v => c * v) c t := by simpa using (hasDerivAt_id' t).const_mul c
  refine ⟨h2, ((A.arctan _ h).comp t (hw.fun_inv h0)).congr_deriv ?_⟩
  generalize c * t = z at *
  have h3 : 1 + z⁻¹ ^ 2 = (1 + z ^ 2) * (z ^ 2)⁻¹ := by
    field_simp
    ring
  rw [h3]
  field_simp

/-- The derivative of `ln(k (a + b W))/(b w d)`, where `W' = w/(1 + (c x)²)`. -/
theorem log_quadratic {g : 𝕜 → 𝕜} {S : 𝕜 → Prop} (G : LogOn g S) {W : 𝕜 → 𝕜} {k a b c d e w t : 𝕜}
    (he : e = c ^ 2 * d) (b0 : b ≠ 0) (w0 : w ≠ 0) (u0 : 1 + (c * t) ^ 2 ≠ 0) (d0 : d ≠ 0)
    (hW : HasDerivAt W (w * (1 + (c * t) ^ 2)⁻¹) t) (hS : S (k * (a + b * W t))) :
    HasDerivAt (fun v => g (k * (a + b * W v)) * (b * w * d)⁻¹) ((d + e * t ^ 2) * (a + b * W t))⁻¹ t := by
  have h0 := G.ne _ hS
  have k0 := left_ne_zero_of_mul h0
  have y0 := right_ne_zero_of_mul h0
  have h1 := G.comp (((hW.const_mul b).const_add a).const_mul k) hS
  refine (h1.mul_const _).congr_deriv ?_
  rw [he, show d + c ^ 2 * d * t ^ 2 = d * (1 + (c * t) ^ 2) by ring]
  generalize a + b * W t = y at *
  generalize 1 + (c * t) ^ 2 = u at *
  field_simp

/-- The facts at a point where the integrand has a value. -/
theorem quadratic_facts {c d e t y : 𝕜} (he : e = c ^ 2 * d) (h : ¬(d + e * t ^ 2) * y = 0) :
    1 + (c * t) ^ 2 ≠ 0 ∧ d ≠ 0 ∧ y ≠ 0 := by
  have h1 := left_ne_zero_of_mul h
  rw [he, show d + c ^ 2 * d * t ^ 2 = d * (1 + (c * t) ^ 2) by ring] at h1
  exact ⟨right_ne_zero_of_mul h1, left_ne_zero_of_mul h1, right_ne_zero_of_mul h⟩

theorem near_abs {D : 𝕜 → Prop} {y : 𝕜 → 𝕜} {c d e k t : 𝕜} (he : e = c ^ 2 * d) (k0 : ¬k = 0)
    (h : ∀ᶠ v in 𝓝 t, D v ∧ ¬(d + e * v ^ 2) * y v = 0) :
    ∀ᶠ v in 𝓝 t, D v ∧ (d ≠ 0 ∧ y v ≠ 0) ∧ k * y v ≠ 0 :=
  h.mono fun _ hv => ⟨hv.1, (quadratic_facts he hv.2).2, mul_ne_zero k0 (quadratic_facts he hv.2).2.2⟩

theorem near_cut {D Z Q : 𝕜 → Prop} {y : 𝕜 → 𝕜} {c d e t : 𝕜} (he : e = c ^ 2 * d)
    (h : ∀ᶠ v in 𝓝 t, (D v ∧ ¬(d + e * v ^ 2) * y v = 0) ∧ Z v ∧ Q v) :
    ∀ᶠ v in 𝓝 t, D v ∧ (d ≠ 0 ∧ y v ≠ 0) ∧ Z v :=
  h.mono fun _ hv => ⟨hv.1.1, (quadratic_facts he hv.1.2).2, hv.2.1⟩

end

/-- `ln|u|` for `ln(u)`. -/
def rule19_real_form : CRule := {rule19 with
  id := rule19.id ++ "_real_form"
  result := .app2 .mul (.app1 .ln (.app1 .abs (.app2 .mul (.fn "k" (.args [.var "a", .var "b", .var "c"]))
    (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))))))
    (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.int (-1)))}

/-- The heads `rule19_real_form` uses. -/
def rule19_real_form.heads : List OSR.HeadSem := []

/-- `ln|u|` for `ln(u)`. -/
def rule20_real_form : CRule := {rule20 with
  id := rule20.id ++ "_real_form"
  result := .app2 .mul (.app2 .mul (.int (-1)) (.app1 .ln (.app1 .abs (.app2 .mul
    (.fn "k" (.args [.var "a", .var "b", .var "c"])) (.app2 .add (.var "a") (.app2 .mul (.var "b")
      (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))))))
    (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.int (-1)))}

/-- The heads `rule20_real_form` uses. -/
def rule20_real_form.heads : List OSR.HeadSem := []

theorem rule19_real_form_v2fractional_real : CRule.HoldsFX rule19_real_form.heads rule19_real_form .real := by
  refine ⟨by simp [Supported, rule19_real_form.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).antideriv_near fun env hc t hF => ?_
  simp only [rule19_real_form, rule19] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨⟨kd, k0⟩, he, b0, c0⟩ := hc
  have A := ArctanCalc.realWith E
  have G := LogOn.abs E
  have near := near_abs he k0 hF
  obtain ⟨h1, ⟨d0, y0⟩, hS⟩ := near.self_of_nhds
  have u0 := (quadratic_facts he hF.self_of_nhds.2).1
  refine ⟨_, _, log_quadratic G he b0 c0 u0 d0 (hasDerivAt_arctan_mul A h1) hS, by ring, near.mono fun v hv => ?_⟩
  have h3 := mul_ne_zero (mul_ne_zero b0 c0) hv.2.1.1
  refine ⟨?_, by rfl⟩
  exact ⟨⟨⟨⟨kd, hv.1⟩, absDefined_real _ _⟩, (lnDefined_abs_real _ _).2 hv.2.2⟩, h3⟩

theorem rule19_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule19.conditions
    rule19.body rule19.offCutComplex :=
  cutThin_cons_of_deriv (cutThin_arctan (by decide) (by decide)) fun env hc t hF => by
    simp only [rule19, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
    read_rule at hc hF ⊢
    obtain ⟨⟨kd, k0⟩, he, b0, c0⟩ := hc
    have A := ArctanCalc.offLog E
    refine ⟨fun v => _ * (env "b" * (env "c" * (1 + (env "c" * v) ^ 2)⁻¹)), hF.mono fun v hv => ⟨⟨kd, hv.1.1⟩,
      (((hasDerivAt_arctan_mul A hv.2).const_mul (env "b")).const_add (env "a")).const_mul _, ?_⟩⟩
    exact mul_ne_zero k0 (mul_ne_zero b0 (mul_ne_zero c0 (inv_ne_zero (quadratic_facts he hv.1.2).1)))

/-- Off the branch cuts of `arctan` and of the logarithm in the result. -/
theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex := by
  refine holdsFX_offCut_near (by decide) (by simp [Supported, rule19.heads]) (fun E _ => rule19_thin E)
    fun E _ env hc t hF => ?_
  simp only [rule19, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨⟨kd, k0⟩, he, b0, c0⟩ := hc
  have A := ArctanCalc.offLog E
  have G := LogOn.offLog E
  have near := near_cut he hF
  obtain ⟨h1, ⟨d0, y0⟩, hS⟩ := near.self_of_nhds
  have u0 := (quadratic_facts he hF.self_of_nhds.1.2).1
  refine ⟨_, _, log_quadratic G he b0 c0 u0 d0 (hasDerivAt_arctan_mul A h1) hS, by ring, near.mono fun v hv => ?_⟩
  have h3 := mul_ne_zero (mul_ne_zero b0 c0) hv.2.1.1
  refine ⟨?_, by rfl⟩
  exact ⟨⟨⟨kd, hv.1⟩, hv.2.2⟩, h3⟩

theorem rule20_real_form_v2fractional_real : CRule.HoldsFX rule20_real_form.heads rule20_real_form .real := by
  refine ⟨by simp [Supported, rule20_real_form.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).antideriv_near fun env hc t hF => ?_
  simp only [rule20_real_form, rule20] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨⟨kd, k0⟩, he, b0, c0⟩ := hc
  have A := ArctanCalc.realWith E
  have G := LogOn.abs E
  have near := near_abs he k0 hF
  obtain ⟨h1, ⟨d0, y0⟩, hS⟩ := near.self_of_nhds
  have u0 := (quadratic_facts he hF.self_of_nhds.2).1
  refine ⟨_, _, log_quadratic G he b0 (neg_ne_zero.2 c0) u0 d0 (hasDerivAt_arctan_mul_inv A h1.1 h1.2).2 hS, by ring, near.mono fun v hv => ?_⟩
  have h3 := mul_ne_zero (mul_ne_zero b0 c0) hv.2.1.1
  refine ⟨?_, by rw [show env "b" * -env "c" * env "d" = -(env "b" * env "c" * env "d") by ring, inv_neg]; ring⟩
  exact ⟨⟨⟨⟨kd, hv.1⟩, absDefined_real _ _⟩, (lnDefined_abs_real _ _).2 hv.2.2⟩, h3⟩

theorem rule20_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule20.conditions
    rule20.body rule20.offCutComplex :=
  cutThin_cons_of_deriv (cutThin_arctan_inv (by decide) (by decide)) fun env hc t hF => by
    simp only [rule20, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
    read_rule at hc hF ⊢
    obtain ⟨⟨kd, k0⟩, he, b0, c0⟩ := hc
    have A := ArctanCalc.offLog E
    refine ⟨fun v => _ * (env "b" * (-env "c" * (1 + (env "c" * v) ^ 2)⁻¹)), hF.mono fun v hv => ⟨⟨kd, hv.1.1⟩,
      (((hasDerivAt_arctan_mul_inv A hv.1.1.1 hv.2).2.const_mul (env "b")).const_add (env "a")).const_mul _, ?_⟩⟩
    exact mul_ne_zero k0 (mul_ne_zero b0 (mul_ne_zero (neg_ne_zero.2 c0) (inv_ne_zero (quadratic_facts he hv.1.2).1)))

/-- Off the branch cuts of `arctan` and of the logarithm in the result. -/
theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex := by
  refine holdsFX_offCut_near (by decide) (by simp [Supported, rule20.heads]) (fun E _ => rule20_thin E)
    fun E _ env hc t hF => ?_
  simp only [rule20, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨⟨kd, k0⟩, he, b0, c0⟩ := hc
  have A := ArctanCalc.offLog E
  have G := LogOn.offLog E
  have near := near_cut he hF
  obtain ⟨h1, ⟨d0, y0⟩, hS⟩ := near.self_of_nhds
  have u0 := (quadratic_facts he hF.self_of_nhds.1.2).1
  refine ⟨_, _, log_quadratic G he b0 (neg_ne_zero.2 c0) u0 d0 (hasDerivAt_arctan_mul_inv A h1.1 h1.2).2 hS, by ring, near.mono fun v hv => ?_⟩
  have h3 := mul_ne_zero (mul_ne_zero b0 c0) hv.2.1.1
  refine ⟨?_, by rw [show env "b" * -env "c" * env "d" = -(env "b" * env "c" * env "d") by ring, inv_neg]; ring⟩
  exact ⟨⟨⟨kd, hv.1⟩, hv.2.2⟩, h3⟩

end OSR.Rubi.S5_3_4
