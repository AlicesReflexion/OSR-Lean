module

public import OSR.Rubi.C7.S7_3_7.Stated
public import OSR.Rubi.C7.S7_3_7.Proofs1
public import OSR.Toolkit.ArctanhByParts
public import OSR.Toolkit.ArctanhLogarithm
public import OSR.Toolkit.CutResultLaws
public import OSR.Toolkit.LocallyConstantPowers
public import OSR.Toolkit.LogAbs
public import OSR.Toolkit.SubstitutionDomain

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# Rubi section 7.3.7: `arctanh (c x/√(a + c² x²))` and `arctanh (1/(a + b f^(c + d x)))`

The arctanh of a number on its branch cut has no value, so only the cuts of the logarithms in the results are left out.
-/

namespace OSR.Rubi.S7_3_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `arctanh u` as a difference of logarithms. -/
def ArctanhLogs (I : Interp 𝕜) : Prop :=
  ∀ u, I.fnDefined .arctanh u → I.lnDefined (1 + 1 * u) ∧ I.lnDefined (1 + -1 * 1 * u) ∧
    I.fn .arctanh u = 1 * 2⁻¹ * I.ln (1 + 1 * u) + -1 * 1 * 2⁻¹ * I.ln (1 + -1 * 1 * u)

theorem arctanhLogs_real (E : Ext ℝ) : ArctanhLogs (Interp.real.withExt E) := fun u h => by
  have h' : -1 < u ∧ u < 1 := h
  rw [show 1 + 1 * u = 1 + u by ring, show 1 + -1 * 1 * u = 1 - u by ring]
  refine ⟨(by linarith : 0 < 1 + u), (by linarith : 0 < 1 - u), (S7_3_2.arctanh_real E u h).trans ?_⟩
  change _ = 1 * 2⁻¹ * Real.log (1 + u) + -1 * 1 * 2⁻¹ * Real.log (1 - u)
  ring

theorem arctanhLogs_complex (E : Ext ℂ) : ArctanhLogs (Interp.complex.withExt E) := fun u h => by
  have h' : 1 + u ∈ Complex.slitPlane ∧ 1 - u ∈ Complex.slitPlane := h
  rw [show 1 + 1 * u = 1 + u by ring, show 1 + -1 * 1 * u = 1 - u by ring]
  refine ⟨Complex.slitPlane_ne_zero h'.1, Complex.slitPlane_ne_zero h'.2, ?_⟩
  change (Complex.log (1 + u) - Complex.log (1 - u)) / 2 = 1 * 2⁻¹ * Complex.log (1 + u) + -1 * 1 * 2⁻¹ * Complex.log (1 - u)
  ring

theorem rule8_split (L : Laws I P) (H : ArctanhLogs I) (two : (2 : 𝕜) ≠ 0) :
    AntiderivRecHoldsF I P rule8.x rule8.conditions rule8.body rule8.result rule8.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule8] at ht ⊢
  read_rule at ht ⊢
  obtain ⟨hw, hs⟩ := ht
  obtain ⟨h1, h2, h3⟩ := H _ hs
  refine ⟨fun _ => 0, fun _ => 1 * 2⁻¹, fun _ => -1 * 1 * 2⁻¹, 0, fun _ _ _ => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _,
    hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  · simp only [hw, h1, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · simp only [hw, h2, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · simp only [two, ne_eq, true_and, and_true, not_false_eq_true, and_self, implies_true]
  · rw [h3]
    ring

theorem rule8_v2fractional_real : CRule.HoldsFX rule8.heads rule8 .real :=
  ⟨by simp [Supported, rule8.heads], fun E _ => rule8_split (Laws.realWith E) (arctanhLogs_real E) two_ne_zero⟩

theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex :=
  ⟨by simp [Supported, rule8.heads], fun E _ => rule8_split (Laws.complexWith E) (arctanhLogs_complex E) two_ne_zero⟩

theorem rule10_split (L : Laws I P) (H : ArctanhLogs I) (two : (2 : 𝕜) ≠ 0) :
    AntiderivRecHoldsF I P rule10.x rule10.conditions rule10.body rule10.result rule10.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule10] at ht ⊢
  read_rule at ht ⊢
  obtain ⟨hm, hw, hs⟩ := ht
  obtain ⟨h1, h2, h3⟩ := H _ hs
  refine ⟨fun _ => 0, fun _ => 1 * 2⁻¹, fun _ => -1 * 1 * 2⁻¹, 0, fun _ _ _ => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _,
    hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  · simp only [hm, hw, h1, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · simp only [hm, hw, h2, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · simp only [two, ne_eq, true_and, and_true, not_false_eq_true, and_self, implies_true]
  · rw [h3]
    ring

theorem rule10_v2fractional_real : CRule.HoldsFX rule10.heads rule10 .real :=
  ⟨by simp [Supported, rule10.heads], fun E _ => rule10_split (Laws.realWith E) (arctanhLogs_real E) two_ne_zero⟩

theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex :=
  ⟨by simp [Supported, rule10.heads], fun E _ => rule10_split (Laws.complexWith E) (arctanhLogs_complex E) two_ne_zero⟩

/-- `arctanh w` and `arctanh (1/w)` have the derivative `c/√(a + c² x²)` for `w = c x/√(a + c² x²)`. -/
theorem hasDerivAt_arctanh_over_root (A : InvCalc I) (two : (2 : 𝕜) ≠ 0) {a b c t : 𝕜} (hb : b = c ^ 2) (h : I.rootDefined (a + b * t ^ 2) 2)
    (r0 : I.root (a + b * t ^ 2) 2 ≠ 0) :
    (I.fnDefined .arctanh (c * t * (I.root (a + b * t ^ 2) 2)⁻¹) →
      HasDerivAt (fun v => I.fn .arctanh (c * v * (I.root (a + b * v ^ 2) 2)⁻¹)) (c * (I.root (a + b * t ^ 2) 2)⁻¹) t) ∧
    (c * t * (I.root (a + b * t ^ 2) 2)⁻¹ ≠ 0 → I.fnDefined .arctanh (c * t * (I.root (a + b * t ^ 2) 2)⁻¹)⁻¹ →
      HasDerivAt (fun v => I.fn .arctanh (c * v * (I.root (a + b * v ^ 2) 2)⁻¹)⁻¹) (c * (I.root (a + b * t ^ 2) 2)⁻¹) t) := by
  have q := A.root_sq _ h
  have u0 : a + b * t ^ 2 ≠ 0 := q ▸ pow_ne_zero 2 r0
  have du : HasDerivAt (fun v => a + b * v ^ 2) (b * (2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul b).const_add a
  have dr : HasDerivAt (fun v => I.root (a + b * v ^ 2) 2) (2⁻¹ * (I.root (a + b * t ^ 2) 2)⁻¹ * (b * (2 * t))) t := chain (f := fun v => a + b * v ^ 2) (A.root _ h u0) du
  have dw : HasDerivAt (fun v => c * v * (I.root (a + b * v ^ 2) 2)⁻¹) (c * a * ((I.root (a + b * t ^ 2) 2)⁻¹) ^ 3) t := by
    refine (((hasDerivAt_id' t).const_mul c).fun_mul (dr.fun_inv r0)).congr_deriv ?_
    generalize I.root (a + b * t ^ 2) 2 = r at *
    field_simp
    linear_combination c * q
  have e : 1 - (c * t * (I.root (a + b * t ^ 2) 2)⁻¹) ^ 2 ≠ 0 →
      c * a * ((I.root (a + b * t ^ 2) 2)⁻¹) ^ 3 * (1 - (c * t * (I.root (a + b * t ^ 2) 2)⁻¹) ^ 2)⁻¹ =
        c * (I.root (a + b * t ^ 2) 2)⁻¹ := by
    intro h1
    generalize I.root (a + b * t ^ 2) 2 = r at *
    have e1 : 1 - (c * t * r⁻¹) ^ 2 = a * (r⁻¹) ^ 2 := by
      field_simp
      linear_combination q + t ^ 2 * hb
    rw [e1] at h1 ⊢
    have a0 := left_ne_zero_of_mul h1
    field_simp
  exact ⟨fun h => let ⟨h1, h2⟩ := (hasDerivAt_arctanh_of A dw).1 h; h2.congr_deriv (e h1),
    fun w0 h => let ⟨h1, h2⟩ := (hasDerivAt_arctanh_of A dw).2 w0 h; h2.congr_deriv (e h1)⟩

theorem rule13_parts (L : Laws I P) (A : InvCalc I) (two : (2 : 𝕜) ≠ 0) :
    AntiderivRecHoldsF I P rule13.x rule13.conditions rule13.body rule13.result rule13.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule13] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hr, r0⟩, hs⟩ := ht
  have hAU := (hasDerivAt_id' t).fun_mul ((hasDerivAt_arctanh_over_root A two hc hr r0).1 hs)
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hr, r0, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · simp only [hr, r0, hs, ne_eq, true_and, and_true, not_false_eq_true, and_self, implies_true]
  · ring

theorem rule13_v2fractional_real : CRule.HoldsFX rule13.heads rule13 .real :=
  ⟨by simp [Supported, rule13.heads], fun E _ => rule13_parts (Laws.realWith E) (InvCalc.realWith E) two_ne_zero⟩

theorem rule13_v2fractional_complex : CRule.HoldsFX rule13.heads rule13 .complex :=
  ⟨by simp [Supported, rule13.heads], fun E _ => rule13_parts (Laws.complexWith E) (InvCalc.complexWith E) two_ne_zero⟩

theorem rule13_miscellaneous_v2fractional_real : CRule.HoldsFX rule13_miscellaneous.heads rule13_miscellaneous .real :=
  rule13_v2fractional_real

theorem rule13_miscellaneous_v2fractional_complex : CRule.HoldsFX rule13_miscellaneous.heads rule13_miscellaneous .complex :=
  rule13_v2fractional_complex

theorem rule14_parts (L : Laws I P) (A : InvCalc I) (two : (2 : 𝕜) ≠ 0) :
    AntiderivRecHoldsF I P rule14.x rule14.conditions rule14.body rule14.result rule14.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule14] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hr, r0⟩, w0⟩, hs⟩ := ht
  have hAU := (hasDerivAt_id' t).fun_mul ((hasDerivAt_arctanh_over_root A two hc hr r0).2 w0 hs)
  refine ⟨_, fun _ => -1 * env "c", _, fun _ _ => by ring, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hr, r0, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · simp only [hr, r0, w0, hs, ne_eq, true_and, and_true, not_false_eq_true, and_self, implies_true]
  · ring

theorem rule14_v2fractional_real : CRule.HoldsFX rule14.heads rule14 .real :=
  ⟨by simp [Supported, rule14.heads], fun E _ => rule14_parts (Laws.realWith E) (InvCalc.realWith E) two_ne_zero⟩

theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex :=
  ⟨by simp [Supported, rule14.heads], fun E _ => rule14_parts (Laws.complexWith E) (InvCalc.complexWith E) two_ne_zero⟩

/-- `ln|x|` for `ln(x)`. -/
def rule15_real_form : CRule := {rule15 with
  id := rule15.id ++ "_real_form"
  result := .app2 .add (.app2 .mul (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x"))
    (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.app1 .ln (.app1 .abs (.var "x"))))
    (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "I1"))
  integrals := [("I1", .app2 .mul (.app1 .ln (.app1 .abs (.var "x"))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))]
  offCutComplex := []}

/-- The heads `rule15_real_form` uses. -/
noncomputable def rule15_real_form.heads : List OSR.HeadSem := []

/-- `ln|x|` for `ln(x)`. -/
def rule16_miscellaneous_real_form : CRule := {rule16_miscellaneous with
  id := rule16_miscellaneous.id ++ "_real_form"
  result := .app2 .add (.app2 .mul (.app1 .arctanh (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x"))
    (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1)))) (.app1 .ln (.app1 .abs (.var "x"))))
    (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "I1"))
  integrals := [("I1", .app2 .mul (.app1 .ln (.app1 .abs (.var "x"))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))]
  offCutComplex := []}

/-- The heads `rule16_miscellaneous_real_form` uses. -/
noncomputable def rule16_miscellaneous_real_form.heads : List OSR.HeadSem := []

theorem rule15_real_form_v2fractional_real : CRule.HoldsFX rule15_real_form.heads rule15_real_form .real := by
  refine ⟨by simp [Supported, rule15_real_form.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule15_real_form, rule15] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hr, r0⟩, hs⟩, x0⟩ := ht
  have hY := (hasDerivAt_arctanh_over_root (InvCalc.realWith E) two_ne_zero hc hr r0).1 hs
  have DL := (lnDefined_abs_real E t).2 x0
  refine ⟨_, fun _ => -1 * env "c", _, fun v z => rfl, hY.fun_mul ((LogOn.abs E).deriv t x0), hasDerivAt_const _ _, ?_, ?_, by ring⟩
  · exact ⟨⟨absDefined_real _ _, DL⟩, hr, r0⟩
  · exact ⟨⟨⟨hr, r0⟩, hs⟩, absDefined_real _ _, DL⟩

theorem rule16_miscellaneous_real_form_v2fractional_real :
    CRule.HoldsFX rule16_miscellaneous_real_form.heads rule16_miscellaneous_real_form .real := by
  refine ⟨by simp [Supported, rule16_miscellaneous_real_form.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule16_miscellaneous_real_form, rule16_miscellaneous] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨⟨hr, r0⟩, w0⟩, hs⟩, x0⟩ := ht
  have hY := (hasDerivAt_arctanh_over_root (InvCalc.realWith E) two_ne_zero hc hr r0).2 w0 hs
  have DL := (lnDefined_abs_real E t).2 x0
  refine ⟨_, fun _ => -1 * env "c", _, fun v z => rfl, hY.fun_mul ((LogOn.abs E).deriv t x0), hasDerivAt_const _ _, ?_, ?_, by ring⟩
  · exact ⟨⟨absDefined_real _ _, DL⟩, hr, r0⟩
  · exact ⟨⟨⟨⟨hr, r0⟩, w0⟩, hs⟩, absDefined_real _ _, DL⟩

/-- `ln(v)` over ℂ, off its cut. -/
theorem logOn_complex (E : Ext ℂ) : LogOn (Interp.complex.withExt E).ln (· ∈ Complex.slitPlane) :=
  ⟨fun _ h => Complex.slitPlane_ne_zero h, fun _ h => Complex.hasDerivAt_log h⟩

/-- Off the branch cut of the logarithm in the result, over ℂ. -/
theorem rule15_v2fractional_complex : CRule.HoldsFX rule15.heads rule15 .complex := by
  refine holdsFX_cut_near_rec (n := "I1") ⟨rfl, rfl, rfl, rfl⟩ rfl (by simp [Supported, rule15.heads])
    (fun E => cutThin_of_moves (by decide)) fun E _ env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule15, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨⟨hr, r0⟩, hs⟩, x0⟩, sx⟩ := ht
  have hY := (hasDerivAt_arctanh_over_root (InvCalc.complexWith E) two_ne_zero hc hr r0).1 hs
  refine ⟨_, fun _ => -1 * env "c", _, fun v z => rfl, hY.fun_mul ((logOn_complex E).deriv t sx), hasDerivAt_const _ _, ?_, ?_, by ring⟩
  · exact ⟨Complex.slitPlane_ne_zero sx, hr, r0⟩
  · exact ⟨⟨⟨hr, r0⟩, hs⟩, Complex.slitPlane_ne_zero sx⟩

theorem rule15_miscellaneous_v2fractional_complex : CRule.HoldsFX rule15_miscellaneous.heads rule15_miscellaneous .complex :=
  rule15_v2fractional_complex

/-- Off the branch cut of the logarithm in the result, over ℂ. -/
theorem rule16_miscellaneous_v2fractional_complex : CRule.HoldsFX rule16_miscellaneous.heads rule16_miscellaneous .complex := by
  refine holdsFX_cut_near_rec (n := "I1") ⟨rfl, rfl, rfl, rfl⟩ rfl (by simp [Supported, rule16_miscellaneous.heads])
    (fun E => cutThin_of_moves (by decide)) fun E _ env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule16_miscellaneous, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨⟨⟨hr, r0⟩, w0⟩, hs⟩, x0⟩, sx⟩ := ht
  have hY := (hasDerivAt_arctanh_over_root (InvCalc.complexWith E) two_ne_zero hc hr r0).2 w0 hs
  refine ⟨_, fun _ => -1 * env "c", _, fun v z => rfl, hY.fun_mul ((logOn_complex E).deriv t sx), hasDerivAt_const _ _, ?_, ?_, by ring⟩
  · exact ⟨Complex.slitPlane_ne_zero sx, hr, r0⟩
  · exact ⟨⟨⟨⟨hr, r0⟩, w0⟩, hs⟩, Complex.slitPlane_ne_zero sx⟩

/-- `rule20` with the sign of the derivative of `arctanh (1/w)`. -/
def rule20_corrected : CRule := {rule20 with
  id := rule20.id ++ "_corrected"
  result := .app2 .mul (.pow (.var "c") (.int (-1))) (.app1 .ln (.app1 .arctanh (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x"))
    (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1)))))
  conditions := [.eq (.var "b") (.pow (.var "c") (.int 2))]
  offCutComplex := [.app1 .arctanh (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x"))
    (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1)))]}

/-- The heads `rule20_corrected` uses. -/
noncomputable def rule20_corrected.heads : List OSR.HeadSem := []

/-- Off the branch cut of the logarithm in the result, over ℂ. -/
theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex := by
  refine holdsFX_offCut_near (by decide) (by simp [Supported, rule19.heads]) (fun E _ => ?_) fun E _ env hc t hF => ?_
  · refine cutThin_cons_of_deriv (cutThin_of_moves (by decide)) fun env hc t hF => ?_
    simp only [rule19] at hc hF ⊢
    read_rule at hc hF ⊢
    refine ⟨fun v => env "c" * ((Interp.complex.withExt E).root (env "a" + env "b" * v ^ 2) 2)⁻¹, hF.mono fun v hv => ?_⟩
    obtain ⟨⟨_, ⟨hr, r0⟩, hs⟩, hy⟩ := hv
    exact ⟨⟨⟨hr, r0⟩, hs⟩, (hasDerivAt_arctanh_over_root (InvCalc.complexWith E) two_ne_zero hc.1 hr r0).1 hs,
      mul_ne_zero hc.2 (inv_ne_zero r0)⟩
  simp only [rule19, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨⟨⟨_, ⟨hr, r0⟩, hs⟩, hy⟩, sy⟩ := hF.self_of_nhds
  have hY : HasDerivAt (fun v => (offLog E).fn .arctanh (env "c" * v * ((offLog E).root (env "a" + env "b" * v ^ 2) 2)⁻¹))
      (env "c" * ((offLog E).root (env "a" + env "b" * t ^ 2) 2)⁻¹) t :=
    (hasDerivAt_arctanh_over_root (InvCalc.complexWith E) two_ne_zero hc.1 hr r0).1 hs
  have y0 := right_ne_zero_of_mul hy
  have hc0 := hc.2
  refine ⟨_, _, ((LogOn.offLog E).comp hY sy).const_mul (1 * (env "c")⁻¹), ?_, hF.mono fun v hv => ⟨?_, rfl⟩⟩
  · clear hY
    generalize (offLog E).root (env "a" + env "b" * t ^ 2) 2 = r at *
    field_simp
  · obtain ⟨⟨⟨_, HA⟩, _⟩, sy⟩ := hv
    exact ⟨hc0, HA, sy⟩

/-- Off the branch cut of the logarithm in the result, over ℂ. -/
theorem rule20_corrected_v2fractional_complex : CRule.HoldsFX rule20_corrected.heads rule20_corrected .complex := by
  refine holdsFX_offCut_near (by decide) (by simp [Supported, rule20_corrected.heads]) (fun E _ => ?_) fun E _ env hc t hF => ?_
  · refine cutThin_cons_of_deriv (cutThin_of_moves (by decide)) fun env hc t hF => ?_
    simp only [rule20_corrected, rule20] at hc hF ⊢
    read_rule at hc hF ⊢
    refine ⟨fun v => env "c" * ((Interp.complex.withExt E).root (env "a" + env "b" * v ^ 2) 2)⁻¹, hF.mono fun v hv => ?_⟩
    obtain ⟨⟨_, ⟨⟨hr, r0⟩, w0⟩, hs⟩, hy⟩ := hv
    have c0 : env "c" ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul w0)
    exact ⟨⟨⟨⟨hr, r0⟩, w0⟩, hs⟩, (hasDerivAt_arctanh_over_root (InvCalc.complexWith E) two_ne_zero hc hr r0).2 w0 hs,
      mul_ne_zero c0 (inv_ne_zero r0)⟩
  simp only [rule20_corrected, rule20, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨⟨⟨_, ⟨⟨hr, r0⟩, w0⟩, hs⟩, hy⟩, sy⟩ := hF.self_of_nhds
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul w0)
  have hY : HasDerivAt (fun v => (offLog E).fn .arctanh (env "c" * v * ((offLog E).root (env "a" + env "b" * v ^ 2) 2)⁻¹)⁻¹)
      (env "c" * ((offLog E).root (env "a" + env "b" * t ^ 2) 2)⁻¹) t :=
    (hasDerivAt_arctanh_over_root (InvCalc.complexWith E) two_ne_zero hc hr r0).2 w0 hs
  have y0 := right_ne_zero_of_mul hy
  have hc0 := c0
  refine ⟨_, _, ((LogOn.offLog E).comp hY sy).const_mul ((env "c")⁻¹), ?_, hF.mono fun v hv => ⟨?_, rfl⟩⟩
  · clear hY
    generalize (offLog E).root (env "a" + env "b" * t ^ 2) 2 = r at *
    field_simp
  · obtain ⟨⟨⟨_, HA⟩, _⟩, sy⟩ := hv
    exact ⟨hc0, HA, sy⟩

end OSR.Rubi.S7_3_7
