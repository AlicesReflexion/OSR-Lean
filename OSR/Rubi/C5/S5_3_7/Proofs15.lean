module

public import OSR.HeadSemantics
public import OSR.Rubi.C5.S5_3_7.Proofs1
public import OSR.Toolkit.CutResultLaws
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.ReciprocalQuadratic

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.7: `arctan(c x/√(a - c² x²))` with a logarithm in the result -/

namespace OSR.Rubi.S5_3_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The derivative of `w = c x/√(a + b x²)`. -/
theorem hasDerivAt_ratio [CharZero 𝕜] (L : Laws I P) {a b c t : 𝕜} (hb : b + c ^ 2 = 0)
    (hr : I.rootDefined (a + b * t ^ 2) 2) (r0 : ¬I.root (a + b * t ^ 2) 2 = 0) :
    HasDerivAt (fun v => c * v * (I.root (a + b * v ^ 2) 2)⁻¹)
      ((1 + (c * t * (I.root (a + b * t ^ 2) 2)⁻¹) ^ 2) * (c * (I.root (a + b * t ^ 2) 2)⁻¹)) t := by
  have h2 := L.root_sq _ hr
  have u0 : a + b * t ^ 2 ≠ 0 := fun h => r0 (pow_eq_zero_iff two_ne_zero |>.1 (h2.trans h))
  have sU : SlopeAt (fun v => a + b * v ^ 2) (2 * b * t * (a + b * t ^ 2)⁻¹) t :=
    ⟨u0, (((hasDerivAt_pow 2 t).const_mul b).const_add a).congr_deriv (by
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      generalize a + b * t ^ 2 = u at u0 ⊢
      field_simp)⟩
  have hw : HasDerivAt (fun v => c * v) c t := by simpa using (hasDerivAt_id' t).const_mul c
  refine (hw.fun_mul (sU.root L hr).inv.2).congr_deriv ?_
  beta_reduce
  generalize I.root (a + b * t ^ 2) 2 = r at *
  rw [← h2]
  obtain rfl : b = -c ^ 2 := by linear_combination hb
  field_simp

theorem hasDerivAt_arctan_ratio [CharZero 𝕜] (L : Laws I P) (A : ArctanCalc I) {a b c t : 𝕜} (hb : b + c ^ 2 = 0)
    (hr : I.rootDefined (a + b * t ^ 2) 2) (r0 : ¬I.root (a + b * t ^ 2) 2 = 0)
    (h : I.arctanDefined (c * t * (I.root (a + b * t ^ 2) 2)⁻¹)) :
    HasDerivAt (fun v => I.arctan (c * v * (I.root (a + b * v ^ 2) 2)⁻¹)) (c * (I.root (a + b * t ^ 2) 2)⁻¹) t :=
  ((A.arctan _ h).comp t (hasDerivAt_ratio L hb hr r0)).congr_deriv (by
    have h1 := A.ne _ h
    generalize 1 + (c * t * (I.root (a + b * t ^ 2) 2)⁻¹) ^ 2 = z at h1 ⊢
    field_simp)

theorem hasDerivAt_arccot_ratio [CharZero 𝕜] (L : Laws I P) (A : ArctanCalc I) {a b c t : 𝕜} (hb : b + c ^ 2 = 0)
    (hr : I.rootDefined (a + b * t ^ 2) 2) (r0 : ¬I.root (a + b * t ^ 2) 2 = 0)
    (w0 : ¬c * t * (I.root (a + b * t ^ 2) 2)⁻¹ = 0) (h : I.arctanDefined (c * t * (I.root (a + b * t ^ 2) 2)⁻¹)⁻¹) :
    HasDerivAt (fun v => I.arctan (c * v * (I.root (a + b * v ^ 2) 2)⁻¹)⁻¹) (-c * (I.root (a + b * t ^ 2) 2)⁻¹) t :=
  ((A.arctan _ h).comp t ((hasDerivAt_ratio L hb hr r0).fun_inv w0)).congr_deriv (by
    have h1 := A.ne _ h
    generalize c * t * (I.root (a + b * t ^ 2) 2)⁻¹ = w at *
    generalize (I.root (a + b * t ^ 2) 2)⁻¹ = s
    have h2 : 1 + w ^ 2 ≠ 0 := fun h => h1 (by
      have : w ^ 2 = -1 := by linear_combination h
      rw [inv_pow, this]
      norm_num)
    rw [show 1 + w⁻¹ ^ 2 = (1 + w ^ 2) * (w ^ 2)⁻¹ by field_simp; ring]
    generalize 1 + w ^ 2 = z at h2 ⊢
    field_simp)

end

/-- `ln|x|` for `ln(x)`. -/
def rule15_real_form : CRule := {rule15 with
  id := rule15.id ++ "_real_form"
  result := .app2 .add (.app2 .mul (.app1 .arctan (.app2 .mul (.app2 .mul (.var "c") (.var "x"))
    (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.app1 .ln (.app1 .abs (.var "x"))))
    (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "I1"))
  integrals := [("I1", .app2 .mul (.app1 .ln (.app1 .abs (.var "x"))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))]}

/-- The heads `rule15_real_form` uses. -/
def rule15_real_form.heads : List OSR.HeadSem := []

/-- `ln|u|` for `ln(u)`. -/
def rule20_real_form : CRule := {rule20 with
  id := rule20.id ++ "_real_form"
  result := .app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int (-1)))) (.app1 .ln (.app1 .abs (.app1 .arctan
    (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x"))
    (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1))))))}

/-- The heads `rule20_real_form` uses. -/
def rule20_real_form.heads : List OSR.HeadSem := []

theorem rule15_real_form_v2fractional_real : CRule.HoldsFX rule15_real_form.heads rule15_real_form .real := by
  refine ⟨by simp [Supported, rule15_real_form.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule15_real_form, rule15] at hc ht ⊢
  read_rule at hc ht ⊢
  have L := Laws.realWith E
  have A := ArctanCalc.realWith E
  obtain ⟨⟨⟨hr, r0⟩, hA⟩, x0⟩ := ht
  have hY := hasDerivAt_arctan_ratio L A hc hr r0 hA
  have hl := (LogOn.abs E).deriv t x0
  have DL := (lnDefined_abs_real E t).2 x0
  refine ⟨_, fun _ => -1 * env "c", _, fun v z => rfl, hY.fun_mul hl, hasDerivAt_const _ _, ?_, ?_, by
    ring⟩
  · exact ⟨⟨absDefined_real _ _, DL⟩, hr, r0⟩
  · exact ⟨⟨⟨hr, r0⟩, hA⟩, absDefined_real _ _, DL⟩

theorem rule15_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule15.conditions
    rule15.body rule15.offCutComplex :=
  cutThin_cons_of_deriv (cutThin_arctan_sqrt (cs := rule15.conditions) (a := "a") (b := "b") (c := "c") (by decide) (by decide)
    (by decide) (fun env h => by
      have H := h (.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0)) (by simp [rule15])
      simpa [CondF, DefinedF, evalF, (PowerCalc.complexWith E).pow_two] using H) (by decide))
    fun env hc t hF => by
      read_rule
      exact ⟨fun _ => 1, .of_forall fun v => ⟨hasDerivAt_id' v, one_ne_zero⟩⟩

/-- Off the branch cuts of `arctan` and of the logarithm in the result. -/
theorem rule15_v2fractional_complex : CRule.HoldsFX rule15.heads rule15 .complex := by
  refine holdsFX_offCut_near_rec (n := "I1") (by decide) rfl (by simp [Supported, rule15.heads])
    (fun E _ => rule15_thin E) fun E _ env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule15, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  have L := Laws.offLog E
  have A := ArctanCalc.offLog E
  obtain ⟨⟨⟨⟨hr, r0⟩, hA⟩, x0⟩, sx, _⟩ := ht
  have hY := hasDerivAt_arctan_ratio L A hc hr r0 hA
  have hl := (LogOn.offLog E).deriv t sx
  have DL := sx
  refine ⟨_, fun _ => -1 * env "c", _, fun v z => rfl, hY.fun_mul hl, hasDerivAt_const _ _, ?_, ?_, by
    ring⟩
  · exact ⟨DL, hr, r0⟩
  · exact ⟨⟨⟨hr, r0⟩, hA⟩, DL⟩

theorem rule16_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule16.conditions
    rule16.body rule16.offCutComplex :=
  cutThin_cons_of_deriv (cutThin_arctan_sqrt_inv (cs := rule16.conditions) (a := "a") (b := "b") (c := "c") (by decide) (by decide)
    (by decide) (fun env h => by
      have H := h (.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0)) (by simp [rule16])
      simpa [CondF, DefinedF, evalF, (PowerCalc.complexWith E).pow_two] using H) (by decide))
    fun env hc t hF => by
      read_rule
      exact ⟨fun _ => 1, .of_forall fun v => ⟨hasDerivAt_id' v, one_ne_zero⟩⟩

/-- Off the branch cuts of `arctan` and of the logarithm in the result. -/
theorem rule16_v2fractional_complex : CRule.HoldsFX rule16.heads rule16 .complex := by
  refine holdsFX_offCut_near_rec (n := "I1") (by decide) rfl (by simp [Supported, rule16.heads])
    (fun E _ => rule16_thin E) fun E _ env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule16, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  have L := Laws.offLog E
  have A := ArctanCalc.offLog E
  obtain ⟨⟨⟨⟨⟨hr, r0⟩, w0⟩, hA⟩, x0⟩, sx, _⟩ := ht
  have hY := hasDerivAt_arccot_ratio L A hc hr r0 w0 hA
  have hl := (LogOn.offLog E).deriv t sx
  have DL := sx
  refine ⟨_, fun _ => env "c", _, fun v z => rfl, hY.fun_mul hl, hasDerivAt_const _ _, ?_, ?_, by
    ring⟩
  · exact ⟨DL, hr, r0⟩
  · exact ⟨⟨⟨⟨hr, r0⟩, w0⟩, hA⟩, DL⟩

theorem rule20_real_form_v2fractional_real : CRule.HoldsFX rule20_real_form.heads rule20_real_form .real := by
  refine ⟨by simp [Supported, rule20_real_form.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).antideriv_near fun env hc t hF => ?_
  simp only [rule20_real_form, rule20] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨hb, c0⟩ := hc
  have L := Laws.realWith E
  have A := ArctanCalc.realWith E
  obtain ⟨⟨_, HA⟩, hy⟩ := hF.self_of_nhds
  obtain ⟨⟨⟨hr, r0⟩, w0⟩, hA⟩ := HA
  have hY := (LogOn.abs E).comp (hasDerivAt_arccot_ratio L A hb hr r0 w0 hA) (right_ne_zero_of_mul hy)
  have y0 := right_ne_zero_of_mul hy
  refine ⟨_, _, hY.const_mul (-1 * (env "c")⁻¹), ?_, hF.mono fun v hv => ⟨?_, rfl⟩⟩
  · clear hY
    beta_reduce
    generalize (Interp.real.withExt E).root (env "a" + env "b" * t ^ 2) 2 = r at *
    field_simp
  · obtain ⟨⟨_, HA⟩, hy⟩ := hv
    exact ⟨c0, ⟨HA, absDefined_real _ _⟩, (lnDefined_abs_real _ _).2 (right_ne_zero_of_mul hy)⟩

theorem rule19_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule19.conditions
    rule19.body rule19.offCutComplex :=
  cutThin_cons_of_deriv (cutThin_arctan_sqrt (cs := rule19.conditions) (a := "a") (b := "b") (c := "c") (by decide) (by decide)
    (by decide) (fun env h => by
      have H := h (.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0)) (by simp [rule19])
      simpa [CondF, DefinedF, evalF, (PowerCalc.complexWith E).pow_two] using H) (by decide))
    fun env hc t hF => by
      simp only [rule19, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
      read_rule at hc hF ⊢
      refine ⟨fun v => env "c" * ((Interp.complex.withExt E).root (env "a" + env "b" * v ^ 2) 2)⁻¹,
        hF.mono fun v hv => ?_⟩
      obtain ⟨⟨⟨_, HA⟩, hy⟩, hs⟩ := hv
      obtain ⟨⟨hr, r0⟩, hA⟩ := HA
      exact ⟨⟨⟨hr, r0⟩, hA⟩, hasDerivAt_arctan_ratio (I := offLog E) (Laws.offLog E) (ArctanCalc.offLog E) hc.1 hr r0 hs,
        mul_ne_zero hc.2 (inv_ne_zero r0)⟩

/-- Off the branch cuts of `arctan` and of the logarithm in the result. -/
theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex := by
  refine holdsFX_offCut_near (by decide) (by simp [Supported, rule19.heads]) (fun E _ => rule19_thin E)
    fun E _ env hc t hF => ?_
  simp only [rule19, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨hb, c0⟩ := hc
  have L := Laws.offLog E
  have A := ArctanCalc.offLog E
  obtain ⟨⟨⟨_, HA⟩, hy⟩, sy, _⟩ := hF.self_of_nhds
  obtain ⟨⟨hr, r0⟩, hA⟩ := HA
  have hY := (LogOn.offLog E).comp (hasDerivAt_arctan_ratio L A hb hr r0 hA) sy
  have y0 := right_ne_zero_of_mul hy
  refine ⟨_, _, hY.const_mul (1 * (env "c")⁻¹), ?_, hF.mono fun v hv => ⟨?_, rfl⟩⟩
  · clear hY
    beta_reduce
    generalize (offLog E).root (env "a" + env "b" * t ^ 2) 2 = r at *
    field_simp
  · obtain ⟨⟨⟨_, HA⟩, hy⟩, sy, _⟩ := hv
    exact ⟨c0, HA, sy⟩

theorem rule20_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule20.conditions
    rule20.body rule20.offCutComplex :=
  cutThin_cons_of_deriv (cutThin_arctan_sqrt_inv (cs := rule20.conditions) (a := "a") (b := "b") (c := "c") (by decide) (by decide)
    (by decide) (fun env h => by
      have H := h (.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0)) (by simp [rule20])
      simpa [CondF, DefinedF, evalF, (PowerCalc.complexWith E).pow_two] using H) (by decide))
    fun env hc t hF => by
      simp only [rule20, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
      read_rule at hc hF ⊢
      refine ⟨fun v => -env "c" * ((Interp.complex.withExt E).root (env "a" + env "b" * v ^ 2) 2)⁻¹,
        hF.mono fun v hv => ?_⟩
      obtain ⟨⟨⟨_, HA⟩, hy⟩, hs⟩ := hv
      obtain ⟨⟨⟨hr, r0⟩, w0⟩, hA⟩ := HA
      exact ⟨⟨⟨⟨hr, r0⟩, w0⟩, hA⟩, hasDerivAt_arccot_ratio (I := offLog E) (Laws.offLog E) (ArctanCalc.offLog E) hc.1 hr r0 w0 hs,
        mul_ne_zero (neg_ne_zero.2 hc.2) (inv_ne_zero r0)⟩

/-- Off the branch cuts of `arctan` and of the logarithm in the result. -/
theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex := by
  refine holdsFX_offCut_near (by decide) (by simp [Supported, rule20.heads]) (fun E _ => rule20_thin E)
    fun E _ env hc t hF => ?_
  simp only [rule20, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨hb, c0⟩ := hc
  have L := Laws.offLog E
  have A := ArctanCalc.offLog E
  obtain ⟨⟨⟨_, HA⟩, hy⟩, sy, _⟩ := hF.self_of_nhds
  obtain ⟨⟨⟨hr, r0⟩, w0⟩, hA⟩ := HA
  have hY := (LogOn.offLog E).comp (hasDerivAt_arccot_ratio L A hb hr r0 w0 hA) sy
  have y0 := right_ne_zero_of_mul hy
  refine ⟨_, _, hY.const_mul (-1 * (env "c")⁻¹), ?_, hF.mono fun v hv => ⟨?_, rfl⟩⟩
  · clear hY
    beta_reduce
    generalize (offLog E).root (env "a" + env "b" * t ^ 2) 2 = r at *
    field_simp
  · obtain ⟨⟨⟨_, HA⟩, hy⟩, sy, _⟩ := hv
    exact ⟨c0, HA, sy⟩

end OSR.Rubi.S5_3_7
