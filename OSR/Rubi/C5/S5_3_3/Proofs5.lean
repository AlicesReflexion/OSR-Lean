module

public import OSR.HeadSemantics
public import OSR.Rubi.C5.S5_3_3.Stated
public import OSR.Toolkit.CutResultLaws

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.3: `(a + b arctan(c xⁿ))/(d + e x)`, by parts with `ln(d + e x)` -/

namespace OSR.Rubi.S5_3_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem pow_two_mul (L : Laws I P) {n t : 𝕜} (h : P.powDefined t n) :
    P.powDefined t (2 * n) ∧ P.pow t (2 * n) = P.pow t n ^ 2 := by
  have h1 := L.alg.mul_int t n 2 h
  rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at h1
  exact ⟨h1.1, h1.2.trans (by norm_cast)⟩

theorem hasDerivAt_mul_pow (L : Laws I P) {c n t : 𝕜} (h : P.powDefined t n) :
    HasDerivAt (fun v => c * P.pow v n) (c * (n * P.pow t (n + -1))) t :=
  ((L.deriv_pow (hasDerivAt_id' t) (.inr h)).const_mul c).congr_deriv (by ring)

theorem hasDerivAt_arctan_pow (L : Laws I P) (A : ArctanCalc I) {c n t : 𝕜} (h : P.powDefined t n)
    (hA : I.arctanDefined (c * P.pow t n)) :
    1 + c ^ 2 * P.pow t (2 * n) ≠ 0 ∧ HasDerivAt (fun v => I.arctan (c * P.pow v n))
      (c * n * P.pow t (n + -1) * (1 + c ^ 2 * P.pow t (2 * n))⁻¹) t := by
  rw [(pow_two_mul L h).2, ← mul_pow]
  exact ⟨A.ne _ hA, ((A.arctan _ hA).comp t (hasDerivAt_mul_pow L h)).congr_deriv (by ring)⟩

theorem hasDerivAt_arccot_pow (L : Laws I P) (A : ArctanCalc I) {c n t : 𝕜} (h : P.powDefined t n)
    (w0 : ¬c * P.pow t n = 0) (hA : I.arctanDefined (c * P.pow t n)⁻¹) :
    1 + c ^ 2 * P.pow t (2 * n) ≠ 0 ∧ HasDerivAt (fun v => I.arctan (c * P.pow v n)⁻¹)
      (-(c * n * P.pow t (n + -1) * (1 + c ^ 2 * P.pow t (2 * n))⁻¹)) t := by
  rw [(pow_two_mul L h).2, ← mul_pow]
  have h1 := A.ne _ hA
  have h2 : 1 + (c * P.pow t n) ^ 2 ≠ 0 := fun h => h1 (by
    have : (c * P.pow t n) ^ 2 = -1 := by linear_combination h
    rw [inv_pow, this]
    norm_num)
  refine ⟨h2, ((A.arctan _ hA).comp t ((hasDerivAt_mul_pow L h).fun_inv w0)).congr_deriv ?_⟩
  generalize P.pow t (n + -1) = q
  generalize c * P.pow t n = w at *
  rw [show 1 + w⁻¹ ^ 2 = (1 + w ^ 2) * (w ^ 2)⁻¹ by field_simp; ring]
  generalize 1 + w ^ 2 = z at h2 ⊢
  field_simp

theorem hasDerivAt_linear (d e t : 𝕜) : HasDerivAt (fun v => d + e * v) e t := by
  simpa using ((hasDerivAt_id' t).const_mul e).const_add d

end

/-- `ln|d + e x|` for `ln(d + e x)`. -/
def rule13_real_form : CRule := {rule13 with
  id := rule13.id ++ "_real_form"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "d") (.app2 .mul
    (.var "e") (.var "x"))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2
    .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul
    (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n"))
    (.pow (.var "e") (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1))
    (.int 1)))) (.app1 .ln (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))
    (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.app2 .mul
    (.int 2) (.var "n"))))) (.int (-1)))))]}

/-- The heads `rule13_real_form` uses. -/
def rule13_real_form.heads : List OSR.HeadSem := []

theorem rule13_real_form_v2fractional_real : CRule.HoldsFX rule13_real_form.heads rule13_real_form .real := by
  refine ⟨by simp [Supported, rule13_real_form.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule13_real_form, rule13] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨e0, _⟩ := hc
  have L := Laws.realWith E
  have A := ArctanCalc.realWith E
  obtain ⟨⟨hp, hA⟩, u0⟩ := ht
  obtain ⟨z0, dA⟩ := hasDerivAt_arctan_pow L A (c := env "c") hp hA
  have hl := (LogOn.abs E).comp (hasDerivAt_linear (env "d") (env "e") t) u0
  have hp1 : (PowerExt.realWith E).powDefined t (env "n" + -1) := by
    have h1 := L.pow.shift_defined _ _ (-1) hp
    rwa [show env "n" + ((-1 : ℤ) : ℝ) = env "n" + -1 by push_cast; ring] at h1
  refine ⟨_, fun _ => -1 * (env "b" * env "c" * env "n" * (env "e")⁻¹), _, fun v z => by ring,
    (hl.fun_mul ((dA.const_mul (env "b")).const_add (env "a"))).mul_const (env "e")⁻¹, hasDerivAt_const _ _,
    ⟨⟨by rwa [mul_one], ⟨absDefined_real _ _, (lnDefined_abs_real E _).2 u0⟩⟩, .inr (pow_two_mul L hp).1, z0⟩, ⟨⟨⟨⟨absDefined_real _ _, (lnDefined_abs_real E _).2 u0⟩, ⟨hp, hA⟩⟩, e0⟩, e0⟩, ?_⟩
  beta_reduce
  rw [mul_one (-1 : ℝ)]
  field_simp
  ring

theorem rule13_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule13.conditions
    rule13.body rule13.offCutComplex :=
  cutThin_cons_of_deriv (cutThin_of_nonzero "c" (cutThin_of_moves (by decide)) fun env h0 _ v hv e he => by
    obtain rfl := List.mem_singleton.1 he
    have L := Laws.complexWith E
    refine ⟨definedF_one_add_sq ((definedF_within _ (by decide)).1 hv), ?_⟩
    have h1 := (L.read _ _).2.1 hv
    simp only [rule13] at h1
    rw [(L.read _ _).1]
    read_rule at h1 ⊢
    simp [h0])
    fun env hc t hF => by
      simp only [rule13] at hc
      read_rule at hc ⊢
      exact ⟨fun _ => env "e", .of_forall fun v => ⟨hasDerivAt_linear _ _ _, hc.1⟩⟩

/-- Off the branch cuts of `arctan` and of the logarithm in the result. -/
theorem rule13_v2fractional_complex : CRule.HoldsFX rule13.heads rule13 .complex := by
  refine holdsFX_offCut_near_rec (n := "I1") (by decide) rfl (by simp [Supported, rule13.heads])
    (fun E _ => rule13_thin E) fun E _ env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule13, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨e0, _⟩ := hc
  have L := Laws.offLog E
  have A := ArctanCalc.offLog E
  obtain ⟨⟨⟨hp, hA⟩, u0⟩, su, _⟩ := ht
  obtain ⟨z0, dA⟩ := hasDerivAt_arctan_pow L A (c := env "c") hp hA
  have hl := (LogOn.offLog E).comp (hasDerivAt_linear (env "d") (env "e") t) su
  have hp1 : (offLogPower E).powDefined t (env "n" + -1) := by
    have h1 := L.pow.shift_defined _ _ (-1) hp
    rwa [show env "n" + ((-1 : ℤ) : ℂ) = env "n" + -1 by push_cast; ring] at h1
  refine ⟨_, fun _ => -1 * (env "b" * env "c" * env "n" * (env "e")⁻¹), _, fun v z => by ring,
    (hl.fun_mul ((dA.const_mul (env "b")).const_add (env "a"))).mul_const (env "e")⁻¹, hasDerivAt_const _ _,
    ⟨⟨by rwa [mul_one], su⟩, .inr (pow_two_mul L hp).1, z0⟩, ⟨⟨⟨su, ⟨hp, hA⟩⟩, e0⟩, e0⟩, ?_⟩
  beta_reduce
  rw [mul_one (-1 : ℂ)]
  field_simp
  ring

/-- `ln|d + e x|` for `ln(d + e x)`. -/
def rule13_listRule13_real_form : CRule := {rule13_listRule13 with
  id := rule13_listRule13.id ++ "_real_form"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "d") (.app2 .mul
    (.var "e") (.var "x"))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2
    .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul
    (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "n"))
    (.pow (.var "e") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1))
    (.int 1)))) (.app1 .ln (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))
    (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.app2 .mul
    (.int 2) (.var "n"))))) (.int (-1)))))]}

/-- The heads `rule13_listRule13_real_form` uses. -/
def rule13_listRule13_real_form.heads : List OSR.HeadSem := []

theorem rule13_listRule13_real_form_v2fractional_real : CRule.HoldsFX rule13_listRule13_real_form.heads rule13_listRule13_real_form .real := by
  refine ⟨by simp [Supported, rule13_listRule13_real_form.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule13_listRule13_real_form, rule13_listRule13] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨e0, _⟩ := hc
  have L := Laws.realWith E
  have A := ArctanCalc.realWith E
  obtain ⟨⟨hp, hA⟩, u0⟩ := ht
  obtain ⟨z0, dA⟩ := hasDerivAt_arctan_pow L A (c := env "c") hp hA
  have hl := (LogOn.abs E).comp (hasDerivAt_linear (env "d") (env "e") t) u0
  have hp1 : (PowerExt.realWith E).powDefined t (env "n" + -1) := by
    have h1 := L.pow.shift_defined _ _ (-1) hp
    rwa [show env "n" + ((-1 : ℤ) : ℝ) = env "n" + -1 by push_cast; ring] at h1
  refine ⟨_, fun _ => -1 * env "b" * env "c" * env "n" * (env "e")⁻¹, _, fun v z => by ring,
    (hl.fun_mul ((dA.const_mul (env "b")).const_add (env "a"))).mul_const (env "e")⁻¹, hasDerivAt_const _ _,
    ⟨⟨by rwa [mul_one], ⟨absDefined_real _ _, (lnDefined_abs_real E _).2 u0⟩⟩, .inr (pow_two_mul L hp).1, z0⟩, ⟨⟨⟨⟨absDefined_real _ _, (lnDefined_abs_real E _).2 u0⟩, ⟨hp, hA⟩⟩, e0⟩, e0⟩, ?_⟩
  beta_reduce
  rw [mul_one (-1 : ℝ)]
  field_simp
  ring

theorem rule13_listRule13_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule13_listRule13.conditions
    rule13_listRule13.body rule13_listRule13.offCutComplex :=
  cutThin_cons_of_deriv (cutThin_of_nonzero "c" (cutThin_of_moves (by decide)) fun env h0 _ v hv e he => by
    obtain rfl := List.mem_singleton.1 he
    have L := Laws.complexWith E
    refine ⟨definedF_one_add_sq ((definedF_within _ (by decide)).1 hv), ?_⟩
    have h1 := (L.read _ _).2.1 hv
    simp only [rule13_listRule13] at h1
    rw [(L.read _ _).1]
    read_rule at h1 ⊢
    simp [h0])
    fun env hc t hF => by
      simp only [rule13_listRule13] at hc
      read_rule at hc ⊢
      exact ⟨fun _ => env "e", .of_forall fun v => ⟨hasDerivAt_linear _ _ _, hc.1⟩⟩

/-- Off the branch cuts of `arctan` and of the logarithm in the result. -/
theorem rule13_listRule13_v2fractional_complex : CRule.HoldsFX rule13_listRule13.heads rule13_listRule13 .complex := by
  refine holdsFX_offCut_near_rec (n := "I1") (by decide) rfl (by simp [Supported, rule13_listRule13.heads])
    (fun E _ => rule13_listRule13_thin E) fun E _ env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule13_listRule13, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨e0, _⟩ := hc
  have L := Laws.offLog E
  have A := ArctanCalc.offLog E
  obtain ⟨⟨⟨hp, hA⟩, u0⟩, su, _⟩ := ht
  obtain ⟨z0, dA⟩ := hasDerivAt_arctan_pow L A (c := env "c") hp hA
  have hl := (LogOn.offLog E).comp (hasDerivAt_linear (env "d") (env "e") t) su
  have hp1 : (offLogPower E).powDefined t (env "n" + -1) := by
    have h1 := L.pow.shift_defined _ _ (-1) hp
    rwa [show env "n" + ((-1 : ℤ) : ℂ) = env "n" + -1 by push_cast; ring] at h1
  refine ⟨_, fun _ => -1 * env "b" * env "c" * env "n" * (env "e")⁻¹, _, fun v z => by ring,
    (hl.fun_mul ((dA.const_mul (env "b")).const_add (env "a"))).mul_const (env "e")⁻¹, hasDerivAt_const _ _,
    ⟨⟨by rwa [mul_one], su⟩, .inr (pow_two_mul L hp).1, z0⟩, ⟨⟨⟨su, ⟨hp, hA⟩⟩, e0⟩, e0⟩, ?_⟩
  beta_reduce
  rw [mul_one (-1 : ℂ)]
  field_simp
  ring

/-- `ln|d + e x|` for `ln(d + e x)`. -/
def rule14_real_form : CRule := {rule14 with
  id := rule14.id ++ "_real_form"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "d") (.app2 .mul
    (.var "e") (.var "x"))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow
    (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1))))))) (.pow (.var "e") (.int
    (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.pow
    (.var "e") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1))
    (.int 1)))) (.app1 .ln (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))
    (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.app2 .mul
    (.int 2) (.var "n"))))) (.int (-1)))))]}

/-- The heads `rule14_real_form` uses. -/
def rule14_real_form.heads : List OSR.HeadSem := []

theorem rule14_real_form_v2fractional_real : CRule.HoldsFX rule14_real_form.heads rule14_real_form .real := by
  refine ⟨by simp [Supported, rule14_real_form.heads], fun E _ => ?_⟩
  refine (Laws.realWith E).rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule14_real_form, rule14] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨e0, _⟩ := hc
  have L := Laws.realWith E
  have A := ArctanCalc.realWith E
  obtain ⟨⟨⟨hp, w0⟩, hA⟩, u0⟩ := ht
  obtain ⟨z0, dA⟩ := hasDerivAt_arccot_pow L A (c := env "c") hp w0 hA
  have hl := (LogOn.abs E).comp (hasDerivAt_linear (env "d") (env "e") t) u0
  have hp1 : (PowerExt.realWith E).powDefined t (env "n" + -1) := by
    have h1 := L.pow.shift_defined _ _ (-1) hp
    rwa [show env "n" + ((-1 : ℤ) : ℝ) = env "n" + -1 by push_cast; ring] at h1
  refine ⟨_, fun _ => env "b" * env "c" * env "n" * (env "e")⁻¹, _, fun v z => by ring,
    (hl.fun_mul ((dA.const_mul (env "b")).const_add (env "a"))).mul_const (env "e")⁻¹, hasDerivAt_const _ _,
    ⟨⟨by rwa [mul_one], ⟨absDefined_real _ _, (lnDefined_abs_real E _).2 u0⟩⟩, .inr (pow_two_mul L hp).1, z0⟩, ⟨⟨⟨⟨absDefined_real _ _, (lnDefined_abs_real E _).2 u0⟩, ⟨⟨hp, w0⟩, hA⟩⟩, e0⟩, e0⟩, ?_⟩
  beta_reduce
  rw [mul_one (-1 : ℝ)]
  field_simp
  ring

theorem rule14_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule14.conditions
    rule14.body rule14.offCutComplex :=
  cutThin_cons_of_deriv (cutThin_of_nonzero "c" (cutThin_of_moves (by decide)) fun env h0 _ v hv e he => by
    obtain rfl := List.mem_singleton.1 he
    have L := Laws.complexWith E
    refine ⟨definedF_one_add_sq ((definedF_within _ (by decide)).1 hv), ?_⟩
    have h1 := (L.read _ _).2.1 hv
    simp only [rule14] at h1
    rw [(L.read _ _).1]
    read_rule at h1 ⊢
    exact absurd (by rw [h0, zero_mul]) h1.1.1.2)
    fun env hc t hF => by
      simp only [rule14] at hc
      read_rule at hc ⊢
      exact ⟨fun _ => env "e", .of_forall fun v => ⟨hasDerivAt_linear _ _ _, hc.1⟩⟩

/-- Off the branch cuts of `arctan` and of the logarithm in the result. -/
theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex := by
  refine holdsFX_offCut_near_rec (n := "I1") (by decide) rfl (by simp [Supported, rule14.heads])
    (fun E _ => rule14_thin E) fun E _ env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule14, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨e0, _⟩ := hc
  have L := Laws.offLog E
  have A := ArctanCalc.offLog E
  obtain ⟨⟨⟨⟨hp, w0⟩, hA⟩, u0⟩, su, _⟩ := ht
  obtain ⟨z0, dA⟩ := hasDerivAt_arccot_pow L A (c := env "c") hp w0 hA
  have hl := (LogOn.offLog E).comp (hasDerivAt_linear (env "d") (env "e") t) su
  have hp1 : (offLogPower E).powDefined t (env "n" + -1) := by
    have h1 := L.pow.shift_defined _ _ (-1) hp
    rwa [show env "n" + ((-1 : ℤ) : ℂ) = env "n" + -1 by push_cast; ring] at h1
  refine ⟨_, fun _ => env "b" * env "c" * env "n" * (env "e")⁻¹, _, fun v z => by ring,
    (hl.fun_mul ((dA.const_mul (env "b")).const_add (env "a"))).mul_const (env "e")⁻¹, hasDerivAt_const _ _,
    ⟨⟨by rwa [mul_one], su⟩, .inr (pow_two_mul L hp).1, z0⟩, ⟨⟨⟨su, ⟨⟨hp, w0⟩, hA⟩⟩, e0⟩, e0⟩, ?_⟩
  beta_reduce
  rw [mul_one (-1 : ℂ)]
  field_simp
  ring

end OSR.Rubi.S5_3_3
