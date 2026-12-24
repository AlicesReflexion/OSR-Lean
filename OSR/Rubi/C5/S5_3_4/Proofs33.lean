module

public import OSR.Rubi.C5.S5_3_4.Proofs31
public import OSR.Toolkit.CutThinQuadratic
public import OSR.Toolkit.ReductionTwoIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: a logarithm times a power of the arctangent, by parts -/

namespace OSR.Rubi.S5_3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The derivative of `arctan(1/(c x))`, without a condition on `c`. -/
theorem hasDerivAt_arctan_inv (A : ArctanCalc I) {c t : 𝕜} (h0 : c * t ≠ 0) (h : I.arctanDefined (c * t)⁻¹) :
    1 + c ^ 2 * t ^ 2 ≠ 0 ∧ HasDerivAt (fun v => I.arctan (c * v)⁻¹) (-c * (1 + c ^ 2 * t ^ 2)⁻¹) t := by
  have hw := (hasDerivAt_mul_const_left c t).fun_inv h0
  have h1 := A.ne _ h
  have c0 := left_ne_zero_of_mul h0
  have t0 := right_ne_zero_of_mul h0
  have e : 1 + c ^ 2 * t ^ 2 = (1 + (c * t)⁻¹ ^ 2) * (c * t) ^ 2 := by
    field_simp
    ring
  refine ⟨e ▸ mul_ne_zero h1 (pow_ne_zero 2 h0), ((A.arctan _ h).comp t hw).congr_deriv ?_⟩
  rw [e, mul_inv]
  field_simp

/-- The derivative of `arctan(c x)`. -/
theorem hasDerivAt_arctan_direct (A : ArctanCalc I) {c t : 𝕜} (h : I.arctanDefined (c * t)) :
    1 + c ^ 2 * t ^ 2 ≠ 0 ∧ HasDerivAt (fun v => I.arctan (c * v)) (c * (1 + c ^ 2 * t ^ 2)⁻¹) t := by
  have h1 := A.ne _ h
  rw [mul_pow] at h1
  refine ⟨h1, ((A.arctan _ h).comp t (hasDerivAt_mul_const_left c t)).congr_deriv ?_⟩
  rw [mul_pow]
  ring

/-- The derivatives of `ln (f + g x)` and `ln (f + g x²)`. -/
theorem hasDerivAt_ln_linear (lc : LogCalc I) {f g t : 𝕜} (h : I.lnDefined (f + g * t)) :
    f + g * t ≠ 0 ∧ HasDerivAt (fun v => I.ln (f + g * v)) (g * (f + g * t)⁻¹) t :=
  ⟨lc.ln_ne _ h, ((lc.ln _ h).comp t ((hasDerivAt_mul_const_left g t).const_add f)).congr_deriv (by ring)⟩

theorem hasDerivAt_ln_quadratic (lc : LogCalc I) {f g t : 𝕜} (h : I.lnDefined (f + g * t ^ 2)) :
    f + g * t ^ 2 ≠ 0 ∧ HasDerivAt (fun v => f + g * v ^ 2) (2 * g * t) t ∧
      HasDerivAt (fun v => I.ln (f + g * v ^ 2)) (2 * g * t * (f + g * t ^ 2)⁻¹) t := by
  have h1 : HasDerivAt (fun v => f + g * v ^ 2) (2 * g * t) t :=
    (((hasDerivAt_pow 2 t).const_mul g).const_add f).congr_deriv (by push_cast; ring)
  exact ⟨lc.ln_ne _ h, h1, ((lc.ln _ h).comp t h1).congr_deriv (by ring)⟩

/-- `RUBI`'s rule with the other sign: the derivative of `arccot(c x)` is `-c/(1 + c² x²)`. -/
def rule128_corrected : CRule := {rule128 with
  id := rule128.id ++ "_corrected"
  legacyId := none
  result := (.app2 .add (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1))) (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1))))) (.app2 .mul (.app2 .mul (.var "g") (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.var "b") (.int 0),
    .or (.ne (.var "g") (.int 0)) (.gt (.var "f") (.int 0))]
  offCutComplex := [.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")),
    .app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2))]}

/-- The heads that rule128_corrected may use. -/
def rule128_corrected.heads : List HeadSem := []

theorem rule127_by_parts (L : Laws I P) (A : ArctanCalc I) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule127.conditions rule127.body rule127.result rule127.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule127] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨he, p1, b0, c0, -⟩ := hc
  have hA : I.arctanDefined ((env "c" * t)) := by tauto
  have hP : P.powDefined (env "a" + env "b" * I.arctan ((env "c" * t))) (env "p") := by tauto
  have hl : I.lnDefined (env "f" + env "g" * t) := by tauto
  have h1 : env "d" + env "e" * t ^ 2 ≠ 0 := by tauto
  have hw := hasDerivAt_mul_const_left (env "c") t
  have g4 := (hasDerivAt_arctan_direct A hA).1
  have e1 : (1 + (env "c" * t) ^ 2)⁻¹ * env "c" = env "c" * (1 + env "c" ^ 2 * t ^ 2)⁻¹ := by
    rw [mul_pow]
    ring
  have eU : env "d" + env "e" * t ^ 2 = env "d" * (1 + env "c" ^ 2 * t ^ 2) := by rw [he]; ring
  have d0 : env "d" ≠ 0 := left_ne_zero_of_mul (eU ▸ h1)
  obtain ⟨g1, -, g3⟩ := hasDerivAt_pow_arctan_succ L A hw hA (a := env "a") (b := env "b") (p := env "p") hP
  obtain ⟨l1, l2⟩ := hasDerivAt_ln_linear lc hl
  rw [e1] at g3
  have k0 : env "b" * env "c" * env "d" * (env "p" + 1) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero b0 c0) d0) p1
  refine ⟨_, fun _ => -1 * env "g" * (env "b" * env "c" * env "d" * (env "p" + 1))⁻¹, _, fun v z => by ring, ((g3.fun_mul l2).const_mul ((env "b" * env "c" * env "d" * (env "p" + 1))⁻¹)),
    hasDerivAt_const _ _, by tauto, by tauto, ?_⟩
  beta_reduce
  generalize P.pow (env "a" + env "b" * I.arctan ((env "c" * t))) (env "p") = V
  generalize P.pow (env "a" + env "b" * I.arctan ((env "c" * t))) (env "p" + 1) = V'
  rw [eU]
  field_simp
  ring

theorem rule127_listRule115_by_parts (L : Laws I P) (A : ArctanCalc I) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule127_listRule115.conditions rule127_listRule115.body rule127_listRule115.result rule127_listRule115.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule127_listRule115] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨he, p1, b0, c0, -⟩ := hc
  have hA : I.arctanDefined ((env "c" * t)) := by tauto
  have hP : P.powDefined (env "a" + env "b" * I.arctan ((env "c" * t))) (env "p") := by tauto
  have hl : I.lnDefined (env "f" + env "g" * t) := by tauto
  have h1 : env "d" + env "e" * t ^ 2 ≠ 0 := by tauto
  have hw := hasDerivAt_mul_const_left (env "c") t
  have g4 := (hasDerivAt_arctan_direct A hA).1
  have e1 : (1 + (env "c" * t) ^ 2)⁻¹ * env "c" = env "c" * (1 + env "c" ^ 2 * t ^ 2)⁻¹ := by
    rw [mul_pow]
    ring
  have eU : env "d" + env "e" * t ^ 2 = env "d" * (1 + env "c" ^ 2 * t ^ 2) := by rw [he]; ring
  have d0 : env "d" ≠ 0 := left_ne_zero_of_mul (eU ▸ h1)
  obtain ⟨g1, -, g3⟩ := hasDerivAt_pow_arctan_succ L A hw hA (a := env "a") (b := env "b") (p := env "p") hP
  obtain ⟨l1, l2⟩ := hasDerivAt_ln_linear lc hl
  rw [e1] at g3
  have k0 : env "b" * env "c" * env "d" * (env "p" + 1) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero b0 c0) d0) p1
  refine ⟨_, fun _ => -1 * env "g" * (env "b" * env "c" * env "d" * (env "p" + 1))⁻¹, _, fun v z => by ring, ((g3.fun_mul l2).const_mul ((env "b" * env "c" * env "d" * (env "p" + 1))⁻¹)),
    hasDerivAt_const _ _, by tauto, by tauto, ?_⟩
  beta_reduce
  generalize P.pow (env "a" + env "b" * I.arctan ((env "c" * t))) (env "p") = V
  generalize P.pow (env "a" + env "b" * I.arctan ((env "c" * t))) (env "p" + 1) = V'
  rw [eU]
  field_simp
  ring

theorem rule128_corrected_by_parts (L : Laws I P) (A : ArctanCalc I) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule128_corrected.conditions rule128_corrected.body rule128_corrected.result rule128_corrected.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule128_corrected, rule128] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨he, p1, b0, -⟩ := hc
  have hA : I.arctanDefined ((env "c" * t)⁻¹) := by tauto
  have hP : P.powDefined (env "a" + env "b" * I.arctan ((env "c" * t)⁻¹)) (env "p") := by tauto
  have hl : I.lnDefined (env "f" + env "g" * t) := by tauto
  have h1 : env "d" + env "e" * t ^ 2 ≠ 0 := by tauto
  have q0 : env "c" * t ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have hw := (hasDerivAt_mul_const_left (env "c") t).fun_inv q0
  have g4 := (hasDerivAt_arctan_inv A q0 hA).1
  have e1 : (1 + (env "c" * t)⁻¹ ^ 2)⁻¹ * (-env "c" / (env "c" * t) ^ 2) = -env "c" * (1 + env "c" ^ 2 * t ^ 2)⁻¹ :=
    ((A.arctan _ hA).comp t hw).unique (hasDerivAt_arctan_inv A q0 hA).2
  have eU : env "d" + env "e" * t ^ 2 = env "d" * (1 + env "c" ^ 2 * t ^ 2) := by rw [he]; ring
  have d0 : env "d" ≠ 0 := left_ne_zero_of_mul (eU ▸ h1)
  obtain ⟨g1, -, g3⟩ := hasDerivAt_pow_arctan_succ L A hw hA (a := env "a") (b := env "b") (p := env "p") hP
  obtain ⟨l1, l2⟩ := hasDerivAt_ln_linear lc hl
  rw [e1] at g3
  have k0 : env "b" * env "c" * env "d" * (env "p" + 1) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero b0 c0) d0) p1
  refine ⟨_, fun _ => env "g" * (env "b" * env "c" * env "d" * (env "p" + 1))⁻¹, _, fun v z => by ring, ((g3.fun_mul l2).const_mul (-1 * (env "b" * env "c" * env "d" * (env "p" + 1))⁻¹)),
    hasDerivAt_const _ _, by tauto, by tauto, ?_⟩
  beta_reduce
  generalize P.pow (env "a" + env "b" * I.arctan ((env "c" * t)⁻¹)) (env "p") = V
  generalize P.pow (env "a" + env "b" * I.arctan ((env "c" * t)⁻¹)) (env "p" + 1) = V'
  rw [eU]
  field_simp
  ring

/-- `x^m`, `x^(m + 1)`, and `x^(m + 2)`. -/
theorem pow_shifts (L : Laws I P) {t m : 𝕜} (hx : P.powDefined t m) :
    P.powDefined t (m + 1) ∧ P.powDefined t (m + 2) ∧ P.pow t (m + 1) = P.pow t m * t ∧
      P.pow t (m + 2) = P.pow t m * t ^ 2 ∧ HasDerivAt (fun v => P.pow v (m + 1)) ((m + 1) * P.pow t m) t := by
  have h1 : P.powDefined t (m + 1) := L.dom_add_one.2 hx
  have h2 : P.powDefined t (m + 2) := by
    have := L.dom_add_one.2 h1
    rwa [show m + 1 + 1 = m + 2 by ring] at this
  have t0 : t ≠ 0 := L.pow.ne_zero _ _ hx
  refine ⟨h1, h2, L.pow_add_one t0, ?_, ?_⟩
  · rw [show m + 2 = m + 1 + 1 by ring, L.pow_add_one t0, L.pow_add_one t0]
    ring
  · exact (L.deriv_pow (p := m + 1) (hasDerivAt_id' t) (.inr h1)).congr_deriv (by
      rw [show m + 1 + -1 = m by ring, mul_one])

theorem rule146_by_parts [CharZero 𝕜] (L : Laws I P) (A : ArctanCalc I) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule146.conditions rule146.body rule146.result rule146.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule146] at hc ht ⊢
  read_rule at hc ht ⊢
  have hA : I.arctanDefined ((env "c" * t)) := by tauto
  have hl : I.lnDefined (env "f" + env "g" * t ^ 2) := by tauto
  obtain ⟨g4, hθ⟩ := hasDerivAt_arctan_direct A hA
  obtain ⟨l1, l2, l3⟩ := hasDerivAt_ln_quadratic lc hl
  have t1 := (hθ.const_mul (env "b")).const_add (env "a")
  have t2 := (l3.const_mul (env "e")).const_add (env "d")
  refine ⟨_, fun _ => -1 * 2 * env "e" * env "g", fun _ => -1 * env "b" * env "c", _, fun v z₁ z₂ => by ring,
    ((hasDerivAt_id' t).fun_mul t2).fun_mul t1, hasDerivAt_const _ _, hasDerivAt_const _ _, by tauto, by tauto, by tauto, ?_⟩
  beta_reduce
  field_simp
  ring

theorem rule147_by_parts [CharZero 𝕜] (L : Laws I P) (A : ArctanCalc I) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule147.conditions rule147.body rule147.result rule147.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule147] at hc ht ⊢
  read_rule at hc ht ⊢
  have hA : I.arctanDefined ((env "c" * t)⁻¹) := by tauto
  have hl : I.lnDefined (env "f" + env "g" * t ^ 2) := by tauto
  have q0 : env "c" * t ≠ 0 := by tauto
  obtain ⟨g4, hθ⟩ := hasDerivAt_arctan_inv A q0 hA
  obtain ⟨l1, l2, l3⟩ := hasDerivAt_ln_quadratic lc hl
  have t1 := (hθ.const_mul (env "b")).const_add (env "a")
  have t2 := (l3.const_mul (env "e")).const_add (env "d")
  refine ⟨_, fun _ => -1 * 2 * env "e" * env "g", fun _ => env "b" * env "c", _, fun v z₁ z₂ => by ring,
    ((hasDerivAt_id' t).fun_mul t2).fun_mul t1, hasDerivAt_const _ _, hasDerivAt_const _ _, by tauto, by tauto, by tauto, ?_⟩
  beta_reduce
  field_simp
  ring

theorem rule154_by_parts [CharZero 𝕜] (L : Laws I P) (A : ArctanCalc I) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule154.conditions rule154.body rule154.result rule154.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule154] at hc ht ⊢
  read_rule at hc ht ⊢
  have hA : I.arctanDefined ((env "c" * t)) := by tauto
  have hl : I.lnDefined (env "f" + env "g" * t ^ 2) := by tauto
  obtain ⟨g4, hθ⟩ := hasDerivAt_arctan_direct A hA
  obtain ⟨l1, l2, l3⟩ := hasDerivAt_ln_quadratic lc hl
  have t1 := (hθ.const_mul (env "b")).const_add (env "a")
  have t2 := (l3.const_mul (env "e")).const_add (env "d")
  obtain ⟨m1, -⟩ := hc
  have hx : P.powDefined t (env "m") := by tauto
  obtain ⟨x1, x2, x3, x4, x5⟩ := pow_shifts L hx
  refine ⟨_, fun _ => -1 * 2 * env "e" * env "g" * (env "m" + 1)⁻¹, fun _ => -1 * env "b" * env "c" * (env "m" + 1)⁻¹, _, fun v z₁ z₂ => by ring,
    ((x5.fun_mul t2).fun_mul t1).mul_const (env "m" + 1)⁻¹, hasDerivAt_const _ _, hasDerivAt_const _ _,
    by tauto, by tauto, by tauto, ?_⟩
  beta_reduce
  rw [x3, x4]
  generalize P.pow t (env "m") = X
  field_simp
  ring

theorem rule155_by_parts [CharZero 𝕜] (L : Laws I P) (A : ArctanCalc I) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule155.conditions rule155.body rule155.result rule155.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule155] at hc ht ⊢
  read_rule at hc ht ⊢
  have hA : I.arctanDefined ((env "c" * t)⁻¹) := by tauto
  have hl : I.lnDefined (env "f" + env "g" * t ^ 2) := by tauto
  have q0 : env "c" * t ≠ 0 := by tauto
  obtain ⟨g4, hθ⟩ := hasDerivAt_arctan_inv A q0 hA
  obtain ⟨l1, l2, l3⟩ := hasDerivAt_ln_quadratic lc hl
  have t1 := (hθ.const_mul (env "b")).const_add (env "a")
  have t2 := (l3.const_mul (env "e")).const_add (env "d")
  obtain ⟨m1, -⟩ := hc
  have hx : P.powDefined t (env "m") := by tauto
  obtain ⟨x1, x2, x3, x4, x5⟩ := pow_shifts L hx
  refine ⟨_, fun _ => -1 * 2 * env "e" * env "g" * (env "m" + 1)⁻¹, fun _ => env "b" * env "c" * (env "m" + 1)⁻¹, _, fun v z₁ z₂ => by ring,
    ((x5.fun_mul t2).fun_mul t1).mul_const (env "m" + 1)⁻¹, hasDerivAt_const _ _, hasDerivAt_const _ _,
    by tauto, by tauto, by tauto, ?_⟩
  beta_reduce
  rw [x3, x4]
  generalize P.pow t (env "m") = X
  field_simp
  ring

theorem rule161_by_parts [CharZero 𝕜] (L : Laws I P) (A : ArctanCalc I) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule161.conditions rule161.body rule161.result rule161.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule161] at hc ht ⊢
  read_rule at hc ht ⊢
  have hA : I.arctanDefined ((env "c" * t)⁻¹) := by tauto
  have hl : I.lnDefined (env "f" + env "g" * t ^ 2) := by tauto
  have q0 : env "c" * t ≠ 0 := by tauto
  obtain ⟨g4, hθ⟩ := hasDerivAt_arctan_inv A q0 hA
  obtain ⟨l1, l2, l3⟩ := hasDerivAt_ln_quadratic lc hl
  have t1 := (hθ.const_mul (env "b")).const_add (env "a")
  have t2 := (l3.const_mul (env "e")).const_add (env "d")
  obtain ⟨hg, g0⟩ := hc
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have f0 : env "f" ≠ 0 := right_ne_zero_of_mul (hg ▸ g0)
  have k0 : ¬2 * env "g" = 0 := mul_ne_zero two_ne_zero g0
  refine ⟨_, fun _ => env "b" * (env "c")⁻¹, fun _ => -1 * (env "b" * env "c" * env "e"), _, fun v z₁ z₂ => by ring,
    (((l2.fun_mul t2).fun_mul (t1.fun_pow 2)).mul_const (2 * env "g")⁻¹).fun_add
      ((((hasDerivAt_pow 2 t).const_mul (-1 * env "e")).fun_mul (t1.fun_pow 2)).mul_const (2 : 𝕜)⁻¹),
    hasDerivAt_const _ _, hasDerivAt_const _ _, by tauto, by tauto, by tauto, ?_⟩
  beta_reduce
  have eU : env "f" + env "g" * t ^ 2 = env "f" * (1 + env "c" ^ 2 * t ^ 2) := by rw [hg]; ring
  rw [eU] at l1 ⊢
  rw [hg]
  push_cast
  field_simp
  ring

theorem rule127_v2fractional_real : CRule.HoldsFX rule127.heads rule127 .real :=
  ⟨by simp [Supported, rule127.heads], fun E _ => rule127_by_parts (Laws.realWith E) (ArctanCalc.realWith E) (LogCalc.realWith E)⟩

/-- Off the branch cuts of the logarithm and the arctangent, over ℂ. -/
theorem rule127_v2fractional_complex : CRule.HoldsFX rule127.heads rule127 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule127.heads])
    (fun E _ => cutThin_cons (fun env _ => cutThin_arctan _ env (by simp)) fun env hc t hF =>
      thin_linear (by decide) (by
        have hc := (Laws.complexWith E).conds hc
        simp only [rule127] at hc
        read_rule at hc
        exact hc.2.2.2.2) hF)
    fun E _ => rule127_by_parts (Laws.offLog E) (ArctanCalc.offLog E) (LogCalc.offLog E)

theorem rule127_listRule115_v2fractional_real : CRule.HoldsFX rule127_listRule115.heads rule127_listRule115 .real :=
  ⟨by simp [Supported, rule127_listRule115.heads], fun E _ => rule127_listRule115_by_parts (Laws.realWith E) (ArctanCalc.realWith E) (LogCalc.realWith E)⟩

/-- Off the branch cuts of the logarithm and the arctangent, over ℂ. -/
theorem rule127_listRule115_v2fractional_complex : CRule.HoldsFX rule127_listRule115.heads rule127_listRule115 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule127_listRule115.heads])
    (fun E _ => cutThin_cons (fun env _ => cutThin_arctan _ env (by simp)) fun env hc t hF =>
      thin_linear (by decide) (by
        have hc := (Laws.complexWith E).conds hc
        simp only [rule127_listRule115] at hc
        read_rule at hc
        exact hc.2.2.2.2) hF)
    fun E _ => rule127_listRule115_by_parts (Laws.offLog E) (ArctanCalc.offLog E) (LogCalc.offLog E)

theorem rule128_corrected_v2fractional_real : CRule.HoldsFX rule128_corrected.heads rule128_corrected .real :=
  ⟨by simp [Supported, rule128_corrected.heads], fun E _ => rule128_corrected_by_parts (Laws.realWith E) (ArctanCalc.realWith E) (LogCalc.realWith E)⟩

/-- Off the branch cuts of the logarithm and the arctangent, over ℂ. -/
theorem rule128_corrected_v2fractional_complex : CRule.HoldsFX rule128_corrected.heads rule128_corrected .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule128_corrected.heads])
    (fun E _ => cutThin_cons (fun env _ => cutThin_arccot (by decide) env (by simp)) fun env hc t hF =>
      thin_linear (by decide) (by
        have hc := (Laws.complexWith E).conds hc
        simp only [rule128_corrected] at hc
        read_rule at hc
        exact hc.2.2.2) hF)
    fun E _ => rule128_corrected_by_parts (Laws.offLog E) (ArctanCalc.offLog E) (LogCalc.offLog E)

theorem rule146_v2fractional_real : CRule.HoldsFX rule146.heads rule146 .real :=
  ⟨by simp [Supported, rule146.heads], fun E _ => rule146_by_parts (Laws.realWith E) (ArctanCalc.realWith E) (LogCalc.realWith E)⟩

/-- Off the branch cuts of the logarithm and the arctangent, over ℂ. -/
theorem rule146_v2fractional_complex : CRule.HoldsFX rule146.heads rule146 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule146.heads])
    (fun E _ => cutThin_cons (fun env _ => cutThin_arctan _ env (by simp)) fun env hc t hF =>
      thin_quadratic (by decide) (by
        have hc := (Laws.complexWith E).conds hc
        simp only [rule146] at hc
        read_rule at hc
        exact hc) hF)
    fun E _ => rule146_by_parts (Laws.offLog E) (ArctanCalc.offLog E) (LogCalc.offLog E)

theorem rule147_v2fractional_real : CRule.HoldsFX rule147.heads rule147 .real :=
  ⟨by simp [Supported, rule147.heads], fun E _ => rule147_by_parts (Laws.realWith E) (ArctanCalc.realWith E) (LogCalc.realWith E)⟩

/-- Off the branch cuts of the logarithm and the arctangent, over ℂ. -/
theorem rule147_v2fractional_complex : CRule.HoldsFX rule147.heads rule147 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule147.heads])
    (fun E _ => cutThin_cons (fun env _ => cutThin_arccot (by decide) env (by simp)) fun env hc t hF =>
      thin_quadratic (by decide) (by
        have hc := (Laws.complexWith E).conds hc
        simp only [rule147] at hc
        read_rule at hc
        exact hc) hF)
    fun E _ => rule147_by_parts (Laws.offLog E) (ArctanCalc.offLog E) (LogCalc.offLog E)

theorem rule154_v2fractional_real : CRule.HoldsFX rule154.heads rule154 .real :=
  ⟨by simp [Supported, rule154.heads], fun E _ => rule154_by_parts (Laws.realWith E) (ArctanCalc.realWith E) (LogCalc.realWith E)⟩

/-- Off the branch cuts of the logarithm and the arctangent, over ℂ. -/
theorem rule154_v2fractional_complex : CRule.HoldsFX rule154.heads rule154 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule154.heads])
    (fun E _ => cutThin_cons (fun env _ => cutThin_arctan _ env (by simp)) fun env hc t hF =>
      thin_quadratic (by decide) (by
        have hc := (Laws.complexWith E).conds hc
        simp only [rule154] at hc
        read_rule at hc
        exact hc.2) hF)
    fun E _ => rule154_by_parts (Laws.offLog E) (ArctanCalc.offLog E) (LogCalc.offLog E)

theorem rule155_v2fractional_real : CRule.HoldsFX rule155.heads rule155 .real :=
  ⟨by simp [Supported, rule155.heads], fun E _ => rule155_by_parts (Laws.realWith E) (ArctanCalc.realWith E) (LogCalc.realWith E)⟩

/-- Off the branch cuts of the logarithm and the arctangent, over ℂ. -/
theorem rule155_v2fractional_complex : CRule.HoldsFX rule155.heads rule155 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule155.heads])
    (fun E _ => cutThin_cons (fun env _ => cutThin_arccot (by decide) env (by simp)) fun env hc t hF =>
      thin_quadratic (by decide) (by
        have hc := (Laws.complexWith E).conds hc
        simp only [rule155] at hc
        read_rule at hc
        exact hc.2) hF)
    fun E _ => rule155_by_parts (Laws.offLog E) (ArctanCalc.offLog E) (LogCalc.offLog E)

theorem rule161_v2fractional_real : CRule.HoldsFX rule161.heads rule161 .real :=
  ⟨by simp [Supported, rule161.heads], fun E _ => rule161_by_parts (Laws.realWith E) (ArctanCalc.realWith E) (LogCalc.realWith E)⟩

/-- Off the branch cuts of the logarithm and the arctangent, over ℂ. -/
theorem rule161_v2fractional_complex : CRule.HoldsFX rule161.heads rule161 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule161.heads])
    (fun E _ => cutThin_cons (fun env _ => cutThin_arccot (by decide) env (by simp)) fun env hc t hF =>
      thin_quadratic (by decide) (by
        have hc := (Laws.complexWith E).conds hc
        simp only [rule161] at hc
        read_rule at hc
        exact .inl hc.2) hF)
    fun E _ => rule161_by_parts (Laws.offLog E) (ArctanCalc.offLog E) (LogCalc.offLog E)

end OSR.Rubi.S5_3_4
