module

public import OSR.Rubi.C5.S5_3_2.Stated
public import OSR.Toolkit.ArctanPowers

@[expose] public section

/-!
# Rubi section 5.3.2: powers of `x` times powers of `a + b arctan (c x^n)`, by parts
-/

namespace OSR.Rubi.S5_3_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule7_parts (L : Laws I P) (A : ArctanCalc I) (env : String → 𝕜) (hc : Conds I P env rule7.conditions) (t : 𝕜)
    (ht : Dom I P (Function.update env "x" t) rule7.body) : ∃ (A φ : 𝕜 → 𝕜) (A' : 𝕜),
      (∀ v z : 𝕜, val I P (Function.update (fun k => if k = "I1" then z else env k) "x" v) rule7.result = A v + φ v * z) ∧
      HasDerivAt A A' t ∧ HasDerivAt φ 0 t ∧ (∀ i ∈ rule7.integrals, Dom I P (Function.update env "x" t) i.2) ∧
      (∀ z : 𝕜, Dom I P (Function.update (fun k => if k = "I1" then z else env k) "x" t) rule7.result) ∧
      ∀ i ∈ rule7.integrals, A' + φ t * val I P (Function.update env "x" t) i.2 = val I P (Function.update env "x" t) rule7.body := by
  simp only [rule7, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, ⟨⟨hx, hA⟩, hP⟩⟩ := ht
  have m0 := hc.1
  obtain ⟨h2, -, t0, -⟩ := L.monomial (env "c") hx
  have h3 : P.powDefined t (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have h4 : P.pow t (env "m" + 1) = P.pow t (env "m") * t := by simpa using L.pow.pow_add_int t (env "m") 1 t0
  have h5 := L.alg.add _ _ _ hm hx
  have h6 : HasDerivAt (fun v => P.pow v (env "m" + 1)) ((env "m" + 1) * P.pow t (env "m")) t :=
    (L.deriv_pow (hasDerivAt_id' t) (.inr h3)).congr_deriv (by simp)
  obtain ⟨g1, g2, g3⟩ := L.arctan_monomial A (a := env "a") (b := env "b") (c := env "c") (n := env "n") (p := env "p") hx hA hP
  refine ⟨_, fun _ => -1 * env "b" * env "c" * env "n" * env "p" * (env "m" + 1)⁻¹, _, fun v z => by ring, (h6.fun_mul g3).mul_const (env "m" + 1)⁻¹,
    hasDerivAt_const _ _, by simp only [mul_one]; tauto, by tauto, ?_⟩
  simp only [mul_one]
  rw [h4, h5.2]
  generalize P.pow (env "a" + env "b" * I.arctan (env "c" * P.pow t (env "n"))) (env "p" + -1) = q at *
  generalize P.pow (env "a" + env "b" * I.arctan (env "c" * P.pow t (env "n"))) (env "p") = u at *
  generalize (1 + env "c" ^ 2 * P.pow t (2 * env "n")) = z at *
  field_simp
  ring

theorem rule8_parts (L : Laws I P) (A : ArctanCalc I) (env : String → 𝕜) (hc : Conds I P env rule8.conditions) (t : 𝕜)
    (ht : Dom I P (Function.update env "x" t) rule8.body) : ∃ (A φ : 𝕜 → 𝕜) (A' : 𝕜),
      (∀ v z : 𝕜, val I P (Function.update (fun k => if k = "I1" then z else env k) "x" v) rule8.result = A v + φ v * z) ∧
      HasDerivAt A A' t ∧ HasDerivAt φ 0 t ∧ (∀ i ∈ rule8.integrals, Dom I P (Function.update env "x" t) i.2) ∧
      (∀ z : 𝕜, Dom I P (Function.update (fun k => if k = "I1" then z else env k) "x" t) rule8.result) ∧
      ∀ i ∈ rule8.integrals, A' + φ t * val I P (Function.update env "x" t) i.2 = val I P (Function.update env "x" t) rule8.body := by
  simp only [rule8, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, ⟨⟨⟨hx, w0⟩, hA⟩, hP⟩⟩ := ht
  have m0 := hc.1
  obtain ⟨h2, -, t0, -⟩ := L.monomial (env "c") hx
  have h3 : P.powDefined t (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have h4 : P.pow t (env "m" + 1) = P.pow t (env "m") * t := by simpa using L.pow.pow_add_int t (env "m") 1 t0
  have h5 := L.alg.add _ _ _ hm hx
  have h6 : HasDerivAt (fun v => P.pow v (env "m" + 1)) ((env "m" + 1) * P.pow t (env "m")) t :=
    (L.deriv_pow (hasDerivAt_id' t) (.inr h3)).congr_deriv (by simp)
  obtain ⟨g1, g2, g3⟩ := L.arccot_monomial A (a := env "a") (b := env "b") (c := env "c") (n := env "n") (p := env "p") hx w0 hA hP
  refine ⟨_, fun _ => env "b" * env "c" * env "n" * env "p" * (env "m" + 1)⁻¹, _, fun v z => by ring, (h6.fun_mul g3).mul_const (env "m" + 1)⁻¹,
    hasDerivAt_const _ _, by simp only [mul_one]; tauto, by tauto, ?_⟩
  simp only [mul_one]
  rw [h4, h5.2]
  generalize P.pow (env "a" + env "b" * I.arctan (env "c" * P.pow t (env "n"))⁻¹) (env "p" + -1) = q at *
  generalize P.pow (env "a" + env "b" * I.arctan (env "c" * P.pow t (env "n"))⁻¹) (env "p") = u at *
  generalize (1 + env "c" ^ 2 * P.pow t (2 * env "n")) = z at *
  field_simp
  ring

theorem rule16_same (L : Laws I P) : AntiderivRecHoldsF I P "x" rule16.conditions rule16.body rule16.result rule16.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule16] at ht ⊢
  read_rule at ht ⊢
  obtain ⟨hm, ⟨⟨hx, w0⟩, hA⟩, hP⟩ := ht
  have h1 := L.alg.mul_int t (env "n") (-1) hx
  rw [show env "n" * ((-1 : ℤ) : 𝕜) = -1 * env "n" by push_cast; ring, zpow_neg_one] at h1
  have e : (P.pow t (env "n"))⁻¹ * (env "c")⁻¹ = (env "c" * P.pow t (env "n"))⁻¹ := by rw [mul_inv, mul_comm]
  have c0 := left_ne_zero_of_mul w0
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  · rw [h1.2, e]
    tauto
  · rw [h1.2, e]
    ring

end

theorem rule7_v2fractional_real : CRule.HoldsFX rule7.heads rule7 .real :=
  ⟨by simp [Supported, rule7.heads], fun E _ => (Laws.realWith E).rec_one fun env hc t hF => by
    obtain ⟨A, φ, A', h1, h2, h3, h4, h5, h6⟩ := rule7_parts (Laws.realWith E) (ArctanCalc.realWith E) env hc t hF.self_of_nhds
    exact ⟨A, φ, A', h1, h2, h3, h4 _ (List.mem_singleton_self _), h5, h6 _ (List.mem_singleton_self _)⟩⟩

/-- Off the branch cut of the arctangent. -/
theorem rule7_v2fractional_complex : CRule.HoldsFX rule7.heads rule7 .complex :=
  holdsFX_offCut_near_rec (n := "I1") (by decide) rfl (by simp [Supported, rule7.heads])
    (fun E _ => (cutThin_arctan_monomial (fun env hc => by
      simp only [rule7] at hc
      read_rule at hc
      exact hc.2) fun env t ht => by
      simp only [rule7] at ht
      read_rule at ht
      exact ht.2.1.1).1) fun E _ env hc t hF => by
    obtain ⟨A, φ, A', h1, h2, h3, h4, h5, h6⟩ := rule7_parts (Laws.offLog E) (ArctanCalc.offLog E) env hc t hF.self_of_nhds.1
    exact ⟨A, φ, A', h1, h2, h3, h4 _ (List.mem_singleton_self _), h5, h6 _ (List.mem_singleton_self _)⟩

theorem rule8_v2fractional_real : CRule.HoldsFX rule8.heads rule8 .real :=
  ⟨by simp [Supported, rule8.heads], fun E _ => (Laws.realWith E).rec_one fun env hc t hF => by
    obtain ⟨A, φ, A', h1, h2, h3, h4, h5, h6⟩ := rule8_parts (Laws.realWith E) (ArctanCalc.realWith E) env hc t hF.self_of_nhds
    exact ⟨A, φ, A', h1, h2, h3, h4 _ (List.mem_singleton_self _), h5, h6 _ (List.mem_singleton_self _)⟩⟩

/-- Off the branch cut of the arctangent. -/
theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex :=
  holdsFX_offCut_near_rec (n := "I1") (by decide) rfl (by simp [Supported, rule8.heads])
    (fun E _ => (cutThin_arccot_monomial (fun env hc => by
      simp only [rule8] at hc
      read_rule at hc
      exact hc.2.imp id fun h => by simpa [inv_pow] using h.2) fun env t ht => by
      simp only [rule8] at ht
      read_rule at ht
      exact ht.2.1.1).1) fun E _ env hc t hF => by
    obtain ⟨A, φ, A', h1, h2, h3, h4, h5, h6⟩ := rule8_parts (Laws.offLog E) (ArctanCalc.offLog E) env hc t hF.self_of_nhds.1
    exact ⟨A, φ, A', h1, h2, h3, h4 _ (List.mem_singleton_self _), h5, h6 _ (List.mem_singleton_self _)⟩

/-- The heads `rule16` uses. -/
def rule16.heads : List HeadSem := []

theorem rule16_v2fractional_real : CRule.HoldsFX rule16.heads rule16 .real :=
  ⟨by simp [Supported, rule16.heads], fun E _ => rule16_same (Laws.realWith E)⟩

theorem rule16_v2fractional_complex : CRule.HoldsFX rule16.heads rule16 .complex :=
  ⟨by simp [Supported, rule16.heads], fun E _ => rule16_same (Laws.complexWith E)⟩

end OSR.Rubi.S5_3_2
