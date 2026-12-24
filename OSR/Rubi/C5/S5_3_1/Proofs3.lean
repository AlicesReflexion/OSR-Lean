module

public import OSR.Rubi.C5.S5_3_1.Stated
public import OSR.Toolkit.ArctanPowers

@[expose] public section

/-!
# Rubi section 5.3.1: powers of `a + b arctan (c x^n)`, by parts
-/

namespace OSR.Rubi.S5_3_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule1_parts (L : Laws I P) (A : ArctanCalc I) (env : String → 𝕜) (hc : Conds I P env rule1.conditions) (t : 𝕜)
    (ht : Dom I P (Function.update env "x" t) rule1.body) : ∃ (A φ : 𝕜 → 𝕜) (A' : 𝕜),
      (∀ v z : 𝕜, val I P (Function.update (fun k => if k = "I1" then z else env k) "x" v) rule1.result = A v + φ v * z) ∧
      HasDerivAt A A' t ∧ HasDerivAt φ 0 t ∧ (∀ i ∈ rule1.integrals, Dom I P (Function.update env "x" t) i.2) ∧
      (∀ z : 𝕜, Dom I P (Function.update (fun k => if k = "I1" then z else env k) "x" t) rule1.result) ∧
      ∀ i ∈ rule1.integrals, A' + φ t * val I P (Function.update env "x" t) i.2 = val I P (Function.update env "x" t) rule1.body := by
  simp only [rule1, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hx, hA⟩, hP⟩ := ht
  obtain ⟨h2, -, t0, -⟩ := L.monomial (env "c") hx
  obtain ⟨g1, g2, g3⟩ := L.arctan_monomial A (a := env "a") (b := env "b") (c := env "c") (n := env "n") (p := env "p") hx hA hP
  refine ⟨_, fun _ => -1 * env "b" * env "c" * env "n" * env "p", _, fun v z => by ring, (hasDerivAt_id' t).fun_mul g3,
    hasDerivAt_const _ _, by simp only [mul_one]; tauto, by tauto, ?_⟩
  simp only [mul_one]
  generalize P.pow (env "a" + env "b" * I.arctan (env "c" * P.pow t (env "n"))) (env "p" + -1) = q at *
  generalize P.pow (env "a" + env "b" * I.arctan (env "c" * P.pow t (env "n"))) (env "p") = u at *
  generalize (1 + env "c" ^ 2 * P.pow t (2 * env "n")) = z at *
  field_simp
  ring

theorem rule2_parts (L : Laws I P) (A : ArctanCalc I) (env : String → 𝕜) (hc : Conds I P env rule2.conditions) (t : 𝕜)
    (ht : Dom I P (Function.update env "x" t) rule2.body) : ∃ (A φ : 𝕜 → 𝕜) (A' : 𝕜),
      (∀ v z : 𝕜, val I P (Function.update (fun k => if k = "I1" then z else env k) "x" v) rule2.result = A v + φ v * z) ∧
      HasDerivAt A A' t ∧ HasDerivAt φ 0 t ∧ (∀ i ∈ rule2.integrals, Dom I P (Function.update env "x" t) i.2) ∧
      (∀ z : 𝕜, Dom I P (Function.update (fun k => if k = "I1" then z else env k) "x" t) rule2.result) ∧
      ∀ i ∈ rule2.integrals, A' + φ t * val I P (Function.update env "x" t) i.2 = val I P (Function.update env "x" t) rule2.body := by
  simp only [rule2, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hx, w0⟩, hA⟩, hP⟩ := ht
  obtain ⟨h2, -, t0, -⟩ := L.monomial (env "c") hx
  obtain ⟨g1, g2, g3⟩ := L.arccot_monomial A (a := env "a") (b := env "b") (c := env "c") (n := env "n") (p := env "p") hx w0 hA hP
  refine ⟨_, fun _ => env "b" * env "c" * env "n" * env "p", _, fun v z => by ring, (hasDerivAt_id' t).fun_mul g3,
    hasDerivAt_const _ _, by simp only [mul_one]; tauto, by tauto, ?_⟩
  simp only [mul_one]
  generalize P.pow (env "a" + env "b" * I.arctan (env "c" * P.pow t (env "n"))⁻¹) (env "p" + -1) = q at *
  generalize P.pow (env "a" + env "b" * I.arctan (env "c" * P.pow t (env "n"))⁻¹) (env "p") = u at *
  generalize (1 + env "c" ^ 2 * P.pow t (2 * env "n")) = z at *
  field_simp
  ring

end

theorem rule1_v2fractional_real : CRule.HoldsFX rule1.heads rule1 .real :=
  ⟨by simp [Supported, rule1.heads], fun E _ => (Laws.realWith E).rec_one fun env hc t hF => by
    obtain ⟨A, φ, A', h1, h2, h3, h4, h5, h6⟩ := rule1_parts (Laws.realWith E) (ArctanCalc.realWith E) env hc t hF.self_of_nhds
    exact ⟨A, φ, A', h1, h2, h3, h4 _ (List.mem_singleton_self _), h5, h6 _ (List.mem_singleton_self _)⟩⟩

/-- Off the branch cut of the arctangent. -/
theorem rule1_v2fractional_complex : CRule.HoldsFX rule1.heads rule1 .complex :=
  holdsFX_offCut_near_rec (n := "I1") (by decide) rfl (by simp [Supported, rule1.heads])
    (fun E _ => (cutThin_arctan_monomial (fun env hc => by
      simp only [rule1] at hc
      read_rule at hc
      exact hc) fun env t ht => by
      simp only [rule1] at ht
      read_rule at ht
      exact ht.1.1).1) fun E _ env hc t hF => by
    obtain ⟨A, φ, A', h1, h2, h3, h4, h5, h6⟩ := rule1_parts (Laws.offLog E) (ArctanCalc.offLog E) env hc t hF.self_of_nhds.1
    exact ⟨A, φ, A', h1, h2, h3, h4 _ (List.mem_singleton_self _), h5, h6 _ (List.mem_singleton_self _)⟩

theorem rule2_v2fractional_real : CRule.HoldsFX rule2.heads rule2 .real :=
  ⟨by simp [Supported, rule2.heads], fun E _ => (Laws.realWith E).rec_one fun env hc t hF => by
    obtain ⟨A, φ, A', h1, h2, h3, h4, h5, h6⟩ := rule2_parts (Laws.realWith E) (ArctanCalc.realWith E) env hc t hF.self_of_nhds
    exact ⟨A, φ, A', h1, h2, h3, h4 _ (List.mem_singleton_self _), h5, h6 _ (List.mem_singleton_self _)⟩⟩

/-- Off the branch cut of the arctangent. -/
theorem rule2_v2fractional_complex : CRule.HoldsFX rule2.heads rule2 .complex :=
  holdsFX_offCut_near_rec (n := "I1") (by decide) rfl (by simp [Supported, rule2.heads])
    (fun E _ => (cutThin_arccot_monomial (fun env hc => by
      simp only [rule2] at hc
      read_rule at hc
      exact hc.imp id fun h => by simpa [inv_pow] using h.2) fun env t ht => by
      simp only [rule2] at ht
      read_rule at ht
      exact ht.1.1).1) fun E _ env hc t hF => by
    obtain ⟨A, φ, A', h1, h2, h3, h4, h5, h6⟩ := rule2_parts (Laws.offLog E) (ArctanCalc.offLog E) env hc t hF.self_of_nhds.1
    exact ⟨A, φ, A', h1, h2, h3, h4 _ (List.mem_singleton_self _), h5, h6 _ (List.mem_singleton_self _)⟩

end OSR.Rubi.S5_3_1
