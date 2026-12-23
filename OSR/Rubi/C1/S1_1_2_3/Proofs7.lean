module

public import OSR.Toolkit.ErrorFunctions
public import OSR.Toolkit.Hypergeometric2F1Calc
public import OSR.Toolkit.BranchCuts
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_2_3.Stated5
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_2_3

/-! ### Off the branch cuts -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule14` over ℂ, off the branch cut of the hypergeometric function. -/
theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex := by
  refine ⟨by simp [Supported, rule14.heads, Heads.hypergeometric2F1], fun E hE => ?_⟩
  have K := PowerCalc.complexWith E
  have R := RootCalc.complex E
  have H := Hyp2F1Calc.complex (E := E) (l := rule14.heads) (by simp [rule14.heads]) hE
  have hpq : ∀ {env : String → ℂ}, (∀ c ∈ rule14.conditions, CondF (Interp.complex.withExt E)
      (PowerExt.complexWith E) env c) → ∃ n : ℤ, env "p" = n ∧ env "q" = -n - 1 - 1 / 2 := by
    intro env hcs
    obtain ⟨-, n, hn⟩ := hcs (.int (.var "p")) (by simp [rule14])
    have hn : env "p" = n := (intValue?_eq _ _).1 hn
    have h2 := hcs (rule14.conditions[1]) (by simp [rule14])
    simp only [rule14, CondF, DefinedF, evalF, List.getElem_cons_succ, List.getElem_cons_zero,
      Int.cast_ofNat, Int.cast_one, Int.cast_zero] at h2
    exact ⟨n, hn, by linear_combination (1 / 2) * h2.2.2 - hn⟩
  have key : ∀ (env : String → ℂ) (n : ℤ) (v : ℂ), env "p" = n → env "q" = -n - 1 - 1 / 2 →
      (0 > n) → DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E)
        (Function.update env "x" v) rule14.body →
      env "a" + env "b" * v ^ 2 ≠ 0 ∧ env "c" + env "d" * v ^ 2 ∈ Complex.slitPlane := by
    intro env n v hn hq hn0 hv
    simp only [rule14, DefinedF, evalF, Function.update_self, ne_eq, String.reduceEq,
      not_false_eq_true, Function.update_of_ne, Int.cast_ofNat, K.pow_two, Expr.closed,
      Bool.false_eq_true, false_and, false_or] at hv
    refine ⟨K.ne_zero _ _ hv.1.2.2, ?_⟩
    refine hv.2.2.2.resolve_right fun h => ?_
    obtain ⟨-, k, hk⟩ := h
    rw [hq] at hk
    exact one_half_ne_int (𝕜 := ℂ) (-n - 1 - k) (by push_cast; linear_combination -hk)
  have neg : ∀ {env : String → ℂ} {n : ℤ}, (∀ c ∈ rule14.conditions, CondF
      (Interp.complex.withExt E) (PowerExt.complexWith E) env c) → env "p" = n → 0 > n := by
    intro env n hcs hn
    have h := hcs (.gt (.int 0) (.var "p")) (by simp [rule14])
    simp only [CondF, DefinedF, evalF, hn, Int.cast_zero, true_and] at h
    simpa [Interp.withExt, Interp.complex] using h
  refine ⟨show CutThin _ _ "x" rule14.conditions rule14.body _ from
      cutThin_of_varies fun env hcs t hF e he => ?_,
    show AntiderivHoldsUnderF _ _ "x" rule14.conditions (cutAway rule14.body _) rule14.result from
      antiderivHoldsUnderF_cutAway half_complex fun env hcs t hF => ?_⟩
  · obtain rfl := List.mem_singleton.1 he
    have ha := ne_of_condF hcs "a" (by simp [rule14])
    have hc := ne_of_condF hcs "c" (by simp [rule14])
    obtain ⟨n, hn, hq⟩ := hpq hcs
    have hC := hF.mono fun v hv =>
      Complex.slitPlane_ne_zero (key env n v hn hq (neg hcs hn) hv).2
    have h : env "b" * env "c" + -(env "a" * env "d") ≠ 0 := by
      have := hcs (rule14.conditions[0]) (by simp [rule14])
      simpa [rule14, CondF, DefinedF, evalF] using this
    exact ⟨hC.mono fun v hv => by simp [DefinedF, evalF, K.pow_two, ha, hv],
      (Varies.quadratic_ratio ha hc h hC).congr fun v => by
        simp [evalF, K.pow_two, K.pow_neg_one]⟩
  · have ha := ne_of_condF hcs "a" (by simp [rule14])
    have hc := ne_of_condF hcs "c" (by simp [rule14])
    obtain ⟨n, hn, hq⟩ := hpq hcs
    have hn0 := neg hcs hn
    let A := fun v : ℂ => env "a" + env "b" * v ^ 2
    let C := fun v : ℂ => env "c" + env "d" * v ^ 2
    let z := fun v : ℂ => -(env "b" * env "c" + -(env "a" * env "d")) * v ^ 2 * (env "a" * C v)⁻¹
    have hz1 : ∀ v, C v ≠ 0 → 1 - z v = env "c" * A v * (env "a" * C v)⁻¹ := fun v hv => by
      have hv' : env "c" + env "d" * v ^ 2 ≠ 0 := hv
      simp only [z, A, C]
      field_simp
      ring
    have hall : ∀ᶠ v in 𝓝 t, A v ≠ 0 ∧ C v ∈ Complex.slitPlane ∧ 1 - z v ∈ Complex.slitPlane :=
      hF.mono fun v hv => by
        obtain ⟨h1, h2⟩ := key env n v hn hq hn0 hv.1
        have h3 := (hv.2 _ (List.mem_singleton.2 rfl)).2
        refine ⟨h1, h2, ?_⟩
        rw [hz1 v (Complex.slitPlane_ne_zero h2)]
        simpa [evalF, K.pow_two, K.pow_neg_one] using h3
    obtain ⟨hA0, hC, hz⟩ := hall.self_of_nhds
    have hC0 := Complex.slitPlane_ne_zero hC
    have hz0 := Complex.slitPlane_ne_zero hz
    have e3 : (3 : ℂ) * 2⁻¹ = 1 / 2 + 1 := by norm_num
    have hb : ¬NonposInt (1 / 2 : ℂ) := Hyp2F1Calc.half_not_nonposInt (by norm_num)
    obtain ⟨F', d1, d2⟩ := H.deriv (-env "p") (1 / 2) (z t) hb (Or.inl hz)
    let rt := fun u : ℂ => (Interp.complex.withExt E).root u 2
    have rdef : ∀ u ∈ Complex.slitPlane, (Interp.complex.withExt E).rootDefined u 2 := fun u hu => by
      exact ⟨(intValue?_eq _ _).2 (by norm_num), Or.inl hu⟩
    have sC : rt (C t) ^ 2 = C t := R.sq _ (rdef _ hC)
    have nC : rt (C t) ≠ 0 := fun e => hC0 (by rw [← sC, e]; ring)
    have dC : HasDerivAt C (env "d" * (2 * t)) t := by
      exact ((((hasDerivAt_id' t).fun_pow 2).const_mul (env "d")).const_add (env "c")).congr_deriv
        (by simp)
    have dz : HasDerivAt z (-(env "b" * env "c" + -(env "a" * env "d")) * (2 * env "c" * t) *
        (env "a" * C t ^ 2)⁻¹) t := by
      refine ((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_mul ((dC.const_mul (env "a")).fun_inv
        (mul_ne_zero ha hC0))).congr_deriv ?_
      have hv' : env "c" + env "d" * t ^ 2 ≠ 0 := hC0
      simp only [C]
      field_simp
      ring
    have hres : ∀ v, evalF (Interp.complex.withExt E) (PowerExt.complexWith E)
        (Function.update env "x" v) rule14.result = env "a" ^ n * v * (env "c" ^ (n + 1) *
          rt (C v))⁻¹ * OSR.Toolkit.hypergeometric2F1 (-env "p") (1 / 2) (1 / 2 + 1) (z v) := fun v => by
      have p1 : (PowerExt.complexWith E).pow (env "a") (env "p") = env "a" ^ n := by
        rw [hn]; exact Complex.cpow_intCast _ _
      have p2 : (PowerExt.complexWith E).pow (env "c") (env "p" + 1) = env "c" ^ (n + 1) := by
        rw [hn, show (n : ℂ) + 1 = ((n + 1 : ℤ) : ℂ) by push_cast; ring]
        exact Complex.cpow_intCast _ _
      have q1 : (1 : ℂ) * 2⁻¹ = 1 / 2 := by norm_num
      have q2 : -1 * env "p" = -env "p" := by ring
      have q4 : -1 * (env "b" * env "c" + -1 * env "a" * env "d") * v ^ 2 *
          (env "a" * (env "c" + env "d" * v ^ 2))⁻¹ = z v := by simp only [z, C]; ring
      rw [H.symm _ _ _ _ (Or.inl rfl)]
      simp only [rule14, evalF, evalArgsF, H.head, Function.update_self, ne_eq, String.reduceEq,
        not_false_eq_true, Function.update_of_ne, K.pow_two, K.pow_neg_one, Int.cast_ofNat,
        Int.cast_neg, Int.cast_one]
      rw [p1, p2, q1, q2, e3, q4]
    refine ⟨hall.mono fun v hv => ?_, ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hv
      have h2' := Complex.slitPlane_ne_zero h2
      have q2 : -1 * env "p" = -env "p" := by ring
      have q4 : -1 * (env "b" * env "c" + -1 * env "a" * env "d") * v ^ 2 *
          (env "a" * (env "c" + env "d" * v ^ 2))⁻¹ = z v := by simp only [z, C]; ring
      have q1 : (1 : ℂ) * 2⁻¹ = 1 / 2 := by norm_num
      have w1 : (PowerExt.complexWith E).powDefined (env "a") (env "p") := Or.inr ⟨ha, n, hn⟩
      have w2 : (PowerExt.complexWith E).powDefined (env "c") (env "p" + 1) :=
        Or.inr ⟨hc, n + 1, by rw [hn]; push_cast; ring⟩
      have w3 : (PowerExt.complexWith E).pow (env "c") (env "p" + 1) ≠ 0 := fun h =>
        hc ((Complex.cpow_eq_zero_iff _ _).1 h).1
      have w4 : (Interp.complex.withExt E).root (C v) 2 ≠ 0 := fun e => h2' (by
        rw [← R.sq _ (rdef _ h2), e]; ring)
      have w5 : Hypergeometric2F1Domain (fun z => 1 - z ∈ Complex.slitPlane) (1 / 2)
          (-env "p") (1 / 2 + 1) (z v) := Or.inr ⟨rfl, hb, Or.inl h3⟩
      have w6 : env "c" + env "d" * v ^ 2 ≠ 0 := h2'
      simp only [one_div] at w5
      have w7 := rdef _ h2
      simp only [rule14, DefinedF, DefinedArgsF, evalF, evalArgsF, H.dom, Function.update_self,
        ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne, K.pow_two,
        K.pow_neg_one, Int.cast_ofNat, Int.cast_neg, Int.cast_one, q1, q2, e3, q4]
      simp [Expr.closed, w1, w2, w3, w4, w5, w6, w7, ha, C]
    · have d3 := (((hasDerivAt_id' t).const_mul (env "a" ^ n)).fun_mul
        ((((R.deriv _ (rdef _ hC) hC0).comp t dC).const_mul (env "c" ^ (n + 1))).fun_inv
          (mul_ne_zero (zpow_ne_zero _ hc) nC))).fun_mul (d1.comp t dz)
      refine (d3.congr_deriv ?_).congr_of_eventuallyEq (.of_forall hres)
      have b1 : evalF (Interp.complex.withExt E) (PowerExt.complexWith E)
          (Function.update env "x" t) rule14.body = A t ^ n * (C t ^ n * C t * rt (C t))⁻¹ := by
        have p1 : A t ^ env "p" = A t ^ n := by rw [hn]; exact Complex.cpow_intCast _ _
        have p2 : C t ^ env "q" = (C t ^ n * C t * rt (C t))⁻¹ := by
          rw [hq, Complex.cpow_sub _ _ hC0, Complex.cpow_sub _ _ hC0, Complex.cpow_neg,
            Complex.cpow_intCast, Complex.cpow_one]
          have : C t ^ (1 / 2 : ℂ) = rt (C t) := by
            simp [rt, Interp.withExt, Interp.complex, FnC.sqrt]
          rw [this]
          field_simp
        rw [← p1, ← p2]
        simp [rule14, evalF, K.pow_two, PowerExt.complexWith, A, C]
      have b2 : z t * F' + 1 / 2 * OSR.Toolkit.hypergeometric2F1 (-env "p") (1 / 2) (1 / 2 + 1) (z t) =
          1 / 2 * (env "c" ^ n * A t ^ n * (env "a" ^ n * C t ^ n)⁻¹) := by
        rw [d2, neg_neg, hn]
        congr 1
        change (1 - z t) ^ (n : ℂ) = _
        rw [Complex.cpow_intCast, hz1 t hC0, mul_zpow, mul_zpow, inv_zpow, mul_zpow]
      have b3 : -(env "b" * env "c" + -(env "a" * env "d")) * (2 * env "c" * t) *
          (env "a" * C t ^ 2)⁻¹ * t = 2 * env "c" * z t * (C t)⁻¹ := by
        simp only [z]
        field_simp
      have b4 : env "d" * t ^ 2 = C t - env "c" := by simp only [C]; ring
      rw [b1, zpow_add_one₀ hc]
      have nan := zpow_ne_zero n ha
      have ncn := zpow_ne_zero n hc
      have nCn := zpow_ne_zero n hC0
      simp only [Function.comp_apply]
      generalize OSR.Toolkit.hypergeometric2F1 (-env "p") (1 / 2) (1 / 2 + 1) (z t) = F at *
      change (env "a" ^ n * 1 * (env "c" ^ n * env "c" * rt (C t))⁻¹ + env "a" ^ n * t *
        (-(env "c" ^ n * env "c" * (2⁻¹ * (rt (C t))⁻¹ * (env "d" * (2 * t)))) /
          (env "c" ^ n * env "c" * rt (C t)) ^ 2)) * F + env "a" ^ n * t *
            (env "c" ^ n * env "c" * rt (C t))⁻¹ * (F' * (-(env "b" * env "c" +
              -(env "a" * env "d")) * (2 * env "c" * t) * (env "a" * C t ^ 2)⁻¹)) = _
      calc _ = env "a" ^ n * (env "c" ^ n * env "c" * rt (C t))⁻¹ * (F * (1 - env "d" * t ^ 2 *
            (rt (C t) ^ 2)⁻¹) + F' * (-(env "b" * env "c" + -(env "a" * env "d")) *
              (2 * env "c" * t) * (env "a" * C t ^ 2)⁻¹ * t)) := by
              field_simp
              ring
        _ = env "a" ^ n * (env "c" ^ n * env "c" * rt (C t))⁻¹ * (2 * env "c" * (C t)⁻¹ *
            (z t * F' + 1 / 2 * F)) := by
          rw [b3, b4, sC]
          field_simp
          ring
        _ = _ := by
          rw [b2]
          field_simp

end

end OSR.Rubi.S1_1_2_3
