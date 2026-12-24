module

public import OSR.HeadSemantics
public import OSR.Rubi.C1.S1_2_4_2.Stated2
public import OSR.Toolkit.LinearCombinationHalves
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.LinearCombinationPowerFactor
public import OSR.Toolkit.VariesQuadratic
public import OSR.Toolkit.LogarithmicDerivative
public import OSR.Toolkit.EvenPower

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.4.2: rules that RUBI chooses by a sign it cannot always decide -/

namespace OSR.Rubi.S1_2_4_2

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule4_factor {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : PolyLaws I P) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env rule4.body)
    (hV : ∀ env, evalF I P env F = evalF I P env rule4.body)
    (hW : ∀ env (x : 𝕜), Conds I P env rule4.conditions → DefinedF I P (Function.update env "x" x) F →
      P.powDefined x (env "m") → P.powDefined x (env "q") → P.powDefined x (env "n") →
        I.rootDefined (P.pow x (env "q") * (env "a" + env "b" * P.pow x (env "n" + -1 * env "q") + env "c" * P.pow x (2 * (env "n" + -1 * env "q")))) 2 →
          I.root (P.pow x (env "q") * (env "a" + env "b" * P.pow x (env "n" + -1 * env "q") + env "c" * P.pow x (2 * (env "n" + -1 * env "q")))) 2 ≠ 0 →
            I.rootDefined (env "a" + env "b" * P.pow x (env "n" + -1 * env "q") + env "c" * P.pow x (2 * (env "n" + -1 * env "q"))) 2 ∧ env "a" + env "b" * P.pow x (env "n" + -1 * env "q") + env "c" * P.pow x (2 * (env "n" + -1 * env "q")) ≠ 0) :
    AntiderivRecHoldsF I P "x" rule4.conditions F rule4.result rule4.integrals := by
  refine L.reduction_deriv ⟨by decide, by decide⟩ fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  clear hN
  have hw := hW env x hc ((L.read _ _).2.2 hF)
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  replace hF := (L.read _ _).2.1 (hD _ ((L.read _ _).2.2 hF))
  simp only [rule4, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hr : env "r" = 2 * env "n" + -1 * env "q" := by tauto
  rw [hr] at hF ⊢
  have hm : P.powDefined x (env "m") := by tauto
  have hq : P.powDefined x (env "q") := by tauto
  have hn : P.powDefined x (env "n") := by tauto
  have hx := L.pow.ne_zero _ _ hq
  have key : ∀ y, P.powDefined y (env "q") → P.powDefined y (env "n") →
      P.powDefined y (env "n" + -1 * env "q") ∧ P.powDefined y (2 * (env "n" + -1 * env "q")) ∧
        P.powDefined y (2 * env "n" + -1 * env "q") ∧
          env "a" * P.pow y (env "q") + env "b" * P.pow y (env "n") + env "c" * P.pow y (2 * env "n" + -1 * env "q") = P.pow y (env "q") * (env "a" + env "b" * P.pow y (env "n" + -1 * env "q") + env "c" * P.pow y (2 * (env "n" + -1 * env "q"))) := fun y hq hn => by
    obtain ⟨d1, e1⟩ := L.alg.combo L.pow (-1) 1 0 (env "n" + -1 * env "q") hq hn (by push_cast; ring)
    obtain ⟨d2, e2⟩ := L.alg.combo L.pow (-2) 2 0 (2 * (env "n" + -1 * env "q")) hq hn (by push_cast; ring)
    obtain ⟨d3, e3⟩ := L.alg.combo L.pow (-1) 2 0 (2 * env "n" + -1 * env "q") hq hn (by push_cast; ring)
    have q0 := L.alg.ne_zero _ _ hq
    refine ⟨d1, d2, d3, ?_⟩
    rw [e1, e2, e3]
    simp only [zpow_neg, zpow_one, zpow_zero, mul_one, zpow_ofNat]
    field_simp
  obtain ⟨d1, d2, d3, e⟩ := key x hq hn
  have hR : I.rootDefined (env "a" * P.pow x (env "q") + env "b" * P.pow x (env "n") + env "c" * P.pow x (2 * env "n" + -1 * env "q")) 2 ∧ I.root (env "a" * P.pow x (env "q") + env "b" * P.pow x (env "n") + env "c" * P.pow x (2 * env "n" + -1 * env "q")) 2 ≠ 0 := by tauto
  obtain ⟨w1, w2⟩ := hw hm hq hn (e ▸ hR.1) (e ▸ hR.2)
  have w3 : I.root (env "a" + env "b" * P.pow x (env "n" + -1 * env "q") + env "c" * P.pow x (2 * (env "n" + -1 * env "q"))) 2 ≠ 0 := fun h => w2 (by rw [← L.root_sq _ w1, h]; simp)
  have h1 : P.powDefined x (env "q" * 2⁻¹) := by
    by_cases h2 : ∃ k : ℤ, env "q" = k
    · by_cases h3 : ∃ k : ℤ, env "m" = k
      · by_cases h4 : ∃ k : ℤ, env "n" = k
        · obtain ⟨k, h5⟩ : ∃ k : ℤ, env "q" * 2⁻¹ = k := by tauto
          rw [h5]
          exact L.pow.int_defined _ _ hx
        · exact L.pow_of_nonint _ _ _ h4 hn
      · exact L.pow_of_nonint _ _ _ h3 hm
    · exact L.pow_of_nonint _ _ _ h2 hq
  obtain ⟨d4, e4⟩ := L.pow_split h1 hm
  have h5 : env "m" + -1 * env "q" * 2⁻¹ = env "m" + -1 * (env "q" * 2⁻¹) := by ring
  rw [h5]
  refine ⟨by tauto, by tauto, ?_, ?_⟩
  · have X := HasLogDerivAt.id hx
    have W := HasLogDerivAt.of_hasDerivAt
      (f := fun v => env "a" + env "b" * P.pow v (env "n" + -1 * env "q") +
        env "c" * P.pow v (2 * (env "n" + -1 * env "q"))) w2 ((((L.pow.deriv _ _ d1).const_mul (env "b")).const_add
      (env "a")).fun_add ((L.pow.deriv _ _ d2).const_mul (env "c")))
    have V := ((X.pow L.pow hq (L.alg.ne_zero _ _ hq)).mul W).congr
      (((L.pow.defined_nhds _ _ hq).and (L.pow.defined_nhds _ _ hn)).mono fun v hv =>
        (key v hv.1 hv.2).2.2.2)
    refine (((X.pow L.pow h1 (L.alg.ne_zero _ _ h1)).mul (W.root L.toLaws w1)).mul
      (V.root L.toLaws hR.1).inv).deriv.congr_deriv ?_
    ring
  · rw [e4]
    generalize I.root (env "a" + env "b" * P.pow x (env "n" + -1 * env "q") + env "c" * P.pow x (2 * (env "n" + -1 * env "q"))) 2 = S at w3 ⊢
    field_simp

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨by simp [Supported, rule4.heads], fun E _ =>
    rule4_factor (.realWith E) (fun _ h => h) (fun _ => rfl) fun env x hc _ hm hq hn h1 h2 => by
      have h0 : 0 < x ^ env "q" := rpow_pos_of_even (hq.elim ne_of_gt (·.1)) (by
        have p : ∀ {e : ℝ}, (PowerExt.realWith E).powDefined x e → (¬∃ k : ℤ, e = k) → 0 < x :=
          fun h h' => h.elim id fun h => (h' h.2).elim
        have h3 : ((∃ k : ℤ, env "q" * 2⁻¹ = k) ∨ ¬∃ k : ℤ, env "q" = k) ∨
            (¬∃ k : ℤ, env "m" = k) ∨ ¬∃ k : ℤ, env "n" = k := by
          simpa [rule4, Conds, CondVal, val, Dom] using hc.2.2.2.1
        rcases h3 with (h | h) | h | h
        exacts [.inr h, .inl (p hq h), .inl (p hm h), .inl (p hn h)])
      have h3 := (mul_nonneg_iff_of_pos_left h0).1 h1.2
      exact ⟨⟨h1.1, h3⟩, fun h => h2 (by rw [h, mul_zero]; exact Real.sqrt_zero)⟩⟩

theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨by simp [Supported, rule4.heads], fun E _ => ⟨by
    refine cutThin_of_varies fun env hc t ht e he => ?_
    obtain rfl := List.mem_singleton.1 he
    have L := PolyLaws.complexWith E
    have hb : env "b" ≠ 0 := ne_of_condF hc "b" (by simp [rule4])
    have hnq : env "n" + -1 * env "q" ≠ 0 := by
      have h := hc (.ne (.var "n") (.var "q")) (by simp [rule4])
      simp only [CondF, DefinedF, evalF, true_and] at h
      exact fun h1 => h (by linear_combination h1)
    have hq : ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined v (env "n" + -1 * env "q") :=
      ht.mono fun v hv => by
        simp only [rule4, DefinedF, evalF, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self, Expr.closed, ite_true, ite_false, true_and, and_true,
          Bool.false_and, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or] at hv
        exact (L.pow_split (r := env "q") (s := env "n") hv.2.1.1.1.1 hv.2.1.1.1.2).1
    have hy := (Varies.var t).pow hnq hq
    have hs : ∀ v : ℂ, v ^ (2 * (env "n" + -1 * env "q")) = (v ^ (env "n" + -1 * env "q")) ^ 2 :=
      fun v => by exact_mod_cast Complex.cpow_nat_mul v 2 (env "n" + -1 * env "q")
    refine ⟨hq.mono fun v hv => ?_, ((varies_quadratic (c := env "c") hy (hq.mono fun v hv =>
      (PowerCalc.complex.deriv _ _ hv).differentiableAt) (.inl hb)).const_add (env "a")).congr fun v => ?_⟩
    · have h2 := (L.alg.mul_int _ _ 2 hv).1
      rw [mul_comm] at h2
      simp only [rule4, DefinedF, evalF, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
        Function.update_self, Expr.closed, Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, true_and, and_true,
        Int.cast_neg, Int.cast_one, Int.cast_ofNat] at h2 ⊢
      exact ⟨hv, h2⟩
    · simp only [rule4, evalF, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
        Function.update_self, Int.cast_neg, Int.cast_one, Int.cast_ofNat]
      change env "a" + env "b" * v ^ (env "n" + -1 * env "q") +
        env "c" * v ^ (2 * (env "n" + -1 * env "q")) = _
      rw [hs]
      ring,
    rule4_factor (.complexWith E) (fun _ h => ((definedF_cutAway_complex _ _).1 h).1)
      (fun _ => evalF_cutAway _ _) fun env x hc hF _ _ _ h1 _ => by
        have h := (((definedF_cutAway_complex _ _).1 hF).2 _ (List.mem_singleton_self _)).2
        simp only [evalF, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
          Function.update_self, Int.reduceNeg, Int.cast_neg, Int.cast_one, Int.cast_ofNat] at h
        exact ⟨⟨h1.1, .inl h⟩, Complex.slitPlane_ne_zero h⟩⟩⟩

end

end OSR.Rubi.S1_2_4_2
