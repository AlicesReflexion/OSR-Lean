module

public import OSR.HeadSemantics
public import OSR.Rubi.C9.S9_3.Stated5
public import OSR.Toolkit.LinearCombinationHalves
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.LinearCombinationPowerFactor
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.LogarithmicDerivative
public import OSR.Toolkit.EvenPower
public import OSR.Toolkit.BranchCuts

@[expose] public section
noncomputable section

/-! # Rubi section 9.3: rules that RUBI chooses by a sign it cannot always decide -/

namespace OSR.Rubi.S9_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule3_v2fractional_real : CRule.HoldsFX rule3.heads rule3 .real :=
  ⟨by simp [Supported, rule3.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  ⟨by simp [Supported, rule3.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨by simp [Supported, rule4.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨by simp [Supported, rule4.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule12_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule12.conditions rule12.body rule12.result rule12.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule12, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hk : ∃ k : ℤ, env "p" = k := by tauto
  have hm : P.powDefined (I.ext.fn "u" [x]) (env "m") := by tauto
  have hn : P.powDefined (I.ext.fn "u" [x]) (env "n") := by tauto
  obtain ⟨d1, e1⟩ := L.pow_opposite hn
  have hv : P.powDefined (env "a" * P.pow (I.ext.fn "u" [x]) (env "n") + I.ext.fn "v" [x]) (env "p") := by tauto
  obtain ⟨f1, f2, f3⟩ := L.pow_factor (w := env "a" + P.pow (I.ext.fn "u" [x]) (-1 * env "n") * I.ext.fn "v" [x]) hk hn hv
    (by linear_combination -(I.ext.fn "v" [x]) * e1)
  rw [mul_comm (env "p") (env "n")] at f1 f3
  obtain ⟨g1, g2⟩ := L.alg.add _ _ _ hm f1
  refine ⟨by tauto, ?_⟩
  rw [g2]
  linear_combination (P.pow (I.ext.fn "u" [x]) (env "m") * I.ext.fn "w" [x]) * f3

theorem rule12_v2fractional_real : CRule.HoldsFX rule12.heads rule12 .real :=
  ⟨by simp [Supported, rule12.heads], fun E _ =>
    rule12_linear (Laws.realWith E)⟩

theorem rule12_v2fractional_complex : CRule.HoldsFX rule12.heads rule12 .complex :=
  ⟨by simp [Supported, rule12.heads], fun E _ =>
    rule12_linear (Laws.complexWith E)⟩

theorem rule46_power {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : PolyLaws I P) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env rule46.body)
    (hV : ∀ env, evalF I P env F = evalF I P env rule46.body)
    (hW : ∀ env (x : 𝕜), Conds I P env rule46.conditions → DefinedF I P (Function.update env "x" x) F →
      P.powDefined x (env "r") → P.powDefined x (env "s") →
        P.powDefined (P.pow x (env "r") * (env "a" + env "b" * P.pow x (env "s" + -1 * env "r"))) (env "m") → P.powDefined (env "a" + env "b" * P.pow x (env "s" + -1 * env "r")) (env "m")) :
    AntiderivRecHoldsF I P "x" rule46.conditions F rule46.result rule46.integrals := by
  refine L.reduction_deriv ⟨by decide, by decide⟩ fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  clear hN
  have hw := hW env x hc ((L.read _ _).2.2 hF)
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  replace hF := (L.read _ _).2.1 (hD _ ((L.read _ _).2.2 hF))
  simp only [rule46, Conds, CondVal, CondF, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  obtain ⟨hK0, -, -, -, c5⟩ := hc
  have hr : P.powDefined x (env "r") := by clear c5; tauto
  have hs : P.powDefined x (env "s") := by clear c5; tauto
  have hv : P.powDefined (env "a" * P.pow x (env "r") + env "b" * P.pow x (env "s")) (env "m") := by clear c5; tauto
  have hK : ∃ k : ℤ, I.ext.fn "k" [env "m"] = k := by clear c5; tauto
  have hK' : I.ext.fnDefined "k" [env "m"] := by clear c5; tauto
  obtain ⟨d1, e1⟩ := L.pow_split hr hs
  have e2 : env "a" * P.pow x (env "r") + env "b" * P.pow x (env "s") = P.pow x (env "r") * (env "a" + env "b" * P.pow x (env "s" + -1 * env "r")) := by rw [e1]; ring
  replace hw := hw hr hs (e2 ▸ hv)
  have hx := L.pow.ne_zero _ _ hr
  have h1 : P.powDefined x (env "m" * env "r") := by
    by_cases hm : ∃ k : ℤ, env "m" = k
    · exact (L.pow_factor hm hr hv e2).1
    by_cases h2 : ∃ k : ℤ, env "r" = k
    · by_cases h3 : ∃ k : ℤ, env "s" = k
      · obtain ⟨k, h4⟩ : ∃ k : ℤ, env "r" * env "m" = k := by
          rcases c5 with (h | h | h) | h
          exacts [(hm h).elim, (h h2).elim, (h h3).elim, h]
        rw [mul_comm, h4]
        exact L.pow.int_defined _ _ hx
      · exact L.pow_of_nonint _ _ _ h3 hs
    · exact L.pow_of_nonint _ _ _ h2 hr
  clear c5
  obtain ⟨k, hk⟩ := hK
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := L.sum_power hr hs h1 hw hv hk
  exact ⟨by tauto, by tauto, g5, by linear_combination I.ext.fn "u" [x] * g6⟩

theorem rule46_v2fractional_real : CRule.HoldsFX rule46.heads rule46 .real :=
  ⟨by simp [Supported, rule46.heads], fun E _ =>
    rule46_power (.realWith E) (fun _ h => h) (fun _ => rfl) fun env x hc _ hr hs hv => by
      have h3 : ((∃ k : ℤ, env "m" = k) ∨ (¬∃ k : ℤ, env "r" = k) ∨ ¬∃ k : ℤ, env "s" = k) ∨
          ∃ k : ℤ, env "r" * 2⁻¹ = k := by
        simp only [rule46, Conds, CondVal, val, Dom, Expr.closed, zpow_neg, zpow_ofNat, pow_one,
          Int.reduceNeg, Int.reduceLT, forall_const, ne_eq, OfNat.ofNat_ne_zero, Int.cast_ofNat,
          not_false_eq_true, and_true, true_and] at hc
        tauto
      by_cases hm : ∃ k : ℤ, env "m" = k
      · exact .inr ⟨right_ne_zero_of_mul (hv.elim ne_of_gt (·.1)), hm⟩
      have p : ∀ {y e : ℝ}, (PowerExt.realWith E).powDefined y e → (¬∃ k : ℤ, e = k) → 0 < y :=
        fun h h' => h.elim id fun h => (h' h.2).elim
      have h0 : 0 < x ^ env "r" := rpow_pos_of_even (hr.elim ne_of_gt (·.1)) (by
        rcases h3 with (h | h | h) | h
        exacts [(hm h).elim, .inl (p hr h), .inl (p hs h), .inr h])
      exact .inl ((mul_pos_iff_of_pos_left h0).1 (p hv hm))⟩

theorem rule46_v2fractional_complex : CRule.HoldsFX rule46.heads rule46 .complex :=
  ⟨by simp [Supported, rule46.heads], fun E _ => ⟨by
    refine cutThin_of_varies fun env hc t ht e he => ?_
    obtain rfl := List.mem_singleton.1 he
    have L := PolyLaws.complexWith E
    have hb : env "b" ≠ 0 := ne_of_condF hc "b" (by simp [rule46])
    have hsr : env "s" + -1 * env "r" ≠ 0 := by
      have h := hc (.ne (.var "s") (.var "r")) (by simp [rule46])
      simp only [CondF, DefinedF, evalF, true_and] at h
      exact fun h1 => h (by linear_combination h1)
    have hq : ∀ᶠ v in 𝓝 t, (PowerExt.complexWith E).powDefined v (env "s" + -1 * env "r") :=
      ht.mono fun v hv => by
        simp only [rule46, DefinedF, evalF, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self, Expr.closed, ite_true, ite_false, true_and, and_true,
          Bool.false_and, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or] at hv
        exact (L.pow_split (r := env "r") (s := env "s") hv.2.1.1 hv.2.1.2).1
    refine ⟨hq.mono fun v hv => ?_,
      ((((Varies.var t).pow hsr hq).const_mul hb).const_add (env "a")).congr fun v => ?_⟩
    · simpa [rule46, DefinedF, evalF, Expr.closed] using hv
    · simp only [rule46, evalF, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
        Function.update_self, Int.cast_neg, Int.cast_one]
      rfl,
    rule46_power (.complexWith E) (fun _ h => ((definedF_cutAway_complex _ _).1 h).1)
      (fun _ => evalF_cutAway _ _) fun env x hc hF _ _ _ => by
        have h := (((definedF_cutAway_complex _ _).1 hF).2 _ (List.mem_singleton_self _)).2
        simp only [evalF, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
          Function.update_self, Int.reduceNeg, Int.cast_neg, Int.cast_one] at h
        exact .inl h⟩⟩

end

end OSR.Rubi.S9_3
