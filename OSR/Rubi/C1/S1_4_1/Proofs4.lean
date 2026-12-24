module

public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_4_1.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.QuotientRoot
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.4.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_4_1

/-! Roots of a quotient of linear terms -/

section

open OSR OSR.Calculus OSR.FractionalPower

/-- The root of a quotient, with `x ^ n` for an integer `1 / n`. -/
theorem rule60_nondegenerate_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule60_nondegenerate.x rule60_nondegenerate.conditions rule60_nondegenerate.body rule60_nondegenerate.result
      rule60_nondegenerate.integrals rule60_nondegenerate.substs := by
  refine antiderivSubstHoldsF_quotient (X := .pow (.var "x") (.var "n")) K A D fun env hc => ?_
  obtain ⟨q, hq⟩ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2
  have he : env "e" ≠ 0 := ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 3) rfl))
  have hE : env "b" * env "c" - env "a" * env "d" ≠ 0 := by
    have h := (hc _ (List.mem_of_getElem? (i := 8) rfl)).2.2
    simp only [eval_mul, eval_add, eval_int, eval_var] at h
    exact fun h0 => h (by push_cast; linear_combination h0)
  have hn : env "n" ≠ 0 := ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 5) rfl))
  obtain ⟨z, hz⟩ := int_exponent (hc _ (List.mem_of_getElem? (i := 2) rfl))
  replace hz : (env "n")⁻¹ = z := by
    simpa only [eval_mul, eval_inv K, eval_int, eval_var, Int.cast_one, one_mul] using hz
  refine ⟨q, (env "n")⁻¹, hq, he, hE, fun E hE' => ?_, fun v hF => ?_⟩
  · obtain ⟨d, h⟩ := quotientFactor_eval (P := P) (A := E) D ((hE' "p" (by decide) (by decide)).trans hq)
    have hn' := hE' "n" (by decide) (by decide)
    refine ⟨⟨d, defined_inv _ trivial (by rwa [eval_var, hn'])⟩, ?_⟩
    rw [eval_mul, h, eval_inv K, eval_var, hn', hE' "e" (by decide) (by decide),
      hE' "a" (by decide) (by decide), hE' "b" (by decide) (by decide),
      hE' "c" (by decide) (by decide), hE' "d" (by decide) (by decide)]
  have hv : P.powDefined v (env "n") := by
    simpa [Expr.closed, evalF] using hF.1.1.2.2.2.2.2
  have hv₀ := K.ne_zero _ _ hv
  have hv₁ : P.powDefined v (env "n" - 1) := K.defined_of_eq (-1) hv (by push_cast; ring)
  refine ⟨hF, P.pow v (env "n"), env "n" * P.pow v (env "n" - 1), by simp [evalF],
    A.ne_zero _ _ hv, by simpa [evalF] using K.hasStrictDerivAt hv,
    mul_ne_zero hn (A.ne_zero _ _ hv₁), fun B hB M hM h => ?_⟩
  have hn' : B "n" ≠ 0 := by rwa [hB "n" (by decide)]
  have hz' : (B "n")⁻¹ = z := by rwa [hB "n" (by decide)]
  obtain ⟨d₁, e₁⟩ := over_eval (I := I) (P := P) K (A := B) (r := .int 1) (j := 1) hn' hz' trivial rfl
  obtain ⟨hs, ht⟩ := exponents_eval d₁ e₁
  refine ⟨_, _, _, 1, hs, ht, (h _ _ _ hs ht).2.2, (mul_one _).symm, ?_⟩
  rw [mul_one, root_int_carry K A hn hz hv, sub_self, zpow_zero, mul_one]
  rfl

theorem rule60_nondegenerate_v2fractional_real : CRule.HoldsFX rule60_nondegenerate.heads rule60_nondegenerate .real :=
  ⟨by simp [Supported, rule60_nondegenerate.heads, Heads.denominator], fun E hE => rule60_nondegenerate_substF
    (PowerCalc.realWith E) (Toolkit.PowerAlg.realWith E)
    (hE Heads.denominator (by simp [rule60_nondegenerate.heads]) _ rfl)⟩

theorem rule60_nondegenerate_v2fractional_complex : CRule.HoldsFX rule60_nondegenerate.heads rule60_nondegenerate .complex :=
  ⟨by simp [Supported, rule60_nondegenerate.heads, Heads.denominator], fun E hE => rule60_nondegenerate_substF
    (PowerCalc.complexWith E) (Toolkit.PowerAlg.complexWith E)
    (hE Heads.denominator (by simp [rule60_nondegenerate.heads]) _ rfl)⟩

/-- The root of a quotient, times `x ^ m`. -/
theorem rule61_nondegenerate_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule61_nondegenerate.x rule61_nondegenerate.conditions rule61_nondegenerate.body rule61_nondegenerate.result
      rule61_nondegenerate.integrals rule61_nondegenerate.substs := by
  refine antiderivSubstHoldsF_quotient (X := .var "x") K A D fun env hc => ?_
  obtain ⟨q, hq⟩ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2
  have he : env "e" ≠ 0 := ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 4) rfl))
  have hE : env "b" * env "c" - env "a" * env "d" ≠ 0 := by
    have h := (hc _ (List.mem_of_getElem? (i := 8) rfl)).2.2
    simp only [eval_mul, eval_add, eval_int, eval_var] at h
    exact fun h0 => h (by push_cast; linear_combination h0)
  obtain ⟨m, hm⟩ := int_value (hc _ (List.mem_of_getElem? (i := 2) rfl))
  refine ⟨q, 1, hq, he, hE, fun E hE' => ?_, fun v hF => ⟨hF.2, v, 1, by simp [evalF], ?_,
    (hasStrictDerivAt_id v).congr_of_eventuallyEq (.of_forall fun w => by simp [evalF]), one_ne_zero, fun B hB M hM h => ?_⟩⟩
  · obtain ⟨d, h⟩ := quotientFactor_eval (P := P) (A := E) D ((hE' "p" (by decide) (by decide)).trans hq)
    refine ⟨d, h.trans ?_⟩
    rw [mul_one, hE' "e" (by decide) (by decide), hE' "a" (by decide) (by decide),
      hE' "b" (by decide) (by decide), hE' "c" (by decide) (by decide),
      hE' "d" (by decide) (by decide)]
  · have := K.ne_zero _ _ (hF.1.2.2.resolve_left (by simp [Expr.closed]))
    simpa [evalF] using this
  · have hs : DefinedF I P B (.var "m") ∧ evalF I P B (.var "m") = m :=
      ⟨trivial, (hB "m" (by decide)).trans hm⟩
    have ht : DefinedF I P B (.app2 .add (.var "m") (.int 2)) ∧
        evalF I P B (.app2 .add (.var "m") (.int 2)) = (m + 2 : ℤ) :=
      ⟨⟨trivial, trivial⟩, by rw [eval_add, hs.2, eval_int]; push_cast; rfl⟩
    refine ⟨m, _, _, 1, hs, ht, (h m _ _ hs ht).2.2, (mul_one _).symm, ?_⟩
    rw [show rule61_nondegenerate.body = .app2 .mul (.pow (.var "x") (.var "m"))
      (.pow (quotientBase (.var "x")) (.var "p")) from rfl, eval_mul, mul_comm, mul_one, mul_one, mul_one]
    congr 1
    simp only [evalF, Function.update_self, Function.update_of_ne (show "m" ≠ "x" by decide), hm, K.pow_int]

theorem rule61_nondegenerate_v2fractional_real : CRule.HoldsFX rule61_nondegenerate.heads rule61_nondegenerate .real :=
  ⟨by simp [Supported, rule61_nondegenerate.heads, Heads.denominator], fun E hE => rule61_nondegenerate_substF
    (PowerCalc.realWith E) (Toolkit.PowerAlg.realWith E)
    (hE Heads.denominator (by simp [rule61_nondegenerate.heads]) _ rfl)⟩

theorem rule61_nondegenerate_v2fractional_complex : CRule.HoldsFX rule61_nondegenerate.heads rule61_nondegenerate .complex :=
  ⟨by simp [Supported, rule61_nondegenerate.heads, Heads.denominator], fun E hE => rule61_nondegenerate_substF
    (PowerCalc.complexWith E) (Toolkit.PowerAlg.complexWith E)
    (hE Heads.denominator (by simp [rule61_nondegenerate.heads]) _ rfl)⟩

end

end OSR.Rubi.S1_4_1

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_4_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule23_linear [CharZero 𝕜] (L : NearLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hQ : I.ext.Gives Heads.polynomialQuotient.sym Heads.quotientMeaning)
    (hR : I.ext.Gives Heads.polynomialRemainder.sym Heads.remainderMeaning)
    (hI : I.ext.Gives Heads.identity.sym Heads.identityMeaning) :
    AntiderivRecHoldsF I P "x" rule23.conditions rule23.body rule23.result rule23.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule23, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, condF_pred,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_zero] at hc hF ⊢
  generalize env "p" = p, env "q" = q at *
  obtain ⟨⟨s1, h1⟩, ⟨s2, h0⟩, ⟨-, h2⟩, ⟨k, rfl⟩, -⟩ := hc
  obtain ⟨⟨hu, -, hp⟩, hQx, hq⟩ := hF
  have h3 := L.pow.ne_zero _ _ hq
  have h4 := L.pow.ne_zero _ _ hp
  have r := poly_quotient_mul hP hQ hR hI
    (g := ⟨fun v => I.ext.fn "Qx" [v], fun v => I.ext.fnDefined "Qx" [v]⟩) h1 h2
    (fun _ => rfl) (fun _ => rfl) ((hP _ _).1 h0) ⟨x, h3⟩ x
  dsimp only [Heads.polynomialQuotient] at r
  have h5 := left_ne_zero_of_mul (r.2 ▸ h4)
  have p1 := L.int_pow (e := (k : 𝕜)) k h4 rfl rfl
  have p2 := L.int_pow (e := (k : 𝕜)) k h5 rfl rfl
  have p3 := L.shift (e := (k : 𝕜) + q) 1 k hq rfl (by push_cast; ring) rfl
  refine ⟨⟨⟨hu, ⟨⟨s1, s2⟩, r.1⟩, p2.1⟩, hQx, p3.1⟩, ?_⟩
  rw [p1.2, p2.2, p3.2, zpow_one, ← r.2, mul_zpow]
  ring

theorem rule23_v2fractional_real : CRule.HoldsFX rule23.heads rule23 .real :=
  ⟨by simp [Supported, rule23.heads, Heads.polyQ, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identity],
      fun E hE => rule23_linear (NearLaws.realWith E) (hE Heads.polyQ (by simp [rule23.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rule23.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rule23.heads]) _ rfl) (hE Heads.identity (by simp [rule23.heads]) _ rfl)⟩

theorem rule23_v2fractional_complex : CRule.HoldsFX rule23.heads rule23 .complex :=
  ⟨by simp [Supported, rule23.heads, Heads.polyQ, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identity],
      fun E hE => rule23_linear (NearLaws.complexWith E) (hE Heads.polyQ (by simp [rule23.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rule23.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rule23.heads]) _ rfl) (hE Heads.identity (by simp [rule23.heads]) _ rfl)⟩

end

end OSR.Rubi.S1_4_1
