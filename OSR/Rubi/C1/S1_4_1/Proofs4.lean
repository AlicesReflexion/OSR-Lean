module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_4_1.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.QuotientRoot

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
