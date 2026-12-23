module

public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_4_1.Stated4
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RootSubstitution
public import OSR.Toolkit.QuotientRoot
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.4.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_4_1

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule41_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule41.x rule41.conditions rule41.body rule41.result
      rule41.integrals rule41.substs :=
  antiderivSubstHoldsF_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.root_pow K r) (.fn _ (.cons (.root_var K r) .nil))

theorem rule41_v2fractional_real : CRule.HoldsFX rule41.heads rule41 .real :=
  ⟨by simp [Supported, rule41.heads, Heads.denominator], fun E hE => rule41_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule41.heads]) _ rfl)⟩

theorem rule41_v2fractional_complex : CRule.HoldsFX rule41.heads rule41 .complex :=
  ⟨by simp [Supported, rule41.heads, Heads.denominator], fun E hE => rule41_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule41.heads]) _ rfl)⟩

end

end OSR.Rubi.S1_4_1

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_4_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule6_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule6.conditions rule6.body rule6.result rule6.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule6, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, -, H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  exact ⟨H3, H4⟩

theorem rule6_v2fractional_real : CRule.HoldsFX rule6.heads rule6 .real :=
  ⟨by simp [Supported, rule6.heads], fun E _ => rule6_linear (Laws.realWith E)⟩

theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex :=
  ⟨by simp [Supported, rule6.heads], fun E _ => rule6_linear (Laws.complexWith E)⟩

theorem rule78_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule78.conditions rule78.body rule78.result rule78.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule78, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceLT, zpow_ofNat, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, -, H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  exact ⟨H3, H4⟩

theorem rule78_v2fractional_real : CRule.HoldsFX rule78.heads rule78 .real :=
  ⟨by simp [Supported, rule78.heads], fun E _ => rule78_linear (Laws.realWith E)⟩

theorem rule78_v2fractional_complex : CRule.HoldsFX rule78.heads rule78 .complex :=
  ⟨by simp [Supported, rule78.heads], fun E _ => rule78_linear (Laws.complexWith E)⟩

theorem rule7_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body rule7.result rule7.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule7, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, -, H1, H2, ⟨k2, rfl⟩, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  have hp1 := L.int_pow (v := a + b * x) (e := (k1 : 𝕜)) (r := (a + b
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H5)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := a + b * x) (e := (k1 : 𝕜) * (k2 : 𝕜)) (r := (a + b * x) ^ (k1
      * k2)) (k1 * k2) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2] at H6 ⊢
  have hz1 : ((a + b * x) ^ k1) ^ k2 = (a + b * x) ^ (k1 * k2) := by
    rw [← zpow_mul, show k1 * k2 = k1 * k2 by ring]
  have hp3 := L.int_pow (v := (a + b * x) ^ k1) (e := (k2 : 𝕜)) (r := (a + b * x) ^ (k1
      * k2)) k2 (L.pow.ne_zero _ _ H6)
      (by ring) (hz1)
  simp only [hp3.2, and_true]
  exact ⟨H4, hp2.1⟩

theorem rule7_v2fractional_real : CRule.HoldsFX rule7.heads rule7 .real :=
  ⟨by simp [Supported, rule7.heads], fun E _ => rule7_linear (Laws.realWith E)⟩

theorem rule7_v2fractional_complex : CRule.HoldsFX rule7.heads rule7 .complex :=
  ⟨by simp [Supported, rule7.heads], fun E _ => rule7_linear (Laws.complexWith E)⟩

theorem rule30_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule30.conditions rule30.body rule30.result rule30.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule30, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_zero] at hc hF ⊢
  generalize env "r" = r, env "p" = p at *
  obtain ⟨-, ⟨k1, rfl⟩, ⟨k2, rfl⟩, Hg1, H1⟩ := hc
  obtain ⟨⟨⟨H2, H3⟩, H4⟩, H5⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H2)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := x) (e := (k1 : 𝕜) * (k2 : 𝕜)) (r := x ^ (k1 * k2)) (k1
      * k2) ((L.pow.ne_zero _ _ H2))
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2] at H4 ⊢
  have hz1 : (x ^ k2) ^ k1 = x ^ (k1 * k2) := by
    rw [← zpow_mul, show k2 * k1 = k1 * k2 by ring]
  have hn1 : I.ext.fn "Px" [x] ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by linear_combination x ^ k2 * h)
  have hp3 := L.int_pow (v := x ^ k2 * I.ext.fn "Px" [x]) (e := (k1 : 𝕜)) (r := x ^ (k1 * k2)
      * I.ext.fn "Px" [x] ^ k1) k1 (L.pow.ne_zero _ _ H4)
      (by ring) (by
      rw [show x ^ k2 * I.ext.fn "Px" [x] = x ^ k2 * I.ext.fn "Px" [x] by ring, mul_zpow, hz1])
  have hp4 := L.int_pow (v := I.ext.fn "Px" [x]) (e := (k1 : 𝕜)) (r := I.ext.fn "Px" [x] ^ k1) k1 (hn1)
      (by ring) (rfl)
  simp only [hp3.2, hp4.2, and_true]
  exact ⟨⟨hp2.1, H3, hp4.1⟩, H5⟩

theorem rule30_v2fractional_real : CRule.HoldsFX rule30.heads rule30 .real :=
  ⟨by simp [Supported, rule30.heads, Heads.polyQ], fun E _ => rule30_linear (Laws.realWith E)⟩

theorem rule30_v2fractional_complex : CRule.HoldsFX rule30.heads rule30 .complex :=
  ⟨by simp [Supported, rule30.heads, Heads.polyQ], fun E _ => rule30_linear (Laws.complexWith E)⟩

theorem rule79_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule79.conditions rule79.body rule79.result rule79.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule79, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.reduceLT, zpow_ofNat, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, -, H1, H2, ⟨k2, rfl⟩, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  have hp1 := L.int_pow (v := a + b * x ^ 2) (e := (k1 : 𝕜)) (r := (a + b
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H5)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := a + b * x ^ 2) (e := (k1 : 𝕜) * (k2 : 𝕜)) (r := (a + b
      * x ^ 2) ^ (k1 * k2)) (k1 * k2) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2] at H6 ⊢
  have hz1 : ((a + b * x ^ 2) ^ k1) ^ k2 = (a + b * x ^ 2) ^ (k1 * k2) := by
    rw [← zpow_mul, show k1 * k2 = k1 * k2 by ring]
  have hp3 := L.int_pow (v := (a + b * x ^ 2) ^ k1) (e := (k2 : 𝕜)) (r := (a + b * x ^ 2) ^ (k1
      * k2)) k2 (L.pow.ne_zero _ _ H6)
      (by ring) (hz1)
  simp only [hp3.2, and_true]
  exact ⟨H4, hp2.1⟩

theorem rule79_v2fractional_real : CRule.HoldsFX rule79.heads rule79 .real :=
  ⟨by simp [Supported, rule79.heads], fun E _ => rule79_linear (Laws.realWith E)⟩

theorem rule79_v2fractional_complex : CRule.HoldsFX rule79.heads rule79 .complex :=
  ⟨by simp [Supported, rule79.heads], fun E _ => rule79_linear (Laws.complexWith E)⟩

end

/-! Roots of a quotient of linear terms -/

section

open OSR OSR.Calculus OSR.FractionalPower

/-- The root of a quotient, times a power of a polynomial. -/
theorem rule64_nondegenerate_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule64_nondegenerate.x rule64_nondegenerate.conditions rule64_nondegenerate.body rule64_nondegenerate.result
      rule64_nondegenerate.integrals rule64_nondegenerate.substs := by
  refine antiderivSubstHoldsF_quotient (X := .pow (.var "x") (.var "n")) K A D fun env hc => ?_
  obtain ⟨q, hq⟩ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2
  have he : env "e" ≠ 0 := ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 6) rfl))
  have hE : env "b" * env "c" - env "a" * env "d" ≠ 0 := by
    have h := (hc _ (List.mem_of_getElem? (i := 11) rfl)).2.2
    simp only [eval_mul, eval_add, eval_int, eval_var] at h
    exact fun h0 => h (by push_cast; linear_combination h0)
  have hn : env "n" ≠ 0 := ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 8) rfl))
  obtain ⟨z, hz⟩ := int_exponent (hc _ (List.mem_of_getElem? (i := 3) rfl))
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
    simpa [Expr.closed, evalF] using hF.2.1.1.2.2.2.2.2
  have hv₀ := K.ne_zero _ _ hv
  have hv₁ : P.powDefined v (env "n" - 1) := K.defined_of_eq (-1) hv (by push_cast; ring)
  refine ⟨hF.2, P.pow v (env "n"), env "n" * P.pow v (env "n" - 1), by simp [evalF],
    A.ne_zero _ _ hv, by simpa [evalF] using K.hasStrictDerivAt hv,
    mul_ne_zero hn (A.ne_zero _ _ hv₁), fun B hB M hM h => ?_⟩
  have hn' : B "n" ≠ 0 := by rwa [hB "n" (by decide)]
  have hz' : (B "n")⁻¹ = z := by rwa [hB "n" (by decide)]
  obtain ⟨d₁, e₁⟩ := over_eval (I := I) (P := P) K (A := B) (r := .int 1) (j := 1) hn' hz' trivial rfl
  obtain ⟨hs, ht⟩ := exponents_eval d₁ e₁
  have hU := quotient_var K A hn' hz' (by rwa [hB "n" (by decide)]) hM quotientNum quotientDen
    ⟨(h _ _ _ hs ht).1.1.1, (h _ _ _ hs ht).1.2.trans (by rw [hB "n" (by decide)])⟩
    ⟨(h _ _ _ hs ht).2.1.1.1, (h _ _ _ hs ht).2.1.2⟩
  have hu : Agree I P (Function.update env "x" v) B (.pow (.fn "u" (.args [.var "x"])) (.var "r"))
      (.pow (.fn "u" (.args [_])) (.var "r")) :=
    .pow (.fn _ (.cons (fun _ => ⟨hU.1, hU.2.trans (by rw [eval_var, Function.update_self])⟩) .nil))
      (.var ((hB "r" (by decide)).trans (Function.update_of_ne (by decide) _ _).symm)) (by decide)
  obtain ⟨d, e⟩ := hu hF.1
  refine ⟨_, _, _, _, hs, ht, ⟨(h _ _ _ hs ht).2.2, d⟩, rfl, ?_⟩
  rw [show rule64_nondegenerate.body = .app2 .mul
    (.pow (.fn "u" (.args [.var "x"])) (.var "r"))
    (.pow (quotientBase (.pow (.var "x") (.var "n"))) (.var "p")) from rfl, root_int_carry K A hn hz hv, sub_self, zpow_zero, one_mul, eval_mul, e, mul_comm]

theorem rule64_nondegenerate_v2fractional_real : CRule.HoldsFX rule64_nondegenerate.heads rule64_nondegenerate .real :=
  ⟨by simp [Supported, rule64_nondegenerate.heads, Heads.polyQ, Heads.denominator], fun E hE => rule64_nondegenerate_substF
    (PowerCalc.realWith E) (Toolkit.PowerAlg.realWith E)
    (hE Heads.denominator (by simp [rule64_nondegenerate.heads]) _ rfl)⟩

theorem rule64_nondegenerate_v2fractional_complex : CRule.HoldsFX rule64_nondegenerate.heads rule64_nondegenerate .complex :=
  ⟨by simp [Supported, rule64_nondegenerate.heads, Heads.polyQ, Heads.denominator], fun E hE => rule64_nondegenerate_substF
    (PowerCalc.complexWith E) (Toolkit.PowerAlg.complexWith E)
    (hE Heads.denominator (by simp [rule64_nondegenerate.heads]) _ rfl)⟩

/-- The root of a quotient, times `x ^ m` and a power of a polynomial. -/
theorem rule65_nondegenerate_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule65_nondegenerate.x rule65_nondegenerate.conditions rule65_nondegenerate.body rule65_nondegenerate.result
      rule65_nondegenerate.integrals rule65_nondegenerate.substs := by
  refine antiderivSubstHoldsF_quotient (X := .pow (.var "x") (.var "n")) K A D fun env hc => ?_
  obtain ⟨q, hq⟩ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2
  have he : env "e" ≠ 0 := ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 8) rfl))
  have hE : env "b" * env "c" - env "a" * env "d" ≠ 0 := by
    have h := (hc _ (List.mem_of_getElem? (i := 13) rfl)).2.2
    simp only [eval_mul, eval_add, eval_int, eval_var] at h
    exact fun h0 => h (by push_cast; linear_combination h0)
  obtain ⟨m, hm⟩ := int_value (hc _ (List.mem_of_getElem? (i := 4) rfl))
  have hn : env "n" ≠ 0 := ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 10) rfl))
  obtain ⟨z, hz⟩ := int_exponent (hc _ (List.mem_of_getElem? (i := 3) rfl))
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
    simpa [Expr.closed, evalF] using hF.2.1.1.2.2.2.2.2
  have hv₀ := K.ne_zero _ _ hv
  have hv₁ : P.powDefined v (env "n" - 1) := K.defined_of_eq (-1) hv (by push_cast; ring)
  refine ⟨hF.2, P.pow v (env "n"), env "n" * P.pow v (env "n" - 1), by simp [evalF],
    A.ne_zero _ _ hv, by simpa [evalF] using K.hasStrictDerivAt hv,
    mul_ne_zero hn (A.ne_zero _ _ hv₁), fun B hB M hM h => ?_⟩
  have hn' : B "n" ≠ 0 := by rwa [hB "n" (by decide)]
  have hz' : (B "n")⁻¹ = z := by rwa [hB "n" (by decide)]
  obtain ⟨d₁, e₁⟩ := over_eval (I := I) (P := P) K (A := B) (r := .app2 .add (.var "m") (.int 1)) (j := m + 1) hn' hz' ⟨trivial, trivial⟩ (by
    rw [eval_add, eval_var, hB "m" (by decide), hm, eval_int]
    push_cast
    rfl)
  obtain ⟨hs, ht⟩ := exponents_eval d₁ e₁
  have hU := quotient_var K A hn' hz' (by rwa [hB "n" (by decide)]) hM quotientNum quotientDen
    ⟨(h _ _ _ hs ht).1.1.1, (h _ _ _ hs ht).1.2.trans (by rw [hB "n" (by decide)])⟩
    ⟨(h _ _ _ hs ht).2.1.1.1, (h _ _ _ hs ht).2.1.2⟩
  have hu : Agree I P (Function.update env "x" v) B (.pow (.fn "u" (.args [.var "x"])) (.var "r"))
      (.pow (.fn "u" (.args [_])) (.var "r")) :=
    .pow (.fn _ (.cons (fun _ => ⟨hU.1, hU.2.trans (by rw [eval_var, Function.update_self])⟩) .nil))
      (.var ((hB "r" (by decide)).trans (Function.update_of_ne (by decide) _ _).symm)) (by decide)
  obtain ⟨d, e⟩ := hu hF.1.2
  refine ⟨_, _, _, _, hs, ht, ⟨(h _ _ _ hs ht).2.2, d⟩, rfl, ?_⟩
  have hx : evalF I P (Function.update env "x" v) (.pow (.var "x") (.var "m")) = v ^ m := by
    simp only [evalF, Function.update_self, Function.update_of_ne (show "m" ≠ "x" by decide), hm, K.pow_int]
  rw [show rule65_nondegenerate.body = .app2 .mul
    (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.fn "u" (.args [.var "x"])) (.var "r")))
    (.pow (quotientBase (.pow (.var "x") (.var "n"))) (.var "p")) from rfl, root_int_carry K A hn hz hv, add_sub_cancel_right, eval_mul, eval_mul, e, hx]
  ring

theorem rule65_nondegenerate_v2fractional_real : CRule.HoldsFX rule65_nondegenerate.heads rule65_nondegenerate .real :=
  ⟨by simp [Supported, rule65_nondegenerate.heads, Heads.polyQ, Heads.denominator], fun E hE => rule65_nondegenerate_substF
    (PowerCalc.realWith E) (Toolkit.PowerAlg.realWith E)
    (hE Heads.denominator (by simp [rule65_nondegenerate.heads]) _ rfl)⟩

theorem rule65_nondegenerate_v2fractional_complex : CRule.HoldsFX rule65_nondegenerate.heads rule65_nondegenerate .complex :=
  ⟨by simp [Supported, rule65_nondegenerate.heads, Heads.polyQ, Heads.denominator], fun E hE => rule65_nondegenerate_substF
    (PowerCalc.complexWith E) (Toolkit.PowerAlg.complexWith E)
    (hE Heads.denominator (by simp [rule65_nondegenerate.heads]) _ rfl)⟩

end

end OSR.Rubi.S1_4_1
