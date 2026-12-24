module

public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.LinearCombinationSums
public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_3_8.Stated3
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.CarriedIntegrand
public import OSR.Toolkit.PowerSuccSubstitution
public import OSR.Toolkit.RootSubstitution
public import OSR.Toolkit.RootLeaves
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_8

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule28_v2fractional_real : CRule.HoldsFX rule28.heads rule28 .real :=
  ⟨by simp [Supported, rule28.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule28_v2fractional_complex : CRule.HoldsFX rule28.heads rule28 .complex :=
  ⟨by simp [Supported, rule28.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule6_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule6.x rule6.conditions rule6.body rule6.result
      rule6.integrals rule6.substs :=
  antiderivSubstHoldsF_power K A "n" (by decide) (fun _ hc => ne_zero_of_ne (hc _
  (List.mem_of_getElem? (i := 5) rfl)))
    fun env hc hn v hv => .mul_right (.mul_right (.power K A hv (hc _ (List.mem_of_getElem? (i :=
    0) rfl)) hn) (.fn _ (.cons .power_self .nil))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .power_self)) (.var rfl) (by decide))

theorem rule6_v2fractional_real : CRule.HoldsFX rule6.heads rule6 .real :=
  ⟨by simp [Supported, rule6.heads, Heads.polyQ], fun E _ =>
    rule6_substF (PowerCalc.realWith E) (Toolkit.PowerAlg.realWith E)⟩

theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex :=
  ⟨by simp [Supported, rule6.heads, Heads.polyQ], fun E _ =>
    rule6_substF (PowerCalc.complexWith E) (Toolkit.PowerAlg.complexWith E)⟩

end

/-! Rules whose substitution is `y = x ^ (m + 1)`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule4_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule4.x rule4.conditions rule4.body rule4.result
      rule4.integrals rule4.substs :=
  antiderivSubstHoldsF_power_succ K A "m" (by decide) (fun _ hc => ne_neg_one (hc _
  (List.mem_of_getElem? (i := 0) rfl)))
    fun env hc v hv => .mul_right (.factor_mul (fun _ => eval_power_self) (.fn _ (.cons
    .power_succ_self .nil))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.power_over K A hv
    (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 1) rfl))) trivial rfl))) (.var rfl) (by
    decide))

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨by simp [Supported, rule4.heads, Heads.polyQ], fun E _ =>
    rule4_substF (PowerCalc.realWith E) (Toolkit.PowerAlg.realWith E)⟩

theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨by simp [Supported, rule4.heads, Heads.polyQ], fun E _ =>
    rule4_substF (PowerCalc.complexWith E) (Toolkit.PowerAlg.complexWith E)⟩

theorem rule26_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule26.x rule26.conditions rule26.body rule26.result
      rule26.integrals rule26.substs :=
  antiderivSubstHoldsF_power_succ K A "m" (by decide) (fun _ hc => (K.int_over_succ (hc _
  (List.mem_of_getElem? (i := 0) rfl))).1)
    fun env hc v hv => .mul_right (.factor_mul (fun _ => eval_power_self) (.fn _ (.cons
    (.power_over K A hv (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 0) rfl))) trivial rfl)
    .nil))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.power_over K A hv (K.int_over_succ (hc
    _ (List.mem_of_getElem? (i := 0) rfl))) trivial rfl))) (.var rfl) (by decide))

theorem rule26_v2fractional_real : CRule.HoldsFX rule26.heads rule26 .real :=
  ⟨by simp [Supported, rule26.heads, Heads.polyQ], fun E _ =>
    rule26_substF (PowerCalc.realWith E) (Toolkit.PowerAlg.realWith E)⟩

theorem rule26_v2fractional_complex : CRule.HoldsFX rule26.heads rule26 .complex :=
  ⟨by simp [Supported, rule26.heads, Heads.polyQ], fun E _ =>
    rule26_substF (PowerCalc.complexWith E) (Toolkit.PowerAlg.complexWith E)⟩

end

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule24_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule24.x rule24.conditions rule24.body rule24.result
      rule24.integrals rule24.substs :=
  antiderivSubstHoldsF_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.root_any K L r) (.fn _ (.cons (.root_var K r)
    .nil))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.root_pow K r))) (.var rfl) (by decide))

theorem rule24_v2fractional_real : CRule.HoldsFX rule24.heads rule24 .real :=
  ⟨by simp [Supported, rule24.heads, Heads.polyQ, Heads.denominator], fun E hE => rule24_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule24.heads]) _ rfl)⟩

theorem rule24_v2fractional_complex : CRule.HoldsFX rule24.heads rule24 .complex :=
  ⟨by simp [Supported, rule24.heads, Heads.polyQ, Heads.denominator], fun E hE => rule24_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule24.heads]) _ rfl)⟩

end

/-! Roots of a linear term -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule3_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule3.x rule3.conditions rule3.body rule3.result
      rule3.integrals rule3.substs :=
  antiderivSubstHoldsF_root K A D (.inr (.inr ⟨"a", "b", by decide, by decide, by decide, fun _ hc
  => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 7) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc =>
  (hc _ (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .root_pow_last K r (.pow (.mul_linear K r (ne_zero_of_ne (hc _
    (List.mem_of_getElem? (i := 7) rfl)))) (.var rfl) (by decide)) (.fn _ (.cons (.var_linear K r
    (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 7) rfl)))) .nil))

theorem rule3_v2fractional_real : CRule.HoldsFX rule3.heads rule3 .real :=
  ⟨by simp [Supported, rule3.heads, Heads.polyQ, Heads.denominator], fun E hE => rule3_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule3.heads]) _ rfl)⟩

theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  ⟨by simp [Supported, rule3.heads, Heads.polyQ, Heads.denominator], fun E hE => rule3_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule3.heads]) _ rfl)⟩

end

end OSR.Rubi.S1_1_3_8

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_3_8

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule15_linear [CharZero 𝕜] (L : PolyLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning)
    (hS : I.ext.Gives Heads.finiteSum.sym Heads.finiteSumMeaning) :
    AntiderivRecHoldsF I P "x" rule15.conditions rule15.body rule15.result rule15.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule15, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, condF_pred,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, toInt?_neg_one,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨⟨s1, h1⟩, ⟨k, hk⟩, hk0, ⟨-, h3⟩, hc0, -, -, -, -, ⟨⟨hE, -⟩, -⟩⟩ := hc
  obtain ⟨⟨hm, -⟩, h4, h5⟩ := hF
  have hf := (hP _ _).1 h1
  have hN := expon_eq hX ⟨fun v => I.ext.fn "Pq" [v], fun v => I.ext.fnDefined "Pq" [v]⟩
  dsimp only at hN
  obtain ⟨K, hK, hn'⟩ := L.pos_nat k hk hk0
  have hn : n = 2 * (K : 𝕜) := by linear_combination 2 * hn'
  have h0 : ∃ n : ℤ, some (-1) = some n ∧ (n < 0 → True) := ⟨-1, rfl, fun _ => trivial⟩
  have hi := (L.int_pow (v := (2 : 𝕜)) (e := -1) (-1) two_ne_zero (by push_cast; rfl)
    (zpow_neg_one 2)).2
  rw [and_iff_right (Or.inl h0)]
  have hd := L.lt_natCast _ (2 * K) (by
    rw [← hN, Nat.cast_mul, Nat.cast_ofNat, ← hn]; exact h3)
  refine sum_goal (E := I.ext) (Y := I.ext.fn "Pq" [x] * (a + b * P.pow x n)⁻¹) ?_ ?_ ?_
  · exact hm
  · ring
  refine sum_pairs hS hf x K hd ((a + b * P.pow x n)⁻¹) (fun j => ?_) (by rw [hi, hn]; ring)
  have c1 := coeff_eq hC hf (k := (j : 𝕜)) j rfl
  have c2 := coeff_eq hC hf (k := n * 2⁻¹ + (j : 𝕜)) (K + j) (by rw [hn']; push_cast; rfl)
  have e2 := intPow_nat I x (e := n * 2⁻¹) K hn'
  have e3 := intPow_nat I x (e := n) (2 * K) (by rw [hn]; push_cast; rfl)
  have hx := L.pow.ne_zero _ _ h4
  have e4 : P.pow x n = x ^ (2 * K) :=
    (L.int_pow (v := x) (e := n) (2 * K : ℕ) hx (by rw [hn]; push_cast; rfl) (zpow_natCast x _)).2
  rw [e4] at h5 ⊢
  have e5 := intPow_nat I c (e := (j : 𝕜)) j rfl
  have e6 := intPow_nat I (c * x) (e := (j : 𝕜)) j rfl
  have e7 := congrArg₂ (· * ·) e5.2 (congrArg (fun y => a + b * y) e3.2)
  have hcj := pow_ne_zero j hc0
  refine ⟨⟨⟨e6.1, ⟨s1, c1.1⟩, ⟨h0, s1, c2.1⟩, h0, e2.1⟩, ⟨e5.1, e3.1⟩, -1, rfl,
      fun _ h => mul_ne_zero hcj h5 (e7.symm.trans h)⟩, ?_⟩
  refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) e6.2
    (congrArg₂ (· + ·) c1.2 (congrArg₂ (· * ·) c2.2 e2.2))) (congrArg (·⁻¹) e7)).trans ?_
  dsimp only
  rw [mul_pow, mul_inv]
  field_simp

theorem rule15_v2fractional_real : CRule.HoldsFX rule15.heads rule15 .real :=
  ⟨by simp [Supported, rule15.heads, Heads.polyQ, Heads.coefficient, Heads.exponent,
      Heads.finiteSum], fun E hE => rule15_linear (PolyLaws.realWith E) (hE Heads.polyQ (by simp [rule15.heads]) _ rfl) (hE Heads.coefficient (by simp [rule15.heads]) _ rfl) (hE Heads.exponent (by simp [rule15.heads]) _ rfl) (hE Heads.finiteSum (by simp [rule15.heads]) _ rfl)⟩

theorem rule15_v2fractional_complex : CRule.HoldsFX rule15.heads rule15 .complex :=
  ⟨by simp [Supported, rule15.heads, Heads.polyQ, Heads.coefficient, Heads.exponent,
      Heads.finiteSum], fun E hE => rule15_linear (PolyLaws.complexWith E) (hE Heads.polyQ (by simp [rule15.heads]) _ rfl) (hE Heads.coefficient (by simp [rule15.heads]) _ rfl) (hE Heads.exponent (by simp [rule15.heads]) _ rfl) (hE Heads.finiteSum (by simp [rule15.heads]) _ rfl)⟩

theorem rule17_linear [CharZero 𝕜] (L : PolyLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning)
    (hS : I.ext.Gives Heads.finiteSum.sym Heads.finiteSumMeaning) :
    AntiderivRecHoldsF I P "x" rule17.conditions rule17.body rule17.result rule17.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule17, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, condF_pred,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, toInt?_neg_one,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨k, hk⟩, hk0, hc0, -, -, -, -, -, ⟨⟨hE, -⟩, -⟩⟩ := hc
  obtain ⟨⟨hm, -⟩, h2, h4⟩ := hF
  have hf := (hP _ _).1 h1
  have hN := expon_eq hX ⟨fun v => I.ext.fn "Pq" [v], fun v => I.ext.fnDefined "Pq" [v]⟩
  dsimp only at hN
  obtain ⟨K, hK, hn'⟩ := L.pos_nat k hk hk0
  have hn : n = 2 * (K : 𝕜) := by linear_combination 2 * hn'
  have h0 : ∃ n : ℤ, some (-1) = some n ∧ (n < 0 → True) := ⟨-1, rfl, fun _ => trivial⟩
  have hi := (L.int_pow (v := (2 : 𝕜)) (e := -1) (-1) two_ne_zero (by push_cast; rfl)
    (zpow_neg_one 2)).2
  rw [and_iff_right (Or.inl h0)]
  have hK0 : (K : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  have hK1 : (K : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  have hn0 : n ≠ 0 := by rw [hn]; exact mul_ne_zero two_ne_zero hK0
  generalize hd : (Heads.toPoly fun v => I.ext.fn "Pq" [v]).natDegree = N at hN
  refine sum_goal (E := I.ext) (Y := I.ext.fn "Pq" [x]) ?_ ?_ ?_
  · exact ⟨hm, h2, h4⟩
  · ring
  refine sum_classes hS hf x K hK (fun j => coeffSumHalf I _ x (fun v => (j : 𝕜) + v * n
      * 2⁻¹) (fun v => v * n * 2⁻¹))
    (fun j => 2 * (I.ext.bind Heads.exponent.sym [fun v => I.ext.fn "Pq" [v]] [] + -1 * (j : 𝕜))
        * n⁻¹ + 1)
    (fun j => ((N : ℚ) - j) * (K : ℚ)⁻¹ + 1)
    (fun j => by rw [hN, hn]; push_cast; field_simp; ring)
    (fun j => by rw [hd]; field_simp; linarith)
    (fun j k => by
      have h := coeff_term hC hf x (i := (j : 𝕜) + k * n * 2⁻¹) (e := k * n * 2⁻¹) (j + k * K) (k
          * K)
        (by rw [hn]; push_cast; ring) (by rw [hn]; push_cast; ring)
      exact ⟨⟨⟨h0, h.1.1⟩, h0, h.1.2⟩, h.2⟩)
    (fun j r => ?_)
    (by rw [hi, hn]; ring)
  exact ⟨⟨⟨(intPow_nat I (c * x) j rfl).1, (intPow_nat I c j rfl).1, ⟨-1, rfl,
      fun _ h => pow_ne_zero j hc0 ((intPow_nat I c j rfl).2.symm.trans h)⟩⟩, ⟨hE, ⟨-1, rfl,
      fun _ => hn0⟩⟩, r⟩, congrArg₂ (· * ·) ((congrArg₂ (fun a b => a * b⁻¹) (intPow_nat I (c
      * x) j rfl).2
      (intPow_nat I c j rfl).2).trans (by rw [mul_pow, mul_right_comm,
          mul_inv_cancel₀ (pow_ne_zero j hc0), one_mul])) rfl⟩

theorem rule17_v2fractional_real : CRule.HoldsFX rule17.heads rule17 .real :=
  ⟨by simp [Supported, rule17.heads, Heads.polyQ, Heads.coefficient, Heads.exponent,
      Heads.finiteSum], fun E hE => rule17_linear (PolyLaws.realWith E) (hE Heads.polyQ (by simp [rule17.heads]) _ rfl) (hE Heads.coefficient (by simp [rule17.heads]) _ rfl) (hE Heads.exponent (by simp [rule17.heads]) _ rfl) (hE Heads.finiteSum (by simp [rule17.heads]) _ rfl)⟩

theorem rule17_v2fractional_complex : CRule.HoldsFX rule17.heads rule17 .complex :=
  ⟨by simp [Supported, rule17.heads, Heads.polyQ, Heads.coefficient, Heads.exponent,
      Heads.finiteSum], fun E hE => rule17_linear (PolyLaws.complexWith E) (hE Heads.polyQ (by simp [rule17.heads]) _ rfl) (hE Heads.coefficient (by simp [rule17.heads]) _ rfl) (hE Heads.exponent (by simp [rule17.heads]) _ rfl) (hE Heads.finiteSum (by simp [rule17.heads]) _ rfl)⟩

end

end OSR.Rubi.S1_1_3_8
