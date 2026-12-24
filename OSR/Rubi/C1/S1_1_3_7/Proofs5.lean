module

public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.LinearCombinationSums
public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_3_7.Stated3
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.RootSubstitution
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_7

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule46_v2fractional_real : CRule.HoldsFX rule46.heads rule46 .real :=
  ⟨by simp [Supported, rule46.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule46_v2fractional_complex : CRule.HoldsFX rule46.heads rule46 .complex :=
  ⟨by simp [Supported, rule46.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule47_holdsF (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" rule47.conditions rule47.body rule47.result rule47.integrals rule47.substs := by
  refine antiderivSubstHoldsF_of_local fun env hcs t hF => ⟨(env "v1")⁻¹, env "v1", ?_⟩
  have h1 : env "v1" ≠ 0 := by
    simpa [CondF, DefinedF, evalF] using hcs (.ne (.var "v1") (.int 0)) (by simp [rule47])
  have h2 : ∀ v, env "v1" * v * (env "v1")⁻¹ = v := fun v => by field_simp
  simp [rule47, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF, substAtF, K.pow_neg_one, h1, h2]
    at hF ⊢
  refine ⟨by simpa using hasStrictDerivAt_affine 0 (env "v1") t, by tauto, ?_⟩
  field_simp

theorem rule47_v2fractional_real : CRule.HoldsFX rule47.heads rule47 .real :=
  ⟨by simp [Supported, rule47.heads, Heads.polyQ], fun E _ => rule47_holdsF (PowerCalc.realWith E)⟩

theorem rule47_v2fractional_complex : CRule.HoldsFX rule47.heads rule47 .complex :=
  ⟨by simp [Supported, rule47.heads, Heads.polyQ], fun E _ => rule47_holdsF (PowerCalc.complexWith E)⟩

end

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule43_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule43.x rule43.conditions rule43.body rule43.result
      rule43.integrals rule43.substs :=
  antiderivSubstHoldsF_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .mul_right (.root_one K r (.fn _ (.cons (.root_var K r) .nil))) (.pow
    (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.root_pow K r))) (.var rfl) (by decide))

theorem rule43_v2fractional_real : CRule.HoldsFX rule43.heads rule43 .real :=
  ⟨by simp [Supported, rule43.heads, Heads.polyQ, Heads.denominator], fun E hE => rule43_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule43.heads]) _ rfl)⟩

theorem rule43_v2fractional_complex : CRule.HoldsFX rule43.heads rule43 .complex :=
  ⟨by simp [Supported, rule43.heads, Heads.polyQ, Heads.denominator], fun E hE => rule43_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule43.heads]) _ rfl)⟩

end

end OSR.Rubi.S1_1_3_7

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_3_7

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule28_linear [CharZero 𝕜] (L : PolyLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning)
    (hS : I.ext.Gives Heads.finiteSum.sym Heads.finiteSumMeaning) :
    AntiderivRecHoldsF I P "x" rule28.conditions rule28.body rule28.result rule28.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule28, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, condF_pred,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, toInt?_neg_one,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨⟨s1, h1⟩, ⟨k, hk⟩, hk0, ⟨-, h3⟩, -, -, -, ⟨⟨hE, -⟩, -⟩⟩ := hc
  obtain ⟨-, h4⟩ := hF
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
  refine sum_goal (E := I.ext) (Y := I.ext.fn "Pq" [x] * 1) ?_ ?_ ?_
  · exact h4
  · ring
  refine sum_pairs hS hf x K hd (1) (fun j => ?_) (by rw [hi, hn]; ring)
  have c1 := coeff_eq hC hf (k := (j : 𝕜)) j rfl
  have c2 := coeff_eq hC hf (k := n * 2⁻¹ + (j : 𝕜)) (K + j) (by rw [hn']; push_cast; rfl)
  have e2 := intPow_nat I x (e := n * 2⁻¹) K hn'
  refine ⟨⟨(intPow_nat I x j rfl).1, ⟨s1, c1.1⟩, ⟨h0, s1, c2.1⟩, h0, e2.1⟩, ?_⟩
  refine Eq.trans ?_ (mul_one _).symm
  exact congrArg₂ (· * ·) (intPow_nat I x j rfl).2
    (congrArg₂ (· + ·) c1.2 (congrArg₂ (· * ·) c2.2 e2.2))

theorem rule28_v2fractional_real : CRule.HoldsFX rule28.heads rule28 .real :=
  ⟨by simp [Supported, rule28.heads, Heads.polyQ, Heads.coefficient, Heads.exponent,
      Heads.finiteSum], fun E hE => rule28_linear (PolyLaws.realWith E) (hE Heads.polyQ (by simp [rule28.heads]) _ rfl) (hE Heads.coefficient (by simp [rule28.heads]) _ rfl) (hE Heads.exponent (by simp [rule28.heads]) _ rfl) (hE Heads.finiteSum (by simp [rule28.heads]) _ rfl)⟩

theorem rule28_v2fractional_complex : CRule.HoldsFX rule28.heads rule28 .complex :=
  ⟨by simp [Supported, rule28.heads, Heads.polyQ, Heads.coefficient, Heads.exponent,
      Heads.finiteSum], fun E hE => rule28_linear (PolyLaws.complexWith E) (hE Heads.polyQ (by simp [rule28.heads]) _ rfl) (hE Heads.coefficient (by simp [rule28.heads]) _ rfl) (hE Heads.exponent (by simp [rule28.heads]) _ rfl) (hE Heads.finiteSum (by simp [rule28.heads]) _ rfl)⟩

theorem rule38_linear [CharZero 𝕜] (L : PolyLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning)
    (hS : I.ext.Gives Heads.finiteSum.sym Heads.finiteSumMeaning) :
    AntiderivRecHoldsF I P "x" rule38.conditions rule38.body rule38.result rule38.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule38, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, condF_pred,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, toInt?_neg_one,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨k, hk⟩, hk0, -, -, -, -, ⟨⟨hE, -⟩, -⟩⟩ := hc
  obtain ⟨-, h2, h4⟩ := hF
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
  · exact ⟨h2, h4⟩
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
  exact ⟨⟨(intPow_nat I x j rfl).1, ⟨hE, ⟨-1, rfl, fun _ => hn0⟩⟩, r⟩,
      congrArg₂ (· * ·) ((intPow_nat I x j rfl).2) rfl⟩

theorem rule38_v2fractional_real : CRule.HoldsFX rule38.heads rule38 .real :=
  ⟨by simp [Supported, rule38.heads, Heads.polyQ, Heads.coefficient, Heads.exponent,
      Heads.finiteSum], fun E hE => rule38_linear (PolyLaws.realWith E) (hE Heads.polyQ (by simp [rule38.heads]) _ rfl) (hE Heads.coefficient (by simp [rule38.heads]) _ rfl) (hE Heads.exponent (by simp [rule38.heads]) _ rfl) (hE Heads.finiteSum (by simp [rule38.heads]) _ rfl)⟩

theorem rule38_v2fractional_complex : CRule.HoldsFX rule38.heads rule38 .complex :=
  ⟨by simp [Supported, rule38.heads, Heads.polyQ, Heads.coefficient, Heads.exponent,
      Heads.finiteSum], fun E hE => rule38_linear (PolyLaws.complexWith E) (hE Heads.polyQ (by simp [rule38.heads]) _ rfl) (hE Heads.coefficient (by simp [rule38.heads]) _ rfl) (hE Heads.exponent (by simp [rule38.heads]) _ rfl) (hE Heads.finiteSum (by simp [rule38.heads]) _ rfl)⟩

end

end OSR.Rubi.S1_1_3_7
