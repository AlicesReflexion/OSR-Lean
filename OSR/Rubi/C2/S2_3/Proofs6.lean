module

public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C2.S2_3.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.RootLeaves
public import OSR.Toolkit.ExponentialRoot
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S2_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule2_v2fractional_real : CRule.HoldsFX rule2.heads rule2 .real :=
  ⟨by simp [Supported, rule2.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule2_v2fractional_complex : CRule.HoldsFX rule2.heads rule2 .complex :=
  ⟨by simp [Supported, rule2.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule5_v2fractional_real : CRule.HoldsFX rule5.heads rule5 .real :=
  ⟨by simp [Supported, rule5.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  ⟨by simp [Supported, rule5.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule34_v2fractional_real : CRule.HoldsFX rule34.heads rule34 .real :=
  ⟨by simp [Supported, rule34.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule34_v2fractional_complex : CRule.HoldsFX rule34.heads rule34 .complex :=
  ⟨by simp [Supported, rule34.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem listRule2_v2fractional_real : CRule.HoldsFX listRule2.heads listRule2 .real :=
  ⟨by simp [Supported, listRule2.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem listRule2_v2fractional_complex : CRule.HoldsFX listRule2.heads listRule2 .complex :=
  ⟨by simp [Supported, listRule2.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

/-! Roots of a linear term -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule13_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule13.x rule13.conditions rule13.body rule13.result
      rule13.integrals rule13.substs :=
  antiderivSubstHoldsF_root K A D (.inr (.inr ⟨"c", "d", by decide, by decide, by decide, fun _ hc
  => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 3) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc =>
  rat_of_two_div K (hc _ (List.mem_of_getElem? (i := 0) rfl)))
    fun env hc q v y w r => .root_one K r (.pow (.var rfl) (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.root_base_pow K r))) (by decide))

theorem rule13_v2fractional_real : CRule.HoldsFX rule13.heads rule13 .real :=
  ⟨by simp [Supported, rule13.heads, Heads.denominator], fun E hE => rule13_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule13.heads]) _ rfl)⟩

theorem rule13_v2fractional_complex : CRule.HoldsFX rule13.heads rule13 .complex :=
  ⟨by simp [Supported, rule13.heads, Heads.denominator], fun E hE => rule13_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule13.heads]) _ rfl)⟩

end

end OSR.Rubi.S2_3

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S2_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule3_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule3.conditions rule3.body rule3.result rule3.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule3, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "F" = F, env "v0" = v0, env "v1" = v1 at *
  obtain ⟨-, H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  refine ⟨⟨H4, H3⟩, ?_⟩
  ring

theorem rule3_v2fractional_real : CRule.HoldsFX rule3.heads rule3 .real :=
  ⟨by simp [Supported, rule3.heads, Heads.polyQ], fun E _ => rule3_linear (Laws.realWith E)⟩

theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  ⟨by simp [Supported, rule3.heads, Heads.polyQ], fun E _ => rule3_linear (Laws.complexWith E)⟩

theorem rule6_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule6.conditions rule6.body rule6.result rule6.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule6, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "F" = F, env "v0" = v0, env "v1" = v1 at *
  obtain ⟨-, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  refine ⟨⟨H7, H5, H6⟩, ?_⟩
  ring

theorem rule6_v2fractional_real : CRule.HoldsFX rule6.heads rule6 .real :=
  ⟨by simp [Supported, rule6.heads, Heads.polyQ], fun E _ => rule6_linear (Laws.realWith E)⟩

theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex :=
  ⟨by simp [Supported, rule6.heads, Heads.polyQ], fun E _ => rule6_linear (Laws.complexWith E)⟩

theorem listRule3_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule3.conditions listRule3.body listRule3.result listRule3.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule3, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "F" = F, env "c" = c, env "v0" = v0, env "v1" = v1 at *
  obtain ⟨-, H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  refine ⟨⟨H5, H4⟩, ?_⟩
  ring

theorem listRule3_v2fractional_real : CRule.HoldsFX listRule3.heads listRule3 .real :=
  ⟨by simp [Supported, listRule3.heads, Heads.polyQ], fun E _ => listRule3_linear (Laws.realWith E)⟩

theorem listRule3_v2fractional_complex : CRule.HoldsFX listRule3.heads listRule3 .complex :=
  ⟨by simp [Supported, listRule3.heads, Heads.polyQ],
      fun E _ => listRule3_linear (Laws.complexWith E)⟩

theorem rule33_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule33.conditions rule33.body rule33.result rule33.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule33, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨-, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6, H7⟩ := hF
  refine ⟨⟨⟨H6, H7⟩, H5⟩, ?_⟩
  ring

theorem rule33_v2fractional_real : CRule.HoldsFX rule33.heads rule33 .real :=
  ⟨by simp [Supported, rule33.heads, Heads.polyQ], fun E _ => rule33_linear (Laws.realWith E)⟩

theorem rule33_v2fractional_complex : CRule.HoldsFX rule33.heads rule33 .complex :=
  ⟨by simp [Supported, rule33.heads, Heads.polyQ], fun E _ => rule33_linear (Laws.complexWith E)⟩

theorem rule79_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule79.conditions rule79.body rule79.result rule79.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule79, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "m" = m, env "F" = F, env "g" = g, env "d" = d, env "e" = e, env "n" = n,
      env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨-, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨⟨H8, H9⟩, H10, H11⟩, H12⟩ := hF
  have hp1 := L.int_pow (v := I.ext.fn "u" [x]) (e := (k1 : 𝕜)) (r := I.ext.fn "u" [x] ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  simp only [hp1.2]
  refine ⟨⟨⟨H10, H11⟩, ⟨H8, hp1.1⟩, H12⟩, ?_⟩
  ring

theorem rule79_v2fractional_real : CRule.HoldsFX rule79.heads rule79 .real :=
  ⟨by simp [Supported, rule79.heads, Heads.polyQ], fun E _ => rule79_linear (Laws.realWith E)⟩

theorem rule79_v2fractional_complex : CRule.HoldsFX rule79.heads rule79 .complex :=
  ⟨by simp [Supported, rule79.heads, Heads.polyQ], fun E _ => rule79_linear (Laws.complexWith E)⟩

theorem rule80_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule80.conditions rule80.body rule80.result rule80.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule80, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "m" = m, env "F" = F, env "g" = g, env "d" = d, env "e" = e, env "n" = n,
      env "a" = a, env "c" = c at *
  obtain ⟨-, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨⟨H8, H9⟩, H10, H11⟩, H12⟩ := hF
  have hp1 := L.int_pow (v := I.ext.fn "u" [x]) (e := (k1 : 𝕜)) (r := I.ext.fn "u" [x] ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  simp only [hp1.2]
  refine ⟨⟨⟨H10, H11⟩, ⟨H8, hp1.1⟩, H12⟩, ?_⟩
  ring

theorem rule80_v2fractional_real : CRule.HoldsFX rule80.heads rule80 .real :=
  ⟨by simp [Supported, rule80.heads, Heads.polyQ], fun E _ => rule80_linear (Laws.realWith E)⟩

theorem rule80_v2fractional_complex : CRule.HoldsFX rule80.heads rule80 .complex :=
  ⟨by simp [Supported, rule80.heads, Heads.polyQ], fun E _ => rule80_linear (Laws.complexWith E)⟩

end

/-! The substitution `y = F ^ (e (c + d x) / k)` -/

section

open OSR OSR.Calculus OSR.FractionalPower

/-- The quotient of the two rates in 2.3 #98. -/
abbrev rate : Expr := (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.app2 .mul (.app2 .mul (.var "s") (.var "t")) (.app1 .ln (.var "H")))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1))))

/-- The substitution `y = F ^ (e (c + d x) / k)`. -/
theorem rule64_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    {S : 𝕜 → Prop} (X : ExpPower I P S) (D : ReadsDenominator I)
    (N : I.ext.Gives ⟨"rubi1", "Numerator"⟩ (Heads.onRational fun q => q.num)) :
    AntiderivSubstHoldsF I P rule64.x rule64.conditions rule64.body rule64.result
      rule64.integrals rule64.substs := by
  refine antiderivSubstHoldsF_near (x := "x") (by decide) fun env hc => ?_
  have c₀ := hc (.rat rate) (List.mem_of_getElem? (i := 0) rfl)
  obtain ⟨q, hq⟩ := c₀.2
  have hh : env "h" ≠ 0 := ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 1) rfl))
  have hg : env "g" ≠ 0 := ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 2) rfl))
  have ht : env "t" ≠ 0 := ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 3) rfl))
  have hs : env "s" ≠ 0 := ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 4) rfl))
  have he : env "e" ≠ 0 := ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 7) rfl))
  have hd : env "d" ≠ 0 := ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 8) rfl))
  have hL : env "d" * env "e" * I.ln (env "F") ≠ 0 := K.ne_of_closed_neg_one (by
    have := c₀.1.2.2.2
    simpa [Expr.closed, evalF] using this)
  have hlF : I.ln (env "F") ≠ 0 := right_ne_zero_of_mul hL
  have hq' : env "g" * env "h" * I.ln (env "G") + env "s" * env "t" * I.ln (env "H") =
      q * (env "d" * env "e" * I.ln (env "F")) := by
    simp only [rate, eval_mul, eval_add, eval_inv K, eval_var] at hq
    change (env "g" * env "h" * I.ln (env "G") + env "s" * env "t" * I.ln (env "H")) *
      (env "d" * env "e" * I.ln (env "F"))⁻¹ = q at hq
    rw [← hq, inv_mul_cancel_right₀ hL]
  have hr : ∀ E : String → 𝕜, (∀ n, n ≠ "x" → n ≠ "I1" → E n = env n) →
      DefinedF I P E rate ∧ evalF I P E rate = q := fun E hE => by
    have c : ∀ n, n ≠ "x" → n ≠ "I1" → Agree I P env E (.var n) (.var n) := fun n h₁ h₂ =>
      .var (hE n h₁ h₂)
    obtain ⟨d, e⟩ := Agree.app2 .mul (.app2 .add
      (.app2 .mul (.app2 .mul (c "g" (by decide) (by decide)) (c "h" (by decide) (by decide)))
        (.app1 .ln (c "G" (by decide) (by decide))))
      (.app2 .mul (.app2 .mul (c "s" (by decide) (by decide)) (c "t" (by decide) (by decide)))
        (.app1 .ln (c "H" (by decide) (by decide)))))
      (.pow (.app2 .mul (.app2 .mul (c "d" (by decide) (by decide)) (c "e" (by decide) (by decide)))
        (.app1 .ln (c "F" (by decide) (by decide)))) (.int (-1)) fun h => h) c₀.1
    exact ⟨d, e.trans hq⟩
  have hk : (q.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  refine ⟨q.den * P.pow (env "G") (env "f" * env "h" + -env "c" * env "g" * env "h" * (env "d")⁻¹) *
    P.pow (env "H") (env "r" * env "t" + -env "c" * env "s" * env "t" * (env "d")⁻¹) *
    (env "d" * env "e" * I.ln (env "F"))⁻¹,
    fun v => P.pow (env "F") (env "e" * (env "c" + env "d" * v) * (q.den : 𝕜)⁻¹), fun v hF => ?_⟩
  have uv : ∀ w n, n ≠ "x" → evalF I P (Function.update env "x" w) (.var n) = env n := fun w n hn =>
    Function.update_of_ne hn _ _
  have ux : ∀ w, evalF I P (Function.update env "x" w) (.var "x") = w := fun w =>
    Function.update_self _ _ _
  have hG : S (env "G") := X.near _ (env "h" * env "f") (env "h" * env "g") v (mul_ne_zero hh hg)
    (hF.mono fun w hw => by
      have := hw.1.1.2.2.resolve_left (by simp [Expr.closed])
      simp only [eval_mul, eval_add, uv w _ (show "h" ≠ "x" by decide), uv w _ (show "G" ≠ "x" by decide), uv w _ (show "f" ≠ "x" by decide), uv w _ (show "g" ≠ "x" by decide), ux] at this
      rwa [mul_add, ← mul_assoc] at this)
  have hH : S (env "H") := X.near _ (env "t" * env "r") (env "t" * env "s") v (mul_ne_zero ht hs)
    (hF.mono fun w hw => by
      have := hw.1.2.2.2.resolve_left (by simp [Expr.closed])
      simp only [eval_mul, eval_add, uv w _ (show "H" ≠ "x" by decide), uv w _ (show "t" ≠ "x" by decide), uv w _ (show "r" ≠ "x" by decide), uv w _ (show "s" ≠ "x" by decide), ux] at this
      rwa [mul_add, ← mul_assoc] at this)
  have hS : S (env "F") := X.near _ (env "e" * env "c") (env "e" * env "d") v (mul_ne_zero he hd)
    (hF.mono fun w hw => by
      have := hw.2.1.2.2.2.2.resolve_left (by simp [Expr.closed])
      simp only [eval_mul, eval_add, uv w _ (show "F" ≠ "x" by decide), uv w _ (show "e" ≠ "x" by decide), uv w _ (show "c" ≠ "x" by decide), uv w _ (show "d" ≠ "x" by decide), ux] at this
      rwa [mul_add, ← mul_assoc] at this)
  have hv := hF.self_of_nhds
  have hdi := mul_inv_cancel₀ hd
  obtain ⟨m₁, m₂⟩ := X.carry (q := q) (a₁ := env "h" * (env "f" + env "g" * v) * I.ln (env "G"))
    (a₂ := env "t" * (env "r" + env "s" * v) * I.ln (env "H"))
    (c₁ := (env "f" * env "h" + -env "c" * env "g" * env "h" * (env "d")⁻¹) * I.ln (env "G"))
    (c₂ := (env "r" * env "t" + -env "c" * env "s" * env "t" * (env "d")⁻¹) * I.ln (env "H"))
    (b := env "e" * (env "c" + env "d" * v) * I.ln (env "F")) (by
      linear_combination (v + env "c" * (env "d")⁻¹) * hq' +
        q * env "e" * env "c" * I.ln (env "F") * hdi)
  have hy : ∀ w, P.pow (env "F") (env "e" * (env "c" + env "d" * w) * (q.den : 𝕜)⁻¹) =
      I.exp (env "e" * (env "c" + env "d" * w) * I.ln (env "F") * (q.den : 𝕜)⁻¹) := fun w => by
    rw [X.exp_ln _ _ hS]
    congr 1
    ring
  have hy₀ := X.ne_zero (env "e" * (env "c" + env "d" * v) * I.ln (env "F") * (q.den : 𝕜)⁻¹)
  have hden : ∀ E : String → 𝕜, (∀ n, n ≠ "x" → n ≠ "I1" → E n = env n) →
      DefinedF I P E (den rate) ∧ evalF I P E (den rate) = q.den := fun E hE =>
    D.den_eval (hr E hE).1 (hr E hE).2
  have hu : ∀ w, ∀ n, n ≠ "x" → n ≠ "I1" → Function.update env "x" w n = env n := fun w n hn _ =>
    Function.update_of_ne hn _ _
  have hB := hu (P.pow (env "F") (env "e" * (env "c" + env "d" * v) * (q.den : 𝕜)⁻¹))
  have hx : evalF I P (Function.update env "x"
      (P.pow (env "F") (env "e" * (env "c" + env "d" * v) * (q.den : 𝕜)⁻¹))) (.var "x") = _ := ux _
  have hF' : P.pow (env "F") (env "e" * (env "c" + env "d" * v)) =
      I.exp (env "e" * (env "c" + env "d" * v) * I.ln (env "F")) := X.exp_ln _ _ hS
  rw [hy v] at hB hx
  -- the power `(a + b y ^ k) ^ p`
  obtain ⟨d₁, e₁⟩ := hden _ hB
  obtain ⟨d₂, e₂⟩ := K.int_power (b := .var "x") (z := q.den) trivial hx hy₀ d₁ (by rw [e₁]; simp)
  obtain ⟨d₃, e₃⟩ := K.int_power (b := .var "x") (z := q.num - 1)
    (e := .app2 .add (.head ⟨"rubi1", "Numerator"⟩ (.args [rate])) (.app2 .mul (.int (-1)) (.int 1)))
    trivial hx hy₀ (by
      obtain ⟨h₁, h₂⟩ := N [(q : 𝕜)]
      refine ⟨⟨⟨(hr _ hB).1, trivial⟩, ?_⟩, trivial, trivial⟩
      change I.ext.headDefined _ [evalF I P _ rate]
      rw [(hr _ hB).2]
      exact h₂.2 ⟨q, rfl⟩) (by
      obtain ⟨h₁, h₂⟩ := N [(q : 𝕜)]
      have : evalF I P (Function.update env "x" (I.exp (env "e" * (env "c" + env "d" * v) *
          I.ln (env "F") * (q.den : 𝕜)⁻¹))) (.head ⟨"rubi1", "Numerator"⟩ (.args [rate])) = q.num := by
        change I.ext.head _ [evalF I P _ rate] = _
        rw [(hr _ hB).2, h₁]
        simp [Heads.ratValue?_cast]
      simp only [eval_add, eval_mul, eval_int, this]
      push_cast
      ring)
  rw [zpow_natCast, m₂] at e₂
  have ha : Agree I P (Function.update env "x" v) (Function.update env "x" (I.exp (env "e" *
      (env "c" + env "d" * v) * I.ln (env "F") * (q.den : 𝕜)⁻¹)))
      (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e")
        (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))
      (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (den rate)))) (.var "p")) :=
    .pow (.app2 .add (.var ((hB "a" (by decide) (by decide)).trans (hu v "a" (by decide) (by decide)).symm))
      (.app2 .mul (.var ((hB "b" (by decide) (by decide)).trans (hu v "b" (by decide) (by decide)).symm))
      fun _ => ⟨d₂, e₂.trans (by
        change _ = P.pow _ _
        simp only [eval_mul, eval_add, ux, uv v _ (show "F" ≠ "x" by decide), uv v _ (show "e" ≠ "x" by decide), uv v _ (show "c" ≠ "x" by decide), uv v _ (show "d" ≠ "x" by decide), hF'])⟩))
      (.var ((hB "p" (by decide) (by decide)).trans (hu v "p" (by decide) (by decide)).symm))
      (by decide)
  obtain ⟨d₄, e₄⟩ := ha hv.2
  have hD : HasStrictDerivAt (fun w => P.pow (env "F") (env "e" * (env "c" + env "d" * w) * (q.den : 𝕜)⁻¹))
      (I.exp (env "e" * (env "c" + env "d" * v) * I.ln (env "F") * (q.den : 𝕜)⁻¹) *
        (env "e" * env "d" * I.ln (env "F") * (q.den : 𝕜)⁻¹)) v := by
    simp only [hy]
    exact (X.deriv _).comp v (((((((hasStrictDerivAt_id v).const_mul (env "d")).const_add (env "c")).const_mul
      (env "e")).mul_const (I.ln (env "F"))).mul_const ((q.den : 𝕜)⁻¹)).congr_deriv (by ring))
  refine ⟨?_, fun E hE _ => ?_, ?_, _, hD, mul_ne_zero hy₀ (mul_ne_zero (mul_ne_zero
    (mul_ne_zero he hd) hlF) (inv_ne_zero hk)), ?_⟩
  · obtain ⟨d₁, e₁⟩ := hden _ (hu v)
    have e₂ : evalF I P (Function.update env "x" v) (.app2 .mul (.app2 .mul (.var "e")
        (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (den rate) (.int (-1)))) =
        env "e" * (env "c" + env "d" * v) * (q.den : 𝕜)⁻¹ := by
      simp only [eval_mul, eval_add, eval_inv K, e₁, ux, uv v _ (show "e" ≠ "x" by decide), uv v _ (show "c" ≠ "x" by decide), uv v _ (show "d" ≠ "x" by decide)]
    refine ⟨⟨trivial, ⟨⟨trivial, trivial, trivial, trivial⟩, defined_inv _ d₁ (e₁.trans_ne hk)⟩,
      .inr (X.defined _ _ ?_)⟩, ?_⟩
    · rwa [uv v _ (by decide)]
    · change P.pow _ (evalF I P (Function.update env "x" v) _) = _
      rw [e₂, uv v _ (by decide)]
  · obtain ⟨d₁, e₁⟩ := hden E hE
    have ev : ∀ n, n ≠ "x" → n ≠ "I1" → evalF I P E (.var n) = env n := hE
    have ed : evalF I P E (.var "d") ≠ 0 := by rwa [ev _ (by decide) (by decide)]
    have dL : DefinedF I P E (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) :=
      (hr E hE).1.2.1
    have eL : evalF I P E (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) =
        env "d" * env "e" * I.ln (env "F") := by
      change evalF I P E (.var "d") * evalF I P E (.var "e") * I.ln (evalF I P E (.var "F")) = _
      simp only [ev _ (show "d" ≠ "x" by decide) (by decide), ev _ (show "e" ≠ "x" by decide)
        (by decide), ev _ (show "F" ≠ "x" by decide) (by decide)]
    refine ⟨⟨⟨⟨d₁, trivial, ⟨⟨trivial, trivial⟩, ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩,
      defined_inv _ trivial ed⟩, .inr (X.defined _ _ ?_)⟩, trivial, ⟨⟨trivial, trivial⟩,
      ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, defined_inv _ trivial ed⟩,
      .inr (X.defined _ _ ?_)⟩, defined_inv _ dL (by rwa [eL])⟩, ?_⟩
    · rwa [ev _ (by decide) (by decide)]
    · rwa [ev _ (by decide) (by decide)]
    · rw [eval_mul, eval_mul, eval_mul, eval_inv K, eL]
      congr 1
      congr 1
      · congr 1
        change P.pow _ _ = P.pow _ _
        simp only [eval_mul, eval_add, eval_inv K, eval_int, ev _ (show "G" ≠ "x" by decide) (by decide), ev _ (show "f" ≠ "x" by decide) (by decide), ev _ (show "h" ≠ "x" by decide) (by decide), ev _ (show "c" ≠ "x" by decide) (by decide), ev _ (show "g" ≠ "x" by decide) (by decide), ev _ (show "d" ≠ "x" by decide) (by decide)]
        push_cast
        rw [neg_one_mul]
      · change P.pow _ _ = P.pow _ _
        simp only [eval_mul, eval_add, eval_inv K, eval_int, ev _ (show "H" ≠ "x" by decide) (by decide), ev _ (show "r" ≠ "x" by decide) (by decide), ev _ (show "t" ≠ "x" by decide) (by decide), ev _ (show "c" ≠ "x" by decide) (by decide), ev _ (show "s" ≠ "x" by decide) (by decide), ev _ (show "d" ≠ "x" by decide) (by decide)]
        push_cast
        rw [neg_one_mul]
  · dsimp only
    rw [hy v]
    exact ⟨d₃, d₄⟩
  · dsimp only
    rw [hy v]
    have e₅ : evalF I P (Function.update env "x" v) (.pow (.var "G") (.app2 .mul (.var "h")
        (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) =
        I.exp (env "h" * (env "f" + env "g" * v) * I.ln (env "G")) := by
      change P.pow _ _ = _
      simp only [eval_mul, eval_add, ux, uv v _ (show "G" ≠ "x" by decide), uv v _ (show "h" ≠ "x" by decide), uv v _ (show "f" ≠ "x" by decide), uv v _ (show "g" ≠ "x" by decide), X.exp_ln _ _ hG]
    have e₆ : evalF I P (Function.update env "x" v) (.pow (.var "H") (.app2 .mul (.var "t")
        (.app2 .add (.var "r") (.app2 .mul (.var "s") (.var "x"))))) =
        I.exp (env "t" * (env "r" + env "s" * v) * I.ln (env "H")) := by
      change P.pow _ _ = _
      simp only [eval_mul, eval_add, ux, uv v _ (show "H" ≠ "x" by decide), uv v _ (show "t" ≠ "x" by decide), uv v _ (show "r" ≠ "x" by decide), uv v _ (show "s" ≠ "x" by decide), X.exp_ln _ _ hH]
    change evalF I P _ (.app2 .mul (.app2 .mul _ _) _) = _ * (evalF I P _ (.app2 .mul _ _) * _)
    rw [eval_mul, eval_mul, e₅, e₆, m₁]
    erw [eval_mul, e₃, e₄]
    rw [X.exp_ln _ _ hG, X.exp_ln _ _ hH, zpow_sub_one₀ hy₀]
    generalize I.exp (env "e" * (env "c" + env "d" * v) * I.ln (env "F") * (q.den : 𝕜)⁻¹) = Y at *
    field_simp

theorem rule64_v2fractional_real : CRule.HoldsFX rule64.heads rule64 .real :=
  ⟨by simp [Supported, rule64.heads, Heads.denominator, Heads.numerator], fun E hE => rule64_substF
    (PowerCalc.realWith E) (ExpPower.realWith E)
    (hE Heads.denominator (by simp [rule64.heads]) _ rfl)
    (hE Heads.numerator (by simp [rule64.heads]) _ rfl)⟩

theorem rule64_v2fractional_complex : CRule.HoldsFX rule64.heads rule64 .complex :=
  ⟨by simp [Supported, rule64.heads, Heads.denominator, Heads.numerator], fun E hE => rule64_substF
    (PowerCalc.complexWith E) (ExpPower.complexWith E)
    (hE Heads.denominator (by simp [rule64.heads]) _ rfl)
    (hE Heads.numerator (by simp [rule64.heads]) _ rfl)⟩

end

end OSR.Rubi.S2_3
