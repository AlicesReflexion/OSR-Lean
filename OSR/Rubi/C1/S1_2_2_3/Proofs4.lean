module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_2.Lemmas
public import OSR.Rubi.C1.S1_2_2_3.Lemmas
public import OSR.Rubi.C1.S1_2_2_3.Proofs5
public import OSR.Rubi.C1.S1_2_2_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrinomialProducts
public import OSR.Toolkit.WeakerConditions
public import OSRTest.Calculus
public import OSR.Toolkit.DefinedCondition
public import OSR.Toolkit.PowerSplit

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_2_3

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.3 #88: splitting into two integrals. -/
theorem r1223c88_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule88.conditions
      rule88.body rule88.result
      rule88.integrals := by
  intro env hcs t hF
  simp [rule88, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize hz1 : a + b * t ^ 2 + c * t ^ 4 = z1 at *
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rule88_fractional_real : rule88.HoldsF .real :=
  r1223c88_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule88_fractional_complex : rule88.HoldsF .complex :=
  r1223c88_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

/-- 1.2.2.3 #89: splitting into two integrals. -/
theorem r1223c89_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule89.conditions
      rule89.body rule89.result
      rule89.integrals := by
  intro env hcs t hF
  simp [rule89, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hi1, ho1, he1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 4) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 4) (p + 1) = P.pow (a + c * t ^ 4) p * (a + c * t ^ 4) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + c * t ^ 4) p = W2 at *
  generalize hz1 : a + c * t ^ 4 = z1 at *
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rule89_fractional_real : rule89.HoldsF .real :=
  r1223c89_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule89_fractional_complex : rule89.HoldsF .complex :=
  r1223c89_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `r1223c95` with the condition `d ≠ 0`. -/
def rule95_nondegenerate : CRule :=
  { Toolkit.r1223c95 with
    id := Toolkit.r1223c95.id ++ "_nondegenerate"
    conditions := Toolkit.r1223c95.conditions ++ [.ne (.var "d") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.3 #95: raising `q` by 1. -/
theorem r1223c95Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule95_nondegenerate.conditions
      rule95_nondegenerate.body
        rule95_nondegenerate.result
      rule95_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule95_nondegenerate, Toolkit.r1223c95, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hn1, hi1, hl1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbcu0 := ic.radicand_ne hbb.self_of_nhds (K.ne_of_closed_neg_one hbc.self_of_nhds)
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬q + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).fun_mul (K.hasDerivAt_comp'
    (f := fun v => d + e * v ^ 2) hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).const_add _))).fun_mul (chain (f := fun v => a + c * v ^ 4)
    (ic.root _ hbb.self_of_nhds hbcu0) ((((hasDerivAt_id' t).fun_pow 4).const_mul _).const_add
    _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + 1) = P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hd1 h1 hp1
  generalize P.pow (d + e * t ^ 2) (q + 1) = W1 at *
  generalize I.root (a + c * t ^ 4) 2 = z1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  generalize hw2 : q + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rule95_nondegenerate_fractional_real : rule95_nondegenerate.HoldsF .real :=
  r1223c95Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule95_nondegenerate_fractional_complex : rule95_nondegenerate.HoldsF .complex
  :=
  r1223c95Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule83_linear {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule83.conditions rule83.body rule83.result rule83.integrals := by
  refine L.linear_defined (by decide) fun env hc hv x hF => ?_
  simp only [rule83, Conds, CondVal, Values, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  have h1 : I.rootDefined (c * a⁻¹) 2 := by tauto
  have ha : a ≠ 0 := by tauto
  have hk : c * d ^ 2 + -1 * a * e ^ 2 ≠ 0 := by tauto
  obtain ⟨hD, hs⟩ : d + e * x ^ 2 ≠ 0 ∧ I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := by
    rw [← mul_ne_zero_iff]; tauto
  have hDs := mul_ne_zero hD hs
  refine ⟨by tauto, by tauto, ?_⟩
  have hs1 := L.root_sq _ h1
  clear hc hv hF h1
  generalize I.root (c * a⁻¹) 2 = q at *
  obtain rfl : c = a * q ^ 2 := by rw [hs1]; field_simp
  clear hs1
  have hk1 : a * (q ^ 2 * d ^ 2 + -1 * e ^ 2) ≠ 0 := fun h => hk (by linear_combination h)
  have hk2 := right_ne_zero_of_mul hk1
  have hk3 : a * q ^ 2 * d ^ 2 + -1 * a * e ^ 2 = a * (q ^ 2 * d ^ 2 + -1 * e ^ 2) := by ring
  rw [hk3]
  clear hk hk1 hk3 hDs
  generalize I.root (a + b * x ^ 2 + a * q ^ 2 * x ^ 4) 2 = s at *
  generalize e1 : d + e * x ^ 2 = D at *
  generalize e2 : q ^ 2 * d ^ 2 + -1 * e ^ 2 = N at *
  field_simp
  subst e1 e2
  ring

theorem rule83_v2fractional_real : CRule.HoldsFX rule83.heads rule83 .real :=
  ⟨by simp [Supported, rule83.heads], fun E _ =>
    rule83_linear (Laws.realWith E)⟩

theorem rule83_v2fractional_complex : CRule.HoldsFX rule83.heads rule83 .complex :=
  ⟨by simp [Supported, rule83.heads], fun E _ =>
    rule83_linear (Laws.complexWith E)⟩

theorem rule84_linear {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule84.conditions rule84.body rule84.result rule84.integrals := by
  refine L.linear_defined (by decide) fun env hc hv x hF => ?_
  simp only [rule84, Conds, CondVal, Values, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  have h1 : I.rootDefined (c * a⁻¹) 2 := by tauto
  have ha : a ≠ 0 := by tauto
  have hk : c * d ^ 2 + -1 * a * e ^ 2 ≠ 0 := by tauto
  obtain ⟨hD, hs⟩ : d + e * x ^ 2 ≠ 0 ∧ I.root (a + c * x ^ 4) 2 ≠ 0 := by
    rw [← mul_ne_zero_iff]; tauto
  have hDs := mul_ne_zero hD hs
  refine ⟨by tauto, by tauto, ?_⟩
  have hs1 := L.root_sq _ h1
  clear hc hv hF h1
  generalize I.root (c * a⁻¹) 2 = q at *
  obtain rfl : c = a * q ^ 2 := by rw [hs1]; field_simp
  clear hs1
  have hk1 : a * (q ^ 2 * d ^ 2 + -1 * e ^ 2) ≠ 0 := fun h => hk (by linear_combination h)
  have hk2 := right_ne_zero_of_mul hk1
  have hk3 : a * q ^ 2 * d ^ 2 + -1 * a * e ^ 2 = a * (q ^ 2 * d ^ 2 + -1 * e ^ 2) := by ring
  rw [hk3]
  clear hk hk1 hk3 hDs
  generalize I.root (a + a * q ^ 2 * x ^ 4) 2 = s at *
  generalize e1 : d + e * x ^ 2 = D at *
  generalize e2 : q ^ 2 * d ^ 2 + -1 * e ^ 2 = N at *
  field_simp
  subst e1 e2
  ring

theorem rule84_v2fractional_real : CRule.HoldsFX rule84.heads rule84 .real :=
  ⟨by simp [Supported, rule84.heads], fun E _ =>
    rule84_linear (Laws.realWith E)⟩

theorem rule84_v2fractional_complex : CRule.HoldsFX rule84.heads rule84 .complex :=
  ⟨by simp [Supported, rule84.heads], fun E _ =>
    rule84_linear (Laws.complexWith E)⟩

end

end OSR.Rubi.S1_2_2_3

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_2_2_3.rule94_real : OSR.Rubi.S1_2_2_3.rule94.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_2_3.listRule39_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_2_3.rule94, OSR.Rubi.S1_2_2_3.listRule39_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_2_3.rule94])
      have h1 := h (.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S1_2_2_3.rule94])
      have h2 := h (.int (.var "q")) (by simp [OSR.Rubi.S1_2_2_3.rule94])
      have h3 := h (.gt (.int (-1)) (.var "q")) (by simp [OSR.Rubi.S1_2_2_3.rule94])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S1_2_2_3.rule94])
      have h5 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S1_2_2_3.rule94])
      have h6 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_2_3.rule94])
      have h7 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_2_2_3.rule94])
      have h8 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_2_3.rule94])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_2_3.listRule39_nondegenerate_real

theorem OSR.Rubi.S1_2_2_3.rule95_fractional_complex : OSR.Rubi.S1_2_2_3.rule95.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_3.rule95_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_3.rule95, OSR.Rubi.S1_2_2_3.rule95_nondegenerate, OSR.Toolkit.r1223c95]) (by simp)
    OSR.Rubi.S1_2_2_3.rule95_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_2_3.rule95_fractional_real : OSR.Rubi.S1_2_2_3.rule95.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_3.rule95_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_3.rule95, OSR.Rubi.S1_2_2_3.rule95_nondegenerate, OSR.Toolkit.r1223c95]) (by simp)
    OSR.Rubi.S1_2_2_3.rule95_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_2_3.rule95_real : OSR.Rubi.S1_2_2_3.rule95.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_2_3.listRule40_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_2_3.rule95, OSR.Rubi.S1_2_2_3.listRule40_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S1_2_2_3.rule95])
      have h1 := h (.int (.var "q")) (by simp [OSR.Rubi.S1_2_2_3.rule95])
      have h2 := h (.gt (.int (-1)) (.var "q")) (by simp [OSR.Rubi.S1_2_2_3.rule95])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S1_2_2_3.rule95])
      have h4 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S1_2_2_3.rule95])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_2_3.rule95])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_2_3.rule95])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_2_3.listRule40_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_2_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule92_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule92.conditions rule92.body rule92.result rule92.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule92, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨H1, H2, ⟨k1, hi1⟩, -, H3, -, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain ⟨H9, H10⟩ := hF
  have hr1 := L.root_of_half _ _ k1 H9 (by ring)
  have hz1 : (a + b * x ^ 2 + c * x ^ 4) ^ (k1 - 1) = (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b
      * x ^ 2 + c * x ^ 4)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H9) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (a + b * x ^ 2 + c * x ^ 4) ^ (k1 - 1) = (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b
      * x ^ 2 + c * x ^ 4)⁻¹ := hz1
  have hp1 := L.half_pow (v := a + b * x ^ 2 + c
      * x ^ 4) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (a + b * x ^ 2 + c * x ^ 4) 2 * ((a + b
      * x ^ 2 + c * x ^ 4) ^ k1 * (a + b * x ^ 2 + c * x ^ 4)⁻¹)) (k1 - 1) H9
      (by push_cast; ring) (by rw [hb1])
  have hn1 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H2 (by linear_combination h)
  have hp2 := L.int_pow (v := c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (e := (k1 : 𝕜) - 1 / 2 + 1
      * 2⁻¹) (r := (a * e ^ 2 - b * d * e + c * d ^ 2) ^ k1) k1 (H2)
      (by ring) (by
      rw [show c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = (a * e ^ 2 - b * d * e + c
          * d ^ 2) by ring, ])
  have hz2 : e ^ (2 * k1) = (e ^ k1) ^ 2 := zpow_shift (n := k1) H8 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.int_pow (v := e) (e := 2 * ((k1 : 𝕜) - 1 / 2) + 1) (r := (e ^ k1) ^ 2) (2 * k1) (H8)
      (by push_cast; ring) (hz2)
  have hz3 : (a * e ^ 2 - b * d * e + c * d ^ 2) ^ (-k1) = ((a * e ^ 2 - b * d * e + c
      * d ^ 2) ^ k1)⁻¹ := zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.int_pow (v := c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (e := -1
      * ((k1 : 𝕜) - 1 / 2) + -1 * 1 * 2⁻¹) (r := ((a * e ^ 2 - b * d * e + c
      * d ^ 2) ^ k1)⁻¹) (-k1) (H2)
      (by push_cast; ring) (by
      rw [show c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = (a * e ^ 2 - b * d * e + c
          * d ^ 2) by ring, hz3])
  have hz4 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) H8 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp5 := L.int_pow (v := e) (e := -2 * ((k1 : 𝕜) - 1 / 2) + -1
      * 1) (r := ((e ^ k1) ^ 2)⁻¹) (-(2 * k1)) (H8)
      (by push_cast; ring) (hz4)
  have hz5 : (a + b * x ^ 2 + c * x ^ 4) ^ (-k1) = ((a + b * x ^ 2 + c
      * x ^ 4) ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H9) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.int_pow (v := a + b * x ^ 2 + c * x ^ 4) (e := -1 * ((k1 : 𝕜) - 1 / 2) + -1 * 1
      * 2⁻¹) (r := ((a + b * x ^ 2 + c * x ^ 4) ^ k1)⁻¹) (-k1) ((L.pow.ne_zero _ _ H9))
      (by push_cast; ring) (hz5)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 = I.root (a + b * x ^ 2 + c
        * x ^ 4) 2 * (d + e * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne hr1 (L.pow.ne_zero _ _ H9))) (H10)
  refine ⟨⟨⟨hr1, hn2⟩, hp1.1, ⟨hp4.1, hp5.1, hp6.1⟩, H10⟩, ⟨⟨hp2.1, hp3.1,
      pow_ne_zero _ ((zpow_ne_zero k1 H8))⟩, hp2.1⟩, ?_⟩
  have hx1 : (a + b * x ^ 2 + c * x ^ 4) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H9))
  have hx2 : (a * e ^ 2 - b * d * e + c * d ^ 2) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx3 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H8)
  have hx4 : I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H9))
  have hx5 : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hs1 := L.root_sq _ hr1
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X1 at *
  generalize (a + b * x ^ 2 + c * x ^ 4) ^ k1 = X2 at *
  generalize (a * e ^ 2 - b * d * e + c * d ^ 2) ^ k1 = X3 at *
  generalize e ^ k1 = X4 at *
  obtain rfl : a = -(b * x ^ 2) - c * x ^ 4 + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x ^ 2 = D1 at *
  generalize eD2 : (-(b * x ^ 2) - c * x ^ 4 + X1 ^ 2) + b * x ^ 2 + c * x ^ 4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule92_fractional_real : rule92.HoldsF .real := rule92_linear Laws.real

theorem rule92_fractional_complex : rule92.HoldsF .complex := rule92_linear Laws.complex

theorem rule93_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule93.conditions rule93.body rule93.result rule93.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule93, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨H1, ⟨k1, hi1⟩, -, H2, -, H3, H4, H5, H6⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain ⟨H7, H8⟩ := hF
  have hr1 := L.root_of_half _ _ k1 H7 (by ring)
  have hz1 : (a + c * x ^ 4) ^ (k1 - 1) = (a + c * x ^ 4) ^ k1 * (a + c
      * x ^ 4)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (a + c * x ^ 4) ^ (k1 - 1) = (a + c * x ^ 4) ^ k1 * (a + c * x ^ 4)⁻¹ := hz1
  have hp1 := L.half_pow (v := a + c * x ^ 4) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (a + c
      * x ^ 4) 2 * ((a + c * x ^ 4) ^ k1 * (a + c * x ^ 4)⁻¹)) (k1 - 1) H7
      (by push_cast; ring) (by rw [hb1])
  have hn1 : a * e ^ 2 + c * d ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  have hp2 := L.int_pow (v := c * d ^ 2 + a * e ^ 2) (e := (k1 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := (a
      * e ^ 2 + c * d ^ 2) ^ k1) k1 (H1)
      (by ring) (by
      rw [show c * d ^ 2 + a * e ^ 2 = (a * e ^ 2 + c * d ^ 2) by ring, ])
  have hz2 : e ^ (2 * k1) = (e ^ k1) ^ 2 := zpow_shift (n := k1) H6 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.int_pow (v := e) (e := 2 * ((k1 : 𝕜) - 1 / 2) + 1) (r := (e ^ k1) ^ 2) (2 * k1) (H6)
      (by push_cast; ring) (hz2)
  have hz3 : (a * e ^ 2 + c * d ^ 2) ^ (-k1) = ((a * e ^ 2 + c
      * d ^ 2) ^ k1)⁻¹ := zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.int_pow (v := c * d ^ 2 + a * e ^ 2) (e := -1 * ((k1 : 𝕜) - 1 / 2) + -1 * 1
      * 2⁻¹) (r := ((a * e ^ 2 + c * d ^ 2) ^ k1)⁻¹) (-k1) (H1)
      (by push_cast; ring) (by
      rw [show c * d ^ 2 + a * e ^ 2 = (a * e ^ 2 + c * d ^ 2) by ring, hz3])
  have hz4 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) H6 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp5 := L.int_pow (v := e) (e := -2 * ((k1 : 𝕜) - 1 / 2) + -1
      * 1) (r := ((e ^ k1) ^ 2)⁻¹) (-(2 * k1)) (H6)
      (by push_cast; ring) (hz4)
  have hz5 : (a + c * x ^ 4) ^ (-k1) = ((a + c
      * x ^ 4) ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H7) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.int_pow (v := a + c * x ^ 4) (e := -1 * ((k1 : 𝕜) - 1 / 2) + -1 * 1
      * 2⁻¹) (r := ((a + c * x ^ 4) ^ k1)⁻¹) (-k1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz5)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : (d + e * x ^ 2) * I.root (a + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + c * x ^ 4) 2 = I.root (a + c * x ^ 4) 2 * (d + e
        * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne hr1 (L.pow.ne_zero _ _ H7))) (H8)
  refine ⟨⟨⟨hr1, hn2⟩, hp1.1, ⟨hp4.1, hp5.1, hp6.1⟩, H8⟩, ⟨⟨hp2.1, hp3.1,
      pow_ne_zero _ ((zpow_ne_zero k1 H6))⟩, hp2.1⟩, ?_⟩
  have hx1 : (a + c * x ^ 4) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H7))
  have hx2 : (a * e ^ 2 + c * d ^ 2) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx3 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H6)
  have hx4 : I.root (a + c * x ^ 4) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H7))
  have hx5 : a + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hs1 := L.root_sq _ hr1
  generalize I.root (a + c * x ^ 4) 2 = X1 at *
  generalize (a + c * x ^ 4) ^ k1 = X2 at *
  generalize (a * e ^ 2 + c * d ^ 2) ^ k1 = X3 at *
  generalize e ^ k1 = X4 at *
  obtain rfl : a = -(c * x ^ 4) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x ^ 2 = D1 at *
  generalize eD2 : (-(c * x ^ 4) + X1 ^ 2) + c * x ^ 4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule93_fractional_real : rule93.HoldsF .real := rule93_linear Laws.real

theorem rule93_fractional_complex : rule93.HoldsF .complex := rule93_linear Laws.complex

theorem rule81_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule81.conditions rule81.body rule81.result rule81.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule81, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨Hg1, H1, Hg2, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hn1 : I.root (a + b * x ^ 2 + c
      * x ^ 4) 2 ≠ 0 := fun h => H8 (by linear_combination (d + e * x ^ 2) * h)
  have hn3 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  have hn4 : 4 * c * (a * e ^ 2 - b * d * e + c * d ^ 2) ≠ 0 := by
    rw [show 4 * c * (a * e ^ 2 - b * d * e + c * d ^ 2) = 4 * c * (a * e ^ 2 - b * d * e + c
        * d ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (hn3)
  have hn5 : b * e - 2 * c * d - e * I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn4 (by
    linear_combination (b * e - 2 * c * d + e * I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + e ^ 2
        * L.root_sq _ ((L.root_of_pos _ Hg1).1))
  have hn6 : 2 * c * d + -1 * e * (b + -1 * I.root (b ^ 2 + -1 * 4 * a
      * c) 2) ≠ 0 := fun h => hn5 (by linear_combination -h)
  refine ⟨⟨⟨H7, hn1⟩, (L.root_of_pos _ Hg1).1, H7, H8⟩, ⟨⟨(L.root_of_pos _ Hg1).1, hn6⟩,
      (L.root_of_pos _ Hg1).1, hn6⟩, ?_⟩
  have hn7 : d + e * x ^ 2 ≠ 0 := fun h => H8 (by linear_combination I.root (a + b * x ^ 2 + c * x ^ 4) 2 * h)
  have hn8 : d + e * x ^ 2 ≠ 0 := fun h => hn7 (by linear_combination h)
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X1 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X2 at *
  generalize eD1 : 2 * c * d + -1 * e * (b + -1 * X2) = D1 at *
  generalize eD2 : d + e * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule81_fractional_real : rule81.HoldsF .real := rule81_linear Laws.real

theorem rule81_fractional_complex : rule81.HoldsF .complex := rule81_linear Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule97_reduction [CharZero 𝕜] [CompleteSpace 𝕜] (L : Laws I P) (O : OrderLaws I)
    (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" rule97.conditions rule97.body rule97.result rule97.integrals := by
  refine L.reduction_near (derivative% rule97) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule97, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, ⟨k1, rfl⟩, Ho1, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.int_pow (v := d + e * x ^ 2) (e := (k1 : 𝕜)) (r := (d + e
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hz1 : (d + e * x ^ 2) ^ (k1 + 1) = (d + e * x ^ 2) ^ k1 * (d + e
      * x ^ 2) := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 1 (by ring)
          (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.int_pow (v := d + e * x ^ 2) (e := (k1 : 𝕜) + 1) (r := (d + e * x ^ 2) ^ k1
      * (d + e * x ^ 2)) (k1 + 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz1)
  have hp3 := L.int_pow (v := d + e * x ^ 2) (e := (k1 : 𝕜) + 1 + -1) (r := (d + e
      * x ^ 2) ^ k1) k1 ((L.pow.ne_zero _ _ H8))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn2 : b ^ 2 - 4 * a * c ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hn3 : a + b * x ^ 2 + c
      * x ^ 4 ≠ 0 := fun h => rootEdge_quartic E (a := a) (b := b) (c := c) (t := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2) H5 hn2
          (by linear_combination 1 * h)
  have hn4 : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn6 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn7 : 2 * d * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show 2 * d * ((k1 : 𝕜) + 1) = 2 * d * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hn6)
  refine ⟨⟨hp2.1, H9, (L.root_ne H9 hn4)⟩, ⟨⟨⟨⟨hp2.1, H9⟩, hn7⟩, hn7⟩, fun _ => hn4⟩, ?_⟩
  have hx1 : I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := (L.root_ne H9 hn4)
  have hn8 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn6 (by linear_combination h)
  have hs1 := L.root_sq _ H9
  generalize (d + e * x ^ 2) ^ k1 = X1 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X2 at *
  obtain rfl : a = -(b * x ^ 2) - c * x ^ 4 + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(b * x ^ 2) - c * x ^ 4 + X2 ^ 2) + b * x ^ 2 + c * x ^ 4 = D1 at *
  generalize eD2 : (k1 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule97_fractional_real : rule97.HoldsF .real := rule97_reduction Laws.real .real .real

theorem rule97_fractional_complex : rule97.HoldsF .complex :=
    rule97_reduction Laws.complex .complex .complex

theorem rule98_reduction [CharZero 𝕜] [CompleteSpace 𝕜] (L : Laws I P) (O : OrderLaws I)
    (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" rule98.conditions rule98.body rule98.result rule98.integrals := by
  refine L.reduction_near (derivative% rule98) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule98, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c at *
  obtain ⟨H1, ⟨k1, rfl⟩, Ho1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.int_pow (v := d + e * x ^ 2) (e := (k1 : 𝕜)) (r := (d + e
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hz1 : (d + e * x ^ 2) ^ (k1 + 1) = (d + e * x ^ 2) ^ k1 * (d + e
      * x ^ 2) := zpow_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 1 (by ring)
          (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.int_pow (v := d + e * x ^ 2) (e := (k1 : 𝕜) + 1) (r := (d + e * x ^ 2) ^ k1
      * (d + e * x ^ 2)) (k1 + 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz1)
  have hp3 := L.int_pow (v := d + e * x ^ 2) (e := (k1 : 𝕜) + 1 + -1) (r := (d + e
      * x ^ 2) ^ k1) k1 ((L.pow.ne_zero _ _ H6))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : 0 ^ 2 - 4 * a * c ≠ 0 := by
    rw [show 0 ^ 2 - 4 * a * c = (-4) * a * c by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5)
  have hn2 : a + c * x ^ 4 ≠ 0 := fun h => rootEdge_quartic E (a := a) (b := 0) (c := c) (t := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2) H4 hn1
          (by linear_combination 1 * h)
  have hn3 : a + c * x ^ 4 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn5 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn6 : 2 * d * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show 2 * d * ((k1 : 𝕜) + 1) = 2 * d * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (hn5)
  refine ⟨⟨hp2.1, H7, (L.root_ne H7 hn3)⟩, ⟨⟨⟨⟨hp2.1, H7⟩, hn6⟩, hn6⟩, fun _ => hn3⟩, ?_⟩
  have hx1 : I.root (a + c * x ^ 4) 2 ≠ 0 := (L.root_ne H7 hn3)
  have hn7 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn5 (by linear_combination h)
  have hs1 := L.root_sq _ H7
  generalize (d + e * x ^ 2) ^ k1 = X1 at *
  generalize I.root (a + c * x ^ 4) 2 = X2 at *
  obtain rfl : a = -(c * x ^ 4) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(c * x ^ 4) + X2 ^ 2) + c * x ^ 4 = D1 at *
  generalize eD2 : (k1 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule98_fractional_real : rule98.HoldsF .real := rule98_reduction Laws.real .real .real

theorem rule98_fractional_complex : rule98.HoldsF .complex :=
    rule98_reduction Laws.complex .complex .complex

end

end OSR.Rubi.S1_2_2_3

/-! ### Rules with conditions as weak as the formula allows -/

namespace OSR.Rubi.S1_2_2_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule82_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule82.conditions rule82.body rule82.result rule82.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule82, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨hr, hD⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hp, hs⟩ := mul_ne_zero_iff.1 h2
  refine ⟨⟨⟨h1, hs⟩, hr, h1, h2⟩, ⟨⟨hr, hD⟩, hr, hD⟩, ?_⟩
  generalize I.root (a + c * x ^ 4) 2 = s at *
  generalize I.root (-1 * a * c) 2 = q at *
  field_simp
  ring

theorem rule82_fractional_real : rule82.HoldsF .real := rule82_linear Laws.real

theorem rule82_fractional_complex : rule82.HoldsF .complex := rule82_linear Laws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule90_linear [CharZero 𝕜] (L : Laws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    AntiderivRecHoldsF I P "x" rule90.conditions rule90.body rule90.result rule90.integrals := by
  refine L.linear_defined (by decide) fun env hc hv x hF => ?_
  simp only [rule90, Conds, CondVal, Values, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hT : P.powDefined (a + b * x ^ 2 + c * x ^ 4) p := by tauto
  have hn : ¬∃ k : ℤ, p = k := by tauto
  have hD : d + e * x ^ 2 ≠ 0 := by tauto
  have hr0 : I.rootDefined (c * a⁻¹) 2 := by tauto
  have hp0 : P.powDefined (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (p + 1 * 2⁻¹) := by tauto
  have hp1 : P.powDefined (e) (2 * p) := by tauto
  have hf0 : I.root (c * a⁻¹) 2 * d + -1 * e ≠ 0 := by tauto
  have hz0 := L.alg.ne_zero _ _ hp0
  have hz1 := L.alg.ne_zero _ _ hp1
  obtain ⟨hTr, hs, hT1, hT2⟩ := L.next_half H hT hn
  have hTz := L.alg.ne_zero _ _ hT
  have hDs := mul_ne_zero hD hs
  obtain ⟨ho0, hw0⟩ := L.opposite hp0 (e := -1 * p + -1 * 1 * 2⁻¹) (by ring)
  obtain ⟨ho1, hw1⟩ := L.opposite hp1 (e := -2 * p) (by ring)
  obtain ⟨ho2, hw2⟩ := L.opposite hT1 (e := -1 * p + -1 * 1 * 2⁻¹) (by ring)
  have hd0 : P.pow (e) (2 * p) * (I.root (c * a⁻¹) 2 * d + -1 * e) ≠ 0 := (mul_ne_zero hz1 hf0)
  have hd1 : I.root (c * a⁻¹) 2 * d + -1 * e ≠ 0 := hf0
  refine ⟨by tauto, by tauto, ?_⟩
  rw [hw0, hw1, hw2, hT2]
  clear hc hv hF
  generalize P.pow (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (p + 1 * 2⁻¹) = y0 at *
  generalize P.pow (e) (2 * p) = y1 at *
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = W at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = s at *
  generalize I.root (c * a⁻¹) 2 = q0 at *
  generalize d + e * x ^ 2 = D at *
  generalize e1 : q0 * d + -1 * e = Z at *
  field_simp
  subst e1
  ring

theorem rule90_v2fractional_real : CRule.HoldsFX rule90.heads rule90 .real :=
  ⟨by simp [Supported, rule90.heads], fun E _ =>
    rule90_linear (Laws.realWith E) root_of_not_int_real⟩

theorem rule90_v2fractional_complex : CRule.HoldsFX rule90.heads rule90 .complex :=
  ⟨by simp [Supported, rule90.heads], fun E _ =>
    rule90_linear (Laws.complexWith E) root_of_not_int_complex⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule91_linear [CharZero 𝕜] (L : Laws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    AntiderivRecHoldsF I P "x" rule91.conditions rule91.body rule91.result rule91.integrals := by
  refine L.linear_defined (by decide) fun env hc hv x hF => ?_
  simp only [rule91, Conds, CondVal, Values, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hT : P.powDefined (a + c * x ^ 4) p := by tauto
  have hn : ¬∃ k : ℤ, p = k := by tauto
  have hD : d + e * x ^ 2 ≠ 0 := by tauto
  have hr0 : I.rootDefined (c * a⁻¹) 2 := by tauto
  have hp0 : P.powDefined (c * d ^ 2 + a * e ^ 2) (p + 1 * 2⁻¹) := by tauto
  have hp1 : P.powDefined (e) (2 * p) := by tauto
  have hf0 : I.root (c * a⁻¹) 2 * d + -1 * e ≠ 0 := by tauto
  have hz0 := L.alg.ne_zero _ _ hp0
  have hz1 := L.alg.ne_zero _ _ hp1
  obtain ⟨hTr, hs, hT1, hT2⟩ := L.next_half H hT hn
  have hTz := L.alg.ne_zero _ _ hT
  have hDs := mul_ne_zero hD hs
  obtain ⟨ho0, hw0⟩ := L.opposite hp0 (e := -1 * p + -1 * 1 * 2⁻¹) (by ring)
  obtain ⟨ho1, hw1⟩ := L.opposite hp1 (e := -2 * p) (by ring)
  obtain ⟨ho2, hw2⟩ := L.opposite hT1 (e := -1 * p + -1 * 1 * 2⁻¹) (by ring)
  have hd0 : P.pow (e) (2 * p) * (I.root (c * a⁻¹) 2 * d + -1 * e) ≠ 0 := (mul_ne_zero hz1 hf0)
  have hd1 : I.root (c * a⁻¹) 2 * d + -1 * e ≠ 0 := hf0
  refine ⟨by tauto, by tauto, ?_⟩
  rw [hw0, hw1, hw2, hT2]
  clear hc hv hF
  generalize P.pow (c * d ^ 2 + a * e ^ 2) (p + 1 * 2⁻¹) = y0 at *
  generalize P.pow (e) (2 * p) = y1 at *
  generalize P.pow (a + c * x ^ 4) p = W at *
  generalize I.root (a + c * x ^ 4) 2 = s at *
  generalize I.root (c * a⁻¹) 2 = q0 at *
  generalize d + e * x ^ 2 = D at *
  generalize e1 : q0 * d + -1 * e = Z at *
  field_simp
  subst e1
  ring

theorem rule91_v2fractional_real : CRule.HoldsFX rule91.heads rule91 .real :=
  ⟨by simp [Supported, rule91.heads], fun E _ =>
    rule91_linear (Laws.realWith E) root_of_not_int_real⟩

theorem rule91_v2fractional_complex : CRule.HoldsFX rule91.heads rule91 .complex :=
  ⟨by simp [Supported, rule91.heads], fun E _ =>
    rule91_linear (Laws.complexWith E) root_of_not_int_complex⟩

end

end OSR.Rubi.S1_2_2_3
