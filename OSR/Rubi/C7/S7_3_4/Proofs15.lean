module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C7.S7_3_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.InverseHyperbolic
public import OSR.Toolkit.InverseHyperbolicTangent
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.WeakerConditions
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: rules that split into two integrals -/

namespace OSR.Rubi.S7_3_4
section
open OSR OSR.Calculus

/-- `rule6` with RUBI's own conditions, for integer exponents. -/
def rule6_nondegenerate : CRule where
  id := "integration.release4173_7_3_4_r6_nondegenerate"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .mul (.var "d") (.var "f")) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "m")]
  priority := 6588
  description := "Rubi 7.3.4 cell 6 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.Statements.lp45HyperRules_revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#6", license := some "MIT"}]}

/-- `rule2` with RUBI's own conditions, for integer exponents. -/
def rule2_nondegenerate : CRule where
  id := "integration.release4173_7_3_4_r2_nondegenerate"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "f") (.pow (.var "e") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.pow (.var "e") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 0)]
  priority := 6584
  description := "Rubi 7.3.4 cell 2 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.Statements.lp45HyperRules_revision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#2", license := some "MIT"}]}

end
end OSR.Rubi.S7_3_4

namespace OSR.Rubi.S7_3_4
section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

/-- Definedness supplies the nonzero division parameters, including the scale
of a negative monomial. The square equality alone would allow zero slopes. -/
theorem rule2_nondegenerate_real : rule2_nondegenerate.Holds .real := by
  change AntiderivRecHolds Interp.real "x" rule2_nondegenerate.conditions rule2_nondegenerate.body rule2_nondegenerate.result rule2_nondegenerate.integrals
  intro env gs t source
  have gi := gs _ (show rule2_nondegenerate.conditions[0]! ∈ rule2_nondegenerate.conditions by simp [rule2_nondegenerate])
  have gp := gs _ (show rule2_nondegenerate.conditions[1]! ∈ rule2_nondegenerate.conditions by simp [rule2_nondegenerate])
  have ge := gs _ (show rule2_nondegenerate.conditions[2]! ∈ rule2_nondegenerate.conditions by simp [rule2_nondegenerate])
  have gm := gs _ (show rule2_nondegenerate.conditions[3]! ∈ rule2_nondegenerate.conditions by simp [rule2_nondegenerate])
  norm_num [rule2_nondegenerate, Cond.Holds, Defined, eval, Interp.real] at gi gp ge gm
  obtain ⟨p,hp⟩ := gi
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rule2_nondegenerate, Defined, eval, Interp.real,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  have negm : 0 < m := by exact_mod_cast (show 0 < (m:ℝ) by rwa [←em])
  have hM : intValue? (env "m" + -1) = some (m-1) := (intValue?_eq _ _).2 (by rw [em]; push_cast;ring)
  have atT := source.self_of_nhds
  norm_num [rule2_nondegenerate, Defined,eval,Interp.real,hp,hm] at atT
  have hc : env "c" ≠ 0 := by tauto
  have den : env "d"+env "e"*t ≠ 0 := by tauto
  have he : env "e" ≠ 0 := by
    intro ez
    have cz : (env "c" * env "d") ^ 2 = 0 := by rw [mul_pow]; simpa [ez] using ge
    have dz : env "d"=0 := by simpa [hc] using cz
    simp [dz,ez] at den
  have hd : env "d" ≠ 0 := by
    intro dz
    simp [dz,he] at ge
  
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule2_nondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl <;> filter_upwards [source] with z h <;>
      norm_num [rule2_nondegenerate,Defined,eval,Interp.real,hm,hM,hp] at h ⊢ <;> grind
  · filter_upwards with z
    norm_num [rule2_nondegenerate,Defined,eval,recEnv,Interp.real,he,hd]
  · have s₁ := slopes _ (show rule2_nondegenerate.integrals[0]! ∈ rule2_nondegenerate.integrals by simp [rule2_nondegenerate])
    have s₂ := slopes _ (show rule2_nondegenerate.integrals[1]! ∈ rule2_nondegenerate.integrals by simp [rule2_nondegenerate])
    norm_num [rule2_nondegenerate,eval,recEnv,Interp.real,hM,hm,hp] at s₁ s₂ ⊢
    apply ((s₁.const_mul (env "f"*(env "e")⁻¹)).add (s₂.const_mul (env "d"*env "f"*(env "e")⁻¹)).neg).congr_deriv
    have scale : (env "f"*t)^(m-1)*(env "f"*t)=(env "f"*t)^m := by
      by_cases z:env "f"*t=0
      · simp [z,zero_zpow _ (by omega : m≠0)]
      · rw [← zpow_add_one₀ z];congr 1;omega
    rw [←scale]
    field_simp [he,den]
    ring

/-- Definedness supplies the nonzero division parameters, including the scale
of a negative monomial. The square equality alone would allow zero slopes. -/
theorem rule6_nondegenerate_real : rule6_nondegenerate.Holds .real := by
  change AntiderivRecHolds Interp.real "x" rule6_nondegenerate.conditions rule6_nondegenerate.body rule6_nondegenerate.result rule6_nondegenerate.integrals
  intro env gs t source
  have gi := gs _ (show rule6_nondegenerate.conditions[0]! ∈ rule6_nondegenerate.conditions by simp [rule6_nondegenerate])
  have gp := gs _ (show rule6_nondegenerate.conditions[1]! ∈ rule6_nondegenerate.conditions by simp [rule6_nondegenerate])
  have ge := gs _ (show rule6_nondegenerate.conditions[2]! ∈ rule6_nondegenerate.conditions by simp [rule6_nondegenerate])
  have gm := gs _ (show rule6_nondegenerate.conditions[3]! ∈ rule6_nondegenerate.conditions by simp [rule6_nondegenerate])
  norm_num [rule6_nondegenerate, Cond.Holds, Defined, eval, Interp.real] at gi gp ge gm
  obtain ⟨p,hp⟩ := gi
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rule6_nondegenerate, Defined, eval, Interp.real,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  have negm : m < -1 := by exact_mod_cast (show (m:ℝ) < -1 by rwa [←em])
  have hM : intValue? (env "m" + 1) = some (m+1) := (intValue?_eq _ _).2 (by rw [em]; push_cast;ring)
  have atT := source.self_of_nhds
  norm_num [rule6_nondegenerate, Defined,eval,Interp.real,hp,hm] at atT
  have hc : env "c" ≠ 0 := by tauto
  have den : env "d"+env "e"*t ≠ 0 := by tauto
  have he : env "e" ≠ 0 := by
    intro ez
    have cz : (env "c" * env "d") ^ 2 = 0 := by rw [mul_pow]; simpa [ez] using ge
    have dz : env "d"=0 := by simpa [hc] using cz
    simp [dz,ez] at den
  have hd : env "d" ≠ 0 := by
    intro dz
    simp [dz,he] at ge
  have hf : env "f" ≠ 0 := by grind
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule6_nondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl <;> filter_upwards [source] with z h <;>
      norm_num [rule6_nondegenerate,Defined,eval,Interp.real,hm,hM,hp] at h ⊢ <;> grind
  · filter_upwards with z
    norm_num [rule6_nondegenerate,Defined,eval,recEnv,Interp.real,he,hd,hf]
  · have s₁ := slopes _ (show rule6_nondegenerate.integrals[0]! ∈ rule6_nondegenerate.integrals by simp [rule6_nondegenerate])
    have s₂ := slopes _ (show rule6_nondegenerate.integrals[1]! ∈ rule6_nondegenerate.integrals by simp [rule6_nondegenerate])
    norm_num [rule6_nondegenerate,eval,recEnv,Interp.real,hM,hm,hp] at s₁ s₂ ⊢
    apply ((s₁.const_mul ((env "d")⁻¹)).add (s₂.const_mul (env "e"*((env "f")⁻¹*(env "d")⁻¹))).neg).congr_deriv
    have scale : (env "f"*t)^(m+1)=(env "f"*t)^m*(env "f"*t) := zpow_add_one₀ (by simp;grind) _
    rw [scale]
    field_simp [hf,hd,den]
    ring_nf
    have nz : t*env "e"+env "d"≠0 := by simpa only [mul_comm,add_comm] using den
    field_simp [nz]
    ring

end
end OSR.Rubi.S7_3_4

namespace OSR.Rubi.S7_3_4
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule2_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body
      rule2.result rule2.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule2, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p,
      env "d" = d, env "e" = e at *
  have H : P.powDefined (f * x) m := by tauto
  have h0 := L.pow.ne_zero _ _ H
  have hB : d + e * x ≠ 0 := by tauto
  simp only [L.dom_sub_one, L.pow_sub_one h0]
  refine ⟨by tauto, by tauto, ?_⟩
  have hf := left_ne_zero_of_mul h0
  have hx := right_ne_zero_of_mul h0
  generalize P.pow (f * x) m = W at *
  generalize P.pow (a + b * I.fn .arctanh (c * x)⁻¹) p = V at *
  field_simp
  ring

theorem rule2_fractional_real : rule2.HoldsF .real := rule2_linear Laws.real

theorem rule2_fractional_complex : rule2.HoldsF .complex := rule2_linear Laws.complex

theorem rule6_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule6.conditions rule6.body
      rule6.result rule6.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule6, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p,
      env "d" = d, env "e" = e at *
  have H : P.powDefined (f * x) m := by tauto
  have h0 := L.pow.ne_zero _ _ H
  have hB : d + e * x ≠ 0 := by tauto
  have hf := left_ne_zero_of_mul h0
  have hx := right_ne_zero_of_mul h0
  have hdf : d * f ≠ 0 := mul_ne_zero (by tauto) hf
  simp only [L.dom_add_one, L.pow_add_one h0]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (f * x) m = W at *
  generalize P.pow (a + b * I.fn .arctanh (c * x)⁻¹) p = V at *
  field_simp
  ring

theorem rule6_fractional_real : rule6.HoldsF .real := rule6_linear Laws.real

theorem rule6_fractional_complex : rule6.HoldsF .complex := rule6_linear Laws.complex

end
end OSR.Rubi.S7_3_4

namespace OSR.Rubi.S7_3_4
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule102_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule102.conditions rule102.body
      rule102.result rule102.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule102, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "p" = p at *
  have H : P.powDefined x m := by tauto
  have hx := L.pow.ne_zero _ _ H
  have H' : P.powDefined (d + e * x ^ 2) q := by tauto
  have h0 := L.pow.ne_zero _ _ H'
  simp only [L.dom_add_one, L.pow_add_one h0, L.dom_sub_ofNat, L.pow_sub_ofNat hx]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow x m = W at *
  generalize P.pow (d + e * x ^ 2) q = U at *
  generalize P.pow (a + b * I.fn .arctanh (c * x)⁻¹) p = V at *
  field_simp
  ring

theorem rule102_fractional_real : rule102.HoldsF .real := rule102_linear Laws.real

theorem rule102_fractional_complex : rule102.HoldsF .complex := rule102_linear Laws.complex

/-- Two residuals eliminate or introduce a quadratic factor. -/
theorem rule102_real : rule102.Holds .real := by
  change AntiderivRecHolds Interp.real "x" rule102.conditions rule102.body rule102.result rule102.integrals
  intro env gs t source
  have he := gs _ (show rule102.conditions[0]! ∈ rule102.conditions by simp [rule102])
  norm_num [rule102,Defined,eval,Interp.real,Cond.Holds] at he
  rcases hq : intValue? (env "q") with _ | q
  · have hs := source.self_of_nhds
    simp [rule102,Defined,eval,Interp.real,hq] at hs
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rule102,Defined,eval,Interp.real,hq,hm] at hs
  rcases hp : intValue? (env "p") with _ | p
  · have hs := source.self_of_nhds
    simp [rule102,Defined,eval,Interp.real,hq,hm,hp] at hs
  have em := (intValue?_eq _ _).1 hm
  have eq := (intValue?_eq _ _).1 hq
  have q1 : intValue? (env "q"+1) = some (q+1) := (intValue?_eq _ _).2 (by rw [eq]; push_cast; rfl)
  have m2 : intValue? (env "m"+(-2)) = some (m+(-2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have reg (z:ℝ) (h : Defined Interp.real (Function.update env "x" z) rule102.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ (q < 0 → env "d"+env "e"*z^2 ≠ 0) := by
    norm_num [rule102,Defined,eval,Interp.real,hq,hm,hp,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_two] at h
    grind
  obtain ⟨hc,ht,hQ⟩ := reg t source.self_of_nhds
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule102,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl <;> filter_upwards [source] with z h <;> have hz := reg z h <;>
      norm_num [rule102,Defined,eval,Interp.real,hq,hp,hm,q1,m2,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_two] at h ⊢ <;> grind
  · filter_upwards with z
    norm_num [rule102,Defined,eval,Interp.real,recEnv,he,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_two]
  · have s₁ := slopes _ (show rule102.integrals[0]! ∈ rule102.integrals by simp [rule102])
    have s₂ := slopes _ (show rule102.integrals[1]! ∈ rule102.integrals by simp [rule102])
    norm_num [rule102,Defined,eval,Interp.real,recEnv,hm,hp,hq,q1,m2,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_two] at s₁ s₂ ⊢
    apply ((s₁.const_mul (env "e")⁻¹).add (s₂.const_mul (env "d"*(env "e")⁻¹)).neg).congr_deriv
    have qstep : (env "d"+env "e"*t^2)^(q+1) = (env "d"+env "e"*t^2)^q*(env "d"+env "e"*t^2) := by
      by_cases hz : env "d"+env "e"*t^2 = 0
      · rw [hz, mul_zero, zero_zpow _ (by have := mt hQ (not_not.2 hz); omega)]
      · exact zpow_add_one₀ hz q
    have mstep : t^(m+(-2:ℤ) : ℤ)*t^2 = t^(m : ℤ) := by
      rw [← zpow_natCast t 2, ← zpow_add₀ ht]
      congr 1
      ring
    rw [qstep, ← mstep]
    field_simp [he]
    ring

end
end OSR.Rubi.S7_3_4

namespace OSR.Rubi.S7_3_4
section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem rule120_real : rule120.Holds .real := Toolkit.basic _ _ _

theorem rule120_complex : rule120.Holds .complex := Toolkit.basic _ _ _

end
end OSR.Rubi.S7_3_4

namespace OSR.Rubi.S7_3_4
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule104_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule104.conditions rule104.body
      rule104.result rule104.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule104, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "p" = p at *
  have H : P.powDefined x m := by tauto
  have hx := L.pow.ne_zero _ _ H
  have H' : P.powDefined (d + e * x ^ 2) q := by tauto
  have h0 := L.pow.ne_zero _ _ H'
  simp only [L.dom_add_one, L.pow_add_one h0, L.dom_add_ofNat, L.pow_add_ofNat hx]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow x m = W at *
  generalize P.pow (d + e * x ^ 2) q = U at *
  generalize P.pow (a + b * I.fn .arctanh (c * x)⁻¹) p = V at *
  field_simp
  ring

theorem rule104_fractional_real : rule104.HoldsF .real := rule104_linear Laws.real

theorem rule104_fractional_complex : rule104.HoldsF .complex := rule104_linear Laws.complex

/-- Two residuals eliminate or introduce a quadratic factor. -/
theorem rule104_real : rule104.Holds .real := by
  change AntiderivRecHolds Interp.real "x" rule104.conditions rule104.body rule104.result rule104.integrals
  intro env gs t source
  have hd := gs _ (show rule104.conditions[0]! ∈ rule104.conditions by simp [rule104])
  norm_num [rule104,Defined,eval,Interp.real,Cond.Holds] at hd
  rcases hq : intValue? (env "q") with _ | q
  · have hs := source.self_of_nhds
    simp [rule104,Defined,eval,Interp.real,hq] at hs
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rule104,Defined,eval,Interp.real,hq,hm] at hs
  rcases hp : intValue? (env "p") with _ | p
  · have hs := source.self_of_nhds
    simp [rule104,Defined,eval,Interp.real,hq,hm,hp] at hs
  have em := (intValue?_eq _ _).1 hm
  have eq := (intValue?_eq _ _).1 hq
  have q1 : intValue? (env "q"+1) = some (q+1) := (intValue?_eq _ _).2 (by rw [eq]; push_cast; rfl)
  have m2 : intValue? (env "m"+(2)) = some (m+(2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have reg (z:ℝ) (h : Defined Interp.real (Function.update env "x" z) rule104.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ (q < 0 → env "d"+env "e"*z^2 ≠ 0) := by
    norm_num [rule104,Defined,eval,Interp.real,hq,hm,hp,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_two] at h
    grind
  obtain ⟨hc,ht,hQ⟩ := reg t source.self_of_nhds
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule104,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl <;> filter_upwards [source] with z h <;> have hz := reg z h <;>
      norm_num [rule104,Defined,eval,Interp.real,hq,hp,hm,q1,m2,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_two] at h ⊢ <;> grind
  · filter_upwards with z
    norm_num [rule104,Defined,eval,Interp.real,recEnv,hd,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_two]
  · have s₁ := slopes _ (show rule104.integrals[0]! ∈ rule104.integrals by simp [rule104])
    have s₂ := slopes _ (show rule104.integrals[1]! ∈ rule104.integrals by simp [rule104])
    norm_num [rule104,Defined,eval,Interp.real,recEnv,hm,hp,hq,q1,m2,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_two] at s₁ s₂ ⊢
    apply ((s₁.const_mul (env "d")⁻¹).add (s₂.const_mul (env "e"*(env "d")⁻¹)).neg).congr_deriv
    have qstep : (env "d"+env "e"*t^2)^(q+1) = (env "d"+env "e"*t^2)^q*(env "d"+env "e"*t^2) := by
      by_cases hz : env "d"+env "e"*t^2 = 0
      · rw [hz, mul_zero, zero_zpow _ (by have := mt hQ (not_not.2 hz); omega)]
      · exact zpow_add_one₀ hz q
    have mstep : t^(m : ℤ)*t^2 = t^(m+2 : ℤ) := by
      rw [← zpow_natCast t 2, ← zpow_add₀ ht]
      congr 1
    rw [qstep, ← mstep]
    field_simp [hd]
    ring

theorem rule120_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule120.conditions rule120.body
      rule120.result rule120.integrals := by
  refine L.linear (by decide) fun env _ x hF => ?_
  simp only [rule120, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c at *
  refine ⟨by tauto, ?_⟩
  ring

theorem rule120_fractional_real : rule120.HoldsF .real := rule120_linear Laws.real

theorem rule120_fractional_complex : rule120.HoldsF .complex := rule120_linear Laws.complex

end
end OSR.Rubi.S7_3_4

namespace OSR.Rubi.S7_3_4
section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem rule143_real : rule143.Holds .real := by
  change AntiderivRecHolds Interp.real "x" rule143.conditions rule143.body rule143.result rule143.integrals
  intro env _ t source
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule143,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> filter_upwards [source] with z h
    all_goals norm_num [rule143,Defined,eval,Interp.real] at h ⊢
    all_goals (repeat' apply And.intro) <;> first | tauto | (have b := h; grind)
  · apply Eventually.of_forall
    intro w
    norm_num [rule143,Defined,eval,recEnv,Interp.real]
  · have s₁ := slopes (rule143.integrals[0]!) (by simp [rule143])
    have s₂ := slopes (rule143.integrals[1]!) (by simp [rule143])
    have h := source.self_of_nhds
    norm_num [rule143,Defined,eval,recEnv,Interp.real] at s₁ s₂ h ⊢
    apply ((s₁.const_mul (1/2:ℝ)).add (s₂.const_mul (1/2:ℝ)).neg).congr_deriv
    rw [Toolkit.artanh_eq_half_log_difference _ (by tauto) (by tauto)]
    ring

end
end OSR.Rubi.S7_3_4

namespace OSR.Rubi.S7_3_4
section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem rule145_real : rule145.Holds .real := Toolkit.rightWeight _ _ _ _

theorem rule145_complex : rule145.Holds .complex := Toolkit.rightWeight _ _ _ _

end
end OSR.Rubi.S7_3_4

namespace OSR.Rubi.S7_3_4
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule145_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule145.conditions rule145.body
      rule145.result rule145.integrals := by
  refine L.linear (by decide) fun env _ x hF => ?_
  simp only [rule145, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  refine ⟨by tauto, ?_⟩
  ring

theorem rule145_fractional_real : rule145.HoldsF .real := rule145_linear Laws.real

theorem rule145_fractional_complex : rule145.HoldsF .complex := rule145_linear Laws.complex

theorem rule143_linear [CharZero 𝕜] (L : Laws I P) (V : InvValues I) :
    AntiderivRecHoldsF I P "x" rule143.conditions rule143.body
      rule143.result rule143.integrals := by
  refine L.linear (by decide) fun env _ x hF => ?_
  simp only [rule143, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hF ⊢
  generalize env "d" = d, env "m" = m, env "c" = c, env "n" = n at *
  obtain ⟨⟨⟨H1, H2⟩, H3⟩, H4⟩ := hF
  obtain ⟨h1, h2, h3⟩ := V.arctanh_ln _ (by tauto)
  refine ⟨by tauto, ?_⟩
  rw [h3]
  ring

theorem rule143_fractional_real : rule143.HoldsF .real := rule143_linear Laws.real InvValues.real

theorem rule143_fractional_complex : rule143.HoldsF .complex := rule143_linear Laws.complex InvValues.complex

end
end OSR.Rubi.S7_3_4
