module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C6.S6_3_11.Stated
public import OSR.Rubi.C6.S6_5_11.Stated
public import OSR.Rule
public import OSR.Toolkit.CarriedIntegrand
public import OSR.Toolkit.General
public import OSR.Toolkit.Hyperbolic
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.LiteralSubstitution
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 6.3.11: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S6_3_11

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

/-- The reciprocal is an actual positive integer under the source guards. -/
theorem tanhRootSubst_n_binder (env : String → ℝ) (gs : ∀ g ∈ rule1.conditions, g.Holds .real env) :
    ∃ k : ℤ, 0 < k ∧ env "n" = ((k:ℝ))⁻¹ := by
  have gi := gs _ (show rule1.conditions[0]! ∈ rule1.conditions by simp [rule1])
  have gp := gs _ (show rule1.conditions[1]! ∈ rule1.conditions by simp [rule1])
  norm_num [rule1, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨_, k,hk⟩ := gi
  have eq := (intValue?_eq _ _).1 hk
  refine ⟨k, ?_, ?_⟩
  · exact_mod_cast (show (0:ℝ)<k by rw [←eq];exact inv_pos.mpr gp.2)
  · rw [←eq, inv_inv]

theorem rule1_real : rule1.Holds .real := by
  intro env guards t source
  have gi := guards _ (show rule1.conditions[0]! ∈ rule1.conditions by simp [rule1])
  have gp := guards _ (show rule1.conditions[1]! ∈ rule1.conditions by simp [rule1])
  norm_num [rule1, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨_,k,hk⟩ := gi
  have atT := source.self_of_nhds
  have ha : ∃ a : ℤ, intValue? (env "n") = some a := by
    norm_num [rule1, Defined, eval, Interp.real] at atT
    grind
  obtain ⟨j,hj⟩ := ha
  have unit := Toolkit.reciprocal_exponent hj hk (inv_pos.mpr gp.2)
  have center (z:ℝ) : substAt Interp.real env rule1.substs "x" "I1" z = z := by
    norm_num [rule1,substAt,eval,Interp.real,unit]
  constructor
  · intro i hi
    simp only [rule1,List.mem_singleton] at hi
    subst i
    refine ⟨?_, ?_⟩
    · filter_upwards with v
      intro g eq
      change some (.pow (.var "x") (.var "n") : Expr) = some g at eq
      simp only [Option.some.injEq] at eq
      subst g
      change Defined Interp.real (Function.update env "x" v) (.pow (.var "x") (.var "n"))
      norm_num [Defined,eval,Interp.real,unit]
    · change ∀ᶠ u in 𝓝 (substAt Interp.real env rule1.substs "x" "I1" t), Defined .real (Function.update env "x" u) rule1.integrals[0]!.2
      rw [center]
      filter_upwards [source] with v hv
      simpa [rule1, Defined,eval,Interp.real,unit] using hv
  · intro Φ slope
    have d := slope _ (show rule1.integrals[0]! ∈ rule1.integrals by simp [rule1])
    change HasDerivAt (Φ "I1") (eval .real (Function.update env "x" (substAt .real env rule1.substs "x" "I1" t)) rule1.integrals[0]!.2) (substAt .real env rule1.substs "x" "I1" t) at d
    rw [center] at d
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · norm_num [rule1, substEnv, Defined,eval,Interp.real,unit]
    · change HasDerivAt (fun v => eval .real (substEnv .real env ["I1"] rule1.substs Φ "x" v) rule1.result) (eval .real (Function.update env "x" t) rule1.body) t
      simpa [rule1, substEnv,substAt,eval,Interp.real,unit] using d

/-- The reciprocal is an actual positive integer under the source guards. -/
theorem cothRootSubst_n_binder (env : String → ℝ) (gs : ∀ g ∈ rule2.conditions, g.Holds .real env) :
    ∃ k : ℤ, 0 < k ∧ env "n" = ((k:ℝ))⁻¹ := by
  have gi := gs _ (show rule2.conditions[0]! ∈ rule2.conditions by simp [rule2])
  have gp := gs _ (show rule2.conditions[1]! ∈ rule2.conditions by simp [rule2])
  norm_num [rule2, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨_, k,hk⟩ := gi
  have eq := (intValue?_eq _ _).1 hk
  refine ⟨k, ?_, ?_⟩
  · exact_mod_cast (show (0:ℝ)<k by rw [←eq];exact inv_pos.mpr gp.2)
  · rw [←eq, inv_inv]

theorem rule2_real : rule2.Holds .real := by
  intro env guards t source
  have gi := guards _ (show rule2.conditions[0]! ∈ rule2.conditions by simp [rule2])
  have gp := guards _ (show rule2.conditions[1]! ∈ rule2.conditions by simp [rule2])
  norm_num [rule2, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨_,k,hk⟩ := gi
  have atT := source.self_of_nhds
  have ha : ∃ a : ℤ, intValue? (env "n") = some a := by
    norm_num [rule2, Defined, eval, Interp.real] at atT
    grind
  obtain ⟨j,hj⟩ := ha
  have unit := Toolkit.reciprocal_exponent hj hk (inv_pos.mpr gp.2)
  have center (z:ℝ) : substAt Interp.real env rule2.substs "x" "I1" z = z := by
    norm_num [rule2,substAt,eval,Interp.real,unit]
  constructor
  · intro i hi
    simp only [rule2,List.mem_singleton] at hi
    subst i
    refine ⟨?_, ?_⟩
    · filter_upwards with v
      intro g eq
      change some (.pow (.var "x") (.var "n") : Expr) = some g at eq
      simp only [Option.some.injEq] at eq
      subst g
      change Defined Interp.real (Function.update env "x" v) (.pow (.var "x") (.var "n"))
      norm_num [Defined,eval,Interp.real,unit]
    · change ∀ᶠ u in 𝓝 (substAt Interp.real env rule2.substs "x" "I1" t), Defined .real (Function.update env "x" u) rule2.integrals[0]!.2
      rw [center]
      filter_upwards [source] with v hv
      simpa [rule2, Defined,eval,Interp.real,unit] using hv
  · intro Φ slope
    have d := slope _ (show rule2.integrals[0]! ∈ rule2.integrals by simp [rule2])
    change HasDerivAt (Φ "I1") (eval .real (Function.update env "x" (substAt .real env rule2.substs "x" "I1" t)) rule2.integrals[0]!.2) (substAt .real env rule2.substs "x" "I1" t) at d
    rw [center] at d
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · norm_num [rule2, substEnv, Defined,eval,Interp.real,unit]
    · change HasDerivAt (fun v => eval .real (substEnv .real env ["I1"] rule2.substs Φ "x" v) rule2.result) (eval .real (Function.update env "x" t) rule2.body) t
      simpa [rule2, substEnv,substAt,eval,Interp.real,unit] using d

/-- The reciprocal is an actual positive integer under the source guards. -/
theorem sechRootSubst_n_binder (env : String → ℝ) (gs : ∀ g ∈ S6_5_11.rule1.conditions, g.Holds .real env) :
    ∃ k : ℤ, 0 < k ∧ env "n" = ((k:ℝ))⁻¹ := by
  have gi := gs _ (show S6_5_11.rule1.conditions[0]! ∈ S6_5_11.rule1.conditions by simp [S6_5_11.rule1])
  have gp := gs _ (show S6_5_11.rule1.conditions[1]! ∈ S6_5_11.rule1.conditions by simp [S6_5_11.rule1])
  norm_num [S6_5_11.rule1, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨_, k,hk⟩ := gi
  have eq := (intValue?_eq _ _).1 hk
  refine ⟨k, ?_, ?_⟩
  · exact_mod_cast (show (0:ℝ)<k by rw [←eq];exact inv_pos.mpr gp.2)
  · rw [←eq, inv_inv]

/-- The reciprocal is an actual positive integer under the source guards. -/
theorem cschRootSubst_n_binder (env : String → ℝ) (gs : ∀ g ∈ S6_5_11.rule2.conditions, g.Holds .real env) :
    ∃ k : ℤ, 0 < k ∧ env "n" = ((k:ℝ))⁻¹ := by
  have gi := gs _ (show S6_5_11.rule2.conditions[0]! ∈ S6_5_11.rule2.conditions by simp [S6_5_11.rule2])
  have gp := gs _ (show S6_5_11.rule2.conditions[1]! ∈ S6_5_11.rule2.conditions by simp [S6_5_11.rule2])
  norm_num [S6_5_11.rule2, Cond.Holds, Defined, eval, Interp.real] at gi gp
  obtain ⟨_, k,hk⟩ := gi
  have eq := (intValue?_eq _ _).1 hk
  refine ⟨k, ?_, ?_⟩
  · exact_mod_cast (show (0:ℝ)<k by rw [←eq];exact inv_pos.mpr gp.2)
  · rw [←eq, inv_inv]

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.3.11 #1: rewriting as another integral. -/
theorem tanhRootSubst_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" rule1.conditions
      rule1.body rule1.result
      rule1.integrals rule1.substs := by
  intro env hcs t hF
  simp [rule1, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨⟨hn1, hri1⟩, ⟨hn2, ho1⟩, hi1⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have hn2 := K.ne_of_closed_neg_one hn2
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.tanh_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hrt := PowerAlg.root K al hb1.self_of_nhds (by tauto : ¬n = 0) hri1
    (show n⁻¹ + (-1) = n⁻¹ + -1 by ring)
  have hrt0 := al.ne_zero _ _ hb1.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined x (n⁻¹ + (-1)) :=
    K.defined_nhds _ _ hrt.1
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), I.fnDefined Op1.tanh (c + d * x) :=
    ((chain (f := fun x => c + d * x) (fc.cosh _) (((hasDerivAt_id' (P.pow t n)).const_mul
      _).const_add _)).continuousAt.eventually_ne hb20).mono
      fun _ hw => fc.tanh_of _ hw
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined (a + b * I.fn Op1.tanh (c + d * x)) p :=
    (((chain (f := fun x => c + d * x) (Toolkit.tanh_d fc hb20)
      (((hasDerivAt_id' (P.pow t n)).const_mul _).const_add _)).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hb3.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp' (f := fun v => v)
    hb1.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  simp only [hrt.2]
  clear hu1 hu2 hu3 hb1 hb2 hb3 h1
  simp only [fc.tanh_eq] at *
  generalize P.pow (a + b * (I.fn Op1.sinh (c + d * P.pow t n) *
    (I.fn Op1.cosh (c + d * P.pow t n))⁻¹)) p = W1 at *
  have hsc1 := fc.hsq (c + d * P.pow t n)
  generalize I.fn Op1.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (c + d * P.pow t n) = ch1 at *
  generalize P.pow t n = W2 at *
  generalize hz3 : a + b * (sh1 * ch1⁻¹) = z3 at *
  field_simp

theorem rule1_fractional_real : rule1.HoldsF .real :=
  tanhRootSubst_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    OrdCalc.real

theorem rule1_fractional_complex : rule1.HoldsF .complex :=
  tanhRootSubst_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex OrdCalc.complex

/-- 6.3.11 #2: rewriting as another integral. -/
theorem cothRootSubst_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" rule2.conditions
      rule2.body rule2.result
      rule2.integrals rule2.substs := by
  intro env hcs t hF
  simp [rule2, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨⟨hn1, hri1⟩, ⟨hn2, ho1⟩, hi1⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have hn2 := K.ne_of_closed_neg_one hn2
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.coth_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hrt := PowerAlg.root K al hb1.self_of_nhds (by tauto : ¬n = 0) hri1
    (show n⁻¹ + (-1) = n⁻¹ + -1 by ring)
  have hrt0 := al.ne_zero _ _ hb1.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined x (n⁻¹ + (-1)) :=
    K.defined_nhds _ _ hrt.1
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), I.fnDefined Op1.coth (c + d * x) :=
    ((chain (f := fun x => c + d * x) (fc.sinh _) (((hasDerivAt_id' (P.pow t n)).const_mul
      _).const_add _)).continuousAt.eventually_ne hb20).mono
      fun _ hw => fc.coth_of _ hw
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined (a + b * I.fn Op1.coth (c + d * x)) p :=
    (((chain (f := fun x => c + d * x) (Toolkit.coth_d fc hb20)
      (((hasDerivAt_id' (P.pow t n)).const_mul _).const_add _)).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hb3.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp' (f := fun v => v)
    hb1.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  simp only [hrt.2]
  clear hu1 hu2 hu3 hb1 hb2 hb3 h1
  simp only [fc.coth_eq] at *
  generalize P.pow (a + b * (I.fn Op1.cosh (c + d * P.pow t n) *
    (I.fn Op1.sinh (c + d * P.pow t n))⁻¹)) p = W1 at *
  have hsc1 := fc.hsq (c + d * P.pow t n)
  generalize I.fn Op1.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (c + d * P.pow t n) = ch1 at *
  generalize P.pow t n = W2 at *
  generalize hz3 : a + b * (ch1 * sh1⁻¹) = z3 at *
  field_simp

theorem rule2_fractional_real : rule2.HoldsF .real :=
  cothRootSubst_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    OrdCalc.real

theorem rule2_fractional_complex : rule2.HoldsF .complex :=
  cothRootSubst_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex OrdCalc.complex

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule5_fractional_real : CRule.HoldsF rule5 .real :=
  antiderivSubstHoldsF_linear PowerCalc.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rule5_fractional_complex : CRule.HoldsF rule5 .complex :=
  antiderivSubstHoldsF_linear PowerCalc.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rule6_fractional_real : CRule.HoldsF rule6 .real :=
  antiderivSubstHoldsF_linear PowerCalc.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rule6_fractional_complex : CRule.HoldsF rule6 .complex :=
  antiderivSubstHoldsF_linear PowerCalc.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule9_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule9.x rule9.conditions rule9.body rule9.result
      rule9.integrals rule9.substs :=
  antiderivSubstHoldsF_power K A "n" (by decide) (fun _ hc => ne_zero_of_ne (hc _
  (List.mem_of_getElem? (i := 6) rfl)))
    fun env hc hn v hv => .mul_right (.power K A hv (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn)
    (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .power_self))))) (.var rfl) (by decide))

theorem rule9_fractional_real : CRule.HoldsF rule9 .real :=
  rule9_substF PowerCalc.real PowerAlg.real

theorem rule9_fractional_complex : CRule.HoldsF rule9 .complex :=
  rule9_substF PowerCalc.complex PowerAlg.complex

theorem rule10_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule10.x rule10.conditions rule10.body rule10.result
      rule10.integrals rule10.substs :=
  antiderivSubstHoldsF_power K A "n" (by decide) (fun _ hc => ne_zero_of_ne (hc _
  (List.mem_of_getElem? (i := 6) rfl)))
    fun env hc hn v hv => .mul_right (.power K A hv (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn)
    (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .power_self))))) (.var rfl) (by decide))

theorem rule10_fractional_real : CRule.HoldsF rule10 .real :=
  rule10_substF PowerCalc.real PowerAlg.real

theorem rule10_fractional_complex : CRule.HoldsF rule10 .complex :=
  rule10_substF PowerCalc.complex PowerAlg.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule11_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule11.conditions rule11.body rule11.result rule11.integrals := by
  refine L.reduction (derivative% rule11) rfl (by decide) fun env hc x hF => ?_
  simp only [rule11, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  have hp1 := L.shift₂ (v := x) (e := m + -1 * n + 1) (r := P.pow x m * (P.pow x n)⁻¹
      * x) 1 (-1) 1 H4 H5
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift₂ (v := x) (e := m + -1 * n + 1 + -1) (r := P.pow x m
      * (P.pow x n)⁻¹) 1 (-1) 0 H4 H5
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift₂ (v := x) (e := m + -1 * n) (r := P.pow x m * (P.pow x n)⁻¹) 1 (-1) 0 H4 H5
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨H4, hp4.1, H5, H6⟩, ⟨⟨⟨⟨hp1.1, H5, H6⟩, mul_ne_zero (H2) (H3)⟩, mul_ne_zero (H2) (H3)⟩,
      fun _ => FnDeriv.tanh L.fn H6 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H5)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.fn .tanh (c + d * X2) = X3 at *
  field_simp
  ring

theorem rule11_fractional_real : rule11.HoldsF .real := rule11_reduction Laws.real

theorem rule11_fractional_complex : rule11.HoldsF .complex := rule11_reduction Laws.complex

theorem rule12_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule12.conditions rule12.body rule12.result rule12.integrals := by
  refine L.reduction (derivative% rule12) rfl (by decide) fun env hc x hF => ?_
  simp only [rule12, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  have hp1 := L.shift₂ (v := x) (e := m + -1 * n + 1) (r := P.pow x m * (P.pow x n)⁻¹
      * x) 1 (-1) 1 H4 H5
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift₂ (v := x) (e := m + -1 * n + 1 + -1) (r := P.pow x m
      * (P.pow x n)⁻¹) 1 (-1) 0 H4 H5
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift₂ (v := x) (e := m + -1 * n) (r := P.pow x m * (P.pow x n)⁻¹) 1 (-1) 0 H4 H5
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨H4, hp4.1, H5, H6⟩, ⟨⟨⟨⟨hp1.1, H5, H6⟩, mul_ne_zero (H2) (H3)⟩, mul_ne_zero (H2) (H3)⟩,
      fun _ => FnDeriv.coth L.fn H6 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H5)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.fn .coth (c + d * X2) = X3 at *
  field_simp
  ring

theorem rule12_fractional_real : rule12.HoldsF .real := rule12_reduction Laws.real

theorem rule12_fractional_complex : rule12.HoldsF .complex := rule12_reduction Laws.complex

theorem rule19_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule19.conditions rule19.body rule19.result rule19.integrals := by
  refine L.reduction (derivative% rule19) rfl (by decide) fun env hc x hF => ?_
  simp only [rule19, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "q" = q at *
  obtain ⟨-, ⟨k1, rfl⟩, Ho1, rfl, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, ⟨H6, H7⟩, H8⟩, ⟨H9, -⟩, H10⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hz1 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_shift (n := k1) (L.pow.ne_zero _ _ H5) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : x ^ (1 - k1) = (x ^ k1)⁻¹ * x := hz1
  have hp2 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜) + 1) (r := P.pow x m * ((x ^ k1)⁻¹
      * x)) 1 (1 - k1) H5 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hz2 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H5) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : x ^ (-k1) = (x ^ k1)⁻¹ := hz2
  have hp3 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜) + 1 + -1) (r := P.pow x m
      * (x ^ k1)⁻¹) 1 (-k1) H5 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz3 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H5) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz3)
  have hp5 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow x m * (x ^ k1)⁻¹) 1 (-k1) H5 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H7 H8 H10 ⊢
  have hp6 := L.shift (v := I.fn .sech (a + b
      * x ^ k1)) (e := p + -1) (r := P.pow (I.fn .sech (a + b * x ^ k1)) p * (I.fn .sech (a + b
      * x ^ k1))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp6.2]
  have hpq := L.int_pow (v := I.fn .tanh (a + b * x ^ k1)) (e := 1) (r := I.fn .tanh (a + b
      * x ^ k1)) 1 (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (zpow_one _)
  rw [hpq.2]
  refine ⟨⟨hp5.1, ⟨hp1.1, H7⟩, H8⟩, ⟨⟨⟨⟨hp2.1, ⟨hp1.1, H7⟩, H8⟩,
      mul_ne_zero (mul_ne_zero (H2) (H3)) (H4)⟩, mul_ne_zero (mul_ne_zero (H2) (H3)) (H4)⟩,
      fun _ => FnDeriv.sech L.fn H7 rfl⟩, ?_⟩
  have hx1 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H5))
  have hx2 : I.fn .sech (a + b * x ^ k1) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow x m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize I.fn .sech (a + b * X2) = X3 at *
  generalize P.pow X3 p = X4 at *
  generalize I.fn .tanh (a + b * X2) = X5 at *
  field_simp
  ring

theorem rule19_fractional_real : rule19.HoldsF .real := rule19_reduction Laws.real

theorem rule19_fractional_complex : rule19.HoldsF .complex := rule19_reduction Laws.complex

theorem rule20_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule20.conditions rule20.body rule20.result rule20.integrals := by
  refine L.reduction (derivative% rule20) rfl (by decide) fun env hc x hF => ?_
  simp only [rule20, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "q" = q at *
  obtain ⟨-, ⟨k1, rfl⟩, Ho1, rfl, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, ⟨H6, H7⟩, H8⟩, ⟨H9, -⟩, H10⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hz1 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_shift (n := k1) (L.pow.ne_zero _ _ H5) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : x ^ (1 - k1) = (x ^ k1)⁻¹ * x := hz1
  have hp2 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜) + 1) (r := P.pow x m * ((x ^ k1)⁻¹
      * x)) 1 (1 - k1) H5 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hz2 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H5) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : x ^ (-k1) = (x ^ k1)⁻¹ := hz2
  have hp3 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜) + 1 + -1) (r := P.pow x m
      * (x ^ k1)⁻¹) 1 (-k1) H5 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz3 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H5) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz3)
  have hp5 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow x m * (x ^ k1)⁻¹) 1 (-k1) H5 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H7 H8 H10 ⊢
  have hp6 := L.shift (v := I.fn .csch (a + b
      * x ^ k1)) (e := p + -1) (r := P.pow (I.fn .csch (a + b * x ^ k1)) p * (I.fn .csch (a + b
      * x ^ k1))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp6.2]
  have hpq := L.int_pow (v := I.fn .coth (a + b * x ^ k1)) (e := 1) (r := I.fn .coth (a + b
      * x ^ k1)) 1 (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (zpow_one _)
  rw [hpq.2]
  refine ⟨⟨hp5.1, ⟨hp1.1, H7⟩, H8⟩, ⟨⟨⟨⟨hp2.1, ⟨hp1.1, H7⟩, H8⟩,
      mul_ne_zero (mul_ne_zero (H2) (H3)) (H4)⟩, mul_ne_zero (mul_ne_zero (H2) (H3)) (H4)⟩,
      fun _ => FnDeriv.csch L.fn H7 rfl⟩, ?_⟩
  have hx1 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H5))
  have hx2 : I.fn .csch (a + b * x ^ k1) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow x m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize I.fn .csch (a + b * X2) = X3 at *
  generalize P.pow X3 p = X4 at *
  generalize I.fn .coth (a + b * X2) = X5 at *
  field_simp
  ring

theorem rule20_fractional_real : rule20.HoldsF .real := rule20_reduction Laws.real

theorem rule20_fractional_complex : rule20.HoldsF .complex := rule20_reduction Laws.complex

end

end OSR.Rubi.S6_3_11
