module

public import OSR.Toolkit.OffLogLaws
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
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
public import OSR.Rubi.C5.S5_1.Lemmas
public import OSR.Rubi.C5.S5_1_5.Stated
public import OSR.Rubi.C7.S7_1_5.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.Statements
public import OSR.Toolkit.WeakerConditions
public import OSR.Toolkit.BranchCutShapes

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_1_5

section
open OSR OSR.Calculus

def rule35_nondegenerate : CRule := {rule35 with id := rule35.id ++ "_nondegenerate", conditions := [.eq (Toolkit.Statements.lp46HyperRules_add (Toolkit.Statements.lp46HyperRules_mul (Toolkit.Statements.lp46HyperRules_pow (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .int (.var "m"), .gt (.var "d") (.int (0)), .or (.gt (.var "m") (.int (0))) (.int (.var "n")), .or (.gt (.var "m") (.int (0))) (.gt (.var "n") (.int (0)))] ++ [.ne (.var "c") (.int 0)]}

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
set_option linter.unusedSimpArgs false

theorem rule35_nondegenerate_real : rule35_nondegenerate.Holds .real := by
  change AntiderivSubstHolds Interp.real "x" rule35_nondegenerate.conditions rule35.body rule35.result rule35.integrals rule35.substs
  intro env gs t source
  have gE := gs _ (show rule35_nondegenerate.conditions[0]! ∈ rule35_nondegenerate.conditions by simp [rule35_nondegenerate,rule35])
  norm_num [rule35_nondegenerate,rule35,Defined,eval,Interp.real,Cond.Holds] at gE
  have gM := gs _ (show rule35_nondegenerate.conditions[1]! ∈ rule35_nondegenerate.conditions by simp [rule35_nondegenerate,rule35])
  norm_num [rule35_nondegenerate,rule35,Defined,eval,Interp.real,Cond.Holds] at gM
  have gD := gs _ (show rule35_nondegenerate.conditions[2]! ∈ rule35_nondegenerate.conditions by simp [rule35_nondegenerate,rule35])
  norm_num [rule35_nondegenerate,rule35,Defined,eval,Interp.real,Cond.Holds] at gD
  have hc := gs _ (show rule35_nondegenerate.conditions[5]! ∈ rule35_nondegenerate.conditions by simp [rule35_nondegenerate,rule35])
  norm_num [rule35_nondegenerate,rule35,Defined,eval,Interp.real,Cond.Holds] at hc
  obtain ⟨m,hm⟩ := gM
  have em := (intValue?_eq _ _).1 hm
  have m1 : intValue? (env "m"+1)=some (m+1) := (intValue?_eq _ _).2 (by rw [em];push_cast;rfl)
  rcases hn : intValue? (env "n") with _ | k
  · have hs := source.self_of_nhds
    simp [rule35_nondegenerate,rule35,Defined,eval,Interp.real,hn] at hs
  have hs := source.self_of_nhds
  norm_num [rule35_nondegenerate,rule35,Defined,eval,Interp.real,hm,hn] at hs
  have bounds := mem_Ioo_of_eventually_mul hc (t:=t) (by
    filter_upwards [source] with z h
    norm_num [rule35_nondegenerate,rule35,Defined,eval,Interp.real,hm,hn] at h
    tauto)
  have dp : 0 < 1-(env "c"*t)^2 := by nlinarith [mul_pos (by linarith : 0<1-env "c"*t) (by linarith : 0<1+env "c"*t)]
  have rootNZ := (Real.sqrt_pos.mpr dp).ne'
  have rootD := (Real.sqrt_pos.mpr gD).ne'
  have scaleNZ := zpow_ne_zero (m+1) hc
  have inverse : Real.sin (Real.arcsin (env "c"*t)) = env "c"*t := Real.sin_arcsin bounds.1.le bounds.2.le
  have factor : env "c"*env "f"+env "g"*(env "c"*t) = env "c"*(env "f"+env "g"*t) := by ring
  have b1 := Toolkit.powerDomain (f:=fun u:ℝ => env "a"+env "b"*u) (y:=Real.arcsin (env "c"*t)) k (by fun_prop) (by dsimp;tauto)
  have b2 := Toolkit.powerDomain (f:=fun u:ℝ => env "c"*env "f"+env "g"*Real.sin u) (y:=Real.arcsin (env "c"*t)) m (by fun_prop) (by
    dsimp; rw [inverse,factor]; intro neg;exact mul_ne_zero hc (by tauto))
  have roots : Real.sqrt (env "d"+env "e"*t^2) = Real.sqrt (env "d") * Real.sqrt (1-(env "c"*t)^2) := by
    rw [← Real.sqrt_mul gD.le]
    congr 1
    have e : env "e"=-((env "c")^2*env "d") := by linarith
    rw [e];ring
  have line := (hasDerivAt_id' t).const_mul (env "c")
  have curve := (Real.hasDerivAt_arcsin bounds.1.ne' bounds.2.ne).comp t line
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule35,List.mem_singleton] at hj
    subst j
    constructor
    · filter_upwards [source] with z hz
      norm_num [rule35_nondegenerate,rule35,Defined,eval,Interp.real,hm,hn] at hz ⊢
      tauto
    · change ∀ᶠ u in 𝓝 (Real.arcsin (env "c"*t)), _
      filter_upwards [b1,b2] with z hz hy
      norm_num [rule35_nondegenerate,rule35,Defined,eval,Interp.real,hm,hn]
      exact ⟨hz,hy⟩
  · filter_upwards with z
    norm_num [rule35_nondegenerate,rule35,Defined,eval,Interp.real,substEnv,hm,m1,gD.le,rootD,scaleNZ,hc]
  · have slope := slopes _ (show rule35.integrals[0]! ∈ rule35.integrals by simp [rule35])
    norm_num [rule35_nondegenerate,rule35,Defined,eval,Interp.real,substEnv,substAt,hm,hn,m1] at slope ⊢
    have derivative := (slope.comp t curve).const_mul (((Real.sqrt (env "d"))⁻¹*(env "c"^(m+1))⁻¹))
    apply derivative.congr_deriv
    simp only [Function.comp_apply,inverse,factor,mul_zpow,roots,zpow_add_one₀ hc]
    field_simp [hc,rootD,rootNZ]

end

section
open OSR OSR.Calculus

def rule36_nondegenerate : CRule := {rule36 with id := rule36.id ++ "_nondegenerate", conditions := [.eq (Toolkit.Statements.lp46HyperRules_add (Toolkit.Statements.lp46HyperRules_mul (Toolkit.Statements.lp46HyperRules_pow (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .int (.var "m"), .gt (.var "d") (.int (0)), .or (.gt (.var "m") (.int (0))) (.int (.var "n")), .or (.gt (.var "m") (.int (0))) (.gt (.var "n") (.int (0)))] ++ [.ne (.var "c") (.int 0)]}

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
set_option linter.unusedSimpArgs false

theorem rule36_nondegenerate_real : rule36_nondegenerate.Holds .real := by
  change AntiderivSubstHolds Interp.real "x" rule36_nondegenerate.conditions rule36.body rule36.result rule36.integrals rule36.substs
  intro env gs t source
  have gE := gs _ (show rule36_nondegenerate.conditions[0]! ∈ rule36_nondegenerate.conditions by simp [rule36_nondegenerate,rule36])
  norm_num [rule36_nondegenerate,rule36,Defined,eval,Interp.real,Cond.Holds] at gE
  have gM := gs _ (show rule36_nondegenerate.conditions[1]! ∈ rule36_nondegenerate.conditions by simp [rule36_nondegenerate,rule36])
  norm_num [rule36_nondegenerate,rule36,Defined,eval,Interp.real,Cond.Holds] at gM
  have gD := gs _ (show rule36_nondegenerate.conditions[2]! ∈ rule36_nondegenerate.conditions by simp [rule36_nondegenerate,rule36])
  norm_num [rule36_nondegenerate,rule36,Defined,eval,Interp.real,Cond.Holds] at gD
  have hc := gs _ (show rule36_nondegenerate.conditions[5]! ∈ rule36_nondegenerate.conditions by simp [rule36_nondegenerate,rule36])
  norm_num [rule36_nondegenerate,rule36,Defined,eval,Interp.real,Cond.Holds] at hc
  obtain ⟨m,hm⟩ := gM
  have em := (intValue?_eq _ _).1 hm
  have m1 : intValue? (env "m"+1)=some (m+1) := (intValue?_eq _ _).2 (by rw [em];push_cast;rfl)
  rcases hn : intValue? (env "n") with _ | k
  · have hs := source.self_of_nhds
    simp [rule36_nondegenerate,rule36,Defined,eval,Interp.real,hn] at hs
  have hs := source.self_of_nhds
  norm_num [rule36_nondegenerate,rule36,Defined,eval,Interp.real,hm,hn] at hs
  have bounds := mem_Ioo_of_eventually_mul hc (t:=t) (by
    filter_upwards [source] with z h
    norm_num [rule36_nondegenerate,rule36,Defined,eval,Interp.real,hm,hn] at h
    tauto)
  have dp : 0 < 1-(env "c"*t)^2 := by nlinarith [mul_pos (by linarith : 0<1-env "c"*t) (by linarith : 0<1+env "c"*t)]
  have rootNZ := (Real.sqrt_pos.mpr dp).ne'
  have rootD := (Real.sqrt_pos.mpr gD).ne'
  have scaleNZ := zpow_ne_zero (m+1) hc
  have inverse : Real.cos (Real.arccos (env "c"*t)) = env "c"*t := Real.cos_arccos bounds.1.le bounds.2.le
  have factor : env "c"*env "f"+env "g"*(env "c"*t) = env "c"*(env "f"+env "g"*t) := by ring
  have b1 := Toolkit.powerDomain (f:=fun u:ℝ => env "a"+env "b"*u) (y:=Real.arccos (env "c"*t)) k (by fun_prop) (by dsimp;tauto)
  have b2 := Toolkit.powerDomain (f:=fun u:ℝ => env "c"*env "f"+env "g"*Real.cos u) (y:=Real.arccos (env "c"*t)) m (by fun_prop) (by
    dsimp; rw [inverse,factor]; intro neg;exact mul_ne_zero hc (by tauto))
  have roots : Real.sqrt (env "d"+env "e"*t^2) = Real.sqrt (env "d") * Real.sqrt (1-(env "c"*t)^2) := by
    rw [← Real.sqrt_mul gD.le]
    congr 1
    have e : env "e"=-((env "c")^2*env "d") := by linarith
    rw [e];ring
  have line := (hasDerivAt_id' t).const_mul (env "c")
  have curve := (Real.hasDerivAt_arccos bounds.1.ne' bounds.2.ne).comp t line
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule36,List.mem_singleton] at hj
    subst j
    constructor
    · filter_upwards [source] with z hz
      norm_num [rule36_nondegenerate,rule36,Defined,eval,Interp.real,hm,hn] at hz ⊢
      tauto
    · change ∀ᶠ u in 𝓝 (Real.arccos (env "c"*t)), _
      filter_upwards [b1,b2] with z hz hy
      norm_num [rule36_nondegenerate,rule36,Defined,eval,Interp.real,hm,hn]
      exact ⟨hz,hy⟩
  · filter_upwards with z
    norm_num [rule36_nondegenerate,rule36,Defined,eval,Interp.real,substEnv,hm,m1,gD.le,rootD,scaleNZ,hc]
  · have slope := slopes _ (show rule36.integrals[0]! ∈ rule36.integrals by simp [rule36])
    norm_num [rule36_nondegenerate,rule36,Defined,eval,Interp.real,substEnv,substAt,hm,hn,m1] at slope ⊢
    have derivative := ((slope.comp t curve).const_mul ((Real.sqrt (env "d"))⁻¹*(env "c"^(m+1))⁻¹)).neg
    apply derivative.congr_deriv
    simp only [Function.comp_apply,inverse,factor,mul_zpow,roots,zpow_add_one₀ hc]
    field_simp [hc,rootD,rootNZ]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
set_option linter.unusedSimpArgs false

/-- c=0 destroys the scale unless m=-1. At m=-1 it instead destroys
the substituted residual at its centre. Both are required by the claim. -/
theorem asinRootSubst_slope_necessary (ρ:String → ℝ) (m:ℤ) (t:ℝ)
    (em : ρ "m"=(m:ℝ)) (scale : Defined Interp.real ρ rule35.result)
    (res : Defined Interp.real (Function.update ρ "x" (substAt .real ρ rule35.substs "x" "I1" t)) (rule35.integrals[0]!).2) :
    ρ "c" ≠ 0 := by
  intro z
  have m1 : intValue? (ρ "m"+1)=some (m+1) := (intValue?_eq _ _).2 (by rw [em];push_cast;rfl)
  by_cases zero : m+1=0
  · have hm : ρ "m"= -1 := by rw [em];norm_cast;omega
    norm_num [rule35,Defined,eval,substAt,Interp.real,z,hm,Real.arccos_zero] at res
  · norm_num [rule35,Defined,eval,Interp.real,z,m1,zero_zpow _ zero] at scale

/-- c=0 destroys the scale unless m=-1. At m=-1 it instead destroys
the substituted residual at its centre. Both are required by the claim. -/
theorem acosRootSubst_slope_necessary (ρ:String → ℝ) (m:ℤ) (t:ℝ)
    (em : ρ "m"=(m:ℝ)) (scale : Defined Interp.real ρ rule36.result)
    (res : Defined Interp.real (Function.update ρ "x" (substAt .real ρ rule36.substs "x" "I1" t)) (rule36.integrals[0]!).2) :
    ρ "c" ≠ 0 := by
  intro z
  have m1 : intValue? (ρ "m"+1)=some (m+1) := (intValue?_eq _ _).2 (by rw [em];push_cast;rfl)
  by_cases zero : m+1=0
  · have hm : ρ "m"= -1 := by rw [em];norm_cast;omega
    norm_num [rule36,Defined,eval,substAt,Interp.real,z,hm,Real.arccos_zero] at res
  · norm_num [rule36,Defined,eval,Interp.real,z,m1,zero_zpow _ zero] at scale

/-- c=0 destroys the scale unless m=-1. At m=-1 it instead destroys
the substituted residual at its centre. Both are required by the claim. -/
theorem asinhRootSubst_slope_necessary (ρ:String → ℝ) (m:ℤ) (t:ℝ)
    (em : ρ "m"=(m:ℝ)) (scale : Defined Interp.real ρ S7_1_5.rule18.result)
    (res : Defined Interp.real (Function.update ρ "x" (substAt .real ρ S7_1_5.rule18.substs "x" "I1" t)) (S7_1_5.rule18.integrals[0]!).2) :
    ρ "c" ≠ 0 := by
  intro z
  have m1 : intValue? (ρ "m"+1)=some (m+1) := (intValue?_eq _ _).2 (by rw [em];push_cast;rfl)
  by_cases zero : m+1=0
  · have hm : ρ "m"= -1 := by rw [em];norm_cast;omega
    norm_num [S7_1_5.rule18,Defined,eval,substAt,Interp.real,z,hm,Real.arccos_zero] at res
  · norm_num [S7_1_5.rule18,Defined,eval,Interp.real,z,m1,zero_zpow _ zero] at scale

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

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
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 5.1.5 #35: rewriting as another integral. -/
theorem asinRootSubstNondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (rm : RootMul I P) (iv : InvValues I) (fc : FunCalc I) (al : PowerAlg I P)
      (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" rule35_nondegenerate.conditions
      rule35_nondegenerate.body rule35_nondegenerate.result
      rule35_nondegenerate.integrals rule35_nondegenerate.substs := by
  intro env hcs t hF
  simp [rule35_nondegenerate, rule35, CondF, DefinedF, evalF,
    substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, hi1, ho1, -, -, hn1⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbbn := ic.arcsin_mul_near (r := fun x => 1 + (-(c * x) ^ 2)) hbb (fun x => by ring)
  have hbbr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c * x) ^ 2)) 2 := hbbn.1
  have hbbs5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c * x) ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c * x) ^ 2)) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  have hbeu0 := ic.radicand_ne hbd.self_of_nhds (K.ne_of_closed_neg_one hbe.self_of_nhds)
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  have hbbr52 := ic.root_sq _ hbbr5.self_of_nhds
  have hbbs5u0 := ic.radicand_ne hbbr5.self_of_nhds (K.ne_of_closed_neg_one hbbs5.self_of_nhds)
  have hbbs50 := K.ne_of_closed_neg_one hbbs5.self_of_nhds
  have hfx : P.powDefined (c * f + g * (c * t)) m := by
    rw [show c * f + g * (c * t) = c * (f + g * t) by ring]
    exact K.defined_toInt (mul_ne_zero (by tauto) hba0) hi1
  have hfx0 := K.ne_zero _ _ hfx
  have hfxw := al.ne_zero _ _ hfx
  have hfc : P.powDefined (c) m := K.defined_toInt (by tauto) hi1
  have hfc0 := K.ne_zero _ _ hfc
  have hfcw := al.ne_zero _ _ hfc
  have hd1 : P.powDefined c (m + 1) := by
    have h := hfc
    exact K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬P.pow (c) (m + 1) = 0 := by exact al.ne_zero _ _ (by tauto)
  have hg2 : ¬I.root (d) 2 = 0 := by exact (rm.root_pos d (by tauto)).2
  have hrd := rm.root_pos d (by tauto)
  have hti1 : I.sin (I.fn Op1.arcsin (c * t)) = c * t := by
    exact iv.sin_arcsin _ hbb.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (I.fn Op1.arcsin (c * t)), P.powDefined (a + b * x) n :=
    (((hasDerivAt_id' (I.fn Op1.arcsin (c * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  have hu2 : ∀ᶠ x in 𝓝 (I.fn Op1.arcsin (c * t)), P.powDefined (c * f + g * I.sin x) m :=
    (((chain (f := fun x => x) (fc.sin _) (hasDerivAt_id' (I.fn Op1.arcsin (c * t)))).const_mul
      _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (c * f + g * I.sin (I.fn Op1.arcsin (c * t))) m
      rw [hti1]
      exact hfx))
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => I.fn Op1.arcsin (c * v)) h1
    (chain (f := fun v => c * v) (ic.arcsin_at (r := 1 + (-(c * t) ^ 2)) hbb.self_of_nhds hbbs50
    (by ring)) ((hasDerivAt_id' t).const_mul _))).const_mul _).congr_deriv ?_
  simp only [hti1]
  have hal1 : P.pow (c * f + g * (c * t)) m = P.pow c m * P.pow (f + g * t) m := by
    rw [show c * f + g * (c * t) = c * (f + g * t) by ring] at hfx ⊢
    exact (al.mul_base _ _ _ (Or.inl (hi1.imp fun k hk => (I.toInt?_eq _ _).1 hk)) hfx
      hba.self_of_nhds).2
  simp only [hal1]
  have hal2 : I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = I.root d 2 * I.root (1 + (-(c * t) ^ 2)) 2 :=
    by
    have h := ic.arcsin_root _ hbb.self_of_nhds
    rw [show 1 - (c * t) ^ 2 = 1 + (-(c * t) ^ 2) by ring] at h
    rw [show d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c * t) ^ 2)) by ring]
    exact rm.root _ _ (by tauto) h
  simp only [hal2]
  have hp1 : P.pow c (m + 1) = P.pow c m * c ^ 1 :=
    K.pow_shift hfc0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hu1 hu2 hba hbb hbc hbd hbe hbbr5 hbbs5 h1 hp1
  generalize P.pow (a + b * I.fn Op1.arcsin (c * t)) n = W1 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.root (1 + (-(c * t) ^ 2)) 2 = z2 at *
  generalize I.fn Op1.arcsin (c * t) = z3 at *
  generalize P.pow (f + g * t) m = W2 at *
  generalize P.pow c (m + 1) = W3 at *
  generalize I.root d 2 = z4 at *
  generalize P.pow c m = W4 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  have hfa2 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz1 : f + g * t = z1 at *
  generalize hz3 : a + b * z3 = z3 at *
  generalize hz8 : c * f + g * (c * t) = z8 at *
  field_simp

theorem rule35_nondegenerate_fractional_real : rule35_nondegenerate.HoldsF .real :=
  asinRootSubstNondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real RootMul.real
    InvValues.real FunCalc.real PowerAlg.real OrdCalc.real

omit [CharZero 𝕜] in
/-- 5.1.5 #36: rewriting as another integral. -/
theorem acosRootSubstNondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (rm : RootMul I P) (iv : InvValues I) (fc : FunCalc I) (al : PowerAlg I P)
      (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" rule36_nondegenerate.conditions
      rule36_nondegenerate.body rule36_nondegenerate.result
      rule36_nondegenerate.integrals rule36_nondegenerate.substs := by
  intro env hcs t hF
  simp [rule36_nondegenerate, rule36, CondF, DefinedF, evalF,
    substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, hi1, ho1, -, -, hn1⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbbn := ic.arcsin_mul_near (r := fun x => 1 + (-(c * x) ^ 2))
    (hbb.mono fun x h => (ic.arccos_iff _).1 h) (fun x => by ring)
  have hbbr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c * x) ^ 2)) 2 := hbbn.1
  have hbbs5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c * x) ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c * x) ^ 2)) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  have hbeu0 := ic.radicand_ne hbd.self_of_nhds (K.ne_of_closed_neg_one hbe.self_of_nhds)
  have hbe0 := K.ne_of_closed_neg_one hbe.self_of_nhds
  have hbbr52 := ic.root_sq _ hbbr5.self_of_nhds
  have hbbs5u0 := ic.radicand_ne hbbr5.self_of_nhds (K.ne_of_closed_neg_one hbbs5.self_of_nhds)
  have hbbs50 := K.ne_of_closed_neg_one hbbs5.self_of_nhds
  have hfx : P.powDefined (c * f + g * (c * t)) m := by
    rw [show c * f + g * (c * t) = c * (f + g * t) by ring]
    exact K.defined_toInt (mul_ne_zero (by tauto) hba0) hi1
  have hfx0 := K.ne_zero _ _ hfx
  have hfxw := al.ne_zero _ _ hfx
  have hfc : P.powDefined (c) m := K.defined_toInt (by tauto) hi1
  have hfc0 := K.ne_zero _ _ hfc
  have hfcw := al.ne_zero _ _ hfc
  have hd1 : P.powDefined c (m + 1) := by
    have h := hfc
    exact K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬P.pow (c) (m + 1) = 0 := by exact al.ne_zero _ _ (by tauto)
  have hg2 : ¬I.root (d) 2 = 0 := by exact (rm.root_pos d (by tauto)).2
  have hrd := rm.root_pos d (by tauto)
  have hti1 : I.cos (I.fn Op1.arccos (c * t)) = c * t := by
    exact iv.cos_arccos _ hbb.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (I.fn Op1.arccos (c * t)), P.powDefined (a + b * x) n :=
    (((hasDerivAt_id' (I.fn Op1.arccos (c * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  have hu2 : ∀ᶠ x in 𝓝 (I.fn Op1.arccos (c * t)), P.powDefined (c * f + g * I.cos x) m :=
    (((chain (f := fun x => x) (fc.cos _) (hasDerivAt_id' (I.fn Op1.arccos (c * t)))).const_mul
      _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (c * f + g * I.cos (I.fn Op1.arccos (c * t))) m
      rw [hti1]
      exact hfx))
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((chain (f := fun v => I.fn Op1.arccos (c * v)) h1
    (chain (f := fun v => c * v) (ic.arccos_at (r := 1 + (-(c * t) ^ 2)) hbb.self_of_nhds hbbs50
    (by ring)) ((hasDerivAt_id' t).const_mul _))).const_mul _).fun_neg).congr_deriv ?_
  simp only [hti1]
  have hal1 : P.pow (c * f + g * (c * t)) m = P.pow c m * P.pow (f + g * t) m := by
    rw [show c * f + g * (c * t) = c * (f + g * t) by ring] at hfx ⊢
    exact (al.mul_base _ _ _ (Or.inl (hi1.imp fun k hk => (I.toInt?_eq _ _).1 hk)) hfx
      hba.self_of_nhds).2
  simp only [hal1]
  have hal2 : I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = I.root d 2 * I.root (1 + (-(c * t) ^ 2)) 2 :=
    by
    have h := ic.arcsin_root _ ((ic.arccos_iff _).1 hbb.self_of_nhds)
    rw [show 1 - (c * t) ^ 2 = 1 + (-(c * t) ^ 2) by ring] at h
    rw [show d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c * t) ^ 2)) by ring]
    exact rm.root _ _ (by tauto) h
  simp only [hal2]
  have hp1 : P.pow c (m + 1) = P.pow c m * c ^ 1 :=
    K.pow_shift hfc0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hu1 hu2 hba hbb hbc hbd hbe hbbr5 hbbs5 h1 hp1
  generalize P.pow (a + b * I.fn Op1.arccos (c * t)) n = W1 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.root (1 + (-(c * t) ^ 2)) 2 = z2 at *
  generalize I.fn Op1.arccos (c * t) = z3 at *
  generalize P.pow (f + g * t) m = W2 at *
  generalize P.pow c (m + 1) = W3 at *
  generalize I.root d 2 = z4 at *
  generalize P.pow c m = W4 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  have hfa2 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz1 : f + g * t = z1 at *
  generalize hz3 : a + b * z3 = z3 at *
  generalize hz8 : c * f + g * (c * t) = z8 at *
  field_simp

theorem rule36_nondegenerate_fractional_real : rule36_nondegenerate.HoldsF .real :=
  acosRootSubstNondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real RootMul.real
    InvValues.real FunCalc.real PowerAlg.real OrdCalc.real

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 5.1.5 #33: rewriting as the same integral. -/
theorem rubi515r33_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule47.conditions
      rule47.body rule47.result
      rule47.integrals := by
  intro env hcs t hF
  simp [rule47, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule47_fractional_real : rule47.HoldsF .real :=
  rubi515r33_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule47_fractional_complex : rule47.HoldsF .complex :=
  rubi515r33_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 5.1.5 #34: rewriting as the same integral. -/
theorem rubi515r34_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule48.conditions
      rule48.body rule48.result
      rule48.integrals := by
  intro env hcs t hF
  simp [rule48, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule48_fractional_real : rule48.HoldsF .real :=
  rubi515r34_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule48_fractional_complex : rule48.HoldsF .complex :=
  rubi515r34_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 5.1.5 #25: moving a square root out of a half-integer power. -/
theorem rule37_fractional_real : rule37.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule37.conditions
    rule37.body rule37.result
      rule37.integrals
  intro env hcs t hF
  simp [rule37, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_powDefined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  obtain ⟨-, -, hi, -⟩ := hcs
  have hu : ∀ᶠ x in 𝓝 t, 0 < d + e * x ^ 2 := h2.mono fun x h => Toolkit.pos_of_half_integer_power hi h
  refine ⟨⟨⟨⟨h3, h4⟩, hu.mono fun x h => h.le, hu.mono fun x h => Or.inl (Real.sqrt_pos.2 h).ne'⟩,
    h1, hu.mono fun x h => Or.inl h⟩,
    fun Φ i => i.congr_deriv ?_⟩
  have s0 := (Real.sqrt_pos.2 hu.self_of_nhds).ne'
  rw [Toolkit.real_pow_add_half p hu.self_of_nhds]
  generalize √(d + e * t ^ 2) = S at *
  field_simp

/-- 5.1.5 #26: moving a square root out of a half-integer power. -/
theorem rule38_fractional_real : rule38.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule38.conditions
    rule38.body rule38.result
      rule38.integrals
  intro env hcs t hF
  simp [rule38, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_powDefined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  obtain ⟨-, -, hi, -⟩ := hcs
  have hu : ∀ᶠ x in 𝓝 t, 0 < d + e * x ^ 2 := h2.mono fun x h => Toolkit.pos_of_half_integer_power hi h
  refine ⟨⟨⟨⟨h3, h4⟩, hu.mono fun x h => h.le, hu.mono fun x h => Or.inl (Real.sqrt_pos.2 h).ne'⟩,
    h1, hu.mono fun x h => Or.inl h⟩,
    fun Φ i => i.congr_deriv ?_⟩
  have s0 := (Real.sqrt_pos.2 hu.self_of_nhds).ne'
  rw [Toolkit.real_pow_add_half p hu.self_of_nhds]
  generalize √(d + e * t ^ 2) = S at *
  field_simp

/-- 5.1.5 #17: moving a square root out of a half-integer power. -/
theorem rule29_fractional_real : rule29.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule29.conditions
    rule29.body rule29.result
      rule29.integrals
  intro env hcs t hF
  simp [rule29, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_powDefined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  obtain ⟨-, -, hi, -⟩ := hcs
  have hu : ∀ᶠ x in 𝓝 t, 0 < d + e * x ^ 2 := h2.mono fun x h => Toolkit.pos_of_half_integer_power hi h
  refine ⟨⟨⟨hu.mono fun x h => h.le, h3, h4⟩, h1, hu.mono fun x h => Or.inl h⟩,
    fun Φ i => i.congr_deriv ?_⟩
  rw [Toolkit.half_down p hu.self_of_nhds]
  ring

/-- 5.1.5 #18: moving a square root out of a half-integer power. -/
theorem rule30_fractional_real : rule30.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule30.conditions
    rule30.body rule30.result
      rule30.integrals
  intro env hcs t hF
  simp [rule30, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_powDefined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  obtain ⟨-, -, hi, -⟩ := hcs
  have hu : ∀ᶠ x in 𝓝 t, 0 < d + e * x ^ 2 := h2.mono fun x h => Toolkit.pos_of_half_integer_power hi h
  refine ⟨⟨⟨hu.mono fun x h => h.le, h3, h4⟩, h1, hu.mono fun x h => Or.inl h⟩,
    fun Φ i => i.congr_deriv ?_⟩
  rw [Toolkit.half_down p hu.self_of_nhds]
  ring

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule28_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (S : ScaleLaws I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule28.conditions rule28.body rule28.result rule28.integrals := by
  refine L.reduction_near (derivative% rule28) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule28, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d" = d, env "e" = e, env "a" = a,
      env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Ho1, Hg1, ⟨k2, rfl⟩, Hg2, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hn1 : a + I.fn .arccos (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by linear_combination h)
  have hp2 := L.int_pow (v := a + b * I.fn .arccos (c
      * x)) (e := (k2 : 𝕜)) (r := (a + I.fn .arccos (c * x) * b) ^ k2) k2 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show a + b * I.fn .arccos (c * x) = (a + I.fn .arccos (c * x) * b) by ring, ])
  have hz1 : (a + I.fn .arccos (c * x) * b) ^ (k2 + 1) = (a + I.fn .arccos (c * x) * b) ^ k2
      * (a + I.fn .arccos (c * x)
      * b) := zpow_shift (n := k2) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.int_pow (v := a + b * I.fn .arccos (c
      * x)) (e := (k2 : 𝕜) + 1) (r := (a + I.fn .arccos (c * x) * b) ^ k2 * (a + I.fn .arccos (c
      * x) * b)) (k2 + 1) ((L.pow.ne_zero _ _ H9))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arccos (c * x) = (a + I.fn .arccos (c * x) * b) by ring, hz1])
  have hz2 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g
      * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜) + -1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz2)
  have hp5 := L.int_pow (v := a + b * I.fn .arccos (c
      * x)) (e := (k2 : 𝕜) + 1 + -1) (r := (a + I.fn .arccos (c * x)
      * b) ^ k2) k2 ((L.pow.ne_zero _ _ H9))
      (by ring) (by
      rw [show a + b * I.fn .arccos (c * x) = (a + I.fn .arccos (c * x) * b) by ring, ])
  have hp6 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜) + -1 * 1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : (k2 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg2 Hg2
      (by push_cast; linear_combination h)
  have hn3 : b * c * I.root d 2 * ((k2 : 𝕜) + 1) ≠ 0 := by
    rw [show b * c * I.root d 2 * ((k2 : 𝕜) + 1) = b * c * I.root d 2 * ((k2 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H5)) ((L.root_ne (L.root_of_pos _ Hg1).1
        ((L.root_of_pos _ Hg1).2)))) (hn2)
  have hn4 : 1 - (c * x) ^ 2 ≠ 0 := arccos_affine ic (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccos) (by ring)) hv.2.1) H5 (by ring)
  refine ⟨⟨hp6.1, H8, hp3.1⟩, ⟨⟨⟨⟨hp1.1, H8, hp3.1⟩, (L.root_of_pos _ Hg1).1, hn3⟩,
      (L.root_of_pos _ Hg1).1, hn3⟩, ⟨fun _ => FnDeriv.arccos ic H8 hn4 rfl,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  have hq2 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = I.root d 2 * I.root (1 + -(c
      * x) ^ 2) 2 := S.root_eq Hg1 ((Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ ((ic.arccos_iff _).1 H8)))) (by ring)
  refine eq_of_relation (-((a + I.fn .arccos (c * x) * b) ^ k2 * (f + g * x) ^ k1)) hq2 ?_
  have hs1 := L.root_sq (1 + -(c
      * x) ^ 2) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _
          ((ic.arccos_iff _).1 H8))))
  refine eq_of_relation ((-((a + I.fn .arccos (c * x) * b) ^ k2 * (f + g * x) ^ k1
      * I.root d 2)) / I.root (1 + -(c * x) ^ 2) 2) hs1 ?_
  have hs2 := L.root_sq d ((L.root_of_pos _ Hg1).1)
  refine eq_of_relation (((a + I.fn .arccos (c * x) * b) ^ k2 * (f + g * x) ^ k1 * (c * x - 1)
      * (c * x + 1)) / (I.root (1 + -(c * x) ^ 2) 2 * I.root d 2)) hs2 ?_
  have hn5 : c * x - 1 ≠ 0 := fun h => hn4 (by linear_combination (-(c * x) - 1) * h)
  have hn6 : c * x + 1 ≠ 0 := fun h => hn4 (by linear_combination (-(c * x) + 1) * h)
  have hn7 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hx1 : I.root (1 + -(c
      * x) ^ 2) 2 ≠ 0 := (L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ ((ic.arccos_iff _).1 H8))) hn7)
  have hx2 : I.root d 2 ≠ 0 := (L.root_ne (L.root_of_pos _ Hg1).1 ((L.root_of_pos _ Hg1).2))
  have hx3 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn8 : (k2 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.fn .arccos (c * x) = X1 at *
  generalize (f + g * x) ^ k1 = X2 at *
  generalize (a + X1 * b) ^ k2 = X3 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X4 at *
  generalize I.root (1 + -(c * x) ^ 2) 2 = X5 at *
  generalize I.root d 2 = X6 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : (k2 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule28_fractional_real : rule28.HoldsF .real := rule28_reduction Laws.real .real .real .real

theorem rule28_fractional_complex : rule28.HoldsF .complex :=
    rule28_reduction Laws.complex .complex .complex .complex

theorem rule31_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (S : ScaleLaws I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule31.conditions rule31.body rule31.result rule31.integrals := by
  refine L.reduction_near (derivative% rule31) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule31, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d" = d, env "e" = e, env "p" = p,
      env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Ho1, ⟨k2, hi1⟩, Hg1, Hg2, ⟨k3, rfl⟩, Hg3, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : p = (k2 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ (k2 + 1) H8 (by push_cast; ring)
  have hn1 : c * x - 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H8)
      (by linear_combination -(d * (c * x + 1)) * h)
  have hn2 : c * x + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H8)
      (by linear_combination -(d * (c * x - 1)) * h)
  have hb1 : (d + (-(c ^ 2 * d)) * x ^ 2) ^ k2 = (-1 : 𝕜) ^ k2 * d ^ k2 * (c * x - 1) ^ k2 * (c
      * x + 1) ^ k2 := by
    rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring,
        mul_zpow, mul_zpow, mul_zpow]
  have hp2 := L.half_pow (v := d + (-(c ^ 2 * d))
      * x ^ 2) (e := (k2 : 𝕜) + 1 / 2) (r := I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2
      * ((-1 : 𝕜) ^ k2 * d ^ k2 * (c * x - 1) ^ k2 * (c * x + 1) ^ k2)) k2 H8
      (by ring) (by rw [hb1])
  have hn3 : a + I.fn .arcsin (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp3 := L.int_pow (v := a + b * I.fn .arcsin (c
      * x)) (e := (k3 : 𝕜)) (r := (a + I.fn .arcsin (c * x) * b) ^ k3) k3 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * I.fn .arcsin (c * x) = (a + I.fn .arcsin (c * x) * b) by ring, ])
  have hz1 : (-1 : 𝕜) ^ (k2 + 1) = (-1 : 𝕜) ^ k2
      * (-1 : 𝕜) := zpow_shift (n := k2) (by norm_num) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hz2 : d ^ (k2 + 1) = d ^ k2
      * d := zpow_shift (n := k2) (L.root_of_pos _ Hg2).2 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hz3 : (c * x - 1) ^ (k2 + 1) = (c * x - 1) ^ k2 * (c
      * x - 1) := zpow_shift (n := k2) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hz4 : (c * x + 1) ^ (k2 + 1) = (c * x + 1) ^ k2 * (c
      * x + 1) := zpow_shift (n := k2) hn2 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := (k2 : 𝕜) + 1 / 2 + 1
      * 2⁻¹) (r := (-1 : 𝕜) ^ k2 * (-1 : 𝕜) * (d ^ k2 * d) * ((c * x - 1) ^ k2 * (c * x - 1))
      * ((c * x + 1) ^ k2 * (c * x + 1))) (k2 + 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by
      rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring,
          mul_zpow, mul_zpow, mul_zpow, hz1, hz2, hz3, hz4])
  have hz5 : (a + I.fn .arcsin (c * x) * b) ^ (k3 + 1) = (a + I.fn .arcsin (c * x) * b) ^ k3
      * (a + I.fn .arcsin (c * x)
      * b) := zpow_shift (n := k3) hn3 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.int_pow (v := a + b * I.fn .arcsin (c
      * x)) (e := (k3 : 𝕜) + 1) (r := (a + I.fn .arcsin (c * x) * b) ^ k3 * (a + I.fn .arcsin (c
      * x) * b)) (k3 + 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arcsin (c * x) = (a + I.fn .arcsin (c * x) * b) by ring, hz5])
  have hz6 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g
      * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜) + -1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz6)
  have hp7 := L.int_pow (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := (k2 : 𝕜) + 1 / 2 + 1
      * 2⁻¹ + -1) (r := (-1 : 𝕜) ^ k2 * d ^ k2 * (c * x - 1) ^ k2 * (c
      * x + 1) ^ k2) k2 ((L.pow.ne_zero _ _ H8))
      (by ring) (by
      rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring,
          mul_zpow, mul_zpow, mul_zpow])
  have hp8 := L.int_pow (v := a + b * I.fn .arcsin (c
      * x)) (e := (k3 : 𝕜) + 1 + -1) (r := (a + I.fn .arcsin (c * x)
      * b) ^ k3) k3 ((L.pow.ne_zero _ _ H10))
      (by ring) (by
      rw [show a + b * I.fn .arcsin (c * x) = (a + I.fn .arcsin (c * x) * b) by ring, ])
  have hp9 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜) + -1 * 1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz6)
  have hp10 := L.int_pow (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := (k2 : 𝕜) + 1 / 2 + -1 * 1
      * 2⁻¹) (r := (-1 : 𝕜) ^ k2 * d ^ k2 * (c * x - 1) ^ k2 * (c
      * x + 1) ^ k2) k2 ((L.pow.ne_zero _ _ H8))
      (by ring) (by
      rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring,
          mul_zpow, mul_zpow, mul_zpow])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2]
  have hn4 : (k3 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg3 Hg3
      (by push_cast; linear_combination h)
  have hn5 : b * c * I.root d 2 * ((k3 : 𝕜) + 1) ≠ 0 := by
    rw [show b * c * I.root d 2 * ((k3 : 𝕜) + 1) = b * c * I.root d 2 * ((k3 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H5) (H6)) ((L.root_ne (L.root_of_pos _ Hg2).1
        ((L.root_of_pos _ Hg2).2)))) (hn4)
  have hn6 : 1 - (c * x) ^ 2 ≠ 0 := arcsin_affine ic (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arcsin) (by ring)) hv.2.1) H6 (by ring)
  refine ⟨⟨⟨hp9.1, H9, hp5.1⟩, hp10.1⟩, ⟨⟨⟨⟨⟨hp1.1, hp4.1⟩, H9, hp5.1⟩, (L.root_of_pos _ Hg2).1,
      hn5⟩, (L.root_of_pos _ Hg2).1, hn5⟩, ⟨fun _ => FnDeriv.arcsin ic H9 hn6 rfl,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  have hq2 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = I.root d 2 * I.root (1 + -(c
      * x) ^ 2) 2 := S.root_eq Hg2 ((Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H9))) (by ring)
  refine eq_of_relation (-((-1 : 𝕜) ^ k2 * (a + I.fn .arcsin (c * x) * b) ^ k3 * (c * x + 1) ^ k2
      * (c * x - 1) ^ k2 * d ^ k2 * (f + g * x) ^ k1)) hq2 ?_
  have hs1 := L.root_sq (1 + -(c
      * x) ^ 2) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _ H9)))
  refine eq_of_relation ((-((-1 : 𝕜) ^ k2 * (a + I.fn .arcsin (c * x) * b) ^ k3 * (c
      * x + 1) ^ k2 * (c * x - 1) ^ k2 * d ^ k2 * (f + g * x) ^ k1
      * I.root d 2)) / I.root (1 + -(c * x) ^ 2) 2) hs1 ?_
  have hs2 := L.root_sq d ((L.root_of_pos _ Hg2).1)
  refine eq_of_relation (((-1 : 𝕜) ^ k2 * (a + I.fn .arcsin (c * x) * b) ^ k3 * (c * x + 1) ^ k2
      * (c * x - 1) ^ k2 * d ^ k2 * (f + g * x) ^ k1 * (c * x - 1) * (c
      * x + 1)) / (I.root (1 + -(c * x) ^ 2) 2 * I.root d 2)) hs2 ?_
  have hn7 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hx1 : I.root (1 + -(c
      * x) ^ 2) 2 ≠ 0 := (L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H9)) hn7)
  have hx2 : I.root d 2 ≠ 0 := (L.root_ne (L.root_of_pos _ Hg2).1 ((L.root_of_pos _ Hg2).2))
  have hx3 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn8 : (k3 : 𝕜) + 1 ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize I.fn .arcsin (c * x) = X1 at *
  generalize (f + g * x) ^ k1 = X2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X3 at *
  generalize (-1 : 𝕜) ^ k2 = X4 at *
  generalize d ^ k2 = X5 at *
  generalize (c * x - 1) ^ k2 = X6 at *
  generalize (c * x + 1) ^ k2 = X7 at *
  generalize (a + X1 * b) ^ k3 = X8 at *
  generalize I.root (1 + -(c * x) ^ 2) 2 = X9 at *
  generalize I.root d 2 = X10 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : (k3 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule31_fractional_real : rule31.HoldsF .real := rule31_reduction Laws.real .real .real .real

theorem rule31_fractional_complex : rule31.HoldsF .complex :=
    rule31_reduction Laws.complex .complex .complex .complex

theorem rule32_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (S : ScaleLaws I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule32.conditions rule32.body rule32.result rule32.integrals := by
  refine L.reduction_near (derivative% rule32) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule32, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d" = d, env "e" = e, env "p" = p,
      env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Ho1, ⟨k2, hi1⟩, Hg1, Hg2, ⟨k3, rfl⟩, Hg3, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : p = (k2 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ (k2 + 1) H8 (by push_cast; ring)
  have hn1 : c * x - 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H8)
      (by linear_combination -(d * (c * x + 1)) * h)
  have hn2 : c * x + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H8)
      (by linear_combination -(d * (c * x - 1)) * h)
  have hb1 : (d + (-(c ^ 2 * d)) * x ^ 2) ^ k2 = (-1 : 𝕜) ^ k2 * d ^ k2 * (c * x - 1) ^ k2 * (c
      * x + 1) ^ k2 := by
    rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring,
        mul_zpow, mul_zpow, mul_zpow]
  have hp2 := L.half_pow (v := d + (-(c ^ 2 * d))
      * x ^ 2) (e := (k2 : 𝕜) + 1 / 2) (r := I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2
      * ((-1 : 𝕜) ^ k2 * d ^ k2 * (c * x - 1) ^ k2 * (c * x + 1) ^ k2)) k2 H8
      (by ring) (by rw [hb1])
  have hn3 : a + I.fn .arccos (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp3 := L.int_pow (v := a + b * I.fn .arccos (c
      * x)) (e := (k3 : 𝕜)) (r := (a + I.fn .arccos (c * x) * b) ^ k3) k3 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * I.fn .arccos (c * x) = (a + I.fn .arccos (c * x) * b) by ring, ])
  have hz1 : (-1 : 𝕜) ^ (k2 + 1) = (-1 : 𝕜) ^ k2
      * (-1 : 𝕜) := zpow_shift (n := k2) (by norm_num) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hz2 : d ^ (k2 + 1) = d ^ k2
      * d := zpow_shift (n := k2) (L.root_of_pos _ Hg2).2 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hz3 : (c * x - 1) ^ (k2 + 1) = (c * x - 1) ^ k2 * (c
      * x - 1) := zpow_shift (n := k2) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hz4 : (c * x + 1) ^ (k2 + 1) = (c * x + 1) ^ k2 * (c
      * x + 1) := zpow_shift (n := k2) hn2 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := (k2 : 𝕜) + 1 / 2 + 1
      * 2⁻¹) (r := (-1 : 𝕜) ^ k2 * (-1 : 𝕜) * (d ^ k2 * d) * ((c * x - 1) ^ k2 * (c * x - 1))
      * ((c * x + 1) ^ k2 * (c * x + 1))) (k2 + 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by
      rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring,
          mul_zpow, mul_zpow, mul_zpow, hz1, hz2, hz3, hz4])
  have hz5 : (a + I.fn .arccos (c * x) * b) ^ (k3 + 1) = (a + I.fn .arccos (c * x) * b) ^ k3
      * (a + I.fn .arccos (c * x)
      * b) := zpow_shift (n := k3) hn3 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.int_pow (v := a + b * I.fn .arccos (c
      * x)) (e := (k3 : 𝕜) + 1) (r := (a + I.fn .arccos (c * x) * b) ^ k3 * (a + I.fn .arccos (c
      * x) * b)) (k3 + 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arccos (c * x) = (a + I.fn .arccos (c * x) * b) by ring, hz5])
  have hz6 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g
      * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜) + -1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz6)
  have hp7 := L.int_pow (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := (k2 : 𝕜) + 1 / 2 + 1
      * 2⁻¹ + -1) (r := (-1 : 𝕜) ^ k2 * d ^ k2 * (c * x - 1) ^ k2 * (c
      * x + 1) ^ k2) k2 ((L.pow.ne_zero _ _ H8))
      (by ring) (by
      rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring,
          mul_zpow, mul_zpow, mul_zpow])
  have hp8 := L.int_pow (v := a + b * I.fn .arccos (c
      * x)) (e := (k3 : 𝕜) + 1 + -1) (r := (a + I.fn .arccos (c * x)
      * b) ^ k3) k3 ((L.pow.ne_zero _ _ H10))
      (by ring) (by
      rw [show a + b * I.fn .arccos (c * x) = (a + I.fn .arccos (c * x) * b) by ring, ])
  have hp9 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜) + -1 * 1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz6)
  have hp10 := L.int_pow (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := (k2 : 𝕜) + 1 / 2 + -1 * 1
      * 2⁻¹) (r := (-1 : 𝕜) ^ k2 * d ^ k2 * (c * x - 1) ^ k2 * (c
      * x + 1) ^ k2) k2 ((L.pow.ne_zero _ _ H8))
      (by ring) (by
      rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring,
          mul_zpow, mul_zpow, mul_zpow])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2]
  have hn4 : (k3 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg3 Hg3
      (by push_cast; linear_combination h)
  have hn5 : b * c * I.root d 2 * ((k3 : 𝕜) + 1) ≠ 0 := by
    rw [show b * c * I.root d 2 * ((k3 : 𝕜) + 1) = b * c * I.root d 2 * ((k3 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H5) (H6)) ((L.root_ne (L.root_of_pos _ Hg2).1
        ((L.root_of_pos _ Hg2).2)))) (hn4)
  have hn6 : 1 - (c * x) ^ 2 ≠ 0 := arccos_affine ic (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccos) (by ring)) hv.2.1) H6 (by ring)
  refine ⟨⟨⟨hp9.1, H9, hp5.1⟩, hp10.1⟩, ⟨⟨⟨⟨⟨hp1.1, hp4.1⟩, H9, hp5.1⟩, (L.root_of_pos _ Hg2).1,
      hn5⟩, (L.root_of_pos _ Hg2).1, hn5⟩, ⟨fun _ => FnDeriv.arccos ic H9 hn6 rfl,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  have hq2 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = I.root d 2 * I.root (1 + -(c
      * x) ^ 2) 2 := S.root_eq Hg2 ((Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ ((ic.arccos_iff _).1 H9)))) (by ring)
  refine eq_of_relation (-((-1 : 𝕜) ^ k2 * (a + I.fn .arccos (c * x) * b) ^ k3 * (c * x + 1) ^ k2
      * (c * x - 1) ^ k2 * d ^ k2 * (f + g * x) ^ k1)) hq2 ?_
  have hs1 := L.root_sq (1 + -(c
      * x) ^ 2) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _
          ((ic.arccos_iff _).1 H9))))
  refine eq_of_relation ((-((-1 : 𝕜) ^ k2 * (a + I.fn .arccos (c * x) * b) ^ k3 * (c
      * x + 1) ^ k2 * (c * x - 1) ^ k2 * d ^ k2 * (f + g * x) ^ k1
      * I.root d 2)) / I.root (1 + -(c * x) ^ 2) 2) hs1 ?_
  have hs2 := L.root_sq d ((L.root_of_pos _ Hg2).1)
  refine eq_of_relation (((-1 : 𝕜) ^ k2 * (a + I.fn .arccos (c * x) * b) ^ k3 * (c * x + 1) ^ k2
      * (c * x - 1) ^ k2 * d ^ k2 * (f + g * x) ^ k1 * (c * x - 1) * (c
      * x + 1)) / (I.root (1 + -(c * x) ^ 2) 2 * I.root d 2)) hs2 ?_
  have hn7 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hx1 : I.root (1 + -(c
      * x) ^ 2) 2 ≠ 0 := (L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ ((ic.arccos_iff _).1 H9))) hn7)
  have hx2 : I.root d 2 ≠ 0 := (L.root_ne (L.root_of_pos _ Hg2).1 ((L.root_of_pos _ Hg2).2))
  have hx3 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn8 : (k3 : 𝕜) + 1 ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize I.fn .arccos (c * x) = X1 at *
  generalize (f + g * x) ^ k1 = X2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X3 at *
  generalize (-1 : 𝕜) ^ k2 = X4 at *
  generalize d ^ k2 = X5 at *
  generalize (c * x - 1) ^ k2 = X6 at *
  generalize (c * x + 1) ^ k2 = X7 at *
  generalize (a + X1 * b) ^ k3 = X8 at *
  generalize I.root (1 + -(c * x) ^ 2) 2 = X9 at *
  generalize I.root d 2 = X10 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : (k3 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule32_fractional_real : rule32.HoldsF .real := rule32_reduction Laws.real .real .real .real

theorem rule32_fractional_complex : rule32.HoldsF .complex :=
    rule32_reduction Laws.complex .complex .complex .complex

theorem rule33_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (S : ScaleLaws I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule33.conditions rule33.body rule33.result rule33.integrals := by
  refine L.reduction_near (derivative% rule33) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule33, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n, env "d" = d, env "e" = e at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Hg1, Hg2, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H6, H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hp2 := L.shift (v := a + b * I.fn .arcsin (c * x)) (e := n + 1) (r := P.pow (a + b
      * I.fn .arcsin (c * x)) n * (a + b * I.fn .arcsin (c * x))) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz1 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g
      * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜) + -1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz1)
  have hp4 := L.shift (v := a + b * I.fn .arcsin (c * x)) (e := n + 1 + -1) (r := P.pow (a + b
      * I.fn .arcsin (c * x)) n) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜) + -1 * 1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn1 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : b * c * I.root d 2 * (n + 1) ≠ 0 := by
    rw [show b * c * I.root d 2 * (n + 1) = b * c * I.root d 2 * (n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) ((L.root_ne (L.root_of_pos _ Hg2).1
        ((L.root_of_pos _ Hg2).2)))) (hn1)
  have hn3 : 1 - (c * x) ^ 2 ≠ 0 := arcsin_affine ic (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arcsin) (by ring)) hv.1.2.1) H4 (by ring)
  refine ⟨⟨hp5.1, H7, hp2.1⟩, ⟨⟨⟨⟨hp1.1, H7, hp2.1⟩, (L.root_of_pos _ Hg2).1, hn2⟩,
      (L.root_of_pos _ Hg2).1, hn2⟩, ⟨fun _ => FnDeriv.arcsin ic H7 hn3 rfl,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  have hq2 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = I.root d 2 * I.root (1 + -(c
      * x) ^ 2) 2 := S.root_eq Hg2 ((Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H7))) (by ring)
  refine eq_of_relation ((P.pow (a + b * I.fn .arcsin (c * x)) n * (f + g
      * x) ^ k1) / (I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 * I.root (1 + -(c * x) ^ 2) 2
      * I.root d 2)) hq2 ?_
  have hn4 : c * x - 1 ≠ 0 := fun h => hn3 (by linear_combination (-(c * x) - 1) * h)
  have hn5 : c * x + 1 ≠ 0 := fun h => hn3 (by linear_combination (-(c * x) + 1) * h)
  have hn6 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn5)
  have hx1 : I.root (1 + -(c
      * x) ^ 2) 2 ≠ 0 := (L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H7)) hn6)
  have hx2 : I.root d 2 ≠ 0 := (L.root_ne (L.root_of_pos _ Hg2).1 ((L.root_of_pos _ Hg2).2))
  have hx3 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn7 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arcsin (c * x) = X1 at *
  generalize P.pow (a + b * X1) n = X2 at *
  generalize (f + g * x) ^ k1 = X3 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X4 at *
  generalize I.root (1 + -(c * x) ^ 2) 2 = X5 at *
  generalize I.root d 2 = X6 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule33_fractional_real : rule33.HoldsF .real := rule33_reduction Laws.real .real .real .real

theorem rule33_fractional_complex : rule33.HoldsF .complex :=
    rule33_reduction Laws.complex .complex .complex .complex

theorem rule33_listRule21_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I)
    (S : ScaleLaws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule33_listRule21.conditions rule33_listRule21.body
        rule33_listRule21.result rule33_listRule21.integrals := by
  refine L.reduction_near (derivative% rule33_listRule21) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule33_listRule21, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n, env "d" = d, env "e" = e at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Hg1, Hg2, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H6, H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hp2 := L.shift (v := a + b * I.fn .arcsin (c * x)) (e := n + 1) (r := P.pow (a + b
      * I.fn .arcsin (c * x)) n * (a + b * I.fn .arcsin (c * x))) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz1 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g
      * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜) + -1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz1)
  have hp4 := L.shift (v := a + b * I.fn .arcsin (c * x)) (e := n + 1 + -1) (r := P.pow (a + b
      * I.fn .arcsin (c * x)) n) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜) + -1 * 1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn1 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : b * c * I.root d 2 * (n + 1) ≠ 0 := by
    rw [show b * c * I.root d 2 * (n + 1) = b * c * I.root d 2 * (n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) ((L.root_ne (L.root_of_pos _ Hg2).1
        ((L.root_of_pos _ Hg2).2)))) (hn1)
  have hn3 : 1 - (c * x) ^ 2 ≠ 0 := arcsin_affine ic (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arcsin) (by ring)) hv.1.2.1) H4 (by ring)
  refine ⟨⟨hp5.1, H7, hp2.1⟩, ⟨⟨⟨⟨hp1.1, H7, hp2.1⟩, (L.root_of_pos _ Hg2).1, hn2⟩,
      (L.root_of_pos _ Hg2).1, hn2⟩, ⟨fun _ => FnDeriv.arcsin ic H7 hn3 rfl,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  have hq2 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = I.root d 2 * I.root (1 + -(c
      * x) ^ 2) 2 := S.root_eq Hg2 ((Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H7))) (by ring)
  refine eq_of_relation ((P.pow (a + b * I.fn .arcsin (c * x)) n * (f + g
      * x) ^ k1) / (I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 * I.root (1 + -(c * x) ^ 2) 2
      * I.root d 2)) hq2 ?_
  have hn4 : c * x - 1 ≠ 0 := fun h => hn3 (by linear_combination (-(c * x) - 1) * h)
  have hn5 : c * x + 1 ≠ 0 := fun h => hn3 (by linear_combination (-(c * x) + 1) * h)
  have hn6 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn5)
  have hx1 : I.root (1 + -(c
      * x) ^ 2) 2 ≠ 0 := (L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H7)) hn6)
  have hx2 : I.root d 2 ≠ 0 := (L.root_ne (L.root_of_pos _ Hg2).1 ((L.root_of_pos _ Hg2).2))
  have hx3 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn7 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arcsin (c * x) = X1 at *
  generalize P.pow (a + b * X1) n = X2 at *
  generalize (f + g * x) ^ k1 = X3 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X4 at *
  generalize I.root (1 + -(c * x) ^ 2) 2 = X5 at *
  generalize I.root d 2 = X6 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule33_listRule21_fractional_real : rule33_listRule21.HoldsF .real :=
    rule33_listRule21_reduction Laws.real .real .real .real

theorem rule33_listRule21_fractional_complex : rule33_listRule21.HoldsF .complex :=
    rule33_listRule21_reduction Laws.complex .complex .complex .complex

theorem rule34_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (S : ScaleLaws I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule34.conditions rule34.body rule34.result rule34.integrals := by
  refine L.reduction_near (derivative% rule34) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule34, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n, env "d" = d, env "e" = e at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Hg1, Hg2, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H6, H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hp2 := L.shift (v := a + b * I.fn .arccos (c * x)) (e := n + 1) (r := P.pow (a + b
      * I.fn .arccos (c * x)) n * (a + b * I.fn .arccos (c * x))) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz1 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g
      * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜) + -1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz1)
  have hp4 := L.shift (v := a + b * I.fn .arccos (c * x)) (e := n + 1 + -1) (r := P.pow (a + b
      * I.fn .arccos (c * x)) n) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜) + -1 * 1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn1 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : b * c * I.root d 2 * (n + 1) ≠ 0 := by
    rw [show b * c * I.root d 2 * (n + 1) = b * c * I.root d 2 * (n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) ((L.root_ne (L.root_of_pos _ Hg2).1
        ((L.root_of_pos _ Hg2).2)))) (hn1)
  have hn3 : 1 - (c * x) ^ 2 ≠ 0 := arccos_affine ic (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccos) (by ring)) hv.1.2.1) H4 (by ring)
  refine ⟨⟨hp5.1, H7, hp2.1⟩, ⟨⟨⟨⟨hp1.1, H7, hp2.1⟩, (L.root_of_pos _ Hg2).1, hn2⟩,
      (L.root_of_pos _ Hg2).1, hn2⟩, ⟨fun _ => FnDeriv.arccos ic H7 hn3 rfl,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  have hq2 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = I.root d 2 * I.root (1 + -(c
      * x) ^ 2) 2 := S.root_eq Hg2 ((Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ ((ic.arccos_iff _).1 H7)))) (by ring)
  refine eq_of_relation ((P.pow (a + b * I.fn .arccos (c * x)) n * (f + g
      * x) ^ k1) / (I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 * I.root (1 + -(c * x) ^ 2) 2
      * I.root d 2)) hq2 ?_
  have hn4 : c * x - 1 ≠ 0 := fun h => hn3 (by linear_combination (-(c * x) - 1) * h)
  have hn5 : c * x + 1 ≠ 0 := fun h => hn3 (by linear_combination (-(c * x) + 1) * h)
  have hn6 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn5)
  have hx1 : I.root (1 + -(c
      * x) ^ 2) 2 ≠ 0 := (L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ ((ic.arccos_iff _).1 H7))) hn6)
  have hx2 : I.root d 2 ≠ 0 := (L.root_ne (L.root_of_pos _ Hg2).1 ((L.root_of_pos _ Hg2).2))
  have hx3 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn7 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arccos (c * x) = X1 at *
  generalize P.pow (a + b * X1) n = X2 at *
  generalize (f + g * x) ^ k1 = X3 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X4 at *
  generalize I.root (1 + -(c * x) ^ 2) 2 = X5 at *
  generalize I.root d 2 = X6 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule34_fractional_real : rule34.HoldsF .real := rule34_reduction Laws.real .real .real .real

theorem rule34_fractional_complex : rule34.HoldsF .complex :=
    rule34_reduction Laws.complex .complex .complex .complex

theorem rule41_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (S : ScaleLaws I P)
    (lc : LogCalc I) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule41.conditions rule41.body rule41.result rule41.integrals := by
  refine L.reduction_near (derivative% rule41) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule41, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF hN ⊢
  generalize env "h" = h₀, env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b,
      env "c" = c, env "n" = n, env "d" = d, env "e" = e at *
  obtain ⟨hq1, Hg1, ⟨k1, rfl⟩, Hg2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨⟨H7, H8⟩, H9, H10⟩, H11, H12⟩ := hF
  have hn1 : a + I.fn .arcsin (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp1 := L.int_pow (v := a + b * I.fn .arcsin (c
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arcsin (c * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * I.fn .arcsin (c * x) = (a + I.fn .arcsin (c * x) * b) by ring, ])
  have hz1 : (a + I.fn .arcsin (c * x) * b) ^ (k1 + 1) = (a + I.fn .arcsin (c * x) * b) ^ k1
      * (a + I.fn .arcsin (c * x)
      * b) := zpow_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.int_pow (v := a + b * I.fn .arcsin (c
      * x)) (e := (k1 : 𝕜) + 1) (r := (a + I.fn .arcsin (c * x) * b) ^ k1 * (a + I.fn .arcsin (c
      * x) * b)) (k1 + 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arcsin (c * x) = (a + I.fn .arcsin (c * x) * b) by ring, hz1])
  have hp3 := L.shift (v := f + g * x) (e := m + -1) (r := P.pow (f + g * x) m * (f + g
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := a + b * I.fn .arcsin (c
      * x)) (e := (k1 : 𝕜) + 1 + -1) (r := (a + I.fn .arcsin (c * x)
      * b) ^ k1) k1 ((L.pow.ne_zero _ _ H10))
      (by ring) (by
      rw [show a + b * I.fn .arcsin (c * x) = (a + I.fn .arcsin (c * x) * b) by ring, ])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg2 Hg2
      (by push_cast; linear_combination h)
  have hn3 : b * c * I.root d 2 * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * c * I.root d 2 * ((k1 : 𝕜) + 1) = b * c * I.root d 2 * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H5)) ((L.root_ne (L.root_of_pos _ Hg1).1
        ((L.root_of_pos _ Hg1).2)))) (hn2)
  have hn4 : 1 - (c * x) ^ 2 ≠ 0 := arcsin_affine ic (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arcsin) (by ring)) hv.1.2.1) H5 (by ring)
  refine ⟨⟨⟨H9, hp2.1⟩, (L.pow.ne_zero _ _ H7)⟩, ⟨⟨⟨⟨⟨H7, H8⟩, H9, hp2.1⟩, (L.root_of_pos _ Hg1).1,
      hn3⟩, (L.root_of_pos _ Hg1).1, hn3⟩, ⟨⟨fun _ => FnDeriv.ln lc H8 rfl,
      fun _ => FnDeriv.arcsin ic H9 hn4 rfl⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, ?_⟩
  have hq2 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = I.root d 2 * I.root (1 + -(c
      * x) ^ 2) 2 := S.root_eq Hg1 ((Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H9))) (by ring)
  refine eq_of_relation (((a + I.fn .arcsin (c * x) * b) ^ k1 * I.ln (h₀ * P.pow (f + g
      * x) m)) / (I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 * I.root (1 + -(c * x) ^ 2) 2
      * I.root d 2)) hq2 ?_
  have hx1 : P.pow (f + g * x) m ≠ 0 := (L.pow_ne H7)
  have hn5 : c * x - 1 ≠ 0 := fun h => hn4 (by linear_combination (-(c * x) - 1) * h)
  have hn6 : c * x + 1 ≠ 0 := fun h => hn4 (by linear_combination (-(c * x) + 1) * h)
  have hn7 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hx2 : I.root (1 + -(c
      * x) ^ 2) 2 ≠ 0 := (L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H9)) hn7)
  have hx3 : I.root d 2 ≠ 0 := (L.root_ne (L.root_of_pos _ Hg1).1 ((L.root_of_pos _ Hg1).2))
  have hx4 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn8 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.fn .arcsin (c * x) = X1 at *
  generalize P.pow (f + g * x) m = X2 at *
  generalize (a + X1 * b) ^ k1 = X3 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X4 at *
  generalize I.ln (h₀ * X2) = X5 at *
  generalize I.root (1 + -(c * x) ^ 2) 2 = X6 at *
  generalize I.root d 2 = X7 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : (k1 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule41_v2fractional_real : CRule.HoldsFX rule41.heads rule41 .real :=
  ⟨by simp [Supported, rule41.heads], fun E _ =>
    rule41_reduction (Laws.realWith E) (OrderLaws.realWith E) (ScaleLaws.realWith E)
      (LogCalc.realWith E) (invCalc_realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule41_v2fractional_complex : CRule.HoldsFX rule41.heads rule41 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule41.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule41_reduction (Laws.offLog E) (OrderLaws.offLog E) (ScaleLaws.offLog E) (LogCalc.offLog E)
        (invCalc_offLog E)

theorem rule41_listRule29_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I)
    (S : ScaleLaws I P) (lc : LogCalc I) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule41_listRule29.conditions rule41_listRule29.body
        rule41_listRule29.result rule41_listRule29.integrals := by
  refine L.reduction_near (derivative% rule41_listRule29) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule41_listRule29, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF hN ⊢
  generalize env "h" = h₀, env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b,
      env "c" = c, env "n" = n, env "d" = d, env "e" = e at *
  obtain ⟨hq1, Hg1, ⟨k1, rfl⟩, Hg2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨⟨H7, H8⟩, H9, H10⟩, H11, H12⟩ := hF
  have hn1 : a + I.fn .arcsin (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp1 := L.int_pow (v := a + b * I.fn .arcsin (c
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arcsin (c * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * I.fn .arcsin (c * x) = (a + I.fn .arcsin (c * x) * b) by ring, ])
  have hz1 : (a + I.fn .arcsin (c * x) * b) ^ (k1 + 1) = (a + I.fn .arcsin (c * x) * b) ^ k1
      * (a + I.fn .arcsin (c * x)
      * b) := zpow_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.int_pow (v := a + b * I.fn .arcsin (c
      * x)) (e := (k1 : 𝕜) + 1) (r := (a + I.fn .arcsin (c * x) * b) ^ k1 * (a + I.fn .arcsin (c
      * x) * b)) (k1 + 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arcsin (c * x) = (a + I.fn .arcsin (c * x) * b) by ring, hz1])
  have hp3 := L.shift (v := f + g * x) (e := m + -1) (r := P.pow (f + g * x) m * (f + g
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := a + b * I.fn .arcsin (c
      * x)) (e := (k1 : 𝕜) + 1 + -1) (r := (a + I.fn .arcsin (c * x)
      * b) ^ k1) k1 ((L.pow.ne_zero _ _ H10))
      (by ring) (by
      rw [show a + b * I.fn .arcsin (c * x) = (a + I.fn .arcsin (c * x) * b) by ring, ])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg2 Hg2
      (by push_cast; linear_combination h)
  have hn3 : b * c * I.root d 2 * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * c * I.root d 2 * ((k1 : 𝕜) + 1) = b * c * I.root d 2 * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H5)) ((L.root_ne (L.root_of_pos _ Hg1).1
        ((L.root_of_pos _ Hg1).2)))) (hn2)
  have hn4 : 1 - (c * x) ^ 2 ≠ 0 := arcsin_affine ic (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arcsin) (by ring)) hv.1.2.1) H5 (by ring)
  refine ⟨⟨⟨H9, hp2.1⟩, (L.pow.ne_zero _ _ H7)⟩, ⟨⟨⟨⟨⟨H7, H8⟩, H9, hp2.1⟩, (L.root_of_pos _ Hg1).1,
      hn3⟩, (L.root_of_pos _ Hg1).1, hn3⟩, ⟨⟨fun _ => FnDeriv.ln lc H8 rfl,
      fun _ => FnDeriv.arcsin ic H9 hn4 rfl⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, ?_⟩
  have hq2 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = I.root d 2 * I.root (1 + -(c
      * x) ^ 2) 2 := S.root_eq Hg1 ((Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H9))) (by ring)
  refine eq_of_relation (((a + I.fn .arcsin (c * x) * b) ^ k1 * I.ln (h₀ * P.pow (f + g
      * x) m)) / (I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 * I.root (1 + -(c * x) ^ 2) 2
      * I.root d 2)) hq2 ?_
  have hx1 : P.pow (f + g * x) m ≠ 0 := (L.pow_ne H7)
  have hn5 : c * x - 1 ≠ 0 := fun h => hn4 (by linear_combination (-(c * x) - 1) * h)
  have hn6 : c * x + 1 ≠ 0 := fun h => hn4 (by linear_combination (-(c * x) + 1) * h)
  have hn7 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hx2 : I.root (1 + -(c
      * x) ^ 2) 2 ≠ 0 := (L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H9)) hn7)
  have hx3 : I.root d 2 ≠ 0 := (L.root_ne (L.root_of_pos _ Hg1).1 ((L.root_of_pos _ Hg1).2))
  have hx4 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn8 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.fn .arcsin (c * x) = X1 at *
  generalize P.pow (f + g * x) m = X2 at *
  generalize (a + X1 * b) ^ k1 = X3 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X4 at *
  generalize I.ln (h₀ * X2) = X5 at *
  generalize I.root (1 + -(c * x) ^ 2) 2 = X6 at *
  generalize I.root d 2 = X7 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : (k1 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule41_listRule29_v2fractional_real :
    CRule.HoldsFX rule41_listRule29.heads rule41_listRule29 .real :=
  ⟨by simp [Supported, rule41_listRule29.heads], fun E _ =>
    rule41_listRule29_reduction (Laws.realWith E) (OrderLaws.realWith E) (ScaleLaws.realWith E)
      (LogCalc.realWith E) (invCalc_realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule41_listRule29_v2fractional_complex :
    CRule.HoldsFX rule41_listRule29.heads rule41_listRule29 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule41_listRule29.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule41_listRule29_reduction (Laws.offLog E) (OrderLaws.offLog E) (ScaleLaws.offLog E)
        (LogCalc.offLog E) (invCalc_offLog E)

theorem rule42_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (S : ScaleLaws I P)
    (lc : LogCalc I) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule42.conditions rule42.body rule42.result rule42.integrals := by
  refine L.reduction_near (derivative% rule42) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule42, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF hN ⊢
  generalize env "h" = h₀, env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b,
      env "c" = c, env "n" = n, env "d" = d, env "e" = e at *
  obtain ⟨hq1, Hg1, ⟨k1, rfl⟩, Hg2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨⟨H7, H8⟩, H9, H10⟩, H11, H12⟩ := hF
  have hn1 : a + I.fn .arccos (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp1 := L.int_pow (v := a + b * I.fn .arccos (c
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arccos (c * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * I.fn .arccos (c * x) = (a + I.fn .arccos (c * x) * b) by ring, ])
  have hz1 : (a + I.fn .arccos (c * x) * b) ^ (k1 + 1) = (a + I.fn .arccos (c * x) * b) ^ k1
      * (a + I.fn .arccos (c * x)
      * b) := zpow_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.int_pow (v := a + b * I.fn .arccos (c
      * x)) (e := (k1 : 𝕜) + 1) (r := (a + I.fn .arccos (c * x) * b) ^ k1 * (a + I.fn .arccos (c
      * x) * b)) (k1 + 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arccos (c * x) = (a + I.fn .arccos (c * x) * b) by ring, hz1])
  have hp3 := L.shift (v := f + g * x) (e := m + -1) (r := P.pow (f + g * x) m * (f + g
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := a + b * I.fn .arccos (c
      * x)) (e := (k1 : 𝕜) + 1 + -1) (r := (a + I.fn .arccos (c * x)
      * b) ^ k1) k1 ((L.pow.ne_zero _ _ H10))
      (by ring) (by
      rw [show a + b * I.fn .arccos (c * x) = (a + I.fn .arccos (c * x) * b) by ring, ])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg2 Hg2
      (by push_cast; linear_combination h)
  have hn3 : b * c * I.root d 2 * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * c * I.root d 2 * ((k1 : 𝕜) + 1) = b * c * I.root d 2 * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H5)) ((L.root_ne (L.root_of_pos _ Hg1).1
        ((L.root_of_pos _ Hg1).2)))) (hn2)
  have hn4 : 1 - (c * x) ^ 2 ≠ 0 := arccos_affine ic (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccos) (by ring)) hv.1.2.1) H5 (by ring)
  refine ⟨⟨⟨H9, hp2.1⟩, (L.pow.ne_zero _ _ H7)⟩, ⟨⟨⟨⟨⟨H7, H8⟩, H9, hp2.1⟩, (L.root_of_pos _ Hg1).1,
      hn3⟩, (L.root_of_pos _ Hg1).1, hn3⟩, ⟨⟨fun _ => FnDeriv.ln lc H8 rfl,
      fun _ => FnDeriv.arccos ic H9 hn4 rfl⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, ?_⟩
  have hq2 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = I.root d 2 * I.root (1 + -(c
      * x) ^ 2) 2 := S.root_eq Hg1 ((Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ ((ic.arccos_iff _).1 H9)))) (by ring)
  refine eq_of_relation (((a + I.fn .arccos (c * x) * b) ^ k1 * I.ln (h₀ * P.pow (f + g
      * x) m)) / (I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 * I.root (1 + -(c * x) ^ 2) 2
      * I.root d 2)) hq2 ?_
  have hx1 : P.pow (f + g * x) m ≠ 0 := (L.pow_ne H7)
  have hn5 : c * x - 1 ≠ 0 := fun h => hn4 (by linear_combination (-(c * x) - 1) * h)
  have hn6 : c * x + 1 ≠ 0 := fun h => hn4 (by linear_combination (-(c * x) + 1) * h)
  have hn7 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hx2 : I.root (1 + -(c
      * x) ^ 2) 2 ≠ 0 := (L.root_ne (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ ((ic.arccos_iff _).1 H9))) hn7)
  have hx3 : I.root d 2 ≠ 0 := (L.root_ne (L.root_of_pos _ Hg1).1 ((L.root_of_pos _ Hg1).2))
  have hx4 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn8 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.fn .arccos (c * x) = X1 at *
  generalize P.pow (f + g * x) m = X2 at *
  generalize (a + X1 * b) ^ k1 = X3 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X4 at *
  generalize I.ln (h₀ * X2) = X5 at *
  generalize I.root (1 + -(c * x) ^ 2) 2 = X6 at *
  generalize I.root d 2 = X7 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : (k1 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule42_v2fractional_real : CRule.HoldsFX rule42.heads rule42 .real :=
  ⟨by simp [Supported, rule42.heads], fun E _ =>
    rule42_reduction (Laws.realWith E) (OrderLaws.realWith E) (ScaleLaws.realWith E)
      (LogCalc.realWith E) (invCalc_realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule42_v2fractional_complex : CRule.HoldsFX rule42.heads rule42 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule42.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ =>
      rule42_reduction (Laws.offLog E) (OrderLaws.offLog E) (ScaleLaws.offLog E) (LogCalc.offLog E)
        (invCalc_offLog E)

end

end OSR.Rubi.S5_1_5

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S5_1_5.rule35_fractional_real : OSR.Rubi.S5_1_5.rule35.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S5_1_5.rule35_nondegenerate) rfl []
    (by simp [OSR.Rubi.S5_1_5.rule35, OSR.Rubi.S5_1_5.rule35_nondegenerate]) (by simp)
    OSR.Rubi.S5_1_5.rule35_nondegenerate_fractional_real

theorem OSR.Rubi.S5_1_5.rule35_real : OSR.Rubi.S5_1_5.rule35.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S5_1_5.rule35_nondegenerate) rfl []
    (by simp [OSR.Rubi.S5_1_5.rule35, OSR.Rubi.S5_1_5.rule35_nondegenerate]) (by simp)
    OSR.Rubi.S5_1_5.rule35_nondegenerate_real

theorem OSR.Rubi.S5_1_5.rule36_fractional_real : OSR.Rubi.S5_1_5.rule36.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S5_1_5.rule36_nondegenerate) rfl []
    (by simp [OSR.Rubi.S5_1_5.rule36, OSR.Rubi.S5_1_5.rule36_nondegenerate]) (by simp)
    OSR.Rubi.S5_1_5.rule36_nondegenerate_fractional_real

theorem OSR.Rubi.S5_1_5.rule36_real : OSR.Rubi.S5_1_5.rule36.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S5_1_5.rule36_nondegenerate) rfl []
    (by simp [OSR.Rubi.S5_1_5.rule36, OSR.Rubi.S5_1_5.rule36_nondegenerate]) (by simp)
    OSR.Rubi.S5_1_5.rule36_nondegenerate_real
