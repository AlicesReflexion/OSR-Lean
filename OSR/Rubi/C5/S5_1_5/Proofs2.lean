module

public import OSR.Toolkit.WeakerConditions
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
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.Statements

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
