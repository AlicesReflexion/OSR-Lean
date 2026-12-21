module

public import OSR.Calculus
public import OSR.Interp
public import OSR.Rubi.C1.S1_1_2_2.Stated
public import OSR.Rubi.C1.S1_1_2_3.Proofs1
public import OSR.Rubi.C1.S1_1_2_8.Stated
public import OSR.Rule
public import OSR.Toolkit.Lp55QuadraticRules
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

def lp55QuadraticWitnesses_Active (I : Interp K) (r : CRule) :=
  ∃ env : String → K, (∀ g∈r.conditions,g.Holds I env) ∧
    (∀ᶠ v in 𝓝 (1:K), Defined I (Function.update env "x" v) r.body) ∧
    eval I (Function.update env "x" 1) r.body ≠ 0

theorem fixedActive (I : Interp K) : lp55QuadraticWitnesses_Active I Rubi.S1_1_2_3.rule20_nondegenerate := by
  have two : I.toInt? (2:K)=some 2 := by simpa using I.toInt?_cast 2
  have one : I.toInt? (1:K)=some 1 := by simpa using I.toInt?_cast 1
  refine ⟨Rubi.S1_1_2_3.coeff 1 0 0,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_2_3.rule20_nondegenerate,lp55QuadraticRules_affine,Rubi.S1_1_2_3.coeff,Cond.Holds,Defined,eval]
  · filter_upwards with v
    projectNum [Rubi.S1_1_2_3.rule20_nondegenerate,lp55QuadraticRules_affine,Rubi.S1_1_2_3.coeff,Defined,eval,one,two]
  · projectNum [Rubi.S1_1_2_3.rule20_nondegenerate,lp55QuadraticRules_affine,Rubi.S1_1_2_3.coeff,eval,one,two]

theorem affineFixed_active_real : lp55QuadraticWitnesses_Active .real Rubi.S1_1_2_3.rule20_nondegenerate := fixedActive .real

theorem affineFixed_active_complex : lp55QuadraticWitnesses_Active .complex Rubi.S1_1_2_3.rule20_nondegenerate := fixedActive .complex

theorem lp55QuadraticWitnesses_iv (k : ℤ) : intValue? (k:ℝ)=some k := (intValue?_eq _ _).mpr rfl

theorem pair_active : lp55QuadraticWitnesses_Active .real pair := by
  have two : intValue? (2:ℝ)=some 2 := by simpa using lp55QuadraticWitnesses_iv 2
  have one : intValue? (1:ℝ)=some 1 := by simpa using lp55QuadraticWitnesses_iv 1
  refine ⟨Rubi.S1_1_2_3.coeff 0 0 0,?_,?_,?_⟩
  · projectNum [pair,Rubi.S1_1_2_3.coeff,Cond.Holds,Defined,eval,Interp.real]
  · filter_upwards with v
    projectNum [pair,Rubi.S1_1_2_3.coeff,Defined,eval,Interp.real,one,two]
  · projectNum [pair,Rubi.S1_1_2_3.coeff,eval,Interp.real,one,two]

theorem resonant_active : lp55QuadraticWitnesses_Active .real Rubi.S1_1_2_2.rule30 := by
  have two : intValue? (2:ℝ)=some 2 := by simpa using lp55QuadraticWitnesses_iv 2
  have one : intValue? (1:ℝ)=some 1 := by simpa using lp55QuadraticWitnesses_iv 1
  have neg : intValue? (-1:ℝ)=some (-1) := by simpa using lp55QuadraticWitnesses_iv (-1)
  have m : intValue? (-3:ℝ)=some (-3) := by simpa using lp55QuadraticWitnesses_iv (-3)
  refine ⟨Rubi.S1_1_2_3.coeff 1 0 (-3),?_,?_,?_⟩
  · projectNum [Rubi.S1_1_2_2.rule30,Rubi.S1_1_2_3.coeff,Cond.Holds,Defined,eval,Interp.real,neg]
  · filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℝ)≠0)] with v hv
    projectNum [Rubi.S1_1_2_2.rule30,Rubi.S1_1_2_3.coeff,Defined,eval,Interp.real,one,two,m,hv]
  · projectNum [Rubi.S1_1_2_2.rule30,Rubi.S1_1_2_3.coeff,eval,Interp.real,one,two,m]

theorem pole_active : lp55QuadraticWitnesses_Active .real Rubi.S1_1_2_8.rule21 := by
  have two : intValue? (2:ℝ)=some 2 := by simpa using lp55QuadraticWitnesses_iv 2
  have one : intValue? (1:ℝ)=some 1 := by simpa using lp55QuadraticWitnesses_iv 1
  have neg : intValue? (-1:ℝ)=some (-1) := by simpa using lp55QuadraticWitnesses_iv (-1)
  refine ⟨Rubi.S1_1_2_3.coeff 1 1 0,?_,?_,?_⟩
  · projectNum [Rubi.S1_1_2_8.rule21,Rubi.S1_1_2_3.coeff,Cond.Holds,Defined,eval,Interp.real,two]
  · filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℝ)≠0)] with v hv
    projectNum [Rubi.S1_1_2_8.rule21,Rubi.S1_1_2_3.coeff,Defined,eval,Interp.real,one,two,neg,hv]
  · projectNum [Rubi.S1_1_2_8.rule21,Rubi.S1_1_2_3.coeff,eval,Interp.real,one,two,neg]

end

end OSR.Toolkit
