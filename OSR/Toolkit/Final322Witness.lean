module

public import OSR.Handoff.Final322Mobius
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rubi.C3.S3_2_2.Proofs
public import OSR.Rule
public import OSR.Toolkit.FinalAlgWitness
public import OSR.Toolkit.Logarithmic
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem r3_real : ∃ env : String → ℝ, finalAlgWitness_Admits Interp.real Rubi.S3_2_2.rule3_nondegenerate env (-1) := by
  let env : String → ℝ := fun k => if k="c" ∨ k="h" then 2 else if k="q" then -3 else if k="n" ∨ k="p" then 0 else 1
  have im3 : intValue? (-3:ℝ)=some (-3) := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have iz : intValue? (0:ℝ)=some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have io : intValue? (1:ℝ)=some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · rnorm [Rubi.S3_2_2.rule3_nondegenerate,Cond.Holds,Defined,eval,Interp.real,env,im3,im,iz,io,i2]
  · have hb : ∀ᶠ v in 𝓝 ((-1):ℝ), 2+v≠0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : 2+((-1):ℝ)≠0)
    filter_upwards [hb] with v hq
    rnorm [Rubi.S3_2_2.rule3_nondegenerate,Defined,eval,Interp.real,env,im3,im,iz,io,i2,hq]

theorem r3_complex : ∃ env : String → ℂ, finalAlgWitness_Admits Interp.complex Rubi.S3_2_2.rule3_nondegenerate env 0 := by
  let env : String → ℂ := fun k => if k="c" ∨ k="h" then 2 else if k="e" then -1 else if k="m" ∨ k="q" ∨ k="A" then 0 else 1
  have im3 : intValue? (-3:ℂ)=some (-3) := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℂ)=some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have iz : intValue? (0:ℂ)=some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have io : intValue? (1:ℂ)=some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℂ)=some (2) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · rnorm [Rubi.S3_2_2.rule3_nondegenerate,Cond.Holds,Defined,eval,Interp.complex,env,im3,im,iz,io,i2]
  · have ha : ∀ᶠ v in 𝓝 (0:ℂ), 1+v≠0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : 1+(0:ℂ)≠0)
    have hb : ∀ᶠ v in 𝓝 (0:ℂ), 2+v≠0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : 2+(0:ℂ)≠0)
    filter_upwards [ha,hb] with v hp hq
    rnorm [Rubi.S3_2_2.rule3_nondegenerate,Defined,eval,Interp.complex,env,im3,im,iz,io,i2,hp,hq]

theorem r4_real : ∃ env : String → ℝ, finalAlgWitness_Admits Interp.real Rubi.S3_2_2.rule4_nondegenerate_proposal env 0 := by
  let env : String → ℝ := fun k => if k="c" ∨ k="h" then 2 else if k="mn" then -1 else if k="m" ∨ k="q" then 0 else 1
  have im3 : intValue? (-3:ℝ)=some (-3) := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have iz : intValue? (0:ℝ)=some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have io : intValue? (1:ℝ)=some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · rnorm [Rubi.S3_2_2.rule4_nondegenerate_proposal,rubi322r4Nondeg,Cond.Holds,Defined,eval,Interp.real,env,im3,im,iz,io,i2]
  · have ha : ∀ᶠ v in 𝓝 (0:ℝ), 0<1+v := (continuous_const.add continuous_id).continuousAt.eventually (lt_mem_nhds (by norm_num : 0<1+(0:ℝ)))
    have hb : ∀ᶠ v in 𝓝 (0:ℝ), 0<2+v := (continuous_const.add continuous_id).continuousAt.eventually (lt_mem_nhds (by norm_num : 0<2+(0:ℝ)))
    filter_upwards [ha,hb] with v hp hq
    have hn := hq.ne'
    have hpos := mul_pos hp (inv_pos.mpr hq)
    rnorm [Rubi.S3_2_2.rule4_nondegenerate_proposal,rubi322r4Nondeg,Defined,eval,Interp.real,env,im3,im,iz,io,i2,hp,hq,hpos,hn]

theorem r5_real : ∃ env : String → ℝ, finalAlgWitness_Admits Interp.real Rubi.S3_2_2.rule5_nondegenerate_proposal env (-1) := by
  let env : String → ℝ := fun k => if k="c" ∨ k="h" then 2 else if k="q" then -3 else if k="n" ∨ k="p" then 0 else 1
  have im3 : intValue? (-3:ℝ)=some (-3) := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have iz : intValue? (0:ℝ)=some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have io : intValue? (1:ℝ)=some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · rnorm [Rubi.S3_2_2.rule5_nondegenerate_proposal,rubi322r5Nondeg,Cond.Holds,Defined,eval,Interp.real,env,im3,im,iz,io,i2]
  · have hb : ∀ᶠ v in 𝓝 ((-1):ℝ), 2+v≠0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : 2+((-1):ℝ)≠0)
    filter_upwards [hb] with v hq
    rnorm [Rubi.S3_2_2.rule5_nondegenerate_proposal,rubi322r5Nondeg,Defined,eval,Interp.real,env,im3,im,iz,io,i2,hq]

theorem r5_complex : ∃ env : String → ℂ, finalAlgWitness_Admits Interp.complex Rubi.S3_2_2.rule5_nondegenerate_proposal env (-1) := by
  let env : String → ℂ := fun k => if k="c" ∨ k="h" then 2 else if k="q" then -3 else if k="n" ∨ k="p" then 0 else 1
  have im3 : intValue? (-3:ℂ)=some (-3) := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℂ)=some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have iz : intValue? (0:ℂ)=some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have io : intValue? (1:ℂ)=some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℂ)=some (2) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · rnorm [Rubi.S3_2_2.rule5_nondegenerate_proposal,rubi322r5Nondeg,Cond.Holds,Defined,eval,Interp.complex,env,im3,im,iz,io,i2]
  · have hb : ∀ᶠ v in 𝓝 ((-1):ℂ), 2+v≠0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : 2+((-1):ℂ)≠0)
    filter_upwards [hb] with v hq
    rnorm [Rubi.S3_2_2.rule5_nondegenerate_proposal,rubi322r5Nondeg,Defined,eval,Interp.complex,env,im3,im,iz,io,i2,hq]

end

end OSR.Toolkit
