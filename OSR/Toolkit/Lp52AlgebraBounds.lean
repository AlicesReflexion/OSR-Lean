module

public import OSR.Calculus
public import OSR.Interp
public import OSR.Rule
public import OSR.Toolkit.Lp52Algebra
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Syntax.Lp52AlgebraBounds

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem lp52AlgebraBounds_castN1 (I : Interp K) : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)

theorem lp52AlgebraBounds_cast0 (I : Interp K) : I.toInt? (0:K)=some (0:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)

theorem lp52AlgebraBounds_cast1 (I : Interp K) : I.toInt? (1:K)=some (1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)

theorem lp52AlgebraBounds_cast2 (I : Interp K) : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)

theorem lp52AlgebraBounds_cast4 (I : Interp K) : I.toInt? (4:K)=some (4:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)

theorem lp52AlgebraBounds_realInt (v:ℤ) : intValue? (v:ℝ)=some v := (intValue?_eq _ _).2 rfl

theorem lp52AlgebraBounds_realNeg : intValue? (-1:ℝ)=some (-1) := by simpa using lp52AlgebraBounds_realInt (-1)

theorem lp52AlgebraBounds_realZero : intValue? (0:ℝ)=some 0 := by simpa using lp52AlgebraBounds_realInt 0

theorem lp52AlgebraBounds_realOne : intValue? (1:ℝ)=some 1 := by simpa using lp52AlgebraBounds_realInt 1

theorem lp52AlgebraBounds_realTwo : intValue? (2:ℝ)=some 2 := by norm_cast;exact lp52AlgebraBounds_realInt 2

theorem lp52AlgebraBounds_realFour : intValue? (4:ℝ)=some 4 := by norm_cast;exact lp52AlgebraBounds_realInt 4

theorem lp52AlgebraBounds_cast3 (I : Interp K) : I.toInt? (3:K) = some 3 := (I.toInt?_eq _ _).2 (by norm_num)

theorem lp52AlgebraBounds_realThree : intValue? (3:ℝ)=some 3 := by norm_cast;exact lp52AlgebraBounds_realInt 3

def lp52AlgebraBounds_Active (I : Interp K) (r : CRule) : Prop := ∃ env : String → K,
    (∀ g∈r.conditions, g.Holds I env) ∧ (∀ᶠ z in 𝓝 (1:K), Defined I (Function.update env "x" z) r.body) ∧
    eval I (Function.update env "x" (1:K)) r.body≠0

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem splitInt (k : ℤ) : intValue? ((k:ℝ)+1/2)=none := by
  cases h : intValue? ((k:ℝ)+1/2) with
  | none => rfl
  | some v =>
    have hv := (intValue?_eq _ _).1 h
    have low : k<v := by exact_mod_cast (show (k:ℝ)<v by linarith)
    have high : v<k+1 := by exact_mod_cast (show (v:ℝ)<k+1 by linarith)
    omega

theorem lp52AlgebraBounds_threeHalves : intValue? (3/2:ℝ)=none := by
  convert splitInt 1 using 2; norm_num

theorem r1123c18_active [CharZero K] (I : Interp K) : lp52AlgebraBounds_Active I r1123c18 := by
  let sample : String → K := fun s => if s="d" then 5 else 1
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [r1123c18,Defined,eval,Cond.Holds,sample,lp52AlgebraBounds_cast1,lp52AlgebraBounds_cast2]
  · filter_upwards with z
    projectNum [r1123c18,Defined,eval,sample,lp52AlgebraBounds_cast1,lp52AlgebraBounds_cast2]
  · projectNum [r1123c18,eval,sample,lp52AlgebraBounds_cast1,lp52AlgebraBounds_cast2]

theorem r1123c18_real_active : lp52AlgebraBounds_Active Interp.real r1123c18 := r1123c18_active _

theorem r1123c18_complex_active : lp52AlgebraBounds_Active Interp.complex r1123c18 := r1123c18_active _

end

end OSR.Toolkit
