module

public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.WeakerConditions
public import OSR.Rubi.C1.S1_2_2_4.Proofs6
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1_2_6.Proofs
public import OSR.Rubi.C1.S1_2.Lemmas
public import OSR.Rubi.C1.S1_2_2_3.Proofs5
public import OSR.Rubi.C1.S1_2_2_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrinomialProducts
public import OSR.Toolkit.DefinedCondition

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_2_4

section
open OSR OSR.Calculus

def rule90_nondegenerate : CRule := {rule90 with
  id := rule90.id ++ "_nondegenerate", conditions := [] ++ [.ne (.var "e") (.int 0)]}

def rule89_nondegenerate : CRule := {rule89 with
  id := rule89.id ++ "_nondegenerate", conditions := [.ne (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (0))] ++ [.ne (.var "e") (.int 0)]}

def rule96_nondegenerate : CRule := {rule96 with
  id := rule96.id ++ "_nondegenerate", conditions := [] ++ [.ne (.var "e") (.int 0)]}

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem r1224c90Nondeg_proof  (I : Interp K) : AntiderivRecHolds I "x" rule90_nondegenerate.conditions rule90_nondegenerate.body rule90_nondegenerate.result rule90_nondegenerate.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have guard : (env "e") ≠ 0 := by
    have H := guards (rule90_nondegenerate.conditions[0]) (by exact List.getElem_mem ..)
    simpa [rule90_nondegenerate,rule90,Cond.Holds,Defined,eval,i2] using H
  constructor
  · intro j mem
    simplifyExpr [rule90_nondegenerate,rule90,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> simplifyExpr [rule90_nondegenerate,rule90,Defined,eval,im,i2,i4] at h ⊢ <;> tauto
  · intro Φ slopes
    have h1 := slopes (rule90_nondegenerate.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rule90_nondegenerate.integrals[1]) (by exact List.getElem_mem ..)
    simplifyExpr [rule90_nondegenerate,rule90,Defined,eval,im,i2,i4] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [rule90_nondegenerate,rule90,Defined,eval,im,i2,i4,recEnv,guard]
    · have h := (h1.const_mul (((1:K)*((env "e")⁻¹)))).add (h2.const_mul (((-1):K)*((env "d")*((env "e")⁻¹))))
      have hs := source.self_of_nhds
      simplifyExpr [rule90_nondegenerate,rule90,Defined,eval,im,i2,i4] at hs
      convert h using 1
      · funext z
        simplifyExpr [rule90_nondegenerate,rule90,Defined,eval,im,i2,i4,recEnv]
      · simplifyExpr [rule90_nondegenerate,rule90,Defined,eval,im,i2,i4]
        obtain ⟨_,hb,hr⟩ := hs
        generalize eR : I.root (env "a" + env "c"*t^4) 2 = R at hr ⊢
        generalize eB : env "d" + env "e"*t^2 = B at hb ⊢
        field_simp [hb,hr,guard]
        subst B
        ring

theorem rule90_nondegenerate_real : rule90_nondegenerate.Holds .real := r1224c90Nondeg_proof _

theorem rule90_nondegenerate_complex : rule90_nondegenerate.Holds .complex := r1224c90Nondeg_proof _

theorem r1224c89Nondeg_proof  (I : Interp K) : AntiderivRecHolds I "x" rule89_nondegenerate.conditions rule89_nondegenerate.body rule89_nondegenerate.result rule89_nondegenerate.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have guard : (env "e") ≠ 0 := by
    have H := guards (rule89_nondegenerate.conditions[1]) (by exact List.getElem_mem ..)
    simpa [rule89_nondegenerate,rule89,Cond.Holds,Defined,eval,i2] using H
  constructor
  · intro j mem
    simplifyExpr [rule89_nondegenerate,rule89,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> simplifyExpr [rule89_nondegenerate,rule89,Defined,eval,im,i2,i4] at h ⊢ <;> tauto
  · intro Φ slopes
    have h1 := slopes (rule89_nondegenerate.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rule89_nondegenerate.integrals[1]) (by exact List.getElem_mem ..)
    simplifyExpr [rule89_nondegenerate,rule89,Defined,eval,im,i2,i4] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [rule89_nondegenerate,rule89,Defined,eval,im,i2,i4,recEnv,guard]
    · have h := (h1.const_mul (((1:K)*((env "e")⁻¹)))).add (h2.const_mul (((-1):K)*((env "d")*((env "e")⁻¹))))
      have hs := source.self_of_nhds
      simplifyExpr [rule89_nondegenerate,rule89,Defined,eval,im,i2,i4] at hs
      convert h using 1
      · funext z
        simplifyExpr [rule89_nondegenerate,rule89,Defined,eval,im,i2,i4,recEnv]
      · simplifyExpr [rule89_nondegenerate,rule89,Defined,eval,im,i2,i4]
        obtain ⟨_,hb,hr⟩ := hs
        generalize eR : I.root (env "a" + env "b"*t^2 + env "c"*t^4) 2 = R at hr ⊢
        generalize eB : env "d" + env "e"*t^2 = B at hb ⊢
        field_simp [hb,hr,guard]
        subst B
        ring

theorem rule89_nondegenerate_real : rule89_nondegenerate.Holds .real := r1224c89Nondeg_proof _

theorem rule89_nondegenerate_complex : rule89_nondegenerate.Holds .complex := r1224c89Nondeg_proof _

theorem r1224c96Nondeg_proof  (I : Interp K) : AntiderivRecHolds I "x" rule96_nondegenerate.conditions rule96_nondegenerate.body rule96_nondegenerate.result rule96_nondegenerate.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have guard : (env "e") ≠ 0 := by
    have H := guards (rule96_nondegenerate.conditions[0]) (by exact List.getElem_mem ..)
    simpa [rule96_nondegenerate,rule96,Cond.Holds,Defined,eval,i2] using H
  constructor
  · intro j mem
    simplifyExpr [rule96_nondegenerate,rule96,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> simplifyExpr [rule96_nondegenerate,rule96,Defined,eval,im,i2,i4] at h ⊢ <;> tauto
  · intro Φ slopes
    have h1 := slopes (rule96_nondegenerate.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rule96_nondegenerate.integrals[1]) (by exact List.getElem_mem ..)
    simplifyExpr [rule96_nondegenerate,rule96,Defined,eval,im,i2,i4] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [rule96_nondegenerate,rule96,Defined,eval,im,i2,i4,recEnv,guard]
    · have h := (h1.const_mul ((((env "d")^2)*(((env "e")^2)⁻¹)))).add (h2.const_mul (((-1):K)*((1:K)*(((env "e")^2)⁻¹))))
      have hs := source.self_of_nhds
      simplifyExpr [rule96_nondegenerate,rule96,Defined,eval,im,i2,i4] at hs
      convert h using 1
      · funext z
        simplifyExpr [rule96_nondegenerate,rule96,Defined,eval,im,i2,i4,recEnv]
      · simplifyExpr [rule96_nondegenerate,rule96,Defined,eval,im,i2,i4]
        obtain ⟨_,hb,hr⟩ := hs
        generalize eR : I.root (env "a" + env "c"*t^4) 2 = R at hr ⊢
        generalize eB : env "d" + env "e"*t^2 = B at hb ⊢
        field_simp [hb,hr,guard]
        subst B
        ring

theorem rule96_nondegenerate_real : rule96_nondegenerate.Holds .real := r1224c96Nondeg_proof _

theorem rule96_nondegenerate_complex : rule96_nondegenerate.Holds .complex := r1224c96Nondeg_proof _

end

section
open OSR OSR.Calculus

def rule95_nondegenerate : CRule := {rule95 with
  id := rule95.id ++ "_nondegenerate", conditions := [.ne (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (0))] ++ [.ne (.var "e") (.int 0)]}

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "esimp" simpArgs (location)? : tactic
macro_rules
  | `(tactic| esimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local syntax "projectGuard" simpArgs "from" term : tactic
macro_rules
  | `(tactic| projectGuard [$xs,*] from $h) => `(tactic| simpa [$xs,*] using $h)
variable {K : Type} [NontriviallyNormedField K]

theorem r1224c95Nondeg_proof (I : Interp K) : AntiderivRecHolds I "x" rule95_nondegenerate.conditions rule95_nondegenerate.body rule95_nondegenerate.result rule95_nondegenerate.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some (3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some (4:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have nz : env "e" ≠ 0 := by
    have tmp := guards (rule95_nondegenerate.conditions[1]) (by exact List.getElem_mem ..)
    projectGuard [rule95_nondegenerate,rule95,Cond.Holds,Defined,eval,i2,im] from tmp
  constructor
  · intro j mem
    esimp [rule95_nondegenerate,rule95,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> esimp [rule95_nondegenerate,rule95,Defined,eval,im,i2,i3,i4] at h ⊢
    all_goals tauto
  · intro Φ slopes
    have h1 := slopes (rule95_nondegenerate.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rule95_nondegenerate.integrals[1]) (by exact List.getElem_mem ..)
    esimp [rule95_nondegenerate,rule95,Defined,eval,im,i2,i3,i4] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [rule95_nondegenerate,rule95,Defined,eval,im,i2,i3,i4,recEnv,nz]
    · have h := (h1.const_mul ((((env "d")^2)*(((env "e")^2)⁻¹)))).add (h2.const_mul (((-1):K)*((1:K)*(((env "e")^2)⁻¹))))
      have hs := source.self_of_nhds
      esimp [rule95_nondegenerate,rule95,Defined,eval,im,i2,i3,i4] at hs
      convert h using 1
      · funext z
        esimp [rule95_nondegenerate,rule95,Defined,eval,im,i2,i3,i4,recEnv]
      · esimp [rule95_nondegenerate,rule95,Defined,eval,im,i2,i3,i4]
        obtain ⟨_,hb,hr⟩ := hs
        generalize eR : I.root (env "a"+env "b"*t^2+env "c"*t^4) 2 = R at hr ⊢
        generalize eB : env "d"+env "e"*t^2 = B at hb ⊢
        field_simp [hb,hr,nz]
        subst B
        ring

theorem rule95_nondegenerate_real : rule95_nondegenerate.Holds .real := r1224c95Nondeg_proof _

theorem rule95_nondegenerate_complex : rule95_nondegenerate.Holds .complex := r1224c95Nondeg_proof _

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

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
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_2_2_4_r69 with non-degeneracy conditions (numerically checked) -/
def rule99_nondegenerate : CRule where
  id := "integration.rubi_1_2_2_4_r69_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:69"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.int 2)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.var "m") (.int 2))) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app2 .add (.var "m") (.int 3)))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.var "m") (.int 3))) (.pow (.var "x") (.int 4))))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .gt (.int 0) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 12167
  description := "RUBI 1.2.2.4 #69"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:69" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#69"

/-- integration.rubi_1_2_2_4_r70 with non-degeneracy conditions (numerically checked) -/
def rule100_nondegenerate : CRule where
  id := "integration.rubi_1_2_2_4_r70_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:70"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app2 .add (.var "m") (.int 3))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.var "m") (.int 3))) (.pow (.var "x") (.int 4))))))]
  independent := ["a", "c", "d", "e", "m"]
  conditions := [.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .gt (.int 0) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 12110
  description := "RUBI 1.2.2.4 #70"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:70" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#70"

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
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_four
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_three
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero
attribute [local simp] _root_.OSR.Toolkit.intValue_real_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_three
attribute [local simp] _root_.OSR.Toolkit.intValue_real_four
attribute [local simp] _root_.OSR.Toolkit.intValue_real_five
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_eq
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two_add_neg_one _root_.OSR.Toolkit.intValue_real_four_add_neg_one

set_option maxHeartbeats 1800000 in
theorem rule99_nondegenerate_real : rule99_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule99_nondegenerate.conditions rule99_nondegenerate.body rule99_nondegenerate.result rule99_nondegenerate.integrals
  refine antiderivRec_open Calc.real _ (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (rule99_nondegenerate.integrals.head!.2) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have ht := hF.self_of_nhds
    simp [rule99_nondegenerate, Defined, eval, Interp.real, hm] at ht
  have hmcast : env "m" = (km : ℝ) := (intValue?_eq _ _).1 hm
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rule99_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc0
  have hc2 := hcs (.gt (.int 0) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))) (by simp [rule99_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, hmcast] at hc2
  have hc3 := hcs (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule99_nondegenerate])
  simp [Cond.Holds, Defined, eval, hmcast] at hc3
  have ht := hF.self_of_nhds
  simp [rule99_nondegenerate, Defined, eval, Interp.real, hmcast, intValue?_eq] at ht
  repeat' casesm* _ ∧ _
  have hQ : 0 < env "a" + env "b" * t^2 + env "c" * t^4 := by grind
  have hsQ := Real.sq_sqrt hQ.le
  have hsN := (Real.sqrt_pos.mpr hQ).ne'
  have hkm : km < 0 := by exact_mod_cast (show (km : ℝ) < 0 by linarith)
  have htN : t ≠ 0 := by grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [rule99_nondegenerate, Defined, eval, d, Ok, Calc.real, Interp.real, Expr.varList, hmcast, intValue?_eq]
  all_goals try solve | tauto | grind (splits := 4) (ematch := 0)
  rw [Toolkit.real_zpow_add_one_of (x := t) (m := km) (by assumption)]
  rw [zpow_add₀ htN km 2, zpow_ofNat]
  generalize (t) ^ km = P
  generalize Real.sqrt (env "a" + env "b" * t^2 + env "c" * t^4) = S at *
  field_simp (disch := first | positivity | assumption | grind (ematch := 0))
  grind (splits := 0)

set_option maxHeartbeats 1800000 in
theorem rule100_nondegenerate_real : rule100_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule100_nondegenerate.conditions rule100_nondegenerate.body rule100_nondegenerate.result rule100_nondegenerate.integrals
  refine antiderivRec_open Calc.real _ (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (rule100_nondegenerate.integrals.head!.2) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have ht := hF.self_of_nhds
    simp [rule100_nondegenerate, Defined, eval, Interp.real, hm] at ht
  have hmcast : env "m" = (km : ℝ) := (intValue?_eq _ _).1 hm
  have hc1 := hcs (.gt (.int 0) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))) (by simp [rule100_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, hmcast] at hc1
  have hc2 := hcs (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule100_nondegenerate])
  simp [Cond.Holds, Defined, eval, hmcast] at hc2
  have ht := hF.self_of_nhds
  simp [rule100_nondegenerate, Defined, eval, Interp.real, hmcast, intValue?_eq] at ht
  repeat' casesm* _ ∧ _
  have hQ : 0 < env "a" + env "c" * t^4 := by grind
  have hsQ := Real.sq_sqrt hQ.le
  have hsN := (Real.sqrt_pos.mpr hQ).ne'
  have hkm : km < 0 := by exact_mod_cast (show (km : ℝ) < 0 by linarith)
  have htN : t ≠ 0 := by grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [rule100_nondegenerate, Defined, eval, d, Ok, Calc.real, Interp.real, Expr.varList, hmcast, intValue?_eq]
  all_goals try solve | tauto | grind (splits := 4) (ematch := 0)
  rw [Toolkit.real_zpow_add_one_of (x := t) (m := km) (by assumption)]
  rw [zpow_add₀ htN km 2, zpow_ofNat]
  generalize (t) ^ km = P
  generalize Real.sqrt (env "a" + env "c" * t^4) = S at *
  field_simp (disch := first | positivity | assumption | grind (ematch := 0))
  grind (splits := 0)

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 1.2.2.4 #83 fails over `ℝ` at `a = 0`, `p = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule83_fractional_counterexample_real : ¬rule83.HoldsF .real := by
  show ¬rule83.HoldsF .real
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule83 h (by simp [rule83, List.lookup])
    (fun s => if s = "a" then 0 else if s = "p" then -2 else 1)
    (by real_defined [rule83])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule83, h0, h0.ne', pow_pos h0 2])
  real_defined [rule83] at hΦ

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

/-- 1.2.2.4 #81 fails over `ℝ` at `a = 0`, `m = 4`, `p = -2`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule81_fractional_counterexample_real : ¬rule81.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule81 h (by simp [rule81, List.lookup])
    (fun s => if s = "a" then 0 else if s = "m" then 4 else if s = "p" then -2 else 1)
    (by real_defined [rule81])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule81, h0, h0.ne', pow_pos h0 2])
  real_defined [rule81] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.4 #86: splitting into two integrals. -/
theorem r1224c86_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule86.conditions
      rule86.body rule86.result
      rule86.integrals := by
  intro env hcs t hF
  simp [rule86, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  have hk1 := hcs
  have hba2 := ic.root_sq _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hg1 : ¬e = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + c * x ^ 4) 2 = 0 ∨ P.powDefined (I.root (a + c * x ^ 4) 2)
    (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hba hbb h1 h2
  generalize I.root (a + c * t ^ 4) 2 = z1 at *
  generalize hz3 : d + e * t ^ 2 = z3 at *
  field_simp
  subst hz3
  grind

theorem rule86_fractional_real : rule86.HoldsF .real :=
  r1224c86_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rule86_fractional_complex : rule86.HoldsF .complex :=
  r1224c86_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

end

section
open OSR OSR.Calculus

/-- `r1224c78` with the condition `d ≠ 0`. -/
def rule78_nondegenerate : CRule :=
  { rule78 with
    id := rule78.id ++ "_nondegenerate"
    conditions := [.gt (.var "p") (.int 0),
    .gt (.int (-2)) (.var "m")] ++ [.ne (.var "d") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.4 #78: splitting into two integrals. -/
theorem r1224c78Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord2 : (∀ a, I.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
      ∀ a, I.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0) :
    AntiderivRecHoldsF I P "x" rule78_nondegenerate.conditions
      rule78_nondegenerate.body
        rule78_nondegenerate.result
      rule78_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule78_nondegenerate, rule78, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨ho1, hl1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord2.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 4) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 4) :=
    hba.mono fun x h => K.defined_of_eq (4) h (by push_cast; ring)
  have hg1 : ¬d ^ 2 = 0 := by grind
  have hg2 : ¬(f) ^ 4 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 4) (p + (-1)) = P.pow (a + c * t ^ 4) p / (a + c * t ^ 4) ^ 1 := by
    rw [K.pow_shift hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + 4) = P.pow (f * t) m * (f * t) ^ 4 :=
    K.pow_shift hba0 _ _ 4 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + c * t ^ 4) p = W2 at *
  generalize P.pow (f * t) (m + 4) = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + c * t ^ 4 = z2 at *
  generalize hz3 : d + e * t ^ 2 = z3 at *
  field_simp
  subst hz2 hz3
  grind

theorem rule78_nondegenerate_fractional_real : rule78_nondegenerate.HoldsF .real :=
  r1224c78Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real Toolkit.real_ne_of_two_lt_or_lt_neg_two

theorem rule78_nondegenerate_fractional_complex : rule78_nondegenerate.HoldsF .complex
  :=
  r1224c78Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex
    Toolkit.complex_ne_of_two_lt_or_lt_neg_two

end

section
open OSR OSR.Calculus

/-- `r1224c79` with the conditions `d ≠ 0` and `e ≠ 0`. -/
def rule79_nondegenerate : CRule :=
  { rule79 with
    id := rule79.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.var "p") (.int 0),
    .gt (.int 0) (.var "m")] ++ [.ne (.var "d") (.int 0), .ne (.var
      "e") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.4 #79: splitting into two integrals. -/
theorem r1224c79Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule79_nondegenerate.conditions
      rule79_nondegenerate.body
        rule79_nondegenerate.result
      rule79_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule79_nondegenerate, rule79, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, ho1, ho2, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have ho21n := oc.ne _ _ (oc.trans _ _ _ ho2 ho1)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hg1 : ¬f ^ 2 = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = P.pow (a + b * t ^ 2 + c * t ^ 4) p /
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 := by
    rw [K.pow_shift hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (f * t) (m + 2) = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hz3 : d + e * t ^ 2 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rule79_nondegenerate_fractional_real : rule79_nondegenerate.HoldsF .real :=
  r1224c79Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule79_nondegenerate_fractional_complex : rule79_nondegenerate.HoldsF .complex
  :=
  r1224c79Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `r1224c80` with the conditions `d ≠ 0` and `e ≠ 0`. -/
def rule80_nondegenerate : CRule :=
  { rule80 with
    id := rule80.id ++ "_nondegenerate"
    conditions := [.gt (.var "p") (.int 0),
    .gt (.int 0) (.var "m")] ++ [.ne (.var "d") (.int 0), .ne (.var
      "e") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.4 #80: splitting into two integrals. -/
theorem r1224c80Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule80_nondegenerate.conditions
      rule80_nondegenerate.body
        rule80_nondegenerate.result
      rule80_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule80_nondegenerate, rule80, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨ho1, ho2, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have ho21n := oc.ne _ _ (oc.trans _ _ _ ho2 ho1)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 4) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hg1 : ¬f ^ 2 = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 4) (p + (-1)) = P.pow (a + c * t ^ 4) p / (a + c * t ^ 4) ^ 1 := by
    rw [K.pow_shift hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + c * t ^ 4) p = W2 at *
  generalize P.pow (f * t) (m + 2) = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + c * t ^ 4 = z2 at *
  generalize hz3 : d + e * t ^ 2 = z3 at *
  field_simp
  subst hz2 hz3
  grind

theorem rule80_nondegenerate_fractional_real : rule80_nondegenerate.HoldsF .real :=
  r1224c80Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule80_nondegenerate_fractional_complex : rule80_nondegenerate.HoldsF .complex
  :=
  r1224c80Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `r1224c83` with the condition `c d^2 + a e^2 - b d e ≠ 0`. -/
def rule83_nondegenerate : CRule :=
  { Toolkit.r1224c83 with
    id := Toolkit.r1224c83.id ++ "_nondegenerate"
    conditions := Toolkit.r1224c83.conditions ++ [.ne (.app2 .add (.app2 .add (.app2
      .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul
      (.var "b") (.var "d")) (.var "e")))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))
      (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.4 #83: splitting into two integrals. -/
theorem r1224c83Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule83_nondegenerate.conditions
      rule83_nondegenerate.body
        rule83_nondegenerate.result
      rule83_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule83_nondegenerate, Toolkit.r1224c83, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, hl1, ho1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (f * t) (m + (-2)) = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hz3 : d + e * t ^ 2 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz2 hz3
  grind

theorem rule83_nondegenerate_fractional_real : rule83_nondegenerate.HoldsF .real :=
  r1224c83Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule83_nondegenerate_fractional_complex : rule83_nondegenerate.HoldsF .complex
  :=
  r1224c83Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `r1224c81` with the condition `c d^2 + a e^2 - b d e ≠ 0`. -/
def rule81_nondegenerate : CRule :=
  { rule81 with
    id := rule81.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 2)] ++ [.ne (.app2 .add (.app2 .add (.app2
      .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul
      (.var "b") (.var "d")) (.var "e")))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))
      (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.4 #81: splitting into two integrals. -/
theorem r1224c81Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0)
    (ord2 : (∀ a, I.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
      ∀ a, I.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0) :
    AntiderivRecHoldsF I P "x" rule81_nondegenerate.conditions
      rule81_nondegenerate.body
        rule81_nondegenerate.result
      rule81_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule81_nondegenerate, rule81, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, hl1, hl2, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 := ord2.2 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-4)) :=
    hba.mono fun x h => K.defined_of_eq (-4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + (-4)) = P.pow (f * t) m / (f * t) ^ 4 := by
    rw [K.pow_shift hba0 m (m + (-4)) 4 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (f * t) (m + (-4)) = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hz3 : d + e * t ^ 2 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz2 hz3
  grind

theorem rule81_nondegenerate_fractional_real : rule81_nondegenerate.HoldsF .real :=
  r1224c81Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one Toolkit.real_ne_of_two_lt_or_lt_neg_two

theorem rule81_nondegenerate_fractional_complex : rule81_nondegenerate.HoldsF .complex
  :=
  r1224c81Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one Toolkit.complex_ne_of_two_lt_or_lt_neg_two

end

section
open OSR OSR.Calculus

/-- `r1224c82` with the condition `c d^2 + a e^2 ≠ 0`. -/
def rule82_nondegenerate : CRule :=
  { rule82 with
    id := rule82.id ++ "_nondegenerate"
    conditions := [.gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 2)] ++ [.ne (.app2 .add (.app2 .mul (.var
      "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int
      0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.4 #82: splitting into two integrals. -/
theorem r1224c82Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0)
    (ord2 : (∀ a, I.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
      ∀ a, I.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0) :
    AntiderivRecHoldsF I P "x" rule82_nondegenerate.conditions
      rule82_nondegenerate.body
        rule82_nondegenerate.result
      rule82_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule82_nondegenerate, rule82, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hl1, hl2, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 := ord2.2 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-4)) :=
    hba.mono fun x h => K.defined_of_eq (-4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 4) (p + 1) = P.pow (a + c * t ^ 4) p * (a + c * t ^ 4) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + (-4)) = P.pow (f * t) m / (f * t) ^ 4 := by
    rw [K.pow_shift hba0 m (m + (-4)) 4 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (f * t) (m + (-4)) = W2 at *
  generalize P.pow (a + c * t ^ 4) p = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + c * t ^ 4 = z2 at *
  generalize hz3 : d + e * t ^ 2 = z3 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rule82_nondegenerate_fractional_real : rule82_nondegenerate.HoldsF .real :=
  r1224c82Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one Toolkit.real_ne_of_two_lt_or_lt_neg_two

theorem rule82_nondegenerate_fractional_complex : rule82_nondegenerate.HoldsF .complex
  :=
  r1224c82Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one Toolkit.complex_ne_of_two_lt_or_lt_neg_two

end

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem rule88_linear {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule88.conditions rule88.body rule88.result rule88.integrals := by
  refine L.linear_defined (by decide) fun env hc hv x hF => ?_
  simp only [rule88, Conds, CondVal, Values, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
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

theorem rule88_v2fractional_real : CRule.HoldsFX rule88.heads rule88 .real :=
  ⟨by simp [Supported, rule88.heads], fun E _ =>
    rule88_linear (Laws.realWith E)⟩

theorem rule88_v2fractional_complex : CRule.HoldsFX rule88.heads rule88 .complex :=
  ⟨by simp [Supported, rule88.heads], fun E _ =>
    rule88_linear (Laws.complexWith E)⟩

theorem rule87_linear {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule87.conditions rule87.body rule87.result rule87.integrals := by
  refine L.linear_defined (by decide) fun env hc hv x hF => ?_
  simp only [rule87, Conds, CondVal, Values, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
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

theorem rule87_v2fractional_real : CRule.HoldsFX rule87.heads rule87 .real :=
  ⟨by simp [Supported, rule87.heads], fun E _ =>
    rule87_linear (Laws.realWith E)⟩

theorem rule87_v2fractional_complex : CRule.HoldsFX rule87.heads rule87 .complex :=
  ⟨by simp [Supported, rule87.heads], fun E _ =>
    rule87_linear (Laws.complexWith E)⟩

theorem rule92_linear {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule92.conditions rule92.body rule92.result rule92.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule92, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨⟨⟨ha, h1⟩, h⟩, -, hr⟩ := hc
  obtain ⟨hW, hF⟩ := hF
  have e1 := L.root_sq _ h1
  obtain ⟨hD, hW0⟩ := mul_ne_zero_iff.1 hF
  clear hF
  generalize I.root (a + c * x ^ 4) 2 = W at *
  generalize I.root (c * a⁻¹) 2 = r at *
  have hc1 : c = a * r ^ 2 := by rw [e1]; field_simp
  have he : e = 2 * r * d := by
    have h2 : a * r * (e - 2 * r * d) = 0 := by linear_combination -h + 2 * d * hc1
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (mul_ne_zero ha hr))
  subst he
  have hd : d ≠ 0 := fun h0 => hD (by rw [h0]; ring)
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have k0 : 2 * r * d ≠ 0 := mul_ne_zero (mul_ne_zero h2 hr) hd
  have ed : 2 * r * d + -1 * d * r = r * d := by ring
  refine ⟨⟨⟨⟨ha, h1⟩, hW, hW0⟩, ⟨ha, h1⟩, hW, mul_ne_zero hD hW0⟩,
    ⟨⟨⟨ha, h1⟩, mul_ne_zero k0 hr⟩, ⟨ha, h1⟩, ?_⟩, ?_⟩
  · rw [ed]; exact mul_ne_zero k0 (mul_ne_zero hr hd)
  have ex : d + 2 * r * d * x ^ 2 = d * (1 + 2 * r * x ^ 2) := by ring
  have hx : 1 + 2 * r * x ^ 2 ≠ 0 := right_ne_zero_of_mul (ex ▸ hD)
  rw [ed, ex]
  field_simp
  ring

theorem rule92_fractional_real : rule92.HoldsF .real := rule92_linear Laws.real

theorem rule92_fractional_complex : rule92.HoldsF .complex := rule92_linear Laws.complex

theorem rule91_linear {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule91.conditions rule91.body rule91.result rule91.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule91, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨⟨ha, h1⟩, h⟩, -, hr⟩ := hc
  obtain ⟨hW, hF⟩ := hF
  have e1 := L.root_sq _ h1
  obtain ⟨hD, hW0⟩ := mul_ne_zero_iff.1 hF
  clear hF
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = W at *
  generalize I.root (c * a⁻¹) 2 = r at *
  have hc1 : c = a * r ^ 2 := by rw [e1]; field_simp
  have he : e = 2 * r * d := by
    have h2 : a * r * (e - 2 * r * d) = 0 := by linear_combination -h + 2 * d * hc1
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (mul_ne_zero ha hr))
  subst he
  have hd : d ≠ 0 := fun h0 => hD (by rw [h0]; ring)
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have k0 : 2 * r * d ≠ 0 := mul_ne_zero (mul_ne_zero h2 hr) hd
  have ed : 2 * r * d + -1 * d * r = r * d := by ring
  refine ⟨⟨⟨⟨ha, h1⟩, hW, hW0⟩, ⟨ha, h1⟩, hW, mul_ne_zero hD hW0⟩,
    ⟨⟨⟨ha, h1⟩, mul_ne_zero k0 hr⟩, ⟨ha, h1⟩, ?_⟩, ?_⟩
  · rw [ed]; exact mul_ne_zero k0 (mul_ne_zero hr hd)
  have ex : d + 2 * r * d * x ^ 2 = d * (1 + 2 * r * x ^ 2) := by ring
  have hx : 1 + 2 * r * x ^ 2 ≠ 0 := right_ne_zero_of_mul (ex ▸ hD)
  rw [ed, ex]
  field_simp
  ring

theorem rule91_fractional_real : rule91.HoldsF .real := rule91_linear Laws.real

theorem rule91_fractional_complex : rule91.HoldsF .complex := rule91_linear Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule97_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule97.conditions rule97.body rule97.result rule97.integrals := by
  refine L.reduction (derivative% rule97) rfl (by decide) fun env hc x hF => ?_
  simp only [rule97, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, ⟨k1, hi1⟩, Ho1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = 2 * (k1 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨H8, H9, H10⟩ := hF
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H8)
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (2 * k1 - 5) = (x ^ k1) ^ 2
      * (x ^ 5)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 2 (-5) (by ring)
          (by simp only [zpow_neg, zpow_ofNat])
  have hp2 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜) + -1 * 5) (r := (x ^ k1) ^ 2 * (x ^ 5)⁻¹) (2
      * k1 - 5) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (2 * k1 - 6) = (x ^ k1) ^ 2
      * (x ^ 6)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 2 (-6) (by ring)
          (by simp only [zpow_neg, zpow_ofNat])
  have hp3 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜) + -1 * 5 + -1) (r := (x ^ k1) ^ 2
      * (x ^ 6)⁻¹) (2 * k1 - 6) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz3)
  have hp4 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜) + -1 * 6) (r := (x ^ k1) ^ 2 * (x ^ 6)⁻¹) (2
      * k1 - 6) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : 2 * (k1 : 𝕜) - 3 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 1 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn2 : c * e * (2 * (k1 : 𝕜) + -1 * 3) ≠ 0 := by
    rw [show c * e * (2 * (k1 : 𝕜) + -1 * 3) = c * e * (2 * (k1 : 𝕜) - 3) by ring]
    exact mul_ne_zero (mul_ne_zero (H7) (H4)) (hn1)
  have hn3 : I.root (a + b * x ^ 2 + c
      * x ^ 4) 2 ≠ 0 := fun h => H10 (by linear_combination (d + e * x ^ 2) * h)
  have hn4 := L.of_root_ne H9 hn3
  have hn5 : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := fun h => hn4 (by linear_combination h)
  refine ⟨⟨hp4.1, H9, H10⟩, ⟨⟨⟨⟨hp2.1, H9⟩, hn2⟩, hn2⟩, fun _ => hn5⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn6 : 2 * (k1 : 𝕜) + -1 * 3 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn7 : d + e * x ^ 2 ≠ 0 := fun h => H10
      (by linear_combination I.root (a + b * x ^ 2 + c * x ^ 4) 2 * h)
  have hn8 : d + e * x ^ 2 ≠ 0 := fun h => hn7 (by linear_combination h)
  have hs1 := L.root_sq _ H9
  generalize x ^ k1 = X1 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X2 at *
  obtain rfl : a = -(b * x ^ 2) - c * x ^ 4 + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(b * x ^ 2) - c * x ^ 4 + X2 ^ 2) + b * x ^ 2 + c * x ^ 4 = D1 at *
  generalize eD2 : 2 * (k1 : 𝕜) + -1 * 3 = D2 at *
  generalize eD3 : d + e * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule97_fractional_real : rule97.HoldsF .real := rule97_reduction Laws.real .real

theorem rule97_fractional_complex : rule97.HoldsF .complex := rule97_reduction Laws.complex .complex

theorem rule98_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule98.conditions rule98.body rule98.result rule98.integrals := by
  refine L.reduction (derivative% rule98) rfl (by decide) fun env hc x hF => ?_
  simp only [rule98, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨⟨k1, hi1⟩, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : m = 2 * (k1 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨H6, H7, H8⟩ := hF
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow.ne_zero _ _ H6) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H6)
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (2 * k1 - 5) = (x ^ k1) ^ 2
      * (x ^ 5)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H6) 2 (-5) (by ring)
          (by simp only [zpow_neg, zpow_ofNat])
  have hp2 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜) + -1 * 5) (r := (x ^ k1) ^ 2 * (x ^ 5)⁻¹) (2
      * k1 - 5) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (2 * k1 - 6) = (x ^ k1) ^ 2
      * (x ^ 6)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H6) 2 (-6) (by ring)
          (by simp only [zpow_neg, zpow_ofNat])
  have hp3 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜) + -1 * 5 + -1) (r := (x ^ k1) ^ 2
      * (x ^ 6)⁻¹) (2 * k1 - 6) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz3)
  have hp4 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜) + -1 * 6) (r := (x ^ k1) ^ 2 * (x ^ 6)⁻¹) (2
      * k1 - 6) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : 2 * (k1 : 𝕜) - 3 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 1 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn2 : c * e * (2 * (k1 : 𝕜) + -1 * 3) ≠ 0 := by
    rw [show c * e * (2 * (k1 : 𝕜) + -1 * 3) = c * e * (2 * (k1 : 𝕜) - 3) by ring]
    exact mul_ne_zero (mul_ne_zero (H5) (H3)) (hn1)
  have hn3 : I.root (a + c * x ^ 4) 2 ≠ 0 := fun h => H8 (by linear_combination (d + e * x ^ 2) * h)
  have hn4 := L.of_root_ne H7 hn3
  have hn5 : a + c * x ^ 4 ≠ 0 := fun h => hn4 (by linear_combination h)
  refine ⟨⟨hp4.1, H7, H8⟩, ⟨⟨⟨⟨hp2.1, H7⟩, hn2⟩, hn2⟩, fun _ => hn5⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn6 : 2 * (k1 : 𝕜) + -1 * 3 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn7 : d + e * x ^ 2 ≠ 0 := fun h => H8 (by linear_combination I.root (a + c * x ^ 4) 2 * h)
  have hn8 : d + e * x ^ 2 ≠ 0 := fun h => hn7 (by linear_combination h)
  have hs1 := L.root_sq _ H7
  generalize x ^ k1 = X1 at *
  generalize I.root (a + c * x ^ 4) 2 = X2 at *
  obtain rfl : a = -(c * x ^ 4) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(c * x ^ 4) + X2 ^ 2) + c * x ^ 4 = D1 at *
  generalize eD2 : 2 * (k1 : 𝕜) + -1 * 3 = D2 at *
  generalize eD3 : d + e * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule98_fractional_real : rule98.HoldsF .real := rule98_reduction Laws.real .real

theorem rule98_fractional_complex : rule98.HoldsF .complex := rule98_reduction Laws.complex .complex

end

end OSR.Rubi.S1_2_2_4

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_2_2_4.rule78_complex : OSR.Rubi.S1_2_2_4.rule78.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_2_4.listRule56_nondegenerate) rfl [(.ne (.pow (.var "d") (.int 2)) (.int 0)), (.ne (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 4))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_2_4.rule78, OSR.Rubi.S1_2_2_4.listRule56_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule78])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule78])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_2_4.listRule56_nondegenerate_complex

theorem OSR.Rubi.S1_2_2_4.rule78_fractional_complex : OSR.Rubi.S1_2_2_4.rule78.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_4.rule78_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_4.rule78, OSR.Rubi.S1_2_2_4.rule78_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_4.rule78_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_2_4.rule78_fractional_real : OSR.Rubi.S1_2_2_4.rule78.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_4.rule78_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_4.rule78, OSR.Rubi.S1_2_2_4.rule78_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_4.rule78_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_2_4.rule78_real : OSR.Rubi.S1_2_2_4.rule78.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_2_4.listRule56_nondegenerate) rfl [(.ne (.pow (.var "d") (.int 2)) (.int 0)), (.ne (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 4))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_2_4.rule78, OSR.Rubi.S1_2_2_4.listRule56_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule78])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule78])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_2_4.listRule56_nondegenerate_real

theorem OSR.Rubi.S1_2_2_4.rule79_fractional_complex : OSR.Rubi.S1_2_2_4.rule79.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_4.rule79_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_4.rule79, OSR.Rubi.S1_2_2_4.rule79_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_4.rule79_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_2_4.rule79_fractional_real : OSR.Rubi.S1_2_2_4.rule79.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_4.rule79_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_4.rule79, OSR.Rubi.S1_2_2_4.rule79_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_4.rule79_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_2_4.rule80_fractional_complex : OSR.Rubi.S1_2_2_4.rule80.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_4.rule80_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_4.rule80, OSR.Rubi.S1_2_2_4.rule80_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_4.rule80_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_2_4.rule80_fractional_real : OSR.Rubi.S1_2_2_4.rule80.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_4.rule80_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_4.rule80, OSR.Rubi.S1_2_2_4.rule80_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_4.rule80_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_2_4.rule89_complex : OSR.Rubi.S1_2_2_4.rule89.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_2_4.rule89_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_4.rule89, OSR.Rubi.S1_2_2_4.rule89_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_4.rule89_nondegenerate_complex

theorem OSR.Rubi.S1_2_2_4.rule89_real : OSR.Rubi.S1_2_2_4.rule89.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_2_4.rule89_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_4.rule89, OSR.Rubi.S1_2_2_4.rule89_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_4.rule89_nondegenerate_real

theorem OSR.Rubi.S1_2_2_4.rule90_complex : OSR.Rubi.S1_2_2_4.rule90.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_2_4.rule90_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_4.rule90, OSR.Rubi.S1_2_2_4.rule90_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_4.rule90_nondegenerate_complex

theorem OSR.Rubi.S1_2_2_4.rule90_real : OSR.Rubi.S1_2_2_4.rule90.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_2_4.rule90_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_4.rule90, OSR.Rubi.S1_2_2_4.rule90_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_4.rule90_nondegenerate_real

theorem OSR.Rubi.S1_2_2_4.rule95_complex : OSR.Rubi.S1_2_2_4.rule95.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_2_4.rule95_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_4.rule95, OSR.Rubi.S1_2_2_4.rule95_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_4.rule95_nondegenerate_complex

theorem OSR.Rubi.S1_2_2_4.rule95_real : OSR.Rubi.S1_2_2_4.rule95.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_2_4.rule95_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_4.rule95, OSR.Rubi.S1_2_2_4.rule95_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_4.rule95_nondegenerate_real

theorem OSR.Rubi.S1_2_2_4.rule96_complex : OSR.Rubi.S1_2_2_4.rule96.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_2_4.rule96_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_4.rule96, OSR.Rubi.S1_2_2_4.rule96_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_4.rule96_nondegenerate_complex

theorem OSR.Rubi.S1_2_2_4.rule96_real : OSR.Rubi.S1_2_2_4.rule96.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_2_4.rule96_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_4.rule96, OSR.Rubi.S1_2_2_4.rule96_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_4.rule96_nondegenerate_real

theorem OSR.Rubi.S1_2_2_4.rule99_real : OSR.Rubi.S1_2_2_4.rule99.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_2_4.rule99_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_2_4.rule99, OSR.Rubi.S1_2_2_4.rule99_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule99])
      have h1 := h (.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S1_2_2_4.rule99])
      have h2 := h (.gt (.int 0) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S1_2_2_4.rule99])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule99])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule99])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule99])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_2_4.rule99_nondegenerate_real

theorem OSR.Rubi.S1_2_2_4.rule100_real : OSR.Rubi.S1_2_2_4.rule100.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_2_4.rule100_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_2_4.rule100, OSR.Rubi.S1_2_2_4.rule100_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S1_2_2_4.rule100])
      have h1 := h (.gt (.int 0) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S1_2_2_4.rule100])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule100])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule100])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_2_4.rule100])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_2_4.rule100_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_2_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- Integrate the release rule as printed under its source conditions., with c d^2 + a e^2 ≠ 0. -/
def rule84_nondegenerate : CRule where
  id := "integration.release4173_1_2_2_4_r84_nondegenerate"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:84"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "f") (.int (2))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.pow (.var "f") (.int (2)))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2))))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "x") (.int (2)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.var "p")))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.int (-1)))))]
  conditions := [.gt (.int (-1)) (.var "p"), .gt (.var "m") (.int (0)),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)]
  independent := ["a", "c", "d", "e", "f", "m", "p"]
  priority := 1690
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#84", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

theorem rule84_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule84_nondegenerate.conditions rule84_nondegenerate.body rule84_nondegenerate.result rule84_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule84_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨-, Hg1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := f * x) (e := m + -1 * 2) (r := P.pow (f * x) m * ((f * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + c * x ^ 4) (e := p + 1) (r := P.pow (a + c * x ^ 4) p * (a + c * x ^ 4)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨hp1.1, H8⟩, ⟨hp1.1, hp2.1⟩, H9⟩, ⟨H6, H6⟩, ?_⟩
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination f * h)
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow (a + c * x ^ 4) p = X2 at *
  generalize eD1 : c * d ^ 2 + a * e ^ 2 = D1 at *
  generalize eD2 : d + e * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule84_nondegenerate_fractional_real : rule84_nondegenerate.HoldsF .real := rule84_nondegenerate_linear Laws.real

theorem rule84_nondegenerate_fractional_complex : rule84_nondegenerate.HoldsF .complex := rule84_nondegenerate_linear Laws.complex

end

end OSR.Rubi.S1_2_2_4

/-! ### Rules with conditions as weak as the formula allows -/

namespace OSR.Rubi.S1_2_2_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule85_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule85.conditions rule85.body rule85.result rule85.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule85, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hp, hs⟩ := mul_ne_zero_iff.1 h2
  have h2e : 2 * e ≠ 0 := mul_ne_zero two_ne_zero hc
  refine ⟨⟨⟨h1, hs⟩, h1, h2⟩, ⟨h2e, h2e⟩, ?_⟩
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = s at *
  field_simp
  ring

theorem rule85_fractional_real : rule85.HoldsF .real := rule85_linear Laws.real

theorem rule85_fractional_complex : rule85.HoldsF .complex := rule85_linear Laws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule93_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule93.conditions rule93.body rule93.result rule93.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule93, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨he, ⟨⟨ha, h1⟩, hN⟩, -, hq0⟩ := hc
  obtain ⟨hT, hF⟩ := hF
  obtain ⟨hD, hs⟩ := mul_ne_zero_iff.1 hF
  have hk0 : c ≠ 0 := by
    rintro rfl
    exact pow_ne_zero 2 hq0 (by rw [L.root_sq _ h1, zero_mul])
  have hk1 := mul_ne_zero (mul_ne_zero hk0 he) hN
  have hk2 := mul_ne_zero he hN
  have hk3 := mul_ne_zero he hq0
  refine ⟨by tauto, by tauto, ?_⟩
  clear hk1 hk2 hk3 hF hk0
  have hs1 := L.root_sq _ h1
  generalize hqv : I.root (c * a⁻¹) 2 = q at *
  obtain rfl : c = a * q ^ 2 := by rw [hs1]; field_simp
  have hT0 := hT
  clear hT hT0
  generalize I.root (a + b * x ^ 2 + a * q ^ 2 * x ^ 4) 2 = s at *
  clear hs1 h1 hqv
  generalize e1 : d + e * x ^ 2 = D at *
  generalize e2 : e + -1 * d * q = N at *
  field_simp
  subst e1 e2
  ring

theorem rule93_fractional_real : rule93.HoldsF .real := rule93_linear Laws.real

theorem rule93_fractional_complex : rule93.HoldsF .complex := rule93_linear Laws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule94_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule94.conditions rule94.body rule94.result rule94.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule94, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨he, ⟨⟨ha, h1⟩, hN⟩, -, hq0⟩ := hc
  obtain ⟨hT, hF⟩ := hF
  obtain ⟨hD, hs⟩ := mul_ne_zero_iff.1 hF
  have hk0 : c ≠ 0 := by
    rintro rfl
    exact pow_ne_zero 2 hq0 (by rw [L.root_sq _ h1, zero_mul])
  have hk1 := mul_ne_zero (mul_ne_zero hk0 he) hN
  have hk2 := mul_ne_zero he hN
  have hk3 := mul_ne_zero he hq0
  refine ⟨by tauto, by tauto, ?_⟩
  clear hk1 hk2 hk3 hF hk0
  have hs1 := L.root_sq _ h1
  generalize hqv : I.root (c * a⁻¹) 2 = q at *
  obtain rfl : c = a * q ^ 2 := by rw [hs1]; field_simp
  have hT0 := hT
  clear hT hT0
  generalize I.root (a + a * q ^ 2 * x ^ 4) 2 = s at *
  clear hs1 h1 hqv
  generalize e1 : d + e * x ^ 2 = D at *
  generalize e2 : e + -1 * d * q = N at *
  field_simp
  subst e1 e2
  ring

theorem rule94_fractional_real : rule94.HoldsF .real := rule94_linear Laws.real

theorem rule94_fractional_complex : rule94.HoldsF .complex := rule94_linear Laws.complex

end

end OSR.Rubi.S1_2_2_4
