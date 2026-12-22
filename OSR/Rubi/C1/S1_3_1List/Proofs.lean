module

public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1_3_1List.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 1.3.1List: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_3_1List

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_3_1_r1 with non-degeneracy conditions (numerically checked) -/
def listRule1_nondegenerate : CRule where
  id := "integration.rubi_1_3_1_r1_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.1 P(x)^p:1"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.int 3) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 3) (.var "a")) (.var "c")) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 3))) (.pow (.var "b") (.int (-1))))) (.var "p")))]
  substs := [("I1", (.app2 .add (.app2 .mul (.var "c") (.pow (.app2 .mul (.int 3) (.var "d")) (.int (-1)))) (.var "x")))]
  independent := ["a", "b", "c", "d", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "b")) (.var "d"))) (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 19009
  description := "RUBI 1.3.1 #1"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.1 P(x)^p:1" "1 Algebraic functions/1.3 Miscellaneous/1.3.1 P(x)^p.m#1"

end

section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem listRule1_nondegenerate_real : listRule1_nondegenerate.Holds .real := by
  apply chain listRule1_nondegenerate.body (listRule1_nondegenerate.integrals[0]!).2 (listRule1_nondegenerate.substs[0]!).2
    (coefficient listRule1_nondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  have i3 : intValue? (3:ℝ) = some (3) := (intValue?_eq _ _).mpr (by norm_num)
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    rnorm [listRule1_nondegenerate,Defined,eval,Interp.real, hp, i2,i3,im] at h
  have g1 := hc _ (show listRule1_nondegenerate.conditions[1]! ∈ listRule1_nondegenerate.conditions by simp [listRule1_nondegenerate])
  rnorm [listRule1_nondegenerate,Cond.Holds,Defined,eval,Interp.real,im,i2,i3,hp] at g1
  have g2 := hc _ (show listRule1_nondegenerate.conditions[2]! ∈ listRule1_nondegenerate.conditions by simp [listRule1_nondegenerate])
  rnorm [listRule1_nondegenerate,Cond.Holds,Defined,eval,Interp.real,im,i2,i3,hp] at g2
  have g3 := hc _ (show listRule1_nondegenerate.conditions[3]! ∈ listRule1_nondegenerate.conditions by simp [listRule1_nondegenerate])
  rnorm [listRule1_nondegenerate,Cond.Holds,Defined,eval,Interp.real,im,i2,i3,hp] at g3
  have hPoint := hF.self_of_nhds
  rnorm [listRule1_nondegenerate,coefficient,Defined,eval,Interp.real,im,i2,i3,hp] at hPoint hF ⊢
  have ib : env "b" ≠ 0 := by
    intro hz
    simp [hz,g3] at g2
  have id : env "d" ≠ 0 := by
    intro hz
    simp [hz,g3] at g2
  have eP := (intValue?_eq _ _).mp hp
  have pPos : 0 < p := by rw [eP] at g1; exact_mod_cast g1
  let U (v : ℝ) := env "c"*((env "d")⁻¹*(1/3))+v
  let P (v : ℝ) := env "a"+env "b"*v+env "c"*v^2+env "d"*v^3
  let H (u : ℝ) := (3*env "a"*env "c"+ -env "b"^2)*(env "c")⁻¹ + env "c"^2*u^3*(env "b")⁻¹
  have identity : H (U t) = 3*P t := by
    dsimp [U,P,H]
    field_simp [ib,id,g3]
    clear * - g2
    grobner
  have derivative : HasDerivAt U 1 t := by
    simpa [U] using (hasDerivAt_id' t).const_add (env "c"*((env "d")⁻¹*(1/3)))
  have hz : (3:ℝ)^p ≠ 0 := zpow_ne_zero _ (by norm_num)
  refine ⟨hz,id,⟨⟨g3,ib⟩,by intro hp; omega⟩,1,?_,?_⟩
  · exact derivative
  · change P t^p = (3^p)⁻¹ * H (U t)^p * 1
    rw [identity,mul_zpow]
    field_simp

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

end OSR.Rubi.S1_3_1List

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_3_1List.listRule1_real : OSR.Rubi.S1_3_1List.listRule1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_3_1List.listRule1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_3_1List.listRule1, OSR.Rubi.S1_3_1List.listRule1_nondegenerate]) (by simp)
    OSR.Rubi.S1_3_1List.listRule1_nondegenerate_real
