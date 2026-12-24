module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.Provenance

@[expose] public section
noncomputable section

/-! # Section 1.2.1: the derivative of a quadratic, and the quotient that substitutes for it -/

namespace OSR.Rubi.S1_2_1

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem quadraticDeriv (a b c t : ℝ) :
    HasDerivAt (fun x => a+b*x+c*x^2) (b+ c*(2*t)) t := by
  simpa [Pi.add_def,mul_assoc] using (Toolkit.hasDerivAt_real_linear a b t).add (((hasDerivAt_id t).pow 2).const_mul c)

/-- Transport through n/√q; the two polynomial identities separately check
the domain of the residual and the derivative of the transformed primitive. -/
theorem quotientChart {Q N : ℝ → ℝ} {qn nn t p k l : ℝ}
    (dq : HasDerivAt Q qn t) (dn : HasDerivAt N nn t) (hq : 0 < Q t)
    (hl : l ≠ 0) (discr : p*Q t-(N t)^2 ≠ 0)
    (alg : k*l*(2*nn*Q t - N t*qn) = 2*(p*Q t-(N t)^2)) :
    let S := √(Q t)
    let u := N t * S⁻¹
    (∀ᶠ y in 𝓝 u, p-y^2 ≠ 0) ∧
    ∃ uv, HasDerivAt (fun x => N x*(√(Q x))⁻¹) uv t ∧
      (l*S)⁻¹ = k*(p-u^2)⁻¹*uv := by
  dsimp only
  let S := √(Q t)
  let u := N t*S⁻¹
  have sp : S ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have ss : S^2=Q t := Real.sq_sqrt hq.le
  have phi : (p-u^2)*S^2 = p*Q t-(N t)^2 := by
    dsimp [u]; rw [← ss]
    field_simp [sp]
  have nz : p-u^2≠0 := by
    intro h
    apply discr
    rw [← phi,h,zero_mul]
  refine ⟨Toolkit.openNonzero (f:=fun y => p-y^2) (by fun_prop) nz,_,dn.mul ((dq.sqrt hq.ne').inv sp),?_⟩
  change _ = k*(p-u^2)⁻¹*(nn*S⁻¹+N t*(-(qn/(2*S))/S^2))
  generalize hs : p-u^2 = H at nz phi ⊢
  change (l*S)⁻¹ = _
  rw [← ss] at alg
  field_simp [sp,nz,hl]
  clear * - phi alg ss sp nz hl
  grobner

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Helpers.integrationRec40_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.Helpers.integrationRec40_repo, locator := legacy, revision := some Toolkit.Helpers.integrationRec40_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Helpers.integrationRec48_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.Helpers.integrationRec48_repo, locator := legacy, revision := some Toolkit.Helpers.integrationRec48_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

end

end OSR.Rubi.S1_2_1
