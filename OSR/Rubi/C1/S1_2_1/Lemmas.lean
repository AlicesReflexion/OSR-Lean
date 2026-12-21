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
public import OSR.Toolkit.IntegrationRec40
public import OSR.Toolkit.IntegrationRec48
public import OSR.Toolkit.LocalSimp.Lp37Algebra
public import OSR.Toolkit.Lp37Algebra
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_1

section
attribute [local simp] _root_.OSR.Toolkit.lp37Algebra_intTwo _root_.OSR.Toolkit.lp37Algebra_intOne _root_.OSR.Toolkit.lp37Algebra_intM _root_.OSR.Toolkit.intFour _root_.OSR.Toolkit.complexInv
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem quadraticDeriv (a b c t : ℝ) :
    HasDerivAt (fun x => a+b*x+c*x^2) (b+ c*(2*t)) t := by
  simpa [Pi.add_def,mul_assoc] using (Toolkit.lp37Algebra_affineDeriv a b t).add (((hasDerivAt_id t).pow 2).const_mul c)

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
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem ivm1R : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem ivm1C : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem iv2R : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem iv2C : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem zmerge {K : Type} [Field K] (X : K) (j k : ℤ) (h : X ≠ 0 ∨ (0 ≤ j ∧ 0 ≤ k)) :
    X ^ j * X ^ k = X ^ (j + k) := by
  rcases h with h | ⟨hj, hk⟩
  · rw [zpow_add₀ h]
  · lift j to ℕ using hj
    lift k to ℕ using hk
    rw [show ((j : ℤ) + k) = ((j + k : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
      zpow_natCast, pow_add]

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

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

theorem pow_four (v : ℝ) : PowerExt.real.pow v 4 = v ^ 4 := by
  change v ^ (4 : ℝ) = v ^ 4
  rw [← Real.rpow_natCast]
  norm_num

theorem near_facts {v : ℝ} (h1 : 1 / 2 < v) (h2 : v < 2) :
    (0 < v ∧ 1 / 4 < v ^ 2 ∧ v ^ 2 < 4) ∧ 0 < v ^ 3 ∧ 1 / 16 < v ^ 4 ∧ v ^ 4 < 4 * v ^ 2 ∧
      0 < (v - 1 / 2) * (2 - v) := by
  have h0 : 0 < v := by linarith
  have h3 : 1 / 4 < v ^ 2 := by nlinarith
  have h4 : v ^ 2 < 4 := by nlinarith
  exact ⟨⟨h0, h3, h4⟩, by positivity, by nlinarith, by nlinarith,
    mul_pos (by linarith) (by linarith)⟩

end

end OSR.Rubi.S1_2_1
