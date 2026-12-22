module

public import Mathlib.Analysis.Real.Pi.Bounds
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
public import OSR.Rubi.C1.S1_1_3_1.Stated
public import OSR.Rubi.C1.S1_1_3_7.Stated
public import OSR.Rubi.C1.S1_1_3_8.Stated
public import OSR.Rubi.C1.S1_2_1_2.Stated
public import OSR.Rubi.C1.S1_2_2_3.Stated
public import OSR.Rubi.C1.S1_2_3_1.Stated
public import OSR.Rubi.C1.S1_2_3_6.Stated
public import OSR.Rubi.C1.S1_3_1.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.Provenance
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 1: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.FractionalPower.CondF _root_.OSR.FractionalPower.DefinedF _root_.OSR.FractionalPower.evalF _root_.OSR.FractionalPower.PowerExt.real _root_.OSR.FractionalPower.PowerExt.complex _root_.OSR.Interp.real
  _root_.OSR.Interp.complex Function.update _root_.OSR.Toolkit.Statements.trinomialWeight_coeff _root_.OSR.Toolkit.Statements.trinomialWeight_weight
  _root_.OSR.Toolkit.Statements.trinomial _root_.OSR.Toolkit.Statements.xn _root_.OSR.Toolkit.Statements.total _root_.OSR.Rubi.S1_2_1_2.rule1

theorem not_int {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] {x : 𝕜} (q d : ℤ)
    (hx : (d : 𝕜) * x = q) (hd : ¬d ∣ q) : ¬∃ k : ℤ, x = k := by
  rintro ⟨k, rfl⟩
  exact hd ⟨k, by exact_mod_cast hx.symm⟩

theorem neg_one_notMem : (-1 : ℂ) ∉ Complex.slitPlane := by
  norm_num [Complex.mem_slitPlane_iff]

end

section
open OSR OSR.Calculus Filter Topology

theorem invert (cs : List Cond) (F H : Expr)
    (work : ∀ env : String → ℝ, (∀ g∈cs, g.Holds Interp.real env) → ∀ t,
      (∀ᶠ z in 𝓝 t, Defined Interp.real (Function.update env "x" z) F) →
      (∀ z, Defined Interp.real (Function.update env "x" z) F → z≠0) ∧
      (∀ w : ℝ, w≠0 → Defined Interp.real (Function.update env "x" w⁻¹) F →
        Defined Interp.real (Function.update env "x" w) H ∧
        eval Interp.real (Function.update env "x" w) H =
          eval Interp.real (Function.update env "x" w⁻¹) F * (w^2)⁻¹)) :
    AntiderivSubstHolds Interp.real "x" cs F Toolkit.negativeHole [("I1",H)] [("I1",Toolkit.inverseVar)] := by
  intro env guards t source
  obtain ⟨avoid,exchange⟩ := work env guards t source
  have t0 := avoid t source.self_of_nhds
  have hn : ∀ᶠ z in 𝓝 t, z≠0 := eventually_ne_nhds t0
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have st (z:ℝ) : substAt Interp.real env [("I1",Toolkit.inverseVar)] "x" "I1" z=z⁻¹ := by simp [substAt,eval,Interp.real,im]
  have img : Tendsto (fun u:ℝ => u⁻¹) (𝓝 t⁻¹) (𝓝 t) := by
    simpa using (continuousAt_inv₀ (inv_ne_zero t0)).tendsto
  refine ⟨?_,?_⟩
  · intro i mem
    simp only [List.mem_singleton] at mem
    subst i
    constructor
    · filter_upwards [hn] with z nz
      intro g eq
      simp only [List.lookup_cons_self,Option.some.injEq] at eq
      subst g
      simp [Defined,eval,Interp.real,im,nz]
    · change ∀ᶠ u in 𝓝 (substAt Interp.real env [("I1",Toolkit.inverseVar)] "x" "I1" t), Defined Interp.real (Function.update env "x" u) H
      rw [st]
      filter_upwards [img.eventually source,eventually_ne_nhds (inv_ne_zero t0)] with u h nz
      exact (exchange u nz h).1
  · intro Φ slope
    have d := slope ("I1",H) (by simp)
    change HasDerivAt (Φ "I1") (eval Interp.real (Function.update env "x" (substAt Interp.real env [("I1",Toolkit.inverseVar)] "x" "I1" t)) H) (substAt Interp.real env [("I1",Toolkit.inverseVar)] "x" "I1" t) at d
    rw [st] at d
    have hi := exchange t⁻¹ (inv_ne_zero t0) (by simpa using source.self_of_nhds)
    rw [hi.2,inv_inv] at d
    have derivative := (d.comp t (hasDerivAt_inv t0)).neg
    refine ⟨Eventually.of_forall (fun _ => by simp [Defined]),?_⟩
    convert derivative using 1
    · funext z
      simp [eval,substEnv,st]
    · field_simp

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Helpers.integrationRec41_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.Helpers.integrationRec41_repo, locator := legacy, revision := some Toolkit.Helpers.integrationRec41_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Helpers.integrationRec43_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.Helpers.integrationRec43_repo, locator := legacy, revision := some Toolkit.Helpers.integrationRec43_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Helpers.integrationRec44_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.Helpers.integrationRec44_repo, locator := legacy, revision := some Toolkit.Helpers.integrationRec44_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Helpers.integrationRec45_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.Helpers.integrationRec45_repo, locator := legacy, revision := some Toolkit.Helpers.integrationRec45_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Helpers.integrationRec92_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.Helpers.integrationRec92_repo, locator := legacy, revision := some Toolkit.Helpers.integrationRec92_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Helpers.integrationRec93_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.Helpers.integrationRec93_repo, locator := legacy, revision := some Toolkit.Helpers.integrationRec93_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem pow_ne {u p : ℝ} (h : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k) :
    PowerExt.real.pow u p ≠ 0 := by
  change u ^ p ≠ 0
  rcases h with h | ⟨h, k, rfl⟩
  · exact (Real.rpow_pos_of_pos h p).ne'
  · rw [Real.rpow_intCast]
    exact zpow_ne_zero k h

theorem zpow_r (u : ℝ) (k : ℤ) : PowerExt.real.pow u k = u ^ k := Real.rpow_intCast u k

end

end OSR.Rubi.S1
