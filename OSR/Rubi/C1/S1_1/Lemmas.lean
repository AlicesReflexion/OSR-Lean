module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rubi.C1.S1_1_1_1.Stated
public import OSR.Rubi.C1.S1_1_2_2.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.Provenance

@[expose] public section
noncomputable section

/-! # Rubi section 1.1: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

/-- The square crosses the negative real axis at i. Approach i from the left. -/
theorem cut : ¬ ContinuousAt (fun z : ℂ => Complex.log (z*z) * (2 : ℂ)⁻¹) Complex.I := by
  intro hc
  have path : Tendsto (fun x : ℝ => (x : ℂ) + Complex.I) (𝓝[<] 0) (𝓝 Complex.I) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt
      (s := Set.Iio (0 : ℝ)) (x := 0)).tendsto.add_const Complex.I
  have sq : Tendsto (fun x : ℝ => ((x : ℂ) + Complex.I) * (x + Complex.I))
      (𝓝[<] 0) (𝓝[{z : ℂ | z.im < 0}] (-1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using path.mul path, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    change x < 0 at hx
    simp [Complex.mul_im, hx]
  have below := Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero (z := -1)
    (by norm_num) (by norm_num)
  have eq := tendsto_nhds_unique (hc.tendsto.comp path) ((below.comp sq).mul_const (2 : ℂ)⁻¹)
  have hi := congrArg Complex.im eq
  norm_num [Complex.log_neg_one, Complex.mul_im] at hi
  linarith [Real.pi_pos]

end

section
open OSR OSR.Calculus Filter Topology

theorem zero_slope {K : Type} [NontriviallyNormedField K] (I : Interp K) (r : CRule)
    (pop : r=S1_1_1_1.rule23 ∨ r=S1_1_2_2.rule2) :
    ¬ AntiderivHoldsUnder I "x" r.conditions r.body r.result := by
  intro valid
  have iz : I.toInt? (0:K)=some 0 := (I.toInt?_eq _ _).2 (by simp)
  have io : I.toInt? (1:K)=some 1 := (I.toInt?_eq _ _).2 (by norm_num)
  have it : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  have guards : ∀ g∈r.conditions, g.Holds I Toolkit.lp39AlgebraFalse_env0 := by
    rcases pop with rfl|rfl <;> norm_num [S1_1_1_1.rule23,S1_1_2_2.rule2,Toolkit.lp39AlgebraFalse_env0,Cond.Holds,Defined,eval]
  have dom : ∀ᶠ z : K in 𝓝 1, Defined I (Function.update Toolkit.lp39AlgebraFalse_env0 "x" z) r.body := by
    filter_upwards with z
    rcases pop with rfl|rfl <;> norm_num [S1_1_1_1.rule23,S1_1_2_2.rule2,Toolkit.lp39AlgebraFalse_env0,Defined,eval,iz,it]
  have impossible := (valid Toolkit.lp39AlgebraFalse_env0 guards (1:K) dom).1.self_of_nhds
  rcases pop with rfl|rfl <;> norm_num [S1_1_1_1.rule23,S1_1_2_2.rule2,Toolkit.lp39AlgebraFalse_env0,Defined,eval,iz,io,it,im] at impossible

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Helpers.migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.Helpers.integrationRec38_repo, locator := legacy, revision := some Toolkit.Helpers.integrationRec38_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- If `m + 1/2` is an integer, `m` is not. -/
theorem not_int_of_half {m : ℝ} {n : ℤ} (hn : m + 2⁻¹ = n) : ¬∃ k : ℤ, m = k := by
  rintro ⟨k, rfl⟩
  have : ((2 * (n - k) : ℤ) : ℝ) = 1 := by push_cast; linarith
  have : 2 * (n - k) = 1 := by exact_mod_cast this
  omega

end

end OSR.Rubi.S1_1
