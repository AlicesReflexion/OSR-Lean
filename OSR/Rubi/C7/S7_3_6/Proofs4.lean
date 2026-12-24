module

public import OSR.Toolkit.NoCommonDomain
public import OSR.HeadSemantics
public import OSR.Toolkit.BranchCutLogarithm
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C7.S7_3.Lemmas
public import OSR.Rubi.C7.S7_3_6.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.InverseHyperbolicTangent
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.RealRule

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_3_6

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] (I : Interp K) (E : String → K)

theorem rule88_real : rule88.Holds .real := Toolkit.expRule _ .arctanh _

theorem rule88_complex : rule88.Holds .complex := Toolkit.expRule _ .arctanh _

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open Calculus

def rule84_exponential : CRule := { Toolkit.rubi733er78 with
  conditions := [(Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "m")), (.gt (Toolkit.Statements.Helpers.integrationBounds_z 0) (Toolkit.Statements.Helpers.integrationBounds_v "m")), (.gt (Toolkit.Statements.Helpers.integrationBounds_v "n") (Toolkit.Statements.Helpers.integrationBounds_z (-1))), (.gt (Toolkit.Statements.Helpers.integrationBounds_z 1) (Toolkit.Statements.Helpers.integrationBounds_v "n")),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)] }

def rule84 : CRule := { Toolkit.rubi736r78 with
  conditions := [(Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "m")), (.gt (Toolkit.Statements.Helpers.integrationBounds_z 0) (Toolkit.Statements.Helpers.integrationBounds_v "m")), (.gt (Toolkit.Statements.Helpers.integrationBounds_v "n") (Toolkit.Statements.Helpers.integrationBounds_z (-1))), (.gt (Toolkit.Statements.Helpers.integrationBounds_z 1) (Toolkit.Statements.Helpers.integrationBounds_v "n")),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_zero _root_.OSR.Toolkit.intValue_one _root_.OSR.Toolkit.intValue_two _root_.OSR.Toolkit.intValue_three _root_.OSR.Toolkit.intValue_four _root_.OSR.Toolkit.iv5 _root_.OSR.Toolkit.iv6 _root_.OSR.Toolkit.iv7 _root_.OSR.Toolkit.iv8 _root_.OSR.Toolkit.iv9 _root_.OSR.Toolkit.iv10 _root_.OSR.Toolkit.iv11 _root_.OSR.Toolkit.iv12 _root_.OSR.Toolkit.intValue_neg_one _root_.OSR.Toolkit.intValue_neg_two _root_.OSR.Toolkit.intValue_neg_three _root_.OSR.Toolkit.intValue_neg_four _root_.OSR.Toolkit.intValue_neg_five _root_.OSR.Toolkit.intValue_neg_six _root_.OSR.Toolkit.intValue_neg_seven _root_.OSR.Toolkit.intValue_neg_eight _root_.OSR.Toolkit.intValue_neg_nine _root_.OSR.Toolkit.intValue_neg_ten _root_.OSR.Toolkit.intValue_neg_eleven _root_.OSR.Toolkit.intValue_neg_twelve _root_.OSR.Toolkit.intValue_ofNat _root_.OSR.Toolkit.intValue_neg_ofNat
open Calculus
open Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

end

/-! Substitutions with a factor that is constant over ℝ -/

section

open OSR OSR.Calculus OSR.FractionalPower

end

/-! ### Off the branch cuts -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `e^(2 k arctanh z)` is the rational function `((1 + z)/(1 - z))^k`. -/
theorem exp_arctanh_complex {z : ℂ} (h1 : 1 + z ≠ 0) (h2 : 1 - z ≠ 0) (k : ℤ) :
    Complex.exp (2 * k * FnC.arctanh z) = ((1 + z) / (1 - z)) ^ k := by
  rw [FnC.arctanh, show 2 * (k : ℂ) * ((Complex.log (1 + z) - Complex.log (1 - z)) / 2) =
    k * (Complex.log (1 + z) - Complex.log (1 - z)) by ring, Complex.exp_int_mul, Complex.exp_sub,
    Complex.exp_log h1, Complex.exp_log h2]

/-- `rule82` over ℂ, off the branch cuts of `arctanh(c (a + b x))`. -/
theorem rule82_v2fractional_complex : CRule.HoldsFX rule82.heads rule82 .complex := by
  refine ⟨by simp [Supported, rule82.heads], fun E hE => ⟨?_, ?_⟩⟩
  · change CutThin _ _ "x" rule82.conditions rule82.body _
    refine cutThin_of_varies fun env hcs t _ e he => ?_
    have hc := ne_of_condF hcs "c" (by simp [rule82])
    have hb := ne_of_condF hcs "b" (by simp [rule82])
    have h1 := (((Varies.var t).const_mul hb).const_add (env "a")).const_mul hc
    rcases List.mem_pair.1 he with rfl | rfl
    · exact ⟨.of_forall fun v => by simp [DefinedF],
        (h1.const_add 1).congr fun v => by simp [rule82, evalF]⟩
    · exact ⟨.of_forall fun v => by simp [DefinedF],
        ((h1.const_mul (c := -1) (by simp)).const_add 1).congr fun v => by simp [rule82, evalF]⟩
  · change AntiderivRecHoldsF _ _ "x" rule82.conditions (cutAway rule82.body _) rule82.result
      rule82.integrals
    refine antiderivRecHoldsF_cutAway half_complex fun env hcs t hF => ?_
    have hn := hcs (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (by simp [rule82])
    obtain ⟨k, hk⟩ : ∃ k : ℤ, env "n" * (2 : ℂ)⁻¹ = k := by
      obtain ⟨-, k, hk⟩ := hn
      have hk := (intValue?_eq _ _).1 hk
      exact ⟨k, by simpa [evalF, PowerExt.complexWith, Complex.cpow_neg_one] using hk⟩
    have hn2 : env "n" = 2 * k := by linear_combination 2 * hk
    have hw : ∀ᶠ v in 𝓝 t, 1 + env "c" * (env "a" + env "b" * v) ∈ Complex.slitPlane ∧
        1 - env "c" * (env "a" + env "b" * v) ∈ Complex.slitPlane := hF.mono fun v hv => by
      have h1 := (hv.2 _ (List.mem_pair.2 (.inl rfl))).2
      have h2 := (hv.2 _ (List.mem_pair.2 (.inr rfl))).2
      exact ⟨by simpa [evalF] using h1, by simpa [evalF, sub_eq_add_neg] using h2⟩
    have hB : ∀ᶠ v in 𝓝 t, env "c" * (env "a" + env "b" * v) ≠ 0 := by
      have h1 := ne_zero_of_definedF_inv (E := E) (env := env) (x := "x") (t := t)
        (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))
        (hF.mono fun v hv => (definedF_within rule82.body (by decide)).1 hv.1)
      simpa [evalF] using h1
    refine ⟨?_, fun Φ hΦ => ⟨.of_forall fun v => ?_, ?_⟩⟩
    · simp only [rule82, List.mem_singleton, forall_eq]
      exact hw.mono fun v hv => by
        have h : (1 + env "c" * (env "a" + env "b" * v)) ∈ Complex.slitPlane ∧
          (1 - env "c" * (env "a" + env "b" * v)) ∈ Complex.slitPlane := hv
        simpa [DefinedF, evalF, Interp.withExt, Interp.complex] using h
    · simp [rule82, DefinedF, evalF, recEnv, PowerExt.complexWith, Complex.cpow_neg_one, hk,
        Interp.withExt, Interp.complex]
    · have h1 := (hΦ _ (List.mem_singleton.2 rfl)).const_mul ((-1 : ℂ) ^ k)
      refine (h1.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
      · obtain ⟨m1, m2⟩ := hw.self_of_nhds
        have m1 := Complex.slitPlane_ne_zero m1
        have m2 := Complex.slitPlane_ne_zero m2
        have m0 := hB.self_of_nhds
        simp only [rule82, evalF, PowerExt.complexWith, Interp.withExt, Interp.complex, Interp.fn,
          Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne,
          Int.cast_neg, Int.cast_one, Complex.cpow_neg_one, hn2]
        generalize env "c" * (env "a" + env "b" * t) = w at *
        change (-1 : ℂ) ^ k * (env "u" * Complex.exp (2 * k * FnC.arctanh w)) =
          env "u" * Complex.exp (2 * k * FnC.arctanh w⁻¹)
        have e1 : 1 + w⁻¹ = (1 + w) / w := by field_simp; ring
        have e2 : 1 - w⁻¹ = -(1 - w) / w := by field_simp; ring
        rw [exp_arctanh_complex m1 m2, exp_arctanh_complex (e1 ▸ div_ne_zero m1 m0)
          (e2 ▸ div_ne_zero (neg_ne_zero.2 m2) m0), e1, e2, mul_left_comm, ← mul_zpow]
        congr 2
        field_simp
      · simp [rule82, evalF, recEnv, PowerExt.complexWith, Complex.cpow_neg_one, hk]

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `arctanh (1/w)` is real for `|w| > 1` and `arctanh w` for `|w| < 1`. -/
theorem rule82_no_common_real_domain : rule82.NoCommonRealDomain [] := by
  refine CRule.noCommonRealDomain_of fun E _ env _ v hF hO => ?_
  obtain ⟨w, hw, -, hI⟩ := hO
  have hI := hI _ (List.mem_singleton_self _)
  have ha : w "a" = env "a" := by rw [hw "a" (by simp [rule82])]; simp [rule82]
  have hb : w "b" = env "b" := by rw [hw "b" (by simp [rule82])]; simp [rule82]
  have hc : w "c" = env "c" := by rw [hw "c" (by simp [rule82])]; simp [rule82]
  have hx : w "x" = v := by rw [hw "x" (by simp [rule82])]; simp [rule82]
  simp only [rule82, List.lookup] at hF hI
  simp only [DefinedF, evalF, ha, hb, hc, hx, ↓evalF_neg_one, ↓definedF_neg_one] at hF hI
  simp [Interp.real, Interp.withExt, -mul_inv_rev] at hF hI
  have h3 : env "c" * (env "a" + env "b" * v) ≠ 0 := mul_ne_zero hF.1.1 hF.1.2
  generalize env "c" * (env "a" + env "b" * v) = z at *
  have h1 : z ^ 2 < 1 := by nlinarith [hI.1, hI.2]
  have h2 : (z⁻¹) ^ 2 < 1 := by nlinarith [hF.2.1, hF.2.2]
  have h4 : z ^ 2 * (z⁻¹) ^ 2 = 1 := by field_simp
  nlinarith [sq_nonneg z, sq_nonneg z⁻¹]

end

end OSR.Rubi.S7_3_6
