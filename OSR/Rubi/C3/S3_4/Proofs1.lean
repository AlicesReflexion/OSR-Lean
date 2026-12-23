module

public import OSR.Toolkit.OffLogLaws
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Basic.Real.Sign
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Decide
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.QuadraticToolkit
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.IntegrationRec172
public import OSR.Interp
public import OSR.RecLin
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C3.S3.Lemmas
public import OSR.Rubi.C3.S3_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.CarriedIntegrand
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.LogarithmProducts
public import OSR.Toolkit.Logarithmic
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Provenance
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.WeakerConditions
public import OSR.TrinomialPrimitive

@[expose] public section
noncomputable section

/-! # Rubi section 3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S3_4

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Helpers.migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.Helpers.integrationRec114_repo, locator := legacy, revision := some Toolkit.Helpers.integrationRec114_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

/-- power_log_binomial with NeQ[Multiply[f, Add[m, 1]], 0]; NeQ[p, 0]; NeQ[n, 0] -/
def rule10_powerLogBinomialNondegenerate : CRule where
  id := "integration.power_log_binomial_nondegenerate"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p"))))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.var "p")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 9321
  description := "power_log_binomial with NeQ[Multiply[f, Add[m, 1]], 0]; NeQ[p, 0]; NeQ[n, 0]"
  provenance := Helpers.migrated "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:7" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#7"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.power_log_binomial_nondegenerate` over ℝ in the extension. -/
theorem logBinWeightedNondeg_holds (P : FractionalPower.PowerExt Interp.real) (K : FractionalPower.PowerCalc Interp.real P) :
    FractionalPower.AntiderivRecHoldsF Interp.real P "x" rule10_powerLogBinomialNondegenerate.conditions rule10_powerLogBinomialNondegenerate.body
      rule10_powerLogBinomialNondegenerate.result rule10_powerLogBinomialNondegenerate.integrals := by
  intro env hcs t hF
  simp [rule10_powerLogBinomialNondegenerate, FractionalPower.CondF, FractionalPower.DefinedF, FractionalPower.evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  simp only [Interp.real] at *
  obtain ⟨-, ⟨hf, hm1⟩, -, -⟩ := hcs
  obtain ⟨hE, ⟨hX, hA⟩, hL⟩ := hF
  have hE0 := hE.self_of_nhds; have hX0 := hX.self_of_nhds; have hA0 := hA.self_of_nhds
  have hL0 := hL.self_of_nhds
  have hT := K.ne_zero _ _ hX0; have hAn := K.ne_zero _ _ hA0
  refine ⟨⟨⟨hX.mono fun v hv => K.defined_add_neg_one hv, hE.mono fun v hv => K.defined_add_one hv⟩,
    hX, hA.mono fun v hv => Or.inl (K.ne_zero _ _ hv)⟩,
    fun Φ h1 => ⟨⟨⟨hE.mono fun v hv => K.defined_add_one hv, ⟨hX, hA⟩, hL⟩, Or.inl ⟨hf, hm1⟩⟩, ?_⟩⟩
  have hi := K.mul_pow_neg_one (mul_ne_zero hf hm1)
  have hP1 := K.hasDerivAt_scale1 (c := f) (K.defined_add_one hE0)
  have hB := K.hasDerivAt_binomial1 hX0 hA0
  have hLg := (hB.const_mul c).log hL0.ne'
  convert (((hP1.mul ((hLg.const_mul b).const_add a)).mul_const (P.pow (f * (m + 1)) (-1))).add
    ((h1.const_mul (b * e * n * p * P.pow (f * (m + 1)) (-1))).neg)) using 1
  generalize P.pow (f * (m + 1)) (-1) = D at hi ⊢
  simp only [add_sub_cancel_right]
  generalize Real.log (c * P.pow (d + e * P.pow t n) p) = Lg
  rw [K.pow_add_one m (K.ne_zero _ _ hE0), K.pow_eq_sub_one_mul p hAn, K.pow_neg_one,
    show n + -1 = n - 1 by ring]
  have hcZ : c * P.pow (d + e * P.pow t n) (p - 1) ≠ 0 := by
    rw [K.pow_eq_sub_one_mul p hAn, ← mul_assoc] at hL0; exact left_ne_zero_of_mul hL0.ne'
  have hc : c ≠ 0 := left_ne_zero_of_mul hcZ
  have hZ := right_ne_zero_of_mul hcZ
  generalize P.pow (d + e * P.pow t n) (p - 1) = Z at hZ ⊢
  have hfrac : c * (p * Z * (e * (n * P.pow t (n - 1)))) / (c * (Z * (d + e * P.pow t n))) =
      p * e * n * P.pow t (n - 1) * (d + e * P.pow t n)⁻¹ := by
    field_simp
  rw [hfrac]
  generalize P.pow (f * t) m = U, P.pow t (n - 1) = Y, (d + e * P.pow t n) = A at *
  linear_combination (-(U * (a + b * Lg))) * hi

theorem rule10_powerLogBinomialNondegenerate_fractional_real : rule10_powerLogBinomialNondegenerate.HoldsF .real :=
  logBinWeightedNondeg_holds FractionalPower.PowerExt.real FractionalPower.PowerCalc.real

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Lp37LogBoundary

def s10 (s : String) : ℂ := if s="e" ∨ s="c" ∨ s="p" ∨ s="n" ∨ s="f" ∨ s="b" then 1 else 0

/-- counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. Residual functions can be chosen affine with their prescribed slopes at this point. -/
theorem rule10_powerLogBinomialNondegenerate_counterexample_complex : ¬ rule10_powerLogBinomialNondegenerate.Holds .complex := by
  have cs : ∀ g ∈ rule10_powerLogBinomialNondegenerate.conditions, g.Holds Interp.complex s10 := by
    norm_num [rule10_powerLogBinomialNondegenerate, s10, Cond.Holds, Defined, eval, Interp.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update s10 "x" w) rule10_powerLogBinomialNondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [rule10_powerLogBinomialNondegenerate, s10, Defined, eval, Interp.complex, hw]
  apply badRec rule10_powerLogBinomialNondegenerate rfl s10 _ cs dom
  · intro k hc
    norm_num [rule10_powerLogBinomialNondegenerate, s10,recEnv, eval, Interp.complex] at hc
    let P (p : ℂ × ℂ) := p.1 * p.2 + -((p.1 + 1) * k "I1")
    have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
    dsimp only [P] at eq
    have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
    apply nonzero
    linear_combination (-1/2:ℂ)*eq
  · intro i hi
    simp [rule10_powerLogBinomialNondegenerate] at hi
    subst i
    rfl

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

def logBinWeightedNondegRestricted := Toolkit.restrict rule10_powerLogBinomialNondegenerate "_constant_log_term" Toolkit.flatWeighted

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simpl" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simpl [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

/-- `S3_4.rule10_powerLogBinomialNondegenerateConstantLogTerm`, stated through its shared definition. -/
def rule10_powerLogBinomialNondegenerateConstantLogTerm : CRule := logBinWeightedNondegRestricted

theorem rule10_powerLogBinomialNondegenerateConstantLogTerm_complex : rule10_powerLogBinomialNondegenerateConstantLogTerm.Holds .complex := by
  show logBinWeightedNondegRestricted.Holds .complex
  show AntiderivRecHolds Interp.complex "x" logBinWeightedNondegRestricted.conditions rule10_powerLogBinomialNondegenerate.body rule10_powerLogBinomialNondegenerate.result rule10_powerLogBinomialNondegenerate.integrals
  intro env gs t source
  have guard : Toolkit.All env Toolkit.flatWeighted := Toolkit.extra gs
  have old : Toolkit.All env rule10_powerLogBinomialNondegenerate.conditions := fun c hc => gs c (List.mem_append_left _ hc)
  rcases hm : intValue? (env "m") with _ | jm
  · have hh := source.self_of_nhds
    simpl [rule10_powerLogBinomialNondegenerate,Defined,eval,Interp.complex,hm] at hh
  have cm := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | jn
  · have hh := source.self_of_nhds
    simpl [rule10_powerLogBinomialNondegenerate,Defined,eval,Interp.complex,hm,hn] at hh
  have cn := (intValue?_eq _ _).1 hn
  rcases hp : intValue? (env "p") with _ | jp
  · have hh := source.self_of_nhds
    simpl [rule10_powerLogBinomialNondegenerate,Defined,eval,Interp.complex,hm,hn,hp] at hh
  have cp := (intValue?_eq _ _).1 hp
  have nextm : intValue? (env "m"+1) = some (jm+1) := (intValue?_eq _ _).2 (by rw [cm]; push_cast; ring)
  have nextn : intValue? (env "n"+ -1) = some (jn-1) := (intValue?_eq _ _).2 (by rw [cn]; push_cast; ring)
  have ng := old (.ne (.var "p") (.int 0)) (by simp [rule10_powerLogBinomialNondegenerate])
  simpl [Cond.Holds,Defined,eval] at ng
  have nn : jp ≠ 0 := by intro h; apply ng; rw [cp,h]; simp
  have denom (x : ℂ) (hx : Defined Interp.complex (Function.update env "x" x) rule10_powerLogBinomialNondegenerate.body) : env "d" + env "e" * x ^ jn ≠ 0 := by
    intro zz
    simpl [rule10_powerLogBinomialNondegenerate,Defined,eval,Interp.complex,hm,hn,hp,nextm,nextn,zz,zero_zpow jp nn] at hx
  have nj : jn ≠ 0 := by
    have g := old (.ne (.var "n") (.int 0)) (by simp [rule10_powerLogBinomialNondegenerate]); simpl [Cond.Holds,Defined,eval] at g
    intro n0; exact g (by rw [cn,n0]; simp)
  have g1 := old _ (show rule10_powerLogBinomialNondegenerate.conditions[1]! ∈ rule10_powerLogBinomialNondegenerate.conditions by simp [rule10_powerLogBinomialNondegenerate])
  simpl [rule10_powerLogBinomialNondegenerate,Cond.Holds,Defined,eval] at g1
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule10_powerLogBinomialNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    all_goals
      filter_upwards [source] with v hv
      have dd := denom v hv
      simpl [rule10_powerLogBinomialNondegenerate,Defined,eval,Interp.complex,hm,hn,hp,nextm,nextn,dd] at hv ⊢
      all_goals grind
  · filter_upwards [source] with v hv
    have dd := denom v hv
    simpl [rule10_powerLogBinomialNondegenerate,Defined,eval,Interp.complex,hm,hn,hp,nextm,nextn,recEnv,dd,g1] at hv ⊢
    all_goals grind
  · have cases := guard (.or (Toolkit.z "e") (Toolkit.z "b")) (by simp [Toolkit.flatWeighted])
    simpl [Toolkit.z,Cond.Holds,Defined,eval] at cases
    have ht := source.self_of_nhds
    have baseOK : env "f"*t ≠ 0 ∨ 0 ≤ jm+1 := by
      simpl [rule10_powerLogBinomialNondegenerate,Defined,eval,Interp.complex,hm,hn,hp,nextm,nextn] at ht
      by_cases neg : jm+1 < 0
      · left; apply mul_ne_zero g1.1; grind
      · right; omega
    have hmk : (jm:ℂ)+1 ≠ 0 := by simpa [cm] using g1.2
    rcases cases with he|hb
    · have H := S3.prim (env "f") t (env "a"+env "b"*Complex.log (env "c"*(env "d")^jp)) jm g1.1 hmk baseOK
      rw [← cm] at H
      simpa [rule10_powerLogBinomialNondegenerate,eval,Interp.complex,hm,hn,hp,nextm,nextn,recEnv,he] using H
    · have H := S3.prim (env "f") t (env "a") jm g1.1 hmk baseOK
      rw [← cm] at H
      simpa [rule10_powerLogBinomialNondegenerate,eval,Interp.complex,hm,hn,hp,nextm,nextn,recEnv,hb] using H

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
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule10_powerLogBinomialNondegenerate_real : rule10_powerLogBinomialNondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule10_powerLogBinomialNondegenerate.conditions rule10_powerLogBinomialNondegenerate.body rule10_powerLogBinomialNondegenerate.result rule10_powerLogBinomialNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have hA0 := hc (.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule10_powerLogBinomialNondegenerate])
  simp [Cond.Holds, Defined, eval] at hA0
  have hp0 : env "p" ≠ 0 := by have h := hc (.ne (.var "p") (.int 0)) (by simp [rule10_powerLogBinomialNondegenerate]); simpa [Cond.Holds, Defined, eval] using h
  have hn0 : env "n" ≠ 0 := by have h := hc (.ne (.var "n") (.int 0)) (by simp [rule10_powerLogBinomialNondegenerate]); simpa [Cond.Holds, Defined, eval] using h
  rcases hk_m : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule10_powerLogBinomialNondegenerate, Defined, eval, Interp.real, hm1, hk_m, -Real.log_eq_zero] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | jn
  · exfalso
    have h := hF.self_of_nhds
    simp [rule10_powerLogBinomialNondegenerate, Defined, eval, Interp.real, hm1, hk_m, hk_n, -Real.log_eq_zero] at h
  have h_n : env "n" = (jn : ℝ) := (intValue?_eq _ _).1 hk_n
  rcases hk_p : intValue? (env "p") with _ | jp
  · exfalso
    have h := hF.self_of_nhds
    simp [rule10_powerLogBinomialNondegenerate, Defined, eval, Interp.real, hm1, hk_m, hk_n, hk_p, -Real.log_eq_zero] at h
  have h_p : env "p" = (jp : ℝ) := (intValue?_eq _ _).1 hk_p
  have em1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have en1 : intValue? (env "n" + -1 * 1) = some (jn - 1) := (intValue?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have en1' : intValue? (env "n" + -1) = some (jn - 1) := (intValue?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have hjp0 : jp ≠ 0 := by intro h; apply hp0; rw [h_p, h]; simp
  have hjn0 : jn ≠ 0 := by intro h; apply hn0; rw [h_n, h]; simp
  have hEne : ∀ w : ℝ, 0 < env "c" * (env "d" + env "e" * w ^ jn) ^ jp → (env "d" + env "e" * w ^ jn) ≠ 0 := by
    intro w h h0; rw [h0, zero_zpow jp hjp0, mul_zero] at h; exact lt_irrefl 0 h
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule10_powerLogBinomialNondegenerate.body →
      (k < 0 → env "f" ≠ 0 ∧ w ≠ 0) ∧ 0 < env "c" * (env "d" + env "e" * w ^ jn) ^ jp ∧ (jn < 0 → w ≠ 0) := by
    intro w h
    simp [rule10_powerLogBinomialNondegenerate, Defined, eval, Interp.real, hk_m, hk_n, hk_p, em1, en1, en1', hm1, -Real.log_eq_zero] at h
    first | tauto | (trace_state; sorry)
  have hw0 : ∀ w, Defined Interp.real (Function.update env "x" w) rule10_powerLogBinomialNondegenerate.body → (jn - 1 < 0 → w ≠ 0) := by
    intro w hw h
    obtain ⟨_, _, h3⟩ := hBody w hw
    exact h3 (by omega)
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule10_powerLogBinomialNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3⟩ := hBody w hw
    have h4 := hw0 w hw
    simp [Defined, eval, Interp.real, hk_m, hk_n, hk_p, em1, en1, en1', hm1, -Real.log_eq_zero, hEne w h2]
    exact ⟨⟨fun h => h4 (by omega), fun h => h1 (by omega)⟩, h3⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3⟩ := hBody w hw
    simp [rule10_powerLogBinomialNondegenerate, Defined, eval, Interp.real, recEnv, hk_m, hk_n, hk_p, em1, en1, en1', hm1, -Real.log_eq_zero, h2, hA0, hEne w h2]
    exact ⟨fun h => (h1 (by omega)).2, h3⟩
  · simp only [rule10_powerLogBinomialNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨h1, hp2', h3⟩ := hBody t hF.self_of_nhds
    have hE0 := hEne t hp2'
    have hft : env "f" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (h1 h).1 (h1 h).2)
      · exact Or.inr (by omega)
    have hft1 : env "f" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hft with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have htn : t ≠ 0 ∨ 0 ≤ jn := by
      by_cases h : jn < 0
      · exact Or.inl (h3 h)
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") (t ^ (jn - 1) * (env "f" * t) ^ (k + 1) * (env "d" + env "e" * t ^ jn)⁻¹) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hk_m, hk_n, hk_p, em1, en1, en1', hm1, -Real.log_eq_zero]
    have hEF : eval Interp.real (Function.update env "x" t) rule10_powerLogBinomialNondegenerate.body = (env "f" * t) ^ k * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t ^ jn) ^ jp)) := by
      simp [rule10_powerLogBinomialNondegenerate, eval, Interp.real, hk_m, hk_n, hk_p, em1, en1, en1', hm1, -Real.log_eq_zero]
    have hfun : (fun w => eval Interp.real (recEnv env (rule10_powerLogBinomialNondegenerate.integrals.map (·.1)) Φ "x" w) rule10_powerLogBinomialNondegenerate.result) =
        fun w => (env "f" * w) ^ (k + 1) * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * w ^ jn) ^ jp)) * (env "f" * (env "m" + 1))⁻¹ + -1 * env "b" * env "e" * env "n" * env "p" * (env "f" * (env "m" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rule10_powerLogBinomialNondegenerate, eval, Interp.real, recEnv, hk_m, hk_n, hk_p, em1, en1, en1', hm1, -Real.log_eq_zero, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hlin : HasDerivAt (fun w => env "f" * w) (env "f") t := by
      simpa using (hasDerivAt_id t).const_mul (env "f")
    have hFp := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hft1) hlin
    have hEd : HasDerivAt (fun w => (env "d" + env "e" * w ^ jn)) (env "e" * ((jn : ℝ) * t ^ (jn - 1))) t :=
      ((hasDerivAt_zpow jn t htn).const_mul _).const_add _
    have hL2 := (Toolkit.hasDerivAt_log_monomial (env "c") (env "d" + env "e" * t ^ jn) jp hp2').comp t hEd
    have hΛ := (hL2.const_mul (env "b")).const_add (env "a")
    refine (((hFp.mul hΛ).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    rw [Toolkit.real_zpow_succ_of _ _ hft]
    generalize (env "f" * t) ^ k = Fk
    generalize t ^ (jn - 1) = Tn
    generalize (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t ^ jn) ^ jp)) = Lm
    simp only [div_eq_mul_inv]
    generalize hEe : (env "d" + env "e" * t ^ jn) = E at hE0 ⊢
    simp only [h_m, h_n, h_p] at *
    try casesm* _ ∧ _
    field_simp
    push_cast
    ring

end

section
open OSR OSR.Calculus

/-- integration.power_log_binomial_nondegenerate_constant_log_term over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem rule10_powerLogBinomialNondegenerateConstantLogTerm_real : rule10_powerLogBinomialNondegenerateConstantLogTerm.Holds .real := by
  show logBinWeightedNondegRestricted.Holds .real
  show AntiderivRecHolds Interp.real "x" logBinWeightedNondegRestricted.conditions logBinWeightedNondegRestricted.body logBinWeightedNondegRestricted.result logBinWeightedNondegRestricted.integrals
  intro env hc t hF
  exact (show AntiderivRecHolds Interp.real "x" rule10_powerLogBinomialNondegenerate.conditions rule10_powerLogBinomialNondegenerate.body rule10_powerLogBinomialNondegenerate.result rule10_powerLogBinomialNondegenerate.integrals from rule10_powerLogBinomialNondegenerate_real) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- rubi_3_4_r2 with NeQ[d, 0] (numerically checked) -/
def rule3_nondegenerate : CRule where
  id := "integration.rubi_3_4_r2_nondegenerate"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:2"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (-1))))) (.var "p")))))) (.var "q"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (-1))))) (.var "p")))))) (.var "q"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "p")) (.var "q")) (.pow (.var "d") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (-1))))) (.var "p")))))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p", "q"]
  conditions := [.int (.var "q"),
    .gt (.var "q") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 9062
  description := "rubi_3_4_r2 with NeQ[d, 0] (numerically checked)"
  provenance := migrated "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:2" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#2"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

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
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **3.4 #2** with `d ≠ 0` and `q > 0`, over ℝ: `d/dx log (c (d + e/x)^p) = -e p / (x (d x + e))`. -/
theorem rule3_nondegenerate_real : rule3_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule3_nondegenerate.conditions rule3_nondegenerate.body
    rule3_nondegenerate.result rule3_nondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have hd0 : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rule3_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hg := hc (.gt (.var "q") (.int 0)) (by simp [rule3_nondegenerate])
  rcases hkp : intValue? (env "p") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule3_nondegenerate, Defined, eval, Interp.real, hkp, hm1] at h
  rcases hkq : intValue? (env "q") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule3_nondegenerate, Defined, eval, Interp.real, hkp, hkq, hm1] at h
  have h_p : env "p" = (j : ℝ) := (intValue?_eq _ _).1 hkp
  have h_q : env "q" = (q : ℝ) := (intValue?_eq _ _).1 hkq
  have hq : 0 < q := by
    simp only [Cond.Holds, Defined, eval, true_and] at hg
    rw [h_q] at hg
    have h' : Interp.real.lt ((((0 : ℤ)) : ℚ) : ℝ) ((q : ℚ) : ℝ) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (Interp.real_lt_rat _ _).1 h'
  have hq0 : ¬ q < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have e1 : intValue? (env "q" + -1 * 1) = some (q - 1) := (intValue?_eq _ _).2 (by rw [h_q]; push_cast; ring)
  have e1' : intValue? (env "q" + -1) = some (q - 1) := (intValue?_eq _ _).2 (by rw [h_q]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule3_nondegenerate.body →
      (¬w = 0 ∧ (j < 0 → ¬env "d" + env "e" * w⁻¹ = 0)) ∧ 0 < env "c" * (env "d" + env "e" * w⁻¹) ^ j := by
    intro w h
    simp [rule3_nondegenerate, Defined, eval, Interp.real, hkp, hkq, hm1, hq0] at h
    exact h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule3_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [Defined, eval, Interp.real, hkp, e1, e1', hm1, hq1]
    exact ⟨hD w hw, (hD w hw).1.1⟩
  · filter_upwards [hF] with w hw
    simp [rule3_nondegenerate, Defined, eval, Interp.real, recEnv, hkp, hkq, hm1, hq0, hd0]
    exact hD w hw
  · simp only [rule3_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨⟨ht0, -⟩, hpos⟩ := hD t hF.self_of_nhds
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t⁻¹) ^ j)) ^ (q - 1) * t⁻¹) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkp, e1, e1', hm1]
    have hEF : eval Interp.real (Function.update env "x" t) rule3_nondegenerate.body = (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t⁻¹) ^ j)) ^ q := by
      simp [rule3_nondegenerate, eval, Interp.real, hkp, hkq, hm1]
    set di := (env "d")⁻¹ with hdi_def
    have hdd : env "d" * di = 1 := by rw [hdi_def]; exact mul_inv_cancel₀ hd0
    have hfun : (fun w => eval Interp.real (recEnv env (rule3_nondegenerate.integrals.map (·.1)) Φ "x" w) rule3_nondegenerate.result) =
        fun w => (env "e" + env "d" * w) * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * w⁻¹) ^ j)) ^ q * di +
          env "b" * env "e" * env "p" * env "q" * di * Φ "I1" w := by
      funext w
      simp [rule3_nondegenerate, eval, Interp.real, recEnv, hkp, hkq, hm1, hdi_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hB : HasDerivAt (fun w => env "d" + env "e" * w⁻¹) (env "e" * (-(t ^ 2)⁻¹)) t :=
      ((hasDerivAt_inv ht0).const_mul (env "e")).const_add (env "d")
    have hL := (Toolkit.hasDerivAt_log_monomial (env "c") (env "d" + env "e" * t⁻¹) j hpos).comp t hB
    have hZ := Toolkit.mul_div_of_log_monomial (env "c") (env "d" + env "e" * t⁻¹) j hpos
    have hA : HasDerivAt (fun w => env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * w⁻¹) ^ j))
        (env "b" * ((j : ℝ) / (env "d" + env "e" * t⁻¹) * (env "e" * (-(t ^ 2)⁻¹)))) t :=
      (hL.const_mul (env "b")).const_add (env "a")
    have hAq := HasDerivAt.comp t (hasDerivAt_zpow q _ (Or.inr (by omega))) hA
    have hlin : HasDerivAt (fun w => env "e" + env "d" * w) (env "d") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "e")
    refine (((hlin.mul hAq).mul_const di).add (hΦ'.const_mul (env "b" * env "e" * env "p" * env "q" * di))).congr_deriv ?_
    simp only [Function.comp_def]
    have hAq1 : (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t⁻¹) ^ j)) ^ q =
        (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t⁻¹) ^ j)) ^ (q - 1) *
          (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t⁻¹) ^ j)) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    have ht2 : (t ^ 2)⁻¹ = t⁻¹ ^ 2 := by rw [inv_pow]
    have hT : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0
    rw [hAq1, ht2]
    generalize (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t⁻¹) ^ j)) ^ (q - 1) = Aq1
    generalize (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t⁻¹) ^ j)) = A
    generalize (j : ℝ) / (env "d" + env "e" * t⁻¹) = Z at hZ ⊢
    generalize t⁻¹ = Ti at hZ hT ⊢
    clear_value di
    simp only [h_p, h_q] at hdd ⊢
    linear_combination (-Aq1 * env "b" * di * (q : ℝ) * (Ti * env "d" * t + Ti * env "e" - env "d")) * hZ +
      (-Aq1 * env "b" * env "d" * di * (q : ℝ) * (-Z * env "d" + (j : ℝ))) * hT + (A * Aq1) * hdd

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.4 #4: rewriting as the same integral. -/
theorem rubi34r4_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule7.conditions
      rule7.body rule7.result
      rule7.integrals := by
  intro env _ t hF
  simp [rule7, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule7_fractional_real : rule7.HoldsF .real :=
  rubi34r4_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule7_fractional_complex : rule7.HoldsF .complex :=
  rubi34r4_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 3.4 #11: rewriting as the same integral. -/
theorem rubi34r11_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule15.conditions
      rule15.body rule15.result
      rule15.integrals := by
  intro env _ t hF
  simp [rule15, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule15_fractional_real : rule15.HoldsF .real :=
  rubi34r11_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule15_fractional_complex : rule15.HoldsF .complex :=
  rubi34r11_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 3.4 #15: rewriting as the same integral. -/
theorem rubi34r15_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule19.conditions
      rule19.body rule19.result
      rule19.integrals := by
  intro env _ t hF
  simp [rule19, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule19_fractional_real : rule19.HoldsF .real :=
  rubi34r15_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule19_fractional_complex : rule19.HoldsF .complex :=
  rubi34r15_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 3.4 #17: rewriting as another integral. -/
theorem rubi34r17_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule21.conditions
      rule21.body rule21.result
      rule21.integrals := by
  intro env hcs t hF
  simp [rule21, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, ⟨⟨hbc, hbd⟩, hbe⟩, hbf⟩ := hF
  obtain ⟨hi1, hi2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := lc.ln_ne _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbf h1
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * P.pow t n) p)) q = W1 at *
  generalize I.ln (c * P.pow (d + e * P.pow t n) p) = ln1 at *
  generalize P.pow (d + e * P.pow t n) p = W2 at *
  generalize P.pow (f + g * t) r = W3 at *
  generalize P.pow t m = W4 at *
  generalize P.pow t n = W5 at *
  generalize hz2 : f + g * t = z2 at *
  generalize hz4 : d + e * W5 = z4 at *
  generalize hz6 : a + b * ln1 = z6 at *
  field_simp

theorem rule21_fractional_real : rule21.HoldsF .real :=
  rubi34r17_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real

omit [CharZero 𝕜] in
/-- 3.4 #18: rewriting as the same integral. -/
theorem rubi34r18_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule23.conditions
      rule23.body rule23.result
      rule23.integrals := by
  intro env _ t hF
  simp [rule23, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule23_fractional_real : rule23.HoldsF .real :=
  rubi34r18_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule23_fractional_complex : rule23.HoldsF .complex :=
  rubi34r18_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 3.4 #2: lowering `q` by 1. -/
theorem rubi34r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule3_nondegenerate.conditions
      rule3_nondegenerate.body rule3_nondegenerate.result
      rule3_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule3_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_of_closed_neg_one hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow (d + e * x⁻¹) p)) (q + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.ln (c * P.pow (d + e * v⁻¹) p)) hbd.self_of_nhds
    (((chain (f := fun v => c * P.pow (d + e * v⁻¹) p) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => d + e * v⁻¹) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_inv hba0).const_mul _).const_add _)).const_mul _)).const_mul
    _).const_add _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow (d + e * t⁻¹) p)) (q + (-1)) = P.pow
    (a + b * I.ln (c * P.pow (d + e * t⁻¹) p)) q / (a + b * I.ln (c * P.pow (d + e * t⁻¹) p)) ^ 1 := by
    rw [K.pow_shift hbd0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 hp1
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t⁻¹) p)) (q + (-1)) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t⁻¹) p)) q = W2 at *
  generalize I.ln (c * P.pow (d + e * t⁻¹) p) = ln1 at *
  generalize P.pow (d + e * t⁻¹) p = W3 at *
  generalize hz2 : d + e * t⁻¹ = z2 at *
  generalize hz4 : a + b * ln1 = z4 at *
  field_simp
  subst hz2 hz4
  grind

theorem rule3_nondegenerate_fractional_real : rule3_nondegenerate.HoldsF .real :=
  rubi34r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real OrdCalc.real

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule9_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule9.x rule9.conditions rule9.body rule9.result
      rule9.integrals rule9.substs :=
  antiderivSubstHoldsF_power K A "n" (by decide) (fun _ hc => ne_zero_of_ne (hc _
  (List.mem_of_getElem? (i := 9) rfl)))
    fun env hc hn v hv => .mul_right (.power K A hv (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn)
    (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) (.pow (.app2 _ (.var
    rfl) (.app2 _ (.var rfl) .power_self)) (.var rfl) (by decide)))))) (.var rfl) (by decide))

theorem rule9_fractional_real : CRule.HoldsF rule9 .real :=
  rule9_substF PowerCalc.real PowerAlg.real

theorem rule9_fractional_complex : CRule.HoldsF rule9 .complex :=
  rule9_substF PowerCalc.complex PowerAlg.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule2_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body rule2.result rule2.integrals := by
  refine L.reduction (derivative% rule2) rfl (by decide) fun env hc x hF => ?_
  simp only [rule2, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "p" = p at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hp2 := L.shift (v := d + e * P.pow x n) (e := p + -1) (r := P.pow (d + e * P.pow x n) p
      * (d + e * P.pow x n)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2]
  refine ⟨⟨H6, H6, (L.pow.ne_zero _ _ H7)⟩, ⟨⟨⟨H6, H7⟩, H8⟩, fun _ => FnDeriv.ln lc H8 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * P.pow x n) p ≠ 0 := (L.pow_ne H7)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hx3 : d + e * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow x n = X1 at *
  generalize P.pow (d + e * X1) p = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize eD1 : d + e * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule2_v2fractional_real : CRule.HoldsFX rule2.heads rule2 .real :=
  ⟨by simp [Supported, rule2.heads], fun E _ =>
    rule2_reduction (Laws.realWith E) (LogCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule2_v2fractional_complex : CRule.HoldsFX rule2.heads rule2 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule2.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule2_reduction (Laws.offLog E) (LogCalc.offLog E)

theorem rule4_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals := by
  refine L.reduction (derivative% rule4) rfl (by decide) fun env hc x hF => ?_
  simp only [rule4, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "q" = q at *
  obtain ⟨⟨k1, rfl⟩, Hg1, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hp2 := L.shift (v := d + e * P.pow x n) (e := p + -1) (r := P.pow (d + e * P.pow x n) p
      * (d + e * P.pow x n)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2]
  have hp3 := L.int_pow (v := a + b * I.ln (c * P.pow (d + e
      * P.pow x n) p)) (e := (k1 : 𝕜)) (r := (a + b * I.ln (c * P.pow (d + e
      * P.pow x n) p)) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hz1 : (a + b * I.ln (c * P.pow (d + e * P.pow x n) p)) ^ (k1 - 1) = (a + b * I.ln (c
      * P.pow (d + e * P.pow x n) p)) ^ k1 * (a + b * I.ln (c * P.pow (d + e
      * P.pow x n) p))⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := a + b * I.ln (c * P.pow (d + e
      * P.pow x n) p)) (e := (k1 : 𝕜) + -1) (r := (a + b * I.ln (c * P.pow (d + e
      * P.pow x n) p)) ^ k1 * (a + b * I.ln (c * P.pow (d + e
      * P.pow x n) p))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz1)
  have hp5 := L.int_pow (v := a + b * I.ln (c * P.pow (d + e * P.pow x n) p)) (e := (k1 : 𝕜) + -1
      * 1) (r := (a + b * I.ln (c * P.pow (d + e * P.pow x n) p)) ^ k1 * (a + b * I.ln (c
      * P.pow (d + e * P.pow x n) p))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz1)
  simp only [hp3.2, hp4.2, hp5.2]
  refine ⟨⟨⟨H7, ⟨⟨H7, H8⟩, H9⟩, hp5.1⟩, H7, (L.pow.ne_zero _ _ H8)⟩, ⟨⟨⟨⟨H7, H8⟩, H9⟩, hp3.1⟩,
      fun _ => FnDeriv.ln lc H9 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * P.pow x n) p ≠ 0 := (L.pow_ne H8)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx3 : a + b * I.ln (c * P.pow (d + e * P.pow x n) p) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx4 : d + e * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow x n = X1 at *
  generalize P.pow (d + e * X1) p = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize (a + b * I.ln (c * P.pow (d + e * X1) p)) ^ k1 = X4 at *
  generalize eD1 : a + b * I.ln (c * P.pow (d + e * X1) p) = D1 at *
  generalize eD2 : d + e * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨by simp [Supported, rule4.heads], fun E _ =>
    rule4_reduction (Laws.realWith E) (LogCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule4.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule4_reduction (Laws.offLog E) (LogCalc.offLog E)

theorem rule4_listRule3_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule4_listRule3.conditions rule4_listRule3.body
        rule4_listRule3.result rule4_listRule3.integrals := by
  refine L.reduction (derivative% rule4_listRule3) rfl (by decide) fun env hc x hF => ?_
  simp only [rule4_listRule3, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "q" = q at *
  obtain ⟨⟨k1, rfl⟩, Hg1, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hp2 := L.shift (v := d + e * P.pow x n) (e := p + -1) (r := P.pow (d + e * P.pow x n) p
      * (d + e * P.pow x n)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2]
  have hp3 := L.int_pow (v := a + b * I.ln (c * P.pow (d + e
      * P.pow x n) p)) (e := (k1 : 𝕜)) (r := (a + b * I.ln (c * P.pow (d + e
      * P.pow x n) p)) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hz1 : (a + b * I.ln (c * P.pow (d + e * P.pow x n) p)) ^ (k1 - 1) = (a + b * I.ln (c
      * P.pow (d + e * P.pow x n) p)) ^ k1 * (a + b * I.ln (c * P.pow (d + e
      * P.pow x n) p))⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := a + b * I.ln (c * P.pow (d + e
      * P.pow x n) p)) (e := (k1 : 𝕜) + -1) (r := (a + b * I.ln (c * P.pow (d + e
      * P.pow x n) p)) ^ k1 * (a + b * I.ln (c * P.pow (d + e
      * P.pow x n) p))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz1)
  have hp5 := L.int_pow (v := a + b * I.ln (c * P.pow (d + e * P.pow x n) p)) (e := (k1 : 𝕜) + -1
      * 1) (r := (a + b * I.ln (c * P.pow (d + e * P.pow x n) p)) ^ k1 * (a + b * I.ln (c
      * P.pow (d + e * P.pow x n) p))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz1)
  simp only [hp3.2, hp4.2, hp5.2]
  refine ⟨⟨⟨H7, ⟨⟨H7, H8⟩, H9⟩, hp5.1⟩, H7, (L.pow.ne_zero _ _ H8)⟩, ⟨⟨⟨⟨H7, H8⟩, H9⟩, hp3.1⟩,
      fun _ => FnDeriv.ln lc H9 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * P.pow x n) p ≠ 0 := (L.pow_ne H8)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx3 : a + b * I.ln (c * P.pow (d + e * P.pow x n) p) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx4 : d + e * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow x n = X1 at *
  generalize P.pow (d + e * X1) p = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize (a + b * I.ln (c * P.pow (d + e * X1) p)) ^ k1 = X4 at *
  generalize eD1 : a + b * I.ln (c * P.pow (d + e * X1) p) = D1 at *
  generalize eD2 : d + e * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule4_listRule3_v2fractional_real :
    CRule.HoldsFX rule4_listRule3.heads rule4_listRule3 .real :=
  ⟨by simp [Supported, rule4_listRule3.heads], fun E _ =>
    rule4_listRule3_reduction (Laws.realWith E) (LogCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule4_listRule3_v2fractional_complex :
    CRule.HoldsFX rule4_listRule3.heads rule4_listRule3 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule4_listRule3.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule4_listRule3_reduction (Laws.offLog E) (LogCalc.offLog E)

theorem rule12_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule12.conditions rule12.body rule12.result rule12.integrals := by
  refine L.reduction (derivative% rule12) rfl (by decide) fun env hc x hF => ?_
  simp only [rule12, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d,
      env "e" = e, env "n" = n, env "p" = p, env "q" = q at *
  obtain ⟨⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨H10, ⟨⟨H11, H12⟩, H13⟩, H14⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hp2 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.int_pow (v := f) (e := (k2 : 𝕜)) (r := f ^ k2) k2 (H2)
      (by ring) (rfl)
  have hp4 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : x ^ (k2 - 1) = x ^ k2
      * x⁻¹ := zpow_shift (n := k2) (L.pow.ne_zero _ _ H11) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.int_pow (v := x) (e := (k2 : 𝕜) + -1) (r := x ^ k2
      * x⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (hz1)
  have hb1 : (f * x) ^ k2 = f ^ k2 * x ^ k2 := by
    rw [show f * x = f * x by ring, mul_zpow]
  have hp6 := L.shift (v := f * x) (e := m + (k2 : 𝕜)) (r := P.pow (f * x) m * (f ^ k2
      * x ^ k2)) 1 k2 H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2] at H12 H13 H14 ⊢
  have hp7 := L.shift (v := d + e * x ^ k2) (e := p + -1) (r := P.pow (d + e * x ^ k2) p * (d + e
      * x ^ k2)⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp7.2]
  have hp8 := L.int_pow (v := a + b * I.ln (c * P.pow (d + e
      * x ^ k2) p)) (e := (k1 : 𝕜)) (r := (a + b * I.ln (c * P.pow (d + e
      * x ^ k2) p)) ^ k1) k1 (L.pow.ne_zero _ _ H14)
      (by ring) (rfl)
  have hz2 : (a + b * I.ln (c * P.pow (d + e * x ^ k2) p)) ^ (k1 - 1) = (a + b * I.ln (c
      * P.pow (d + e * x ^ k2) p)) ^ k1 * (a + b * I.ln (c * P.pow (d + e
      * x ^ k2) p))⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H14) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp9 := L.int_pow (v := a + b * I.ln (c * P.pow (d + e
      * x ^ k2) p)) (e := (k1 : 𝕜) + -1) (r := (a + b * I.ln (c * P.pow (d + e * x ^ k2) p)) ^ k1
      * (a + b * I.ln (c * P.pow (d + e * x ^ k2) p))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H14))
      (by push_cast; ring) (hz2)
  have hp10 := L.int_pow (v := a + b * I.ln (c * P.pow (d + e * x ^ k2) p)) (e := (k1 : 𝕜) + -1
      * 1) (r := (a + b * I.ln (c * P.pow (d + e * x ^ k2) p)) ^ k1 * (a + b * I.ln (c
      * P.pow (d + e * x ^ k2) p))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H14))
      (by push_cast; ring) (hz2)
  simp only [hp8.2, hp9.2, hp10.2]
  have hn1 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : f * (m + 1) ≠ 0 := by
    rw [show f * (m + 1) = f * (m + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  have hn3 : f ^ k2 * (m + 1) ≠ 0 := by
    rw [show f ^ k2 * (m + 1) = f ^ k2 * (m + 1) by ring]
    exact mul_ne_zero ((zpow_ne_zero k2 H2)) (hn1)
  refine ⟨⟨⟨hp6.1, ⟨⟨hp1.1, H12⟩, H13⟩, hp10.1⟩, hp1.1, (L.pow.ne_zero _ _ H12)⟩, ⟨⟨⟨⟨hp2.1,
      ⟨⟨hp1.1, H12⟩, H13⟩, hp8.1⟩, hn2⟩, hp3.1, hn3⟩, fun _ => FnDeriv.ln lc H13 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * x ^ k2) p ≠ 0 := (L.pow_ne H12)
  have hx2 : f ^ k2 ≠ 0 := (zpow_ne_zero k2 H2)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx4 : a + b * I.ln (c * P.pow (d + e * x ^ k2) p) ≠ 0 := (L.pow.ne_zero _ _ H14)
  have hx5 : d + e * x ^ k2 ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k2 = X2 at *
  generalize f ^ k2 = X3 at *
  generalize P.pow (d + e * X2) p = X4 at *
  generalize I.ln (c * X4) = X5 at *
  generalize (a + b * I.ln (c * P.pow (d + e * X2) p)) ^ k1 = X6 at *
  generalize eD1 : a + b * I.ln (c * P.pow (d + e * X2) p) = D1 at *
  generalize eD2 : d + e * X2 = D2 at *
  generalize eD3 : m + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule12_v2fractional_real : CRule.HoldsFX rule12.heads rule12 .real :=
  ⟨by simp [Supported, rule12.heads], fun E _ =>
    rule12_reduction (Laws.realWith E) (LogCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule12_v2fractional_complex : CRule.HoldsFX rule12.heads rule12 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule12.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule12_reduction (Laws.offLog E) (LogCalc.offLog E)

theorem rule12_listRule9_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule12_listRule9.conditions rule12_listRule9.body
        rule12_listRule9.result rule12_listRule9.integrals := by
  refine L.reduction (derivative% rule12_listRule9) rfl (by decide) fun env hc x hF => ?_
  simp only [rule12_listRule9, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d,
      env "e" = e, env "n" = n, env "p" = p, env "q" = q at *
  obtain ⟨⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨H10, ⟨⟨H11, H12⟩, H13⟩, H14⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hp2 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.int_pow (v := f) (e := (k2 : 𝕜)) (r := f ^ k2) k2 (H2)
      (by ring) (rfl)
  have hp4 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : x ^ (k2 - 1) = x ^ k2
      * x⁻¹ := zpow_shift (n := k2) (L.pow.ne_zero _ _ H11) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.int_pow (v := x) (e := (k2 : 𝕜) + -1) (r := x ^ k2
      * x⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (hz1)
  have hb1 : (f * x) ^ k2 = f ^ k2 * x ^ k2 := by
    rw [show f * x = f * x by ring, mul_zpow]
  have hp6 := L.shift (v := f * x) (e := m + (k2 : 𝕜)) (r := P.pow (f * x) m * (f ^ k2
      * x ^ k2)) 1 k2 H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2] at H12 H13 H14 ⊢
  have hp7 := L.shift (v := d + e * x ^ k2) (e := p + -1) (r := P.pow (d + e * x ^ k2) p * (d + e
      * x ^ k2)⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp7.2]
  have hp8 := L.int_pow (v := a + b * I.ln (c * P.pow (d + e
      * x ^ k2) p)) (e := (k1 : 𝕜)) (r := (a + b * I.ln (c * P.pow (d + e
      * x ^ k2) p)) ^ k1) k1 (L.pow.ne_zero _ _ H14)
      (by ring) (rfl)
  have hz2 : (a + b * I.ln (c * P.pow (d + e * x ^ k2) p)) ^ (k1 - 1) = (a + b * I.ln (c
      * P.pow (d + e * x ^ k2) p)) ^ k1 * (a + b * I.ln (c * P.pow (d + e
      * x ^ k2) p))⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H14) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp9 := L.int_pow (v := a + b * I.ln (c * P.pow (d + e
      * x ^ k2) p)) (e := (k1 : 𝕜) + -1) (r := (a + b * I.ln (c * P.pow (d + e * x ^ k2) p)) ^ k1
      * (a + b * I.ln (c * P.pow (d + e * x ^ k2) p))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H14))
      (by push_cast; ring) (hz2)
  have hp10 := L.int_pow (v := a + b * I.ln (c * P.pow (d + e * x ^ k2) p)) (e := (k1 : 𝕜) + -1
      * 1) (r := (a + b * I.ln (c * P.pow (d + e * x ^ k2) p)) ^ k1 * (a + b * I.ln (c
      * P.pow (d + e * x ^ k2) p))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H14))
      (by push_cast; ring) (hz2)
  simp only [hp8.2, hp9.2, hp10.2]
  have hn1 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : f * (m + 1) ≠ 0 := by
    rw [show f * (m + 1) = f * (m + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  have hn3 : f ^ k2 * (m + 1) ≠ 0 := by
    rw [show f ^ k2 * (m + 1) = f ^ k2 * (m + 1) by ring]
    exact mul_ne_zero ((zpow_ne_zero k2 H2)) (hn1)
  refine ⟨⟨⟨hp6.1, ⟨⟨hp1.1, H12⟩, H13⟩, hp10.1⟩, hp1.1, (L.pow.ne_zero _ _ H12)⟩, ⟨⟨⟨⟨hp2.1,
      ⟨⟨hp1.1, H12⟩, H13⟩, hp8.1⟩, hn2⟩, hp3.1, hn3⟩, fun _ => FnDeriv.ln lc H13 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * x ^ k2) p ≠ 0 := (L.pow_ne H12)
  have hx2 : f ^ k2 ≠ 0 := (zpow_ne_zero k2 H2)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx4 : a + b * I.ln (c * P.pow (d + e * x ^ k2) p) ≠ 0 := (L.pow.ne_zero _ _ H14)
  have hx5 : d + e * x ^ k2 ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k2 = X2 at *
  generalize f ^ k2 = X3 at *
  generalize P.pow (d + e * X2) p = X4 at *
  generalize I.ln (c * X4) = X5 at *
  generalize (a + b * I.ln (c * P.pow (d + e * X2) p)) ^ k1 = X6 at *
  generalize eD1 : a + b * I.ln (c * P.pow (d + e * X2) p) = D1 at *
  generalize eD2 : d + e * X2 = D2 at *
  generalize eD3 : m + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule12_listRule9_v2fractional_real :
    CRule.HoldsFX rule12_listRule9.heads rule12_listRule9 .real :=
  ⟨by simp [Supported, rule12_listRule9.heads], fun E _ =>
    rule12_listRule9_reduction (Laws.realWith E) (LogCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule12_listRule9_v2fractional_complex :
    CRule.HoldsFX rule12_listRule9.heads rule12_listRule9 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule12_listRule9.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule12_listRule9_reduction (Laws.offLog E) (LogCalc.offLog E)

theorem rule18_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule18.conditions rule18.body rule18.result rule18.integrals := by
  refine L.reduction (derivative% rule18) rfl (by decide) fun env hc x hF => ?_
  simp only [rule18, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Smooth] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "r" = r, env "a" = a, env "b" = b, env "c" = c,
      env "d" = d, env "e" = e, env "n" = n, env "p" = p at *
  obtain ⟨-, -, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨H10, ⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := f + g * x) (e := r + 1) (r := P.pow (f + g * x) r * (f + g
      * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f + g * x) (e := r + 1 + -1) (r := P.pow (f + g * x) r) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := n + -1 * 1) (r := P.pow x n * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hp5 := L.shift (v := d + e * P.pow x n) (e := p + -1) (r := P.pow (d + e * P.pow x n) p
      * (d + e * P.pow x n)⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2]
  have hn1 : r + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : g * (r + 1) ≠ 0 := by
    rw [show g * (r + 1) = g * (r + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  refine ⟨⟨⟨hp4.1, hp1.1⟩, H11, (L.pow.ne_zero _ _ H12)⟩, ⟨⟨⟨⟨hp1.1, ⟨H11, H12⟩, H13⟩, hn2⟩, hn2⟩,
      fun _ => FnDeriv.ln lc H13 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * P.pow x n) p ≠ 0 := (L.pow_ne H12)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx3 : d + e * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn3 : r + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (f + g * x) r = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (d + e * X2) p = X3 at *
  generalize I.ln (c * X3) = X4 at *
  generalize eD1 : d + e * X2 = D1 at *
  generalize eD2 : r + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule18_v2fractional_real : CRule.HoldsFX rule18.heads rule18 .real :=
  ⟨by simp [Supported, rule18.heads], fun E _ =>
    rule18_reduction (Laws.realWith E) (LogCalc.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule18_v2fractional_complex : CRule.HoldsFX rule18.heads rule18 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule18.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule18_reduction (Laws.offLog E) (LogCalc.offLog E)

end

end OSR.Rubi.S3_4

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S3_4.rule10_powerLogBinomial_fractional_real : OSR.Rubi.S3_4.rule10_powerLogBinomial.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S3_4.rule10_powerLogBinomialNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S3_4.rule10_powerLogBinomial, OSR.Rubi.S3_4.rule10_powerLogBinomialNondegenerate, OSR.Toolkit.Statements.Helpers.integrationRec_v]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S3_4.rule10_powerLogBinomial, OSR.Toolkit.Statements.Helpers.integrationRec_v])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S3_4.rule10_powerLogBinomial, OSR.Toolkit.Statements.Helpers.integrationRec_v])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S3_4.rule10_powerLogBinomial, OSR.Toolkit.Statements.Helpers.integrationRec_v])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S3_4.rule10_powerLogBinomialNondegenerate_fractional_real

theorem OSR.Rubi.S3_4.rule10_powerLogBinomial_real : OSR.Rubi.S3_4.rule10_powerLogBinomial.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S3_4.rule10_powerLogBinomialNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S3_4.rule10_powerLogBinomial, OSR.Rubi.S3_4.rule10_powerLogBinomialNondegenerate, OSR.Toolkit.Statements.Helpers.integrationRec_v]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S3_4.rule10_powerLogBinomial, OSR.Toolkit.Statements.Helpers.integrationRec_v])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S3_4.rule10_powerLogBinomial, OSR.Toolkit.Statements.Helpers.integrationRec_v])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S3_4.rule10_powerLogBinomial, OSR.Toolkit.Statements.Helpers.integrationRec_v])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S3_4.rule10_powerLogBinomialNondegenerate_real

theorem OSR.Rubi.S3_4.rule3_fractional_real : OSR.Rubi.S3_4.rule3.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S3_4.rule3_nondegenerate) rfl []
    (by simp [OSR.Rubi.S3_4.rule3, OSR.Rubi.S3_4.rule3_nondegenerate]) (by simp)
    OSR.Rubi.S3_4.rule3_nondegenerate_fractional_real

theorem OSR.Rubi.S3_4.rule3_real : OSR.Rubi.S3_4.rule3.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S3_4.rule3_nondegenerate) rfl []
    (by simp [OSR.Rubi.S3_4.rule3, OSR.Rubi.S3_4.rule3_nondegenerate]) (by simp)
    OSR.Rubi.S3_4.rule3_nondegenerate_real
