module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Decide
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C3.S3.Lemmas
public import OSR.Rubi.C3.S3_2.Lemmas
public import OSR.Rubi.C3.S3_2_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.InverseFunctionPowers
public import OSR.Toolkit.LogarithmProducts
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Provenance
public import OSR.Toolkit.RealRule
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.WeakerConditions
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 3.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S3_2_3

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_3_2_3_r11 with non-degeneracy conditions (numerically checked) -/
def rule15_nondegenerate : CRule where
  id := "integration.rubi_3_2_3_r11_nondegenerate"; legacyId := some "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:11"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1))))))) (.var "n")) (.pow (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "g")) (.pow (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "A", "B", "C", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "C") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "e")) (.var "g"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "B") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))))) (.int 0),
    .ne (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int 0)]
  priority := 19326
  description := "RUBI 3.2.3 #11"
  provenance := migrated "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:11" "3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s.m#11"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_intCast
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 OSR.NextInv Filter Topology
open Lean.Parser.Tactic
local syntax "rn" simpArgs (location)? : tactic
macro_rules
| `(tactic| rn [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rule15_nondegenerate_real : rule15_nondegenerate.Holds .real := by
  apply chain rule15_nondegenerate.body (rule15_nondegenerate.integrals[0]!).2 (rule15_nondegenerate.substs[0]!).2 (coefficient rule15_nondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  rcases hn : intValue? (env "n") with _|kn
  · have ht := hF.self_of_nhds
    rn [rule15_nondegenerate, Cond.Holds, Defined, eval, Interp.real,hn] at ht
  have g0 := hc _ (show rule15_nondegenerate.conditions[0]! ∈ rule15_nondegenerate.conditions by simp [rule15_nondegenerate])
  rn [rule15_nondegenerate, Cond.Holds, Defined, eval, Interp.real] at g0
  have g1 := hc _ (show rule15_nondegenerate.conditions[1]! ∈ rule15_nondegenerate.conditions by simp [rule15_nondegenerate])
  rn [rule15_nondegenerate, Cond.Holds, Defined, eval, Interp.real] at g1
  have g2 := hc _ (show rule15_nondegenerate.conditions[2]! ∈ rule15_nondegenerate.conditions by simp [rule15_nondegenerate])
  rn [rule15_nondegenerate, Cond.Holds, Defined, eval, Interp.real] at g2
  let U := fun w:ℝ => env "d"+env "e"*w
  let V := fun w:ℝ => env "f"+env "g"*w
  let R := Real.sqrt (U t)
  let S := Real.sqrt (V t)
  have ht := hF.self_of_nhds
  rn [rule15_nondegenerate, Cond.Holds, Defined, eval, Interp.real, hn] at ht
  have rv : S≠0 := by tauto
  have arg : 0 < env "c"*R*S⁻¹ := by tauto
  have ru : R≠0 := by intro hh; simp [hh] at arg
  have up : 0<U t := Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm ru))
  have vp : 0<V t := Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm rv))
  have R2 : R^2=U t := Real.sq_sqrt up.le
  have S2 : S^2=V t := Real.sq_sqrt vp.le
  have den : env "A"+env "B"*t+env "C"*t^2≠0 := by tauto
  have dg : HasDerivAt (fun w => Real.sqrt (U w)*(Real.sqrt (V w))⁻¹)
      (((env "e"/(2*R))*S-R*(env "g"/(2*S)))/S^2) t := by
    have dU := (((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")).sqrt up.ne'
    have dV := (((hasDerivAt_id' t).const_mul (env "g")).const_add (env "f")).sqrt vp.ne'
    apply (dU.div dV rv).congr_deriv
    simp [R,S,U,V]
  have nearU : ∀ᶠ w in 𝓝 t, 0≤U w ∧ 0≤V w ∧ Real.sqrt (V w)≠0 := by
    filter_upwards [hF] with w hw
    rn [rule15_nondegenerate, Cond.Holds, Defined, eval, Interp.real,hn] at hw
    tauto
  have cA : ContinuousAt (fun u:ℝ => env "c"*u) (R*S⁻¹) := continuousAt_const.mul continuousAt_id
  have harg : 0<env "c"*(R*S⁻¹) := by rwa [←mul_assoc]
  have nearLog : ∀ᶠ u in 𝓝 (R*S⁻¹), 0<env "c"*u :=
    cA.tendsto.eventually (lt_mem_nhds harg)
  have nearI := eventually_ne_nhds (mul_ne_zero ru (inv_ne_zero rv))
  have hlog : kn<0 → env "a"+env "b"*Real.log (env "c"*(R*S⁻¹))≠0 := by rw [←mul_assoc]; tauto
  have nearV : kn<0 → ∀ᶠ u in 𝓝 (R*S⁻¹), env "a"+env "b"*Real.log (env "c"*u)≠0 := fun h =>
    (continuousAt_const.add (continuousAt_const.mul ((Real.continuousAt_log harg.ne').comp cA))).eventually_ne (hlog h)
  rn [rule15_nondegenerate, Cond.Holds, Defined, eval, Interp.real,coefficient,hn]
  refine ⟨g2,⟨nearU.mono (fun _ hw => hw.1),nearU.mono (fun _ hw => hw.2.1),nearU.mono (fun _ hw => hw.2.2)⟩,
    ⟨⟨nearLog,nearV⟩,nearI⟩,_,dg,?_⟩
  let T := env "A"+env "B"*t+env "C"*t^2
  let K := env "e"*env "f"+ -(env "d"*env "g")
  have knz : K≠0 := g2.2
  have tnz : T≠0 := den
  have eqD : R^2*S^2*env "C" = T*env "e"*env "g" := by
    rw [R2,S2]; dsimp [U,V,T]; linear_combination g0 - t*g1
  have diff : env "e"*S^2-env "g"*R^2=K := by rw [R2,S2]; dsimp [U,V,K]; ring
  have slp : ((env "e"/(2*R)*S-R*(env "g"/(2*S)))/S^2) = K/(2*R*S^3) := by
    rw [←diff]; field_simp [ru,rv]
  change (env "a"+env "b"*Real.log (env "c"*R*S⁻¹))^kn*T⁻¹ =
    2*env "e"*env "g"*(K⁻¹*(env "C")⁻¹)*((env "a"+env "b"*Real.log (env "c"*(R*S⁻¹)))^kn*(S*R⁻¹))*_
  rw [slp,←mul_assoc (env "c") R S⁻¹]
  generalize (env "a"+env "b"*Real.log (env "c"*R*S⁻¹))^kn=P
  field_simp [knz,tnz,ru,rv,g2.1]
  linear_combination P*eqD

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Lp37LogBoundary

def s9 (s : String) : ℂ := if s="b" ∨ s="c" ∨ s="e" ∨ s="f" ∨ s="h" ∨ s="p" ∨ s="q" ∨ s="r" then 1 else 0

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ (g + h x)^m log(e (f (a + b x)^p (c + d x)^q)^r), when h (m + 1) ≠ 0 and p, q, r ≠ 0 -/
def rule4_powerLogProductNondegenerate : CRule where
  id := "integration.power_log_product_nondegenerate"; legacyId := some "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r"))))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "p")) (.var "r")) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "q")) (.var "r")) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))), ("I2", .app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "m", "p", "q", "r"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "r") (.int 0)]
  priority := 9163
  description := "∫ (g + h x)^m log(e (f (a + b x)^p (c + d x)^q)^r), when h (m + 1) ≠ 0 and p, q, r ≠ 0"
  provenance := S3_2.Helpers.migrated "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:4" "3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s.m#4"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Lp37LogBoundary

/-- counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. Residual functions can be chosen affine with their prescribed slopes at this point. -/
theorem rule4_powerLogProductNondegenerate_counterexample_complex : ¬ rule4_powerLogProductNondegenerate.Holds .complex := by
  have cs : ∀ g ∈ rule4_powerLogProductNondegenerate.conditions, g.Holds Interp.complex s9 := by
    norm_num [rule4_powerLogProductNondegenerate, s9, Cond.Holds, Defined, eval, Interp.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update s9 "x" w) rule4_powerLogProductNondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [rule4_powerLogProductNondegenerate, s9, Defined, eval, Interp.complex, hw]
  apply badRec rule4_powerLogProductNondegenerate rfl s9 _ cs dom
  · intro k hc
    norm_num [rule4_powerLogProductNondegenerate, s9,recEnv, eval, Interp.complex] at hc
    let P (p : ℂ × ℂ) := p.1 * p.2 + -((p.1 + 1) * k "I1")
    have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
    dsimp only [P] at eq
    have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
    apply nonzero
    linear_combination (-1/2:ℂ)*eq
  · intro i hi
    simp [rule4_powerLogProductNondegenerate] at hi
    rcases hi with rfl | rfl <;> rfl

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

/-- The extra p=0 branch admits d=0 and a nonzero integrand on the whole line. -/
theorem zero_slope (I : Interp K) (logone : I.lnDefined 1) :
    ∃ (env : String → K) (t : K), (∀ g∈Toolkit.lp48LogProportional_repaired.conditions,g.Holds I env) ∧
      env "d"=0 ∧ (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) Toolkit.lp48LogProportional_repaired.body) ∧
      eval I (Function.update env "x" t) Toolkit.lp48LogProportional_repaired.body≠0 := by
  have one : I.toInt? (1:K)=some 1 := (I.toInt?_eq _ _).2 (by simp)
  have zero : I.toInt? (0:K)=some 0 := (I.toInt?_eq _ _).2 (by simp)
  refine ⟨Toolkit.lp48LogBoundary_sample 0,0,?_,by simp [Toolkit.lp48LogBoundary_sample],?_,?_⟩
  · simp [Toolkit.lp48LogProportional_repaired,rule1,Cond.Holds,Defined,eval,Toolkit.lp48LogBoundary_sample,zero]
  · filter_upwards with z
    simp [Toolkit.lp48LogProportional_repaired,rule1,Defined,eval,Toolkit.lp48LogBoundary_sample,one,zero,logone]
  · simp [Toolkit.lp48LogProportional_repaired,rule1,eval,Toolkit.lp48LogBoundary_sample,zero]

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted
variable {K : Type} [NontriviallyNormedField K]
variable [CharZero K]

/-- The wildcard u accepts an arbitrary pointwise weight. -/
theorem weighted (I : Interp K) :
    WeightedStep I Toolkit.lp48LogProportional_repaired.conditions Toolkit.lp48LogProportional_repaired.body Toolkit.lp48LogProportional_repaired.integrals[0].2 (.int 1) := by
  intro env guards z weight source
  let E := weightedEnv env z weight
  have base : Defined I E Toolkit.Statements.inputBase := source.2.1.1.2.1
  obtain ⟨dom,eq⟩ := Toolkit.factor_at I env z weight guards base
  change Defined I E (Toolkit.Statements.wrapped Toolkit.Statements.inputBase) at source
  change True ∧ Defined I E (Toolkit.Statements.wrapped Toolkit.Statements.outputBase) ∧ eval I E (Toolkit.Statements.wrapped Toolkit.Statements.inputBase)=eval I env (.int 1)*eval I E (Toolkit.Statements.wrapped Toolkit.Statements.outputBase)
  have wrap (a : Expr) : Defined I E (Toolkit.Statements.wrapped a) ↔ Defined I E a ∧
      (∃ j, I.toInt? (E "r")=some j ∧ (j<0 → eval I E a≠0)) ∧
      I.lnDefined (E "e"*eval I E (.pow a (Toolkit.Statements.lp48LogProportional_v "r"))) ∧
      ∃ j, I.toInt? (E "s")=some j ∧ (j<0 → I.ln (E "e"*eval I E (.pow a (Toolkit.Statements.lp48LogProportional_v "r")))≠0) := by
    simp [Defined,eval,and_assoc]
  have valpow : eval I E (Toolkit.Statements.lp48LogProportional_pow Toolkit.Statements.inputBase (Toolkit.Statements.lp48LogProportional_v "r")) = eval I E (Toolkit.Statements.lp48LogProportional_pow Toolkit.Statements.outputBase (Toolkit.Statements.lp48LogProportional_v "r")) := by
    change (match I.toInt? (E "r") with | some n => eval I E Toolkit.Statements.inputBase^n | none => 0) = _
    rw [show eval I E Toolkit.Statements.inputBase = eval I E Toolkit.Statements.outputBase from eq]
    rfl
  refine ⟨trivial,(wrap _).2 ?_,?_⟩
  · have facts := (wrap _).1 source
    rw [← valpow, ← show eval I E Toolkit.Statements.inputBase=eval I E Toolkit.Statements.outputBase from eq]
    exact ⟨dom,facts.2⟩
  · have ext (a b : Expr) (h : eval I E a = eval I E b) :
        eval I E (Toolkit.Statements.wrapped a)=eval I E (Toolkit.Statements.wrapped b) := by
      simp only [eval,h]
    simpa [eval] using ext Toolkit.Statements.inputBase Toolkit.Statements.outputBase eq

/-- `S3_2_3.rule1_nondegenerate`, stated through its shared definition. -/
def rule1_nondegenerate : CRule := Toolkit.lp48LogProportional_repaired

theorem rule1_nondegenerate_real : rule1_nondegenerate.Holds .real := by
  show Toolkit.lp48LogProportional_repaired.Holds .real
  exact single (weighted _)

theorem rule1_nondegenerate_complex : rule1_nondegenerate.Holds .complex := by
  show Toolkit.lp48LogProportional_repaired.Holds .complex
  exact single (weighted _)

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
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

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
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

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
      { name := Toolkit.Helpers.integrationRec107_repo, locator := legacy, revision := some Toolkit.Helpers.integrationRec107_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

/-- rubi_3_2_3_r8 with NeQ[Multiply[k, n, t, Add[m, 1]], 0]; NeQ[p, 0]; NeQ[q, 0]; NeQ[r, 0] -/
def rule9_nondegenerate : CRule where
  id := "integration.rubi_3_2_3_r8_nondegenerate"; legacyId := some "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "s") (.app2 .mul (.var "t") (.app1 .ln (.app2 .mul (.var "i") (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "n")))))) (.var "m")) (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r"))))) (.pow (.app2 .add (.var "j") (.app2 .mul (.var "k") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "s") (.app2 .mul (.var "t") (.app1 .ln (.app2 .mul (.var "i") (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "n")))))) (.app2 .add (.var "m") (.int 1))) (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r"))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "k") (.var "n")) (.var "t")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "p")) (.var "r")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "k") (.var "n")) (.var "t")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "q")) (.var "r")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "k") (.var "n")) (.var "t")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "s") (.app2 .mul (.var "t") (.app1 .ln (.app2 .mul (.var "i") (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "n")))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))), ("I2", .app2 .mul (.pow (.app2 .add (.var "s") (.app2 .mul (.var "t") (.app1 .ln (.app2 .mul (.var "i") (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "n")))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "s", "t", "m", "n", "p", "q", "r"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .eq (.app2 .add (.app2 .mul (.var "h") (.var "j")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.var "k"))) (.int 0), .int (.var "m"), .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "k") (.var "n")) (.var "t")) (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "r") (.int 0)]
  priority := 9251
  description := "rubi_3_2_3_r8 with NeQ[Multiply[k, n, t, Add[m, 1]], 0]; NeQ[p, 0]; NeQ[q, 0]; NeQ[r, 0]"
  provenance := Helpers.migrated "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:8" "3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s.m#8"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- `d/dw log (e (f Aᵖ C^q)^r) = r (p b/A + q d/C)` for linear `A`, `C`, where the
argument is positive and `p, q, r ≠ 0`. -/
theorem hasDerivAt_log_prod (e f a b c d : ℝ) (p q r : ℤ) (t : ℝ) (hp : p ≠ 0) (hq : q ≠ 0)
    (hr : r ≠ 0) (h : 0 < e * (f * (a + b * t) ^ p * (c + d * t) ^ q) ^ r) :
    a + b * t ≠ 0 ∧ c + d * t ≠ 0 ∧
    HasDerivAt (fun w => Real.log (e * (f * (a + b * w) ^ p * (c + d * w) ^ q) ^ r))
      ((r : ℝ) * ((p : ℝ) * b * (a + b * t)⁻¹ + (q : ℝ) * d * (c + d * t)⁻¹)) t := by
  have hA : a + b * t ≠ 0 := by
    intro h0
    rw [h0, zero_zpow p hp, mul_zero, zero_mul, zero_zpow r hr, mul_zero] at h
    exact lt_irrefl 0 h
  have hC : c + d * t ≠ 0 := by
    intro h0
    rw [h0, zero_zpow q hq, mul_zero, zero_zpow r hr, mul_zero] at h
    exact lt_irrefl 0 h
  have hP : f * (a + b * t) ^ p * (c + d * t) ^ q ≠ 0 := by
    intro h0
    rw [h0, zero_zpow r hr, mul_zero] at h
    exact lt_irrefl 0 h
  have he : e ≠ 0 := by rintro rfl; simp at h
  have hf : f ≠ 0 := by rintro rfl; simp at hP
  refine ⟨hA, hC, ?_⟩
  have hAd : HasDerivAt (fun w => a + b * w) b t := by
    simpa using ((hasDerivAt_id' t).const_mul b).const_add a
  have hCd : HasDerivAt (fun w => c + d * w) d t := by
    simpa using ((hasDerivAt_id' t).const_mul d).const_add c
  have hAp := (hasDerivAt_zpow p _ (Or.inl hA)).comp t hAd
  have hCp := (hasDerivAt_zpow q _ (Or.inl hC)).comp t hCd
  have hPd := (hAp.const_mul f).mul hCp
  have hPr := (hasDerivAt_zpow r _ (Or.inl hP)).comp t hPd
  have hg := (hPr.const_mul e).log h.ne'
  convert hg using 1
  all_goals first
    | (funext w; simp [Function.comp_def]; done)
    | (simp only [Function.comp_def, Pi.mul_apply]
       rw [zpow_sub_one₀ hA, zpow_sub_one₀ hC, zpow_sub_one₀ hP]
       have hAp0 := zpow_ne_zero p hA
       have hCq0 := zpow_ne_zero q hC
       have hPr0 := zpow_ne_zero r hP
       generalize a + b * t = A at *
       generalize c + d * t = C at *
       field_simp
       try ring)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule9_nondegenerate_real : rule9_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule9_nondegenerate.conditions rule9_nondegenerate.body rule9_nondegenerate.result rule9_nondegenerate.integrals
  intro env hc x0 hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have ord : ∀ (x y : ℤ), Interp.real.lt (x : ℝ) (y : ℝ) → x < y := by
    intro x y h
    have h' : Interp.real.lt ((x : ℚ) : ℝ) ((y : ℚ) : ℝ) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (Interp.real_lt_rat _ _).1 h'
  have heq := hc (.eq (.app2 .add (.app2 .mul (.var "h") (.var "j")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.var "k"))) (.int 0)) (by simp [rule9_nondegenerate])
  simp [Cond.Holds, Defined, eval] at heq
  have hA0 := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "k") (.var "n")) (.var "t")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule9_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hA0
  have hp0 : env "p" ≠ 0 := by have h := hc (.ne (.var "p") (.int 0)) (by simp [rule9_nondegenerate]); simpa [Cond.Holds, Defined, eval] using h
  have hq0 : env "q" ≠ 0 := by have h := hc (.ne (.var "q") (.int 0)) (by simp [rule9_nondegenerate]); simpa [Cond.Holds, Defined, eval] using h
  have hr0 : env "r" ≠ 0 := by have h := hc (.ne (.var "r") (.int 0)) (by simp [rule9_nondegenerate]); simpa [Cond.Holds, Defined, eval] using h
  have hk0 : env "k" ≠ 0 := by intro h; simp [h] at hA0
  have hn0 : env "n" ≠ 0 := by intro h; simp [h] at hA0
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso
    have h := hF.self_of_nhds
    simp [rule9_nondegenerate, Defined, eval, Interp.real, hm1, hk_m, -Real.log_eq_zero] at h
  have h_m : env "m" = (km : ℝ) := (intValue?_eq _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [rule9_nondegenerate, Defined, eval, Interp.real, hm1, hk_m, hk_n, -Real.log_eq_zero] at h
  have h_n : env "n" = (kn : ℝ) := (intValue?_eq _ _).1 hk_n
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rule9_nondegenerate, Defined, eval, Interp.real, hm1, hk_m, hk_n, hk_p, -Real.log_eq_zero] at h
  have h_p : env "p" = (kp : ℝ) := (intValue?_eq _ _).1 hk_p
  rcases hk_q : intValue? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rule9_nondegenerate, Defined, eval, Interp.real, hm1, hk_m, hk_n, hk_p, hk_q, -Real.log_eq_zero] at h
  have h_q : env "q" = (kq : ℝ) := (intValue?_eq _ _).1 hk_q
  rcases hk_r : intValue? (env "r") with _ | kr
  · exfalso
    have h := hF.self_of_nhds
    simp [rule9_nondegenerate, Defined, eval, Interp.real, hm1, hk_m, hk_n, hk_p, hk_q, hk_r, -Real.log_eq_zero] at h
  have h_r : env "r" = (kr : ℝ) := (intValue?_eq _ _).1 hk_r
  have g_m := hc (.gt (.var "m") (.int 0)) (by simp [rule9_nondegenerate])
  have hkm : 0 < km := by
    simp only [Cond.Holds, Defined, eval, true_and] at g_m; simp only [h_m] at g_m
    exact ord _ _ (by simpa using g_m)
  have hkn0 : kn ≠ 0 := by intro h; apply hn0; rw [h_n, h]; simp
  have hkp0 : kp ≠ 0 := by intro h; apply hp0; rw [h_p, h]; simp
  have hkq0 : kq ≠ 0 := by intro h; apply hq0; rw [h_q, h]; simp
  have hkr0 : kr ≠ 0 := by intro h; apply hr0; rw [h_r, h]; simp
  have em1 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have hm0 : ¬ km < 0 := by omega
  have hm1' : ¬ km + 1 < 0 := by omega
  have hGne : ∀ w : ℝ, 0 < env "i" * (env "g" + env "h" * w) ^ kn → (env "g" + env "h" * w) ≠ 0 := by
    intro w h h0; rw [h0, zero_zpow kn hkn0, mul_zero] at h; exact lt_irrefl 0 h
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule9_nondegenerate.body →
      0 < env "i" * (env "g" + env "h" * w) ^ kn ∧ 0 < (env "e" * (env "f" * (env "a" + env "b" * w) ^ kp * (env "c" + env "d" * w) ^ kq) ^ kr) ∧ (env "j" + env "k" * w) ≠ 0 := by
    intro w h
    simp [rule9_nondegenerate, Defined, eval, Interp.real, hk_m, hk_n, hk_p, hk_q, hk_r, em1, hm1, -Real.log_eq_zero, hm0] at h
    first | exact ⟨h.1.1.2, h.1.2.2, h.2⟩ | exact ⟨h.1.1.1.2, h.1.2.2, h.2⟩ | tauto
  have hfac : ∀ w, 0 < (env "e" * (env "f" * (env "a" + env "b" * w) ^ kp * (env "c" + env "d" * w) ^ kq) ^ kr) → (env "a" + env "b" * w) ≠ 0 ∧ (env "c" + env "d" * w) ≠ 0 ∧ env "f" ≠ 0 := by
    intro w h
    obtain ⟨h1, h2, -⟩ := hasDerivAt_log_prod (env "e") (env "f") (env "a") (env "b") (env "c") (env "d") kp kq kr w hkp0 hkq0 hkr0 h
    refine ⟨h1, h2, ?_⟩
    rintro h0
    rw [h0, zero_mul, zero_mul, zero_zpow kr hkr0, mul_zero] at h
    exact lt_irrefl 0 h
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule9_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · obtain ⟨h1, h2, h3⟩ := hBody w hw
      obtain ⟨hA, hC, hf⟩ := hfac w h2
      simp [Defined, eval, Interp.real, hk_m, hk_n, hk_p, hk_q, hk_r, em1, hm1, -Real.log_eq_zero, hm1', h1, hA, hC, hGne w h1]
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3⟩ := hBody w hw
    obtain ⟨hA, hC, hf⟩ := hfac w h2
    simp [rule9_nondegenerate, Defined, eval, Interp.real, recEnv, hk_m, hk_n, hk_p, hk_q, hk_r, em1, hm1, -Real.log_eq_zero, hm1', h1, h2, hA, hC, hf, hA0, zpow_ne_zero kp hA, zpow_ne_zero kq hC, hGne w h1]
  · simp only [rule9_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    obtain ⟨hpos1, hpos2, hJ0⟩ := hBody x0 hF.self_of_nhds
    have hG0 := hGne x0 hpos1
    obtain ⟨hA0', hC0', hL2⟩ := hasDerivAt_log_prod (env "e") (env "f") (env "a") (env "b") (env "c") (env "d") kp kq kr x0 hkp0 hkq0 hkr0 hpos2
    have hh0 : env "h" ≠ 0 := by
      intro h0
      rw [h0, zero_mul, add_zero] at hG0
      apply hG0
      have : env "g" * env "k" = 0 := by rw [h0] at heq; linear_combination -heq
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h hk0
    have hJe : (env "j" + env "k" * x0) = env "k" * (env "g" + env "h" * x0) * (env "h")⁻¹ := by
      field_simp
      first | linear_combination heq | linear_combination -heq | linear_combination (-1) * heq
    have hJinv : (env "j" + env "k" * x0)⁻¹ = env "h" * (env "k" * (env "g" + env "h" * x0))⁻¹ := by
      rw [hJe, mul_inv, inv_inv]; ring
    have hΦ1' : HasDerivAt (Φ "I1") ((env "s" + env "t" * Real.log (env "i" * (env "g" + env "h" * x0) ^ kn)) ^ (km + 1) * (env "a" + env "b" * x0)⁻¹) x0 := by
      convert hΦ1 using 1
      simp [eval, Interp.real, hk_m, hk_n, hk_p, hk_q, hk_r, em1, hm1, -Real.log_eq_zero]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "s" + env "t" * Real.log (env "i" * (env "g" + env "h" * x0) ^ kn)) ^ (km + 1) * (env "c" + env "d" * x0)⁻¹) x0 := by
      convert hΦ2 using 1
      simp [eval, Interp.real, hk_m, hk_n, hk_p, hk_q, hk_r, em1, hm1, -Real.log_eq_zero]
    have hEF : eval Interp.real (Function.update env "x" x0) rule9_nondegenerate.body = (env "s" + env "t" * Real.log (env "i" * (env "g" + env "h" * x0) ^ kn)) ^ km * Real.log (env "e" * (env "f" * (env "a" + env "b" * x0) ^ kp * (env "c" + env "d" * x0) ^ kq) ^ kr) * (env "j" + env "k" * x0)⁻¹ := by
      simp [rule9_nondegenerate, eval, Interp.real, hk_m, hk_n, hk_p, hk_q, hk_r, em1, hm1, -Real.log_eq_zero]
    have hfun : (fun w => eval Interp.real (recEnv env (rule9_nondegenerate.integrals.map (·.1)) Φ "x" w) rule9_nondegenerate.result) =
        fun w => (env "s" + env "t" * Real.log (env "i" * (env "g" + env "h" * w) ^ kn)) ^ (km + 1) * Real.log (env "e" * (env "f" * (env "a" + env "b" * w) ^ kp * (env "c" + env "d" * w) ^ kq) ^ kr) * (env "k" * env "n" * env "t" * (env "m" + 1))⁻¹ +
          -1 * env "b" * env "p" * env "r" * (env "k" * env "n" * env "t" * (env "m" + 1))⁻¹ * Φ "I1" w +
          -1 * env "d" * env "q" * env "r" * (env "k" * env "n" * env "t" * (env "m" + 1))⁻¹ * Φ "I2" w := by
      funext w
      simp [rule9_nondegenerate, eval, Interp.real, recEnv, hk_m, hk_n, hk_p, hk_q, hk_r, em1, hm1, -Real.log_eq_zero, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF, hJinv]
    have hGd : HasDerivAt (fun w => (env "g" + env "h" * w)) (env "h") x0 := by
      simpa using ((hasDerivAt_id' x0).const_mul (env "h")).const_add (env "g")
    have hL1 := (Toolkit.hasDerivAt_log_monomial (env "i") (env "g" + env "h" * x0) kn hpos1).comp x0 hGd
    have hM := (hL1.const_mul (env "t")).const_add (env "s")
    have hMp := HasDerivAt.comp x0 (hasDerivAt_zpow (km + 1) _ (Or.inr (by omega))) hM
    refine ((((hMp.mul hL2).mul_const _).add (hΦ1'.const_mul _)).add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.real_zpow_succ_of _ _ (Or.inr (by omega)), div_eq_mul_inv]
    generalize (env "s" + env "t" * Real.log (env "i" * (env "g" + env "h" * x0) ^ kn)) ^ km = Mk
    generalize (env "s" + env "t" * Real.log (env "i" * (env "g" + env "h" * x0) ^ kn)) = Mv
    generalize Real.log (env "e" * (env "f" * (env "a" + env "b" * x0) ^ kp * (env "c" + env "d" * x0) ^ kq) ^ kr) = L
    generalize hAe : env "a" + env "b" * x0 = A at hA0' ⊢
    generalize hCe : env "c" + env "d" * x0 = C at hC0' ⊢
    generalize hGe : (env "g" + env "h" * x0) = Gv at hG0 ⊢
    simp only [h_m, h_n, h_p, h_q, h_r] at *
    casesm* _ ∧ _
    field_simp
    push_cast
    ring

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
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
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

/-- ∫ log(e (f (a + b x)^p (c + d x)^q)^r)^s, when b ≠ 0 and p, q, r ≠ 0 -/
def rule2_logProductPowerNondegenerate : CRule where
  id := "integration.log_product_power_nondegenerate"; legacyId := some "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:2"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.var "s"))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.var "s"))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "r")) (.var "s")) (.app2 .add (.var "p") (.var "q"))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.var "r")) (.var "s")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", .pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.int 1)))), ("I2", .app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "f", "p", "q", "r", "s"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .ne (.app2 .add (.var "p") (.var "q")) (.int 0), .int (.var "s"), .gt (.var "s") (.int 0), .gt (.int 4) (.var "s"),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "r") (.int 0)]
  priority := 9162
  description := "∫ log(e (f (a + b x)^p (c + d x)^q)^r)^s, when b ≠ 0 and p, q, r ≠ 0"
  provenance := S3_2.Helpers.migrated "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:2" "3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s.m#2"

/-- ∫ (g + h x)^m log(e (f (a + b x)^p (c + d x)^q)^r)^s, when h (m + 1) ≠ 0 and p, q, r ≠ 0 -/
def rule8_powerLogProductPowerNondegenerate : CRule where
  id := "integration.power_log_product_power_nondegenerate"; legacyId := some "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.var "s")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.var "s"))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "p")) (.var "r")) (.var "s")) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "q")) (.var "r")) (.var "s")) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))), ("I2", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "m", "p", "q", "r", "s"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .int (.var "s"), .gt (.var "s") (.int 0), .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "r") (.int 0)]
  priority := 9164
  description := "∫ (g + h x)^m log(e (f (a + b x)^p (c + d x)^q)^r)^s, when h (m + 1) ≠ 0 and p, q, r ≠ 0"
  provenance := S3_2.Helpers.migrated "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:7" "3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s.m#7"

theorem rule2_logProductPowerNondegenerate_real : rule2_logProductPowerNondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule2_logProductPowerNondegenerate.conditions rule2_logProductPowerNondegenerate.body rule2_logProductPowerNondegenerate.result rule2_logProductPowerNondegenerate.integrals
  intro env hc t hF
  have hN_b : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rule2_logProductPowerNondegenerate]); simpa [Cond.Holds, Defined, eval] using h
  have hN_p : env "p" ≠ 0 := by
    have h := hc (.ne (.var "p") (.int 0)) (by simp [rule2_logProductPowerNondegenerate]); simpa [Cond.Holds, Defined, eval] using h
  have hN_q : env "q" ≠ 0 := by
    have h := hc (.ne (.var "q") (.int 0)) (by simp [rule2_logProductPowerNondegenerate]); simpa [Cond.Holds, Defined, eval] using h
  have hN_r : env "r" ≠ 0 := by
    have h := hc (.ne (.var "r") (.int 0)) (by simp [rule2_logProductPowerNondegenerate]); simpa [Cond.Holds, Defined, eval] using h
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rule2_logProductPowerNondegenerate, Defined, eval, Interp.real, hm1, hk_p] at h
  have h_p : env "p" = (kp : ℝ) := (intValue?_eq _ _).1 hk_p
  rcases hk_q : intValue? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rule2_logProductPowerNondegenerate, Defined, eval, Interp.real, hm1, hk_p, hk_q] at h
  have h_q : env "q" = (kq : ℝ) := (intValue?_eq _ _).1 hk_q
  rcases hk_r : intValue? (env "r") with _ | kr
  · exfalso
    have h := hF.self_of_nhds
    simp [rule2_logProductPowerNondegenerate, Defined, eval, Interp.real, hm1, hk_p, hk_q, hk_r] at h
  have h_r : env "r" = (kr : ℝ) := (intValue?_eq _ _).1 hk_r
  rcases hk_s : intValue? (env "s") with _ | ks
  · exfalso
    have h := hF.self_of_nhds
    simp [rule2_logProductPowerNondegenerate, Defined, eval, Interp.real, hm1, hk_p, hk_q, hk_r, hk_s] at h
  have h_s : env "s" = (ks : ℝ) := (intValue?_eq _ _).1 hk_s
  have hkp0 : kp ≠ 0 := by intro h; apply hN_p; rw [h_p, h]; simp
  have hkq0 : kq ≠ 0 := by intro h; apply hN_q; rw [h_q, h]; simp
  have hkr0 : kr ≠ 0 := by intro h; apply hN_r; rw [h_r, h]; simp
  have hpos : ∀ w, Defined Interp.real (Function.update env "x" w) rule2_logProductPowerNondegenerate.body → 0 < (env "e" * (env "f" * (env "a" + env "b" * w) ^ kp * (env "c" + env "d" * w) ^ kq) ^ kr) := by
    intro w h
    simp [rule2_logProductPowerNondegenerate, Defined, eval, Interp.real, hm1, hk_p, hk_q, hk_r, hk_s, -Real.log_eq_zero] at h
    first | exact h.1.2 | exact h.2 | exact h.2.2 | exact h.2.1.2 | exact h.2.1 | (trace_state; sorry)
  have hfac : ∀ w, 0 < (env "e" * (env "f" * (env "a" + env "b" * w) ^ kp * (env "c" + env "d" * w) ^ kq) ^ kr) → (env "a" + env "b" * w) ≠ 0 ∧ (env "c" + env "d" * w) ≠ 0 ∧ env "f" ≠ 0 := by
    intro w h
    obtain ⟨h1, h2, -⟩ := hasDerivAt_log_prod (env "e") (env "f") (env "a") (env "b") (env "c") (env "d") kp kq kr w hkp0 hkq0 hkr0 h
    refine ⟨h1, h2, ?_⟩
    rintro h0
    rw [h0, zero_mul, zero_mul, zero_zpow kr hkr0, mul_zero] at h
    exact lt_irrefl 0 h
  have hg_s := hc (.gt (.var "s") (.int 0)) (by simp [rule2_logProductPowerNondegenerate])
  have hkspos : 0 < ks := by
    simp only [Cond.Holds, Defined, eval, true_and] at hg_s
    rw [h_s] at hg_s
    have h' : Interp.real.lt ((((0 : ℤ)) : ℚ) : ℝ) ((ks : ℚ) : ℝ) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_s
    exact_mod_cast (Interp.real_lt_rat _ _).1 h'
  have e1 : intValue? (env "s" + -1 * 1) = some (ks - 1) := (intValue?_eq _ _).2 (by rw [h_s]; push_cast; ring)
  have e1' : intValue? (env "s" + -1) = some (ks - 1) := (intValue?_eq _ _).2 (by rw [h_s]; push_cast; ring)
  have hks0 : ¬ ks < 0 := by omega
  have hks1 : ¬ ks - 1 < 0 := by omega
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule2_logProductPowerNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · have hpw := hpos w hw
      obtain ⟨hA, hC, hf⟩ := hfac w hpw
      simp [Defined, eval, Interp.real, hm1, hk_p, hk_q, hk_r, hk_s, e1, e1', hks1, hA, hC, hf, hpw, zpow_ne_zero kp hA, zpow_ne_zero kq hC, -Real.log_eq_zero]
  · filter_upwards [hF] with w hw
    have hpw := hpos w hw
    obtain ⟨hA, hC, hf⟩ := hfac w hpw
    simp [rule2_logProductPowerNondegenerate, Defined, eval, Interp.real, recEnv, hm1, hk_p, hk_q, hk_r, hk_s, hks0, hA, hC, hf, hpw, hN_b, zpow_ne_zero kp hA, zpow_ne_zero kq hC, -Real.log_eq_zero]
  · simp only [rule2_logProductPowerNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hpt := hpos t hF.self_of_nhds
    obtain ⟨hA, hC, hL⟩ := hasDerivAt_log_prod (env "e") (env "f") (env "a") (env "b") (env "c") (env "d") kp kq kr t hkp0 hkq0 hkr0 hpt
    have hΦ1' : HasDerivAt (Φ "I1") ((Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr)) ^ (ks - 1)) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, hm1, hk_p, hk_q, hk_r, hk_s, e1, e1', -Real.log_eq_zero]
    have hΦ2' : HasDerivAt (Φ "I2") ((Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr)) ^ (ks - 1) * (env "c" + env "d" * t)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, hm1, hk_p, hk_q, hk_r, hk_s, e1, e1', -Real.log_eq_zero]
    have hEF : eval Interp.real (Function.update env "x" t) rule2_logProductPowerNondegenerate.body = (Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr)) ^ ks := by
      simp [rule2_logProductPowerNondegenerate, eval, Interp.real, hm1, hk_p, hk_q, hk_r, hk_s, -Real.log_eq_zero]
    have hfun : (fun w => eval Interp.real (recEnv env (rule2_logProductPowerNondegenerate.integrals.map (·.1)) Φ "x" w) rule2_logProductPowerNondegenerate.result) =
        fun w => (((((env "a" + (env "b" * w)) * Real.log (env "e" * ((env "f" * (env "a" + (env "b" * w)) ^ kp) * (env "c" + (env "d" * w)) ^ kq) ^ kr) ^ ks) * (env "b")⁻¹) + (((((-1) * env "r") * env "s") * (env "p" + env "q")) * Φ "I1" w)) + (((((env "q" * env "r") * env "s") * ((env "b" * env "c") + (((-1) * env "a") * env "d"))) * (env "b")⁻¹) * Φ "I2" w)) := by
      funext w
      simp [rule2_logProductPowerNondegenerate, eval, Interp.real, recEnv, hm1, hk_p, hk_q, hk_r, hk_s, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, -Real.log_eq_zero]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hAd : HasDerivAt (fun w => env "a" + env "b" * w) (env "b") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")
    have hLs := HasDerivAt.comp t (hasDerivAt_zpow ks _ (Or.inr (by omega))) hL
    refine ((((hAd.mul hLs).mul_const _).add (hΦ1'.const_mul _)).add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def]
    have hk' : (Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr)) ^ ks = (Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr)) ^ (ks - 1) * (Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr)) := by
      rw [← Toolkit.real_zpow_succ_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hk']
    simp only [h_p, h_q, h_r, h_s] at *
    generalize (Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr)) ^ (ks - 1) = Lk
    generalize Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr) = Lm
    generalize hAe : env "a" + env "b" * t = A at hA ⊢
    generalize hCe : env "c" + env "d" * t = C at hC ⊢
    field_simp
    subst hAe hCe
    push_cast
    ring

theorem rule4_powerLogProductNondegenerate_real : rule4_powerLogProductNondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule4_powerLogProductNondegenerate.conditions rule4_powerLogProductNondegenerate.body rule4_powerLogProductNondegenerate.result rule4_powerLogProductNondegenerate.integrals
  intro env hc t hF
  have hN_p : env "p" ≠ 0 := by
    have h := hc (.ne (.var "p") (.int 0)) (by simp [rule4_powerLogProductNondegenerate]); simpa [Cond.Holds, Defined, eval] using h
  have hN_q : env "q" ≠ 0 := by
    have h := hc (.ne (.var "q") (.int 0)) (by simp [rule4_powerLogProductNondegenerate]); simpa [Cond.Holds, Defined, eval] using h
  have hN_r : env "r" ≠ 0 := by
    have h := hc (.ne (.var "r") (.int 0)) (by simp [rule4_powerLogProductNondegenerate]); simpa [Cond.Holds, Defined, eval] using h
  have hN_W := hc (.ne (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule4_powerLogProductNondegenerate])
  simp [Cond.Holds, Defined, eval] at hN_W
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rule4_powerLogProductNondegenerate, Defined, eval, Interp.real, hm1, hk_p] at h
  have h_p : env "p" = (kp : ℝ) := (intValue?_eq _ _).1 hk_p
  rcases hk_q : intValue? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rule4_powerLogProductNondegenerate, Defined, eval, Interp.real, hm1, hk_p, hk_q] at h
  have h_q : env "q" = (kq : ℝ) := (intValue?_eq _ _).1 hk_q
  rcases hk_r : intValue? (env "r") with _ | kr
  · exfalso
    have h := hF.self_of_nhds
    simp [rule4_powerLogProductNondegenerate, Defined, eval, Interp.real, hm1, hk_p, hk_q, hk_r] at h
  have h_r : env "r" = (kr : ℝ) := (intValue?_eq _ _).1 hk_r
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso
    have h := hF.self_of_nhds
    simp [rule4_powerLogProductNondegenerate, Defined, eval, Interp.real, hm1, hk_p, hk_q, hk_r, hk_m] at h
  have h_m : env "m" = (km : ℝ) := (intValue?_eq _ _).1 hk_m
  have hkp0 : kp ≠ 0 := by intro h; apply hN_p; rw [h_p, h]; simp
  have hkq0 : kq ≠ 0 := by intro h; apply hN_q; rw [h_q, h]; simp
  have hkr0 : kr ≠ 0 := by intro h; apply hN_r; rw [h_r, h]; simp
  have hpos : ∀ w, Defined Interp.real (Function.update env "x" w) rule4_powerLogProductNondegenerate.body → 0 < (env "e" * (env "f" * (env "a" + env "b" * w) ^ kp * (env "c" + env "d" * w) ^ kq) ^ kr) := by
    intro w h
    simp [rule4_powerLogProductNondegenerate, Defined, eval, Interp.real, hm1, hk_p, hk_q, hk_r, hk_m, -Real.log_eq_zero] at h
    first | exact h.1.2 | exact h.2 | exact h.2.2 | exact h.2.1.2 | exact h.2.1 | (trace_state; sorry)
  have hfac : ∀ w, 0 < (env "e" * (env "f" * (env "a" + env "b" * w) ^ kp * (env "c" + env "d" * w) ^ kq) ^ kr) → (env "a" + env "b" * w) ≠ 0 ∧ (env "c" + env "d" * w) ≠ 0 ∧ env "f" ≠ 0 := by
    intro w h
    obtain ⟨h1, h2, -⟩ := hasDerivAt_log_prod (env "e") (env "f") (env "a") (env "b") (env "c") (env "d") kp kq kr w hkp0 hkq0 hkr0 h
    refine ⟨h1, h2, ?_⟩
    rintro h0
    rw [h0, zero_mul, zero_mul, zero_zpow kr hkr0, mul_zero] at h
    exact lt_irrefl 0 h

  have e2 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have hGb : ∀ w, Defined Interp.real (Function.update env "x" w) rule4_powerLogProductNondegenerate.body → (km < 0 → (env "g" + env "h" * w) ≠ 0) := by
    intro w h
    simp [rule4_powerLogProductNondegenerate, Defined, eval, Interp.real, hm1, hk_p, hk_q, hk_r, hk_m, -Real.log_eq_zero] at h
    first | exact h.1 | exact h.1.1 | tauto
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule4_powerLogProductNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · have hpw := hpos w hw
      obtain ⟨hA, hC, hf⟩ := hfac w hpw
      have hg := hGb w hw
      have hg' : km + 1 < 0 → (env "g" + env "h" * w) ≠ 0 := fun h => hg (by omega)
      simp [Defined, eval, Interp.real, hm1, hk_p, hk_q, hk_r, hk_m, e2, hA, hC, hf, hpw, zpow_ne_zero kp hA, zpow_ne_zero kq hC, -Real.log_eq_zero]
      first | done | exact hg' | tauto
  · filter_upwards [hF] with w hw
    have hpw := hpos w hw
    obtain ⟨hA, hC, hf⟩ := hfac w hpw
    have hg := hGb w hw
    have hg' : km + 1 < 0 → (env "g" + env "h" * w) ≠ 0 := fun h => hg (by omega)
    simp [rule4_powerLogProductNondegenerate, Defined, eval, Interp.real, recEnv, hm1, hk_p, hk_q, hk_r, hk_m, e2, hA, hC, hf, hpw, hN_W, zpow_ne_zero kp hA, zpow_ne_zero kq hC, -Real.log_eq_zero]
    first | done | exact hg' | tauto
  · simp only [rule4_powerLogProductNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hpt := hpos t hF.self_of_nhds
    have hG0' := hGb t hF.self_of_nhds
    have hG0 : (env "g" + env "h" * t) ≠ 0 ∨ 0 ≤ km := by
      by_cases h : km < 0
      · exact Or.inl (hG0' h)
      · exact Or.inr (by omega)
    have hG1 : (env "g" + env "h" * t) ≠ 0 ∨ 0 ≤ km + 1 := by
      rcases hG0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    obtain ⟨hA, hC, hL⟩ := hasDerivAt_log_prod (env "e") (env "f") (env "a") (env "b") (env "c") (env "d") kp kq kr t hkp0 hkq0 hkr0 hpt
    have hΦ1' : HasDerivAt (Φ "I1") ((env "g" + env "h" * t) ^ (km + 1) * (env "a" + env "b" * t)⁻¹) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, hm1, hk_p, hk_q, hk_r, hk_m, e2, -Real.log_eq_zero]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "g" + env "h" * t) ^ (km + 1) * (env "c" + env "d" * t)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, hm1, hk_p, hk_q, hk_r, hk_m, e2, -Real.log_eq_zero]
    have hEF : eval Interp.real (Function.update env "x" t) rule4_powerLogProductNondegenerate.body = (env "g" + env "h" * t) ^ km * Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr) := by
      simp [rule4_powerLogProductNondegenerate, eval, Interp.real, hm1, hk_p, hk_q, hk_r, hk_m, -Real.log_eq_zero]
    have hfun : (fun w => eval Interp.real (recEnv env (rule4_powerLogProductNondegenerate.integrals.map (·.1)) Φ "x" w) rule4_powerLogProductNondegenerate.result) =
        fun w => (((((env "g" + (env "h" * w)) ^ (km + 1) * Real.log (env "e" * ((env "f" * (env "a" + (env "b" * w)) ^ kp) * (env "c" + (env "d" * w)) ^ kq) ^ kr)) * (env "h" * (env "m" + 1))⁻¹) + ((((((-1) * env "b") * env "p") * env "r") * (env "h" * (env "m" + 1))⁻¹) * Φ "I1" w)) + ((((((-1) * env "d") * env "q") * env "r") * (env "h" * (env "m" + 1))⁻¹) * Φ "I2" w)) := by
      funext w
      simp [rule4_powerLogProductNondegenerate, eval, Interp.real, recEnv, hm1, hk_p, hk_q, hk_r, hk_m, e2, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, -Real.log_eq_zero]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hGd : HasDerivAt (fun w => (env "g" + env "h" * w)) (env "h") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "h")).const_add (env "g")
    have hGp := HasDerivAt.comp t (hasDerivAt_zpow (km + 1) _ hG1) hGd
    have hLs := hL
    refine ((((hGp.mul hLs).mul_const _).add (hΦ1'.const_mul _)).add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.real_zpow_succ_of _ _ hG0]
    simp only [h_p, h_q, h_r, h_m] at *
    try casesm* _ ∧ _
    generalize Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr) = Lm
    generalize (env "g" + env "h" * t) ^ km = Gk
    generalize hAe : env "a" + env "b" * t = A at hA ⊢
    generalize hCe : env "c" + env "d" * t = C at hC ⊢
    field_simp
    subst hAe hCe
    push_cast
    ring

theorem rule8_powerLogProductPowerNondegenerate_real : rule8_powerLogProductPowerNondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule8_powerLogProductPowerNondegenerate.conditions rule8_powerLogProductPowerNondegenerate.body rule8_powerLogProductPowerNondegenerate.result rule8_powerLogProductPowerNondegenerate.integrals
  intro env hc t hF
  have hN_p : env "p" ≠ 0 := by
    have h := hc (.ne (.var "p") (.int 0)) (by simp [rule8_powerLogProductPowerNondegenerate]); simpa [Cond.Holds, Defined, eval] using h
  have hN_q : env "q" ≠ 0 := by
    have h := hc (.ne (.var "q") (.int 0)) (by simp [rule8_powerLogProductPowerNondegenerate]); simpa [Cond.Holds, Defined, eval] using h
  have hN_r : env "r" ≠ 0 := by
    have h := hc (.ne (.var "r") (.int 0)) (by simp [rule8_powerLogProductPowerNondegenerate]); simpa [Cond.Holds, Defined, eval] using h
  have hN_W := hc (.ne (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule8_powerLogProductPowerNondegenerate])
  simp [Cond.Holds, Defined, eval] at hN_W
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rule8_powerLogProductPowerNondegenerate, Defined, eval, Interp.real, hm1, hk_p] at h
  have h_p : env "p" = (kp : ℝ) := (intValue?_eq _ _).1 hk_p
  rcases hk_q : intValue? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rule8_powerLogProductPowerNondegenerate, Defined, eval, Interp.real, hm1, hk_p, hk_q] at h
  have h_q : env "q" = (kq : ℝ) := (intValue?_eq _ _).1 hk_q
  rcases hk_r : intValue? (env "r") with _ | kr
  · exfalso
    have h := hF.self_of_nhds
    simp [rule8_powerLogProductPowerNondegenerate, Defined, eval, Interp.real, hm1, hk_p, hk_q, hk_r] at h
  have h_r : env "r" = (kr : ℝ) := (intValue?_eq _ _).1 hk_r
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso
    have h := hF.self_of_nhds
    simp [rule8_powerLogProductPowerNondegenerate, Defined, eval, Interp.real, hm1, hk_p, hk_q, hk_r, hk_m] at h
  have h_m : env "m" = (km : ℝ) := (intValue?_eq _ _).1 hk_m
  rcases hk_s : intValue? (env "s") with _ | ks
  · exfalso
    have h := hF.self_of_nhds
    simp [rule8_powerLogProductPowerNondegenerate, Defined, eval, Interp.real, hm1, hk_p, hk_q, hk_r, hk_m, hk_s] at h
  have h_s : env "s" = (ks : ℝ) := (intValue?_eq _ _).1 hk_s
  have hkp0 : kp ≠ 0 := by intro h; apply hN_p; rw [h_p, h]; simp
  have hkq0 : kq ≠ 0 := by intro h; apply hN_q; rw [h_q, h]; simp
  have hkr0 : kr ≠ 0 := by intro h; apply hN_r; rw [h_r, h]; simp
  have hpos : ∀ w, Defined Interp.real (Function.update env "x" w) rule8_powerLogProductPowerNondegenerate.body → 0 < (env "e" * (env "f" * (env "a" + env "b" * w) ^ kp * (env "c" + env "d" * w) ^ kq) ^ kr) := by
    intro w h
    simp [rule8_powerLogProductPowerNondegenerate, Defined, eval, Interp.real, hm1, hk_p, hk_q, hk_r, hk_m, hk_s, -Real.log_eq_zero] at h
    first | exact h.1.2 | exact h.2 | exact h.2.2 | exact h.2.1.2 | exact h.2.1 | (trace_state; sorry)
  have hfac : ∀ w, 0 < (env "e" * (env "f" * (env "a" + env "b" * w) ^ kp * (env "c" + env "d" * w) ^ kq) ^ kr) → (env "a" + env "b" * w) ≠ 0 ∧ (env "c" + env "d" * w) ≠ 0 ∧ env "f" ≠ 0 := by
    intro w h
    obtain ⟨h1, h2, -⟩ := hasDerivAt_log_prod (env "e") (env "f") (env "a") (env "b") (env "c") (env "d") kp kq kr w hkp0 hkq0 hkr0 h
    refine ⟨h1, h2, ?_⟩
    rintro h0
    rw [h0, zero_mul, zero_mul, zero_zpow kr hkr0, mul_zero] at h
    exact lt_irrefl 0 h
  have hg_s := hc (.gt (.var "s") (.int 0)) (by simp [rule8_powerLogProductPowerNondegenerate])
  have hkspos : 0 < ks := by
    simp only [Cond.Holds, Defined, eval, true_and] at hg_s
    rw [h_s] at hg_s
    have h' : Interp.real.lt ((((0 : ℤ)) : ℚ) : ℝ) ((ks : ℚ) : ℝ) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_s
    exact_mod_cast (Interp.real_lt_rat _ _).1 h'
  have e1 : intValue? (env "s" + -1 * 1) = some (ks - 1) := (intValue?_eq _ _).2 (by rw [h_s]; push_cast; ring)
  have e1' : intValue? (env "s" + -1) = some (ks - 1) := (intValue?_eq _ _).2 (by rw [h_s]; push_cast; ring)
  have hks0 : ¬ ks < 0 := by omega
  have hks1 : ¬ ks - 1 < 0 := by omega
  have e2 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have hGb : ∀ w, Defined Interp.real (Function.update env "x" w) rule8_powerLogProductPowerNondegenerate.body → (km < 0 → (env "g" + env "h" * w) ≠ 0) := by
    intro w h
    simp [rule8_powerLogProductPowerNondegenerate, Defined, eval, Interp.real, hm1, hk_p, hk_q, hk_r, hk_m, hk_s, -Real.log_eq_zero] at h
    first | exact h.1 | exact h.1.1 | tauto
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule8_powerLogProductPowerNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · have hpw := hpos w hw
      obtain ⟨hA, hC, hf⟩ := hfac w hpw
      have hg := hGb w hw
      have hg' : km + 1 < 0 → (env "g" + env "h" * w) ≠ 0 := fun h => hg (by omega)
      simp [Defined, eval, Interp.real, hm1, hk_p, hk_q, hk_r, hk_m, hk_s, e2, e1, e1', hks0, hks1, hA, hC, hf, hpw, zpow_ne_zero kp hA, zpow_ne_zero kq hC, -Real.log_eq_zero]
      first | done | exact hg' | tauto
  · filter_upwards [hF] with w hw
    have hpw := hpos w hw
    obtain ⟨hA, hC, hf⟩ := hfac w hpw
    have hg := hGb w hw
    have hg' : km + 1 < 0 → (env "g" + env "h" * w) ≠ 0 := fun h => hg (by omega)
    simp [rule8_powerLogProductPowerNondegenerate, Defined, eval, Interp.real, recEnv, hm1, hk_p, hk_q, hk_r, hk_m, hk_s, e2, e1, e1', hks0, hks1, hA, hC, hf, hpw, hN_W, zpow_ne_zero kp hA, zpow_ne_zero kq hC, -Real.log_eq_zero]
    first | done | exact hg' | tauto
  · simp only [rule8_powerLogProductPowerNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hpt := hpos t hF.self_of_nhds
    have hG0' := hGb t hF.self_of_nhds
    have hG0 : (env "g" + env "h" * t) ≠ 0 ∨ 0 ≤ km := by
      by_cases h : km < 0
      · exact Or.inl (hG0' h)
      · exact Or.inr (by omega)
    have hG1 : (env "g" + env "h" * t) ≠ 0 ∨ 0 ≤ km + 1 := by
      rcases hG0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    obtain ⟨hA, hC, hL⟩ := hasDerivAt_log_prod (env "e") (env "f") (env "a") (env "b") (env "c") (env "d") kp kq kr t hkp0 hkq0 hkr0 hpt
    have hΦ1' : HasDerivAt (Φ "I1") ((env "g" + env "h" * t) ^ (km + 1) * (Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr)) ^ (ks - 1) * (env "a" + env "b" * t)⁻¹) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, hm1, hk_p, hk_q, hk_r, hk_m, hk_s, e2, e1, e1', hks0, hks1, -Real.log_eq_zero]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "g" + env "h" * t) ^ (km + 1) * (Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr)) ^ (ks - 1) * (env "c" + env "d" * t)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, hm1, hk_p, hk_q, hk_r, hk_m, hk_s, e2, e1, e1', hks0, hks1, -Real.log_eq_zero]
    have hEF : eval Interp.real (Function.update env "x" t) rule8_powerLogProductPowerNondegenerate.body = (env "g" + env "h" * t) ^ km * (Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr)) ^ ks := by
      simp [rule8_powerLogProductPowerNondegenerate, eval, Interp.real, hm1, hk_p, hk_q, hk_r, hk_m, hk_s, -Real.log_eq_zero]
    have hfun : (fun w => eval Interp.real (recEnv env (rule8_powerLogProductPowerNondegenerate.integrals.map (·.1)) Φ "x" w) rule8_powerLogProductPowerNondegenerate.result) =
        fun w => (((((env "g" + (env "h" * w)) ^ (km + 1) * Real.log (env "e" * ((env "f" * (env "a" + (env "b" * w)) ^ kp) * (env "c" + (env "d" * w)) ^ kq) ^ kr) ^ ks) * (env "h" * (env "m" + 1))⁻¹) + (((((((-1) * env "b") * env "p") * env "r") * env "s") * (env "h" * (env "m" + 1))⁻¹) * Φ "I1" w)) + (((((((-1) * env "d") * env "q") * env "r") * env "s") * (env "h" * (env "m" + 1))⁻¹) * Φ "I2" w)) := by
      funext w
      simp [rule8_powerLogProductPowerNondegenerate, eval, Interp.real, recEnv, hm1, hk_p, hk_q, hk_r, hk_m, hk_s, e2, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, -Real.log_eq_zero]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hGd : HasDerivAt (fun w => (env "g" + env "h" * w)) (env "h") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "h")).const_add (env "g")
    have hGp := HasDerivAt.comp t (hasDerivAt_zpow (km + 1) _ hG1) hGd
    have hLs := HasDerivAt.comp t (hasDerivAt_zpow ks _ (Or.inr (by omega))) hL
    refine ((((hGp.mul hLs).mul_const _).add (hΦ1'.const_mul _)).add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hk' : (Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr)) ^ ks = (Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr)) ^ (ks - 1) * (Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr)) := by
      rw [← Toolkit.real_zpow_succ_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hk']
    rw [Toolkit.real_zpow_succ_of _ _ hG0]
    simp only [h_p, h_q, h_r, h_m, h_s] at *
    try casesm* _ ∧ _
    generalize (Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr)) ^ (ks - 1) = Lk
    generalize Real.log (env "e" * (env "f" * (env "a" + env "b" * t) ^ kp * (env "c" + env "d" * t) ^ kq) ^ kr) = Lm
    generalize (env "g" + env "h" * t) ^ km = Gk
    generalize hAe : env "a" + env "b" * t = A at hA ⊢
    generalize hCe : env "c" + env "d" * t = C at hC ⊢
    field_simp
    subst hAe hCe
    push_cast
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.2.3 #10: rewriting as the same integral. -/
theorem rubi323r10_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule11.conditions
      rule11.body rule11.result
      rule11.integrals := by
  intro env hcs t hF
  simp [rule11, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "i" = i, env "j" = j, env "k" = k, env "m" = m, env "n" = n, env
    "p" = p, env "q" = q, env "r" = r, env "s" = s, env "u" = u at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule11_fractional_real : rule11.HoldsF .real :=
  rubi323r10_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule11_fractional_complex : rule11.HoldsF .complex :=
  rubi323r10_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 3.2.3 #8: splitting into two integrals. -/
theorem rubi323r8Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule9_nondegenerate.conditions
      rule9_nondegenerate.body rule9_nondegenerate.result
      rule9_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule9_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "i" = i, env "j" = j, env "k" = k, env "m" = m, env "n" = n, env
    "p" = p, env "q" = q, env "r" = r, env "s" = s, env "t" = t_ at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, ⟨⟨hbd, hbe⟩, hbf⟩, hbg⟩, hbh⟩ := hF
  obtain ⟨hn1, he1, hi1, ho1, ⟨⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩, hn6, hn7, hn8⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  have hbg0 := lc.ln_ne _ hbg.self_of_nhds
  have hbh0 := K.ne_of_closed_neg_one hbh.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (s + t_ * I.ln (i * P.pow (g + h * x) n)) (m + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 ∨ P.powDefined (a + b * x) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf, hbg, hbh] with x hba hbb hbc hbd hbe hbf hbg hbh
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := K.ne_zero _ _ hbd
    have hbe0 := K.ne_zero _ _ hbe
    have hbf0 := K.ne_zero _ _ hbf
    have hbh0 := K.ne_of_closed_neg_one hbh
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬c + d * x = 0 ∨ P.powDefined (c + d * x) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf, hbg, hbh] with x hba hbb hbc hbd hbe hbf hbg hbh
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := K.ne_zero _ _ hbd
    have hbe0 := K.ne_zero _ _ hbe
    have hbf0 := K.ne_zero _ _ hbf
    have hbh0 := K.ne_of_closed_neg_one hbh
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => s + t_ * I.ln (i * P.pow (g + h * v) n))
    hd1.self_of_nhds (((chain (f := fun v => i * P.pow (g + h * v) n) (lc.ln _ hbb.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => g + h * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)).const_mul _).const_add
    _)).fun_mul (chain (f := fun v => e * P.pow (f * P.pow (a + b * v) p * P.pow (c + d * v) q) r)
    (lc.ln _ hbg.self_of_nhds) ((K.hasDerivAt_comp' (f := fun v => f * P.pow (a + b * v) p * P.pow
    (c + d * v) q) hbf.self_of_nhds (((K.hasDerivAt_comp' (f := fun v => a + b * v)
    hbd.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => c + d * v) hbe.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)))).const_mul _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (s + t_ * I.ln (i * P.pow (g + h * t) n)) (m + 1) = P.pow
    (s + t_ * I.ln (i * P.pow (g + h * t) n)) m * (s + t_ * I.ln (i * P.pow (g + h * t) n)) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbf hbg hbh hd1 h1 h2 hp1
  generalize I.ln (e * P.pow (f * P.pow (a + b * t) p * P.pow (c + d * t) q) r) = ln1 at *
  generalize P.pow (f * P.pow (a + b * t) p * P.pow (c + d * t) q) r = W1 at *
  generalize P.pow (s + t_ * I.ln (i * P.pow (g + h * t) n)) (m + 1) = W2 at *
  generalize P.pow (s + t_ * I.ln (i * P.pow (g + h * t) n)) m = W3 at *
  generalize I.ln (i * P.pow (g + h * t) n) = ln2 at *
  generalize P.pow (g + h * t) n = W4 at *
  generalize P.pow (a + b * t) p = W5 at *
  generalize P.pow (c + d * t) q = W6 at *
  generalize hz1 : g + h * t = z1 at *
  generalize hz3 : s + t_ * ln2 = z3 at *
  generalize hz4 : a + b * t = z4 at *
  generalize hz5 : c + d * t = z5 at *
  have hbf_f : f ≠ 0 := by
    rintro rfl
    simp at hbf0
  have hbf_W5 : W5 ≠ 0 := by
    rintro rfl
    simp at hbf0
  have hbf_W6 : W6 ≠ 0 := by
    rintro rfl
    simp at hbf0
  generalize hz8 : j + k * t = z8 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz3 hz4 hz5 hz8
  grind

theorem rule9_nondegenerate_fractional_real : rule9_nondegenerate.HoldsF .real :=
  rubi323r8Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real OrdCalc.real

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule1_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals := by
  refine L.reduction (derivative% rule1) rfl (by decide) fun env hc x hF => ?_
  simp only [rule1, OSR.Toolkit.Statements.wrapped, OSR.Toolkit.Statements.inputBase,
      OSR.Toolkit.Statements.lp48LogProportional_v, OSR.Toolkit.Statements.outputBase,
      OSR.Rubi.S3_2_3.determinantCondition, OSR.Toolkit.Statements.lp48LogProportional_mul,
      OSR.Toolkit.Statements.lp48LogProportional_pow, OSR.Toolkit.Statements.leftForm,
      OSR.Toolkit.Statements.rightForm, OSR.Toolkit.Statements.lp48LogProportional_add, Conds,
      CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
      Function.update_of_ne, Function.update_self, ite_true, true_and, and_true, Bool.and_false,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "u" = u, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q, env "r" = r, env "s" = s at *
  obtain ⟨hq1, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  have hn1 : -d ≠ 0 := fun h => H6 (by linear_combination -h)
  obtain rfl : a = -(b * c) / -d := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨⟨⟨H10, H11⟩, H12⟩, H13⟩, H14⟩ := hF
  have hz1 : d ^ (-k1) = (d ^ k1)⁻¹ := zpow_shift (n := k1) H6 (-1) 0 (by ring) (by
      simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp1 := L.int_pow (v := -(b * c) / -d + b * x) (e := (k1 : 𝕜)) (r := b ^ k1 *
      (c + d * x) ^ k1 * (d ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show -(b * c) / -d + b * x = b * (c + d * x) * d ^ (-1 : ℤ) by
          field_simp, mul_zpow, mul_zpow, ← zpow_mul d, show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hp2 := L.int_pow (v := b) (e := (k1 : 𝕜)) (r := b ^ k1) k1 (H4)
      (by ring) (rfl)
  have hp3 := L.int_pow (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H6)
      (by ring) (rfl)
  have hb1 : (c + d * x) ^ k1 = (c + d * x) ^ k1 := rfl
  have hp4 := L.shift (v := c + d * x) (e := (k1 : 𝕜) + q) (r := P.pow (c + d * x) q *
      (c + d * x) ^ k1) 1 k1 H11 rfl
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H12 H13 H14 ⊢
  have hp5 := L.shift (v := b ^ k1 * f * (d ^ k1)⁻¹ * (P.pow (c + d * x) q * (c + d * x) ^ k1))
      (e := r) (r := P.pow (f * (b ^ k1 * (c + d * x) ^ k1 * (d ^ k1)⁻¹) * P.pow
      (c + d * x) q) r) 1 0 H12 (by
      (generalize d ^ k1 = X4 at *; generalize (c + d * x) ^ k1 = X3 at *; generalize b ^ k1 = X2
        at *; generalize P.pow (c + d * x) q = X1 at *; field_simp))
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp5.2, and_true]
  exact ⟨⟨⟨⟨⟨hp2.1, hp3.1, (zpow_ne_zero k1 H6)⟩, hp4.1⟩, hp5.1⟩, H13⟩, H14⟩

theorem rule1_fractional_real : rule1.HoldsF .real := rule1_reduction Laws.real

theorem rule1_fractional_complex : rule1.HoldsF .complex := rule1_reduction Laws.complex

theorem rule15_nondegenerate_fractional_real : CRule.HoldsF rule15_nondegenerate .real :=
  antiderivSubstHoldsF_near (by decide) fun env H₀ => by
    have hq₁ := (H₀ _ (List.mem_of_getElem? (i := 0) rfl))
    simp [CondF, evalF, DefinedF] at hq₁
    have hq₂ := (H₀ _ (List.mem_of_getElem? (i := 1) rfl))
    simp [CondF, evalF, DefinedF] at hq₂
    have hC := (H₀ _ (List.mem_of_getElem? (i := 2) rfl))
    simp [CondF, evalF, DefinedF] at hC
    refine ⟨2 * (env "e") * (env "g") * ((env "C") * ((env "e") * (env "f") - (env "d") *
        (env "g")))⁻¹, fun v => √((env "d") + (env "e") * v) * (√((env "f") + (env "g") * v))⁻¹,
        fun v hF => ?_⟩
    dsimp only [rule15_nondegenerate] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_nat, RealRule.def_root,
      RealRule.def_ln, RealRule.def_pow, evalF, RealRule.casts, RealRule.pow_eq, RealRule.evals,
      Function.update_self, Function.update_of_ne, true_and, and_true, ne_eq
      ] at hF ⊢
    have hF₀ := hF.self_of_nhds
    obtain ⟨hC, hD⟩ := hC
    have he : (env "e") ≠ 0 := fun h => by
      rw [h] at hq₂ hD
      simp only [mul_zero, zero_mul, zero_add, neg_eq_zero, hC, false_or, mul_eq_zero] at hq₂ hD
      exact hD hq₂
    have hg : (env "g") ≠ 0 := fun h => by
      rw [h] at hq₂ hD
      simp only [mul_zero, zero_add, add_zero, neg_zero, neg_eq_zero, hC, false_or,
          mul_eq_zero] at hq₂ hD
      exact hD hq₂
    have hm : (env "c") * √((env "d") + (env "e") * v) * (√((env "f") + (env "g") * v))⁻¹ =
        (env "c") * (√((env "d") + (env "e") * v) * (√((env "f") + (env "g") * v))⁻¹) :=
        mul_assoc _ _ _
    rw [hm] at hF₀ ⊢
    obtain ⟨⟨⟨k₁, k₂⟩, k₃⟩, hQ⟩ := hF₀
    have e₁ : (env "e") * (env "g") * ((env "A") + (env "B") * v + (env "C") * v ^ 2) = (env "C") *
        (((env "d") + (env "e") * v) * ((env "f") + (env "g") * v)) := by
      linear_combination v * hq₂ - hq₁
    have h₀ := mul_ne_zero (mul_ne_zero he hg) hQ
    rw [e₁] at h₀
    have p₁ : 0 < (env "d") + (env "e") * v := lt_of_le_of_ne k₁.1 (Ne.symm (left_ne_zero_of_mul
        (right_ne_zero_of_mul h₀)))
    have p₂ : 0 < (env "f") + (env "g") * v := lt_of_le_of_ne k₁.2.1 (Ne.symm (right_ne_zero_of_mul
        (right_ne_zero_of_mul h₀)))
    have s₁ := Real.sqrt_pos.2 p₁
    have s₂ := Real.sqrt_pos.2 p₂
    have q₁ := Real.sq_sqrt p₁.le
    have q₂ := Real.sq_sqrt p₂.le
    have eD : (env "e") * √((env "f") + (env "g") * v) ^ 2 - (env "g") * √((env "d") +
        (env "e") * v) ^ 2 = (env "e") * (env "f") - (env "d") * (env "g") := by rw [q₁, q₂]; ring
    have hD' : (env "e") * (env "f") - (env "d") * (env "g") ≠ 0 := fun h => hD
        (by linear_combination h)
    have hd := ((hasStrictDerivAt_affine (env "d") (env "e") v).sqrt p₁.ne').fun_mul
      (show HasStrictDerivAt (fun v => (√((env "f") + (env "g") * v))⁻¹) (-(√((env "f") +
          (env "g") * v) ^ 2)⁻¹ * ((env "g") / (2 * √((env "f") + (env "g") * v)))) v from
        (hasStrictDerivAt_inv s₂.ne').comp v ((hasStrictDerivAt_affine (env "f")
            (env "g") v).sqrt p₂.ne'))
    have eQ : (env "A") + (env "B") * v + (env "C") * v ^ 2 =
        (env "C") * (√((env "d") + (env "e") * v) ^ 2 * √((env "f") + (env "g") * v) ^ 2) *
            ((env "e") * (env "g"))⁻¹ := by
      rw [q₁, q₂, ← e₁]; field_simp
    refine ⟨k₁, fun E hE hx => ?_, ⟨⟨k₂, k₃⟩, (mul_pos s₁ (inv_pos.2 s₂)).ne'⟩, _,
      hd.congr_deriv (g' := ((env "e") * √((env "f") + (env "g") * v) ^ 2 -
          (env "g") * √((env "d") + (env "e") * v) ^ 2) *
        (2 * √((env "d") + (env "e") * v) * √((env "f") + (env "g") * v) ^ 3)⁻¹)
            (by field_simp; ring), ?_, ?_⟩
    · rw [hE "C" (by decide) (by decide), hE "d" (by decide) (by decide), hE "e" (by decide)
        (by decide), hE "f" (by decide) (by decide), hE "g" (by decide) (by decide)]
      exact ⟨mul_ne_zero hC fun h => hD' (by linear_combination h), by ring_nf⟩
    · rw [eD]
      exact mul_ne_zero hD' (inv_ne_zero (by positivity))
    · rw [eD, eQ]
      generalize √((env "d") + (env "e") * v) = S at s₁ ⊢
      generalize √((env "f") + (env "g") * v) = S' at s₂ ⊢
      generalize (env "e") * (env "f") - (env "d") * (env "g") = D at hD' ⊢
      generalize ((env "a") + (env "b") * Interp.real.ln ((env "c") * (S * S'⁻¹))) ^ (env "n") = T
      field_simp

end

end OSR.Rubi.S3_2_3

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S3_2_3.rule1_complex : OSR.Rubi.S3_2_3.rule1.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S3_2_3.rule1_nondegenerate) rfl [(.or (.ne (.var "d") (.int 0)) (.eq (.var "p") (.int 0)))]
    (by simp [OSR.Rubi.S3_2_3.rule1, OSR.Rubi.S3_2_3.rule1_nondegenerate, OSR.Toolkit.lp48LogProportional_repaired]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S3_2_3.rule1])
      have h1 := h (.int (.var "p")) (by simp [OSR.Rubi.S3_2_3.rule1])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S3_2_3.rule1])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S3_2_3.rule1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S3_2_3.rule1_nondegenerate_complex

theorem OSR.Rubi.S3_2_3.rule1_real : OSR.Rubi.S3_2_3.rule1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S3_2_3.rule1_nondegenerate) rfl [(.or (.ne (.var "d") (.int 0)) (.eq (.var "p") (.int 0)))]
    (by simp [OSR.Rubi.S3_2_3.rule1, OSR.Rubi.S3_2_3.rule1_nondegenerate, OSR.Toolkit.lp48LogProportional_repaired]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S3_2_3.rule1])
      have h1 := h (.int (.var "p")) (by simp [OSR.Rubi.S3_2_3.rule1])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S3_2_3.rule1])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S3_2_3.rule1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S3_2_3.rule1_nondegenerate_real

