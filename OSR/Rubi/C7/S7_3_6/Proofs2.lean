module

public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.LinearCombination
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.RecLin
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C7.S7_3.Lemmas
public import OSR.Rubi.C7.S7_3_6.Lemmas
public import OSR.Rubi.C7.S7_3_6.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.InverseHyperbolic
public import OSR.Toolkit.InverseHyperbolicTangent
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigonometricValues
public import OSR.Rubi.C7.S7_3_6.RuleLemmas

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_3_6

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem expFactor_holds (C : Calc I) : rule43_constant.HoldsIn I := by
  refine Toolkit.extract C rule43_constant.conditions Toolkit.Statements.onePower (Toolkit.Statements.expTerm (Toolkit.Statements.linearParts_affine "a" "b"))
    (Toolkit.Statements.expTerm (.var "a")) (by decide)
    (by simp [Toolkit.Statements.onePower, Toolkit.Statements.linearParts_affine, Defined, Ok, Expr.varList, imp_iff_not_or, or_comm]) ?_
  intro env hc t
  have hb := hc (.eq (.var "b") (.int 0)) (by simp [rule43_constant])
  norm_num [Cond.Holds, Defined, eval] at hb
  simp [Toolkit.Statements.expTerm, Toolkit.Statements.linearParts_affine, Defined, eval, hb]

theorem rule43_constant_real : rule43_constant.Holds .real :=
  expFactor_holds Calc.real

theorem rule43_constant_complex : rule43_constant.Holds .complex :=
  expFactor_holds Calc.complex

end

section
open OSR OSR.Calculus

def rule29_nondegenerate : CRule := {rule29 with id := rule29.id ++ "_nondegenerate", conditions := [.eq (Toolkit.Statements.lp50HyperRules_add (Toolkit.Statements.lp50HyperRules_mul (Toolkit.Statements.lp50HyperRules_pow (.var "a") (.int (2))) (.var "c")) (.var "d")) (.int (0)), .or (.int (.var "p")) (.gt (.var "c") (.int (0)))] ++ [.int (Toolkit.Statements.lp50HyperRules_mul (.var "n") (Toolkit.Statements.lp50HyperRules_pow (.int 2) (.int (-1))))]}

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

end

section
attribute [local simp] _root_.OSR.Toolkit.notNegHalf _root_.OSR.Toolkit.intValue_real_neg_half_eq_none _root_.OSR.Toolkit.notHalf _root_.OSR.Toolkit.intValue_real_half_eq_none _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem atanhSq_step (I : Interp K) : WeightedStep I rule36.conditions rule36.body rule36.integrals[0].2 _root_.OSR.Handoff.Lp55AngleProofs.Helpers.coeff := by
  intro env gs x u src
  have two : I.toInt? (2:K)=some 2 := by simpa using I.toInt?_cast 2
  have neg : I.toInt? (-1:K)=some (-1) := by simpa using I.toInt?_cast (-1)
  have ig := gs rule36.conditions[1] (by exact List.getElem_mem ..)
  obtain ⟨j,hj⟩ := ig.2
  change I.toInt? (env "p")=some j at hj
  have rel := gs rule36.conditions[0] (by exact List.getElem_mem ..)
  project [rule36,Cond.Holds,Defined,eval,two] at rel
  have dbl : I.toInt? (2*env "p")=some (2*j) := (I.toInt?_eq ..).2 (by rw [(I.toInt?_eq ..).1 hj];push_cast;ring)
  project [rule36,_root_.OSR.Handoff.Lp55AngleProofs.Helpers.coeff,weightedEnv,Defined,eval,two,neg,hj,dbl] at src ⊢
  have hx := src.1.1
  have eq : env "c" + env "d"*(x^2)⁻¹ = env "d"*(1 + -(env "a"^2*x^2))/(x^2) := by
    field_simp [hx]
    linear_combination x^2*rel
  have law := Toolkit.lp55AngleProofs_factor _ _ _ _ j eq src.1.2
  have Uok := fun (h : j<0) => (law.1 h).2
  have Xok := zpow_ne_zero j hx
  have D := fun (h : j<0) => (law.1 h).1
  have X2 := zpow_ne_zero (2*j) hx
  have xx : (x^2)^j = x^(2*j) := by rw [zpow_mul]; norm_num
  rw [xx] at law
  refine ⟨D,?_,?_⟩
  · exact by have angle := src.2; grind
  · rw [law.2]
    ring

theorem rule36_real : rule36.Holds .real := scaled (by decide) (atanhSq_step .real)

theorem rule36_complex : rule36.Holds .complex := scaled (by decide) (atanhSq_step .complex)

end

section
open OSR OSR.Calculus Filter Topology

/-- Under any additional guards, a single admissible source neighbourhood
is enough to refute the real projection of this recurrence. -/
theorem coth_no_active_repair (guards : List Cond) (env : String → ℝ) (t : ℝ)
    (hg : ∀ g ∈ guards, g.Holds .real env)
    (hs : ∀ᶠ x in 𝓝 t, Defined .real (Function.update env "x" x) rule47.body) :
    ¬ AntiderivRecHolds .real "x" guards rule47.body rule47.result rule47.integrals := by
  apply not_antiderivRecHolds_integrand env t hg hs
  exact ⟨_,List.Mem.head _,Toolkit.coth_domains_disjoint env t hs.self_of_nhds⟩

/-- counterexample: Every point in the real source domain is outside the domain of the residual artanh. Additional guards cannot yield an active real repair. -/
theorem rule47_counterexample_real : ¬ rule47.Holds .real := by
  let env : String → ℝ := fun s => if s="n" ∨ s="a" then 2 else 1
  apply coth_no_active_repair rule47.conditions env 1
  · norm_num [rule47,env,Cond.Holds,Defined,eval,Interp.real,Toolkit.intValue_real_neg_one,intValue?_eq]
    exact ⟨1,by norm_num⟩
  · filter_upwards [lt_mem_nhds (show (1/2:ℝ)<1 by norm_num)] with x hx
    have hz : 1 < 2*x := by linarith
    have hp : 0 < 2*x := by linarith
    have lo := inv_pos.mpr hp
    have hi : (2*x)⁻¹ < 1 := by rw [← one_div,div_lt_iff₀ hp]; linarith
    have bounds : 2*x ≠ 0 ∧ -1 < (2*x)⁻¹ ∧ (2*x)⁻¹ < 1 := ⟨hp.ne',by linarith,hi⟩
    simpa [rule47,env,Defined,eval,Interp.real,Toolkit.intValue_real_neg_one] using bounds

/-- With ordinary real powers the affine exponential factor is valid for
every real exponent on the real artanh domain. -/
theorem exp_artanh_rpow (z n : ℝ) (h : -1 < z ∧ z < 1) :
    Real.exp (n*Real.artanh z) = (1+z)^(n/2) / (1-z)^(n/2) := by
  have hp : 0 < 1+z := by linarith [h.1]
  have hm : 0 < 1-z := by linarith [h.2]
  rw [Real.artanh_eq_half_log ⟨h.1.le,h.2.le⟩, Real.log_div hp.ne' hm.ne',
    Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hm, ← Real.exp_sub]
  congr 1
  ring

end

section
open OSR OSR.Calculus Filter Topology

def exampleEnv (n : ℝ) (s : String) : ℝ :=
  if s="n" then n else if s="d" ∨ s="m" then 1 else 0

end

section
open OSR OSR.Calculus

def rule33_nondegenerate : CRule := {Toolkit.quadraticAtanh with
  id := Toolkit.quadraticAtanh.id ++ "_nondegenerate"
  conditions := Toolkit.quadraticAtanh.conditions ++ [.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))]}

end

section
open OSR OSR.Calculus

def rule41_nondegenerate : CRule := {Toolkit.atanhExp with
  id := Toolkit.atanhExp.id ++ "_nondegenerate"
  conditions := Toolkit.atanhExp.conditions ++ [.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))]}

def rule43_nondegenerate : CRule := {Toolkit.weightedAtanhExp with
  id := Toolkit.weightedAtanhExp.id ++ "_nondegenerate"
  conditions := Toolkit.weightedAtanhExp.conditions ++ [.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))]}

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted Filter Topology

theorem step (r : CRule) (hr : r = rule41_nondegenerate ∨ r = rule43_nondegenerate) :
    WeightedStep Interp.real r.conditions r.body r.integrals[0]!.2 (.int 1) := by
  intro env guards x u src
  have hg := guards (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))
    (by rcases hr with h|h <;> subst r <;> exact List.Mem.head _)
  simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_neg_one] at hg
  obtain ⟨j,hj⟩ := hg
  have hz : -1 < env "c"*(env "a"+env "b"*x) ∧ env "c"*(env "a"+env "b"*x) < 1 := by
    rcases hr with h|h <;> subst r <;>
      simp [rule41_nondegenerate,Toolkit.atanhExp,rule43_nondegenerate,Toolkit.weightedAtanhExp,
        Defined,eval,Interp.real,weightedEnv] at src <;> tauto
  obtain ⟨hp,hm,he⟩ := Toolkit.atanh_core _ _ _ _ _ j ((intValue?_eq ..).1 hj) hz
  have hmj := zpow_ne_zero j hm
  simp only [neg_mul, mul_assoc] at hp hm hmj he
  rcases hr with h|h <;> subst r <;>
    simp [rule41_nondegenerate,Toolkit.atanhExp,rule43_nondegenerate,Toolkit.weightedAtanhExp,
      Defined,eval,Interp.real,weightedEnv,Toolkit.intValue_real_neg_one,hj,hp,hm,hmj,he,mul_assoc] at src ⊢
  all_goals tauto

theorem rule43_nondegenerate_real : rule43_nondegenerate.Holds .real :=
  single (step _ (Or.inr rfl))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted Filter Topology

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem quadratic_active :
    ∃ env : String → ℝ, (∀ g ∈ rule33_nondegenerate.conditions, g.Holds .real env) ∧
        (∀ᶠ x in 𝓝 (0:ℝ), Defined .real (Function.update env "x" x) Toolkit.quadraticAtanh.body) ∧
        eval .real (Function.update env "x" 0) Toolkit.quadraticAtanh.body ≠ 0 := by
  refine ⟨Toolkit.lp56QuadraticDomain_sample 2,?_,Filter.Eventually.of_forall fun x => ?_,?_⟩ <;>
    norm_num [rule33_nondegenerate,Toolkit.quadraticAtanh,Toolkit.lp56QuadraticDomain_sample,Cond.Holds,Defined,eval,Interp.real]

end

section
open OSR OSR.Calculus

def rule44_nondegenerate : CRule := {Toolkit.shiftedAtanh with
  id := Toolkit.shiftedAtanh.id ++ "_nondegenerate"
  conditions := Toolkit.shiftedAtanh.conditions ++ [
    .ne Toolkit.constantDenom (.int 0), .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    Toolkit.coefficientGuard]}

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted Filter Topology

theorem shift_step : WeightedStep .real rule44_nondegenerate.conditions
    rule44_nondegenerate.body rule44_nondegenerate.integrals[0]!.2 Toolkit.lp56Shift_coeff := by
  intro env gs x u src
  have he := gs rule44_nondegenerate.conditions[1] (List.getElem_mem ..)
  have hq := gs rule44_nondegenerate.conditions[3] (List.getElem_mem ..)
  have hg := gs rule44_nondegenerate.conditions[4] (List.getElem_mem ..)
  have hd := gs rule44_nondegenerate.conditions[5] (List.getElem_mem ..)
  simp [rule44_nondegenerate,Toolkit.shiftedAtanh,Toolkit.constantDenom,Toolkit.coefficientGuard,Cond.Holds,Defined,eval,Interp.real] at he hq hg hd
  obtain ⟨j,hj⟩ := hg
  simp [rule44_nondegenerate,Toolkit.shiftedAtanh,weightedEnv,Defined,eval,Interp.real] at src
  obtain ⟨⟨k,hk,hkn⟩,hz⟩ := src
  have hP := (intValue?_eq ..).1 hk
  have hN := (intValue?_eq ..).1 hj
  have plus : intValue? (env "p" + env "n"*2⁻¹) = some (k+j) :=
    (intValue?_eq ..).2 (by rw [hP,hN];push_cast;rfl)
  have minus : intValue? (env "p" + -(env "n"*2⁻¹)) = some (k-j) :=
    (intValue?_eq ..).2 (by rw [hP,hN];push_cast;ring)
  let a := env "a"; let b := env "b"; let c := env "c"; let d := env "d"; let e := env "e"
  let Q := 1 + -(a^2); let P := c+d*x+e*x^2; let D := c*Q⁻¹
  let M := 1 + -a + -(b*x); let U := 1+a+b*x
  have qNZ : Q≠0 := hq
  have fac : k=0 ∨ P=D*M*U := by
    rcases hd with h|h
    · left; exact_mod_cast hP.symm.trans h
    · right
      change Q*d+2*a*b*c=0 at h
      change b^2*c+e*Q=0 at he
      change P=c*Q⁻¹*M*U
      field_simp [qNZ]
      dsimp [P,M,U]
      linear_combination x*h + x^2*he
  obtain ⟨hD,law⟩ := Toolkit.powerFactor P D M U k fac hkn
  have hm : M≠0 := by dsimp [M,a,b];linarith [hz.2]
  have hp : U≠0 := by dsimp [U,a,b];linarith [hz.1]
  have hU : 1+(a+b*x)=U := by dsimp [U];ring
  have hM : 1-(a+b*x)=M := by dsimp [M];ring
  have ex := Toolkit.evenExpArtanh hN hz.1 hz.2
  change Real.exp (env "n"*Real.artanh (a+b*x)) = _ at ex
  rw [hU,hM] at ex
  simp [rule44_nondegenerate,Toolkit.shiftedAtanh,Toolkit.constantDenom,weightedEnv,Defined,eval,Interp.real,
    hk,plus,minus,hq,show 1 + -env "a" + -(env "b"*x) ≠ 0 from hm,
    show 1+env "a"+env "b"*x ≠ 0 from hp]
  refine ⟨fun hk hc => hD hk (by simp [D,c,hc]),?_⟩
  change u*P^k*Real.exp (env "n"*Real.artanh (a+b*x))=D^k*(u*M^(k-j)*U^(k+j))
  rw [ex,law,zpow_add₀ hp,zpow_sub₀ hm,div_eq_mul_inv]
  ring

theorem rule44_nondegenerate_real : rule44_nondegenerate.Holds .real := scaled (by decide) shift_step

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem shift_exponent_necessary (env : String → ℝ) (x : ℝ)
    (hs : Defined .real (Function.update env "x" x) Toolkit.shiftedAtanh.body)
    (hr : Defined .real (Function.update env "x" x) Toolkit.shiftedAtanh.integrals[0]!.2) :
    ∃ k : ℤ, env "n"*2⁻¹ = (k:ℝ) := by
  simp [Toolkit.shiftedAtanh,Defined,eval,Interp.real] at hs hr
  obtain ⟨⟨j,hj,_⟩,_⟩ := hs
  obtain ⟨_,⟨l,hl,_⟩⟩ := hr
  refine ⟨l-j,?_⟩
  have hp := (intValue?_eq ..).1 hj
  have hsum := (intValue?_eq ..).1 hl
  push_cast
  linarith

theorem shift_denominator_necessary (env : String → ℝ)
    (hr : Defined .real env Toolkit.shiftedAtanh.result) : 1 + -(env "a" ^ 2) ≠ 0 := by
  simp [Toolkit.shiftedAtanh,Defined,eval,Interp.real] at hr
  exact hr.1

theorem shift_active :
    ∃ env : String → ℝ, (∀ g ∈ rule44_nondegenerate.conditions, g.Holds .real env) ∧
        (∀ᶠ x in 𝓝 (0:ℝ), Defined .real (Function.update env "x" x) Toolkit.shiftedAtanh.body) ∧
        eval .real (Function.update env "x" 0) Toolkit.shiftedAtanh.body ≠ 0 := by
  refine ⟨Toolkit.setting 0,?_,Filter.Eventually.of_forall fun x => ?_,?_⟩ <;>
    norm_num [rule44_nondegenerate,Toolkit.shiftedAtanh,Toolkit.constantDenom,Toolkit.coefficientGuard,Toolkit.setting,Cond.Holds,Defined,eval,Interp.real]

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open Calculus

def rule42_exponential : CRule := { Toolkit.rubi733er40 with
  conditions := [(Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "m")), (.gt (Toolkit.Statements.Helpers.integrationBounds_z 0) (Toolkit.Statements.Helpers.integrationBounds_v "m")), (.gt (Toolkit.Statements.Helpers.integrationBounds_v "n") (Toolkit.Statements.Helpers.integrationBounds_z (-1))), (.gt (Toolkit.Statements.Helpers.integrationBounds_z 1) (Toolkit.Statements.Helpers.integrationBounds_v "n")),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)] }

def rule42 : CRule := { Toolkit.rubi736r40 with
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

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.6 #43: rewriting as another integral. -/
theorem weightedAtanhExpGuarded_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ae : ∀ u q, I.fnDefined .arctanh u → P.powDefined (1 + u) q ∧ P.powDefined (1 + -u) q ∧
      I.exp (2 * q * I.fn .arctanh u) = P.pow (1 + u) q * (P.pow (1 + -u) q)⁻¹)
    (ic : InvCalc I) (al : PowerAlg I P) (cs : List Cond) :
    AntiderivRecHoldsF I P "x" cs
      rule43_nondegenerate.body rule43_nondegenerate.result
      rule43_nondegenerate.integrals := by
  intro env _ t hF
  simp [rule43_nondegenerate, Toolkit.weightedAtanhExp, DefinedF, evalF, recEnv]
    at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * (a + b * x)) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * (a + b * x)) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hae := fun x (ha : I.fnDefined Op1.arctanh (c * (a + b * x))) =>
    ae (c * (a + b * x)) (n * 2⁻¹) ha
  have he1 (x : 𝕜) : 1 + c * (a + b * x) = 1 + a * c + b * c * x := by ring
  have he2 (x : 𝕜) : 1 + -(c * (a + b * x)) = 1 + (-(a * c)) + (-(b * c * x)) := by ring
  simp only [he1, he2, show 2 * (n * 2⁻¹) = n by ring] at hae
  have hm := hbb.mono fun x h => (hae x h).1
  have hq := hbb.mono fun x h => (hae x h).2.1
  have hw : ∀ᶠ x in 𝓝 t, ¬P.pow (1 + (-(a * c)) + (-(b * c * x))) (n * 2⁻¹) = 0 ∨
      P.powDefined (P.pow (1 + (-(a * c)) + (-(b * c * x))) (n * 2⁻¹)) (-1) :=
    hq.mono fun x h => Or.inl (al.ne_zero _ _ h)
  have hr := (hae t hbb.self_of_nhds).2.2
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  rw [hr]
  ring

theorem rule43_nondegenerate_fractional_real : rule43_nondegenerate.HoldsF .real :=
  weightedAtanhExpGuarded_holdsF Interp.real PowerExt.real PowerCalc.real
    _root_.OSR.Rubi.Section7.ArtanhExp.real.int InvCalc.real PowerAlg.real _

/-- Over `ℂ`, `exp (2 q artanh u)` is the quotient of the principal powers of `1 + u` and `1 - u`,
because `artanh u` is half the difference of their logarithms. -/
theorem complex_exp_artanh (u q : ℂ) (h : Interp.complex.fnDefined .arctanh u) :
    PowerExt.complex.powDefined (1 + u) q ∧ PowerExt.complex.powDefined (1 + -u) q ∧
      Interp.complex.exp (2 * q * Interp.complex.fn .arctanh u) =
        PowerExt.complex.pow (1 + u) q * (PowerExt.complex.pow (1 + -u) q)⁻¹ := by
  have h1 : 1 + u ∈ Complex.slitPlane := h.1
  have h2 : 1 + -u ∈ Complex.slitPlane := by rw [← sub_eq_add_neg]; exact h.2
  refine ⟨Or.inl h1, Or.inl h2, ?_⟩
  rw [(InvValues.complex.arctanh_ln u h).2.2]
  show Complex.exp (2 * q * (2⁻¹ * Complex.log (1 + u) + -(2⁻¹ * Complex.log (1 + -u)))) =
    (1 + u) ^ q * ((1 + -u) ^ q)⁻¹
  rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero h1),
    Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero h2), ← Complex.exp_neg,
    ← Complex.exp_add]
  congr 1
  ring

theorem rule43_fractional_real : rule43.HoldsF .real :=
  weightedAtanhExpGuarded_holdsF Interp.real PowerExt.real PowerCalc.real
    _root_.OSR.Rubi.Section7.ArtanhExp.real.int InvCalc.real PowerAlg.real _

theorem rule43_fractional_complex : rule43.HoldsF .complex :=
  weightedAtanhExpGuarded_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    complex_exp_artanh InvCalc.complex PowerAlg.complex _

omit [CharZero 𝕜] in
/-- 7.3.6 #43: rewriting as another integral. -/
theorem expFactor_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule43_constant.conditions
      rule43_constant.body rule43_constant.result
      rule43_constant.integrals := by
  intro env hcs t hF
  simp [rule43_constant, Toolkit.Statements.expTerm, Toolkit.Statements.onePower,
    Toolkit.Statements.linearParts_affine, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  have hb00 : b = 0 := by tauto
  simp only [hb00, zero_mul, add_zero] at hF ⊢
  obtain ⟨hba, hbb⟩ := hF
  have he1 := hcs
  subst he1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbc := hbb.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  clear hba hbb h1
  have hex0 := fc.exp_ne (n * I.fn Op1.arctanh (c * a))
  generalize I.exp (n * I.fn Op1.arctanh (c * a)) = ex1 at *
  generalize I.fn Op1.arctanh (c * a) = z1 at *
  generalize P.pow (d + e * t) m = W1 at *
  generalize hz1 : d + e * t = z1 at *
  field_simp

theorem rule43_constant_fractional_real : rule43_constant.HoldsF .real :=
  expFactor_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule43_constant_fractional_complex : rule43_constant.HoldsF .complex :=
  expFactor_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- Release 7.3.6 #44 fails at `d = u = 1`, `a = b = c = e = n = p = 0` and `x = 1`: the
integrand contains `x ^ 0`, which is defined, while the result contains `0 ^ 0`, which is not. -/
theorem rule44_nondegenerate_fractional_counterexample_real : ¬rule44_nondegenerate.HoldsF .real :=
  by
  intro h
  let env : String → ℝ := fun s => if s = "d" ∨ s = "u" then 1 else 0
  have hp (u : ℝ) (hu : u ≠ 0) : PowerExt.real.powDefined u 0 :=
    Or.inr ⟨hu, 0, by simp⟩
  have e2 : PowerExt.real.pow 0 2 = 0 := by rw [PowerCalc.real.pow_two]; simp
  have hcs : ∀ c ∈ rule44_nondegenerate.conditions, CondF Interp.real PowerExt.real env c := by
    simp [rule44_nondegenerate, Toolkit.shiftedAtanh, Toolkit.constantDenom, Toolkit.coefficientGuard,
      CondF, DefinedF, evalF, env, e2]
  have hx0 : ∀ᶠ x in 𝓝 (1 : ℝ), x ≠ 0 := isOpen_ne.mem_nhds one_ne_zero
  have ha : Interp.real.fnDefined .arctanh 0 := by simp [Interp.real]
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedF Interp.real PowerExt.real
      (Function.update env "x" v) rule44_nondegenerate.body := by
    filter_upwards [hx0] with x h0
    simp [rule44_nondegenerate, Toolkit.shiftedAtanh, DefinedF, evalF, env, Function.update, hp x
      h0, ha]
  have hI := (((h env hcs 1 hF).2 (fun _ v => evalF Interp.real PowerExt.real
    (Function.update env "x" 1) Toolkit.shiftedAtanh.integrals.head!.2 * v) (by
      intro i hi
      obtain rfl := List.mem_singleton.1 hi
      exact hasDerivAt_const_mul _)).1).self_of_nhds
  simp [rule44_nondegenerate, Toolkit.shiftedAtanh, DefinedF, evalF, env, recEnv, e2] at hI
  rcases hI with h | ⟨h, -⟩
  · simp at h
  · exact h rfl

/-- Release 7.3.6 #44 fails over `ℂ` at `d = u = 1`, `a = b = c = e = n = p = 0` and `x = 1`: the
integrand contains `x ^ 0`, which is defined, while the result contains `0 ^ 0`, which is not. -/
theorem rule44_nondegenerate_fractional_counterexample_complex : ¬rule44_nondegenerate.HoldsF
  .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "d" ∨ s = "u" then 1 else 0
  have hp (u : ℂ) (hu : u ≠ 0) : PowerExt.complex.powDefined u 0 :=
    Or.inr ⟨hu, 0, by simp⟩
  have e2 : PowerExt.complex.pow 0 2 = 0 := by rw [PowerCalc.complex.pow_two]; simp
  have hcs : ∀ c ∈ rule44_nondegenerate.conditions, CondF Interp.complex PowerExt.complex env c := by
    simp [rule44_nondegenerate, Toolkit.shiftedAtanh, Toolkit.constantDenom, Toolkit.coefficientGuard,
      CondF, DefinedF, evalF, env, e2]
  have hx0 : ∀ᶠ x in 𝓝 (1 : ℂ), x ≠ 0 := isOpen_ne.mem_nhds one_ne_zero
  have ha : Interp.complex.fnDefined .arctanh 0 := by simp [Interp.complex]
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) rule44_nondegenerate.body := by
    filter_upwards [hx0] with x h0
    simp [rule44_nondegenerate, Toolkit.shiftedAtanh, DefinedF, evalF, env, Function.update, hp x
      h0, ha]
  have hI := (((h env hcs 1 hF).2 (fun _ v => evalF Interp.complex PowerExt.complex
    (Function.update env "x" 1) Toolkit.shiftedAtanh.integrals.head!.2 * v) (by
      intro i hi
      obtain rfl := List.mem_singleton.1 hi
      exact hasDerivAt_const_mul _)).1).self_of_nhds
  simp [rule44_nondegenerate, Toolkit.shiftedAtanh, DefinedF, evalF, env, recEnv, e2] at hI
  rcases hI with h | ⟨h, -⟩
  · simp at h
  · exact h rfl

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

end

end OSR.Rubi.S7_3_6

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S7_3_6

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule30_linear [CharZero 𝕜] (L : FunLaws I P) :
    AntiderivRecHoldsF I P "x" rule30.conditions rule30.body rule30.result rule30.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule30, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨hq, -, -, ⟨k, hk⟩, -⟩ := hc
  obtain ⟨⟨h0, h1⟩, h2⟩ := hF
  obtain rfl : n = 2 * (k : 𝕜) := by linear_combination 2 * hk
  obtain ⟨h3, h4, h5⟩ := L.exp_arctanh k h2
  have h6 : c + d * x ^ 2 = c * ((1 + a * x) * (1 + -(a * x))) := by
    linear_combination x ^ 2 * hq
  have hv := L.pow.ne_zero _ _ h1
  have hc0 : c ≠ 0 := fun h => hv (by rw [h6, h, zero_mul])
  have p1 := L.shift (e := p + -1 * (2 * (k : 𝕜)) * 2⁻¹) 1 (-k) h1 rfl (by push_cast; ring) rfl
  have p2 := L.int_pow (e := 2 * (k : 𝕜) * 2⁻¹) k hc0 (by ring) rfl
  have p3 := L.int_pow (e := 2 * (k : 𝕜)) (k + k) h3 (by push_cast; ring) rfl
  rw [h5, p1.2, p2.2, p3.2]
  refine ⟨⟨⟨h0, p1.1⟩, p3.1⟩, p2.1, ?_⟩
  have h7 : c ^ k ≠ 0 := zpow_ne_zero k hc0
  have h8 : (1 + a * x) ^ k ≠ 0 := zpow_ne_zero k h3
  have h9 : (1 + -(a * x)) ^ k ≠ 0 := zpow_ne_zero k h4
  rw [zpow_neg, h6, mul_zpow, mul_zpow, mul_zpow, inv_zpow, zpow_add₀ h3, zpow_one]
  field_simp

theorem rule30_fractional_real : rule30.HoldsF .real := rule30_linear FunLaws.real

theorem rule30_fractional_complex : rule30.HoldsF .complex := rule30_linear FunLaws.complex

theorem rule31_linear [CharZero 𝕜] (L : FunLaws I P) :
    AntiderivRecHoldsF I P "x" rule31.conditions rule31.body rule31.result rule31.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule31, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨hq, -, -, ⟨k, hk⟩, -⟩ := hc
  obtain ⟨⟨h0, h1⟩, h2⟩ := hF
  obtain rfl : n = 2 * (k : 𝕜) := by linear_combination 2 * hk
  obtain ⟨h3, h4, h5⟩ := L.exp_arctanh k h2
  have h6 : c + d * x ^ 2 = c * ((1 + a * x) * (1 + -(a * x))) := by
    linear_combination x ^ 2 * hq
  have hv := L.pow.ne_zero _ _ h1
  have hc0 : c ≠ 0 := fun h => hv (by rw [h6, h, zero_mul])
  have p1 := L.shift (e := p + 2 * (k : 𝕜) * 2⁻¹) 1 k h1 rfl (by push_cast; ring) rfl
  have p2 := L.int_pow (e := 2 * (k : 𝕜) * 2⁻¹) k hc0 (by ring) rfl
  have p3 := L.int_pow (e := 2 * (k : 𝕜)) (k + k) h4 (by push_cast; ring) rfl
  have h7 : c ^ k ≠ 0 := zpow_ne_zero k hc0
  have h8 : (1 + a * x) ^ k ≠ 0 := zpow_ne_zero k h3
  have h9 : (1 + -(a * x)) ^ k ≠ 0 := zpow_ne_zero k h4
  rw [show 1 + -1 * a * x = 1 + -(a * x) by ring, h5, p1.2, p2.2, p3.2]
  refine ⟨⟨⟨h0, p1.1⟩, p3.1, zpow_ne_zero _ h4⟩, ⟨p2.1, h7⟩, ?_⟩
  rw [h6, mul_zpow, mul_zpow, mul_zpow, inv_zpow, zpow_add₀ h4, zpow_one]
  field_simp

theorem rule31_fractional_real : rule31.HoldsF .real := rule31_linear FunLaws.real

theorem rule31_fractional_complex : rule31.HoldsF .complex := rule31_linear FunLaws.complex

theorem rule46_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule46.conditions rule46.body rule46.result rule46.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule46, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "n" = n, env "c" = c, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  have ha1 : (a * c⁻¹ + b * x * c⁻¹)⁻¹ = c * (a + b * x)⁻¹ := by field_simp
  simp only [ha1]
  have hn1 : a * c⁻¹ + b * x * c⁻¹ ≠ 0 := by
    rw [show a * c⁻¹ + b * x * c⁻¹ = ((a + b * x)) / (c) by (field_simp)]
    exact div_ne_zero (H5) (H3)
  exact ⟨⟨⟨⟨H3, H3⟩, hn1⟩, H6⟩, trivial⟩

theorem rule46_fractional_real : rule46.HoldsF .real := rule46_linear Laws.real

theorem rule46_fractional_complex : rule46.HoldsF .complex := rule46_linear Laws.complex

end

end OSR.Rubi.S7_3_6
