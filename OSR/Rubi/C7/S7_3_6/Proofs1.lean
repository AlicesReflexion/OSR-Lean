module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Basic.Real.Sign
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
public import OSR.RecLin
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C5.S5_3_6.Proofs1
public import OSR.Rubi.C7.S7_3.Lemmas
public import OSR.Rubi.C7.S7_3_6.Lemmas
public import OSR.Rubi.C7.S7_3_6.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.InverseHyperbolic
public import OSR.Toolkit.InverseHyperbolicTangent
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.WeakerConditions
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_3_6

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem reduce (env:String → ℝ)
    (guard:(Cond.int Toolkit.Statements.oddHalf).Holds Interp.real env)
    (w:ℝ) (source:Defined Interp.real (Function.update env "x" w) Toolkit.Statements.src) :
    let E := Function.update env "x" w
    Defined Interp.real E Toolkit.Statements.num ∧ Defined Interp.real E (Toolkit.Statements.inv Toolkit.Statements.lp39HyperRules_den) ∧
    eval Interp.real E Toolkit.Statements.src = eval Interp.real E Toolkit.Statements.num * eval Interp.real E (Toolkit.Statements.inv Toolkit.Statements.lp39HyperRules_den) := by
  simp [Cond.Holds,Defined,eval,Interp.real] at guard
  obtain ⟨k,hk⟩ := guard
  have ki := (intValue?_eq _ _).1 hk
  have kn : env "n"=2*(k:ℝ)+1 := by linarith
  have next : intValue? ((env "n"+1)*2⁻¹) = some (k+1) := (intValue?_eq _ _).2 (by rw [kn]; push_cast; ring)
  simp [Defined,eval,Interp.real] at source
  obtain ⟨lo,hi⟩ := source
  have pos : 0 < 1+env "a"*w := by linarith
  have neg : 0 < 1+ -(env "a"*w) := by linarith
  have sq : 0 < 1+ -(env "a"^2*w^2) := by nlinarith [mul_pos pos neg]
  have ns := (Real.sqrt_pos.mpr sq).ne'
  have nz := zpow_ne_zero k neg.ne'
  have value := Toolkit.odd_exp_artanh (env "a"*w) k lo hi
  have upper : env "a"^2*w^2 ≤ 1 := by linarith
  simp [Defined,eval,Interp.real,hk,next,pos.ne',neg.ne',upper,ns,nz]
  simpa [kn,sub_eq_add_neg,mul_pow] using value

theorem recursive {F H:Expr} {cs:List Cond}
    (point: ∀ (env:String→ℝ), (∀ g ∈ cs, g.Holds Interp.real env) → ∀ w,
      let E := Function.update env "x" w
      Defined Interp.real E F → Defined Interp.real E H ∧ eval Interp.real E F = eval Interp.real E H) :
    AntiderivRecHolds Interp.real "x" cs F (.var "I1") [("I1",H)] := by
  intro env guards t source
  constructor
  · intro j hj; simp only [List.mem_singleton] at hj; subst j
    filter_upwards [source] with w hw using (point env guards w hw).1
  · intro Φ slopes
    refine ⟨Eventually.of_forall (fun _ => trivial),?_⟩
    rw [(point env guards t source.self_of_nhds).2]
    simpa [eval,recEnv] using slopes ("I1",H) (by simp)

theorem rule1_real : rule1.Holds .real := by
  apply recursive
  intro env guards w
  dsimp only
  intro source
  obtain ⟨dn,di,e⟩ := reduce env (guards _ (by simp [rule1])) w source
  exact ⟨⟨dn,di⟩,e⟩

end

section
open OSR OSR.Calculus Filter Topology

abbrev weight := Expr.pow (Toolkit.Statements.lp39HyperRules_mul Toolkit.c Toolkit.Statements.x) Toolkit.m

def rule2 : CRule := {rule1 with
  id := "integration.release4173_7_3_6_r2"
  legacyId := some ("rubi@" ++ Toolkit.Statements.lp39HyperRules_revision ++ ":" ++ Toolkit.Statements.path ++ ":2")
  body := Toolkit.Statements.lp39HyperRules_mul weight Toolkit.Statements.src
  integrals := [("I1", Toolkit.Statements.lp39HyperRules_mul (Toolkit.Statements.lp39HyperRules_mul weight Toolkit.Statements.num) (Toolkit.Statements.inv Toolkit.Statements.lp39HyperRules_den))]
  independent := ["a","c","m","n"]
  priority := 6765
  description := "Reduce the same exponential under a monomial weight."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.Statements.lp39HyperRules_revision, locator := Toolkit.Statements.path ++ "#2", license := some "MIT"}]}}

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem rule2_real : rule2.Holds .real := by
  apply recursive
  intro env guards w
  dsimp only
  intro source
  obtain ⟨dw,ds⟩ := source
  obtain ⟨dn,di,e⟩ := reduce env (guards _ (by simp [rule2,rule1])) w ds
  refine ⟨⟨⟨dw,dn⟩,di⟩,?_⟩
  change _ * eval Interp.real _ Toolkit.Statements.src = _ * _ * _
  rw [e,mul_assoc]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem splitEvenNecessary {r n : ℝ} {p j : ℤ} (h : intValue? r=some p)
    (h' : intValue? (r+n*2⁻¹)=some j) : intValue? (n*2⁻¹)=some (j-p) := by
  apply (intValue?_eq _ _).2
  push_cast
  linarith [(intValue?_eq _ _).1 h,(intValue?_eq _ _).1 h']

end

section
open OSR OSR.Calculus

def rule18_nondegenerate : CRule := {rule18 with id := rule18.id ++ "_nondegenerate", conditions := [.eq (Toolkit.Statements.lp50HyperRules_add (Toolkit.Statements.lp50HyperRules_mul (Toolkit.Statements.lp50HyperRules_pow (.var "a") (.int (2))) (.var "c")) (.var "d")) (.int (0)), .or (.int (.var "p")) (.gt (.var "c") (.int (0)))] ++ [.int (Toolkit.Statements.lp50HyperRules_mul (.var "n") (Toolkit.Statements.lp50HyperRules_pow (.int 2) (.int (-1))))]}

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule18_nondegenerate_real : rule18_nondegenerate.Holds .real := by
  apply SymDeriv.antiderivRec_lin1_def (I:=Interp.real) rule18.body rule18.integrals[0]!.2 (Toolkit.Statements.lp50HyperRules_pow (.var "c") (.var "p")) (by decide)
  intro env gs t source
  have g0 := gs _ (show rule18_nondegenerate.conditions[0]! ∈ rule18_nondegenerate.conditions by simp [rule18_nondegenerate,rule18])
  have gh := gs _ (show rule18_nondegenerate.conditions[2]! ∈ rule18_nondegenerate.conditions by simp [rule18_nondegenerate,rule18])
  norm_num [rule18_nondegenerate,rule18,Defined,eval,Interp.real,Cond.Holds] at gh g0
  obtain ⟨k,hk⟩ := gh
  have ek := (intValue?_eq _ _).1 hk
  have EE : env "d"= -(env "a")^2*(env "c") := by linarith
  rcases hp:intValue? (env "p") with _ | p
  · have hs:=source.self_of_nhds
    simp [rule18_nondegenerate,rule18,Defined,eval,Interp.real,hp] at hs
  have ep := (intValue?_eq _ _).1 hp
  have hp1 : intValue? (env "p"+env "n"*(1/2))=some (p+k) := (intValue?_eq _ _).2 (by push_cast;linarith)
  have hm1 : intValue? (env "p"+ -(env "n"*(1/2)))=some (p-k) := (intValue?_eq _ _).2 (by push_cast;linarith)
  have point (z:ℝ) (hz:Defined Interp.real (Function.update env "x" z) rule18.body) :
      (-1<env "a"*z ∧ env "a"*z<1) ∧ (p<0 → env "c"≠0) := by
    norm_num [rule18_nondegenerate,rule18,Defined,eval,Interp.real,hp] at hz
    have hc : p<0 → env "c"≠0 := by intro h zc;rw [EE,zc] at hz;simp [h] at hz
    exact ⟨by tauto,hc⟩
  have q := point t source.self_of_nhds
  refine ⟨?_,?_,?_⟩
  · norm_num [rule18_nondegenerate,rule18,Defined,eval,Interp.real,hp]
    exact q.2
  · filter_upwards [source] with z hz
    have v := point z hz
    have P : 0<1+env "a"*z := by linarith [v.1.1]
    have M : 0<1+ -(env "a"*z) := by linarith [v.1.2]
    norm_num [rule18_nondegenerate,rule18,Defined,eval,Interp.real,hp,hp1,hm1,P.ne',M.ne']
  · norm_num [rule18_nondegenerate,rule18,Defined,eval,Interp.real,hp,hp1,hm1]
    have val := splitValue p k (t:=t) (a:=env "a") (n:=env "n") (by simpa only [one_div] using ek) EE q.1.1 q.1.2
    exact val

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
open OSR OSR.Calculus

def rule9_nondegenerate : CRule := {rule9 with
  id := rule9.id ++ "_nondegenerate"
  conditions := [.eq (.app2 .add (.pow (.var "c") (.int (2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int (2)))) (.pow (.var "d") (.int (2))))) (.int (0)), .int (.var "p")] ++ [.ne (.var "d") (.int 0)]}

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem atanhLinFixed_step (I : Interp K) : WeightedStep I rule9_nondegenerate.conditions rule9_nondegenerate.body rule9_nondegenerate.integrals[0].2 _root_.OSR.Handoff.Lp55AngleProofs.Helpers.coeff := by
  intro env gs x u src
  have two : I.toInt? (2:K)=some 2 := by simpa using I.toInt?_cast 2
  have neg : I.toInt? (-1:K)=some (-1) := by simpa using I.toInt?_cast (-1)
  have ig := gs rule9_nondegenerate.conditions[1] (by exact List.getElem_mem ..)
  obtain ⟨j,hj⟩ := ig.2
  change I.toInt? (env "p")=some j at hj
  have hd := gs rule9_nondegenerate.conditions[2] (by exact List.getElem_mem ..)
  project [rule9_nondegenerate,rule9,Cond.Holds,Defined,eval] at hd
  project [rule9_nondegenerate,rule9,_root_.OSR.Handoff.Lp55AngleProofs.Helpers.coeff,weightedEnv,Defined,eval,two,neg,hj,hd] at src ⊢
  have hx := src.1.1
  have eq : env "c" + env "d"*x⁻¹ = env "d"*(1 + env "c"*x*(env "d")⁻¹)/x := by
    field_simp [hx,hd]
    ring
  have law := Toolkit.lp55AngleProofs_factor _ _ _ _ j eq src.1.2
  have Uok := fun (h : j<0) => (law.1 h).2
  have Xok := zpow_ne_zero j hx
  constructor
  · exact by grind
  · rw [law.2]
    ring

theorem rule9_nondegenerate_real : rule9_nondegenerate.Holds .real := scaled (by decide) (atanhLinFixed_step .real)

theorem rule9_nondegenerate_complex : rule9_nondegenerate.Holds .complex := scaled (by decide) (atanhLinFixed_step .complex)

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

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

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.6 #2: rewriting as another integral. -/
theorem weightedOddExpArtanh_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ae : Toolkit.ArtanhExp I P) (ic : InvCalc I) (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" rule2.conditions
      rule2.body rule2.result
      rule2.integrals := by
  intro env hcs t hF
  simp [rule2, Toolkit.Statements.inv, rule1,
    Toolkit.Statements.mone, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(a * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(a * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hae := fun x (ha : I.fnDefined Op1.arctanh (a * x)) => ae.odd (a * x) ((n + -1) * 2⁻¹) ha
  simp only [show (n + -1) * 2⁻¹ + 1 = (n + 1) * 2⁻¹ by ring, mul_pow,
    show 2 * ((n + -1) * 2⁻¹) + 1 = n by ring] at hae
  have hm := hbb.mono fun x h => (hae x h).1
  have hq := hbb.mono fun x h => (hae x h).2.1
  have hs := hbb.mono fun x h => (hae x h).2.2.1
  have hw : ∀ᶠ x in 𝓝 t, ¬P.pow (1 + (-(a * x))) ((n + -1) * 2⁻¹) = 0 ∧
      ¬I.root (1 + (-(a ^ 2 * x ^ 2))) 2 = 0 ∨
      P.powDefined (P.pow (1 + (-(a * x))) ((n + -1) * 2⁻¹) * I.root (1 + (-(a ^ 2 * x ^ 2))) 2)
        (-1) :=
    hbb.mono fun x h => Or.inl ⟨al.ne_zero _ _ (hae x h).2.1, (hae x h).2.2.2.1⟩
  have hr := (hae t hbb.self_of_nhds).2.2.2.2
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  rw [hr]
  ring

theorem rule2_fractional_real : rule2.HoldsF .real :=
  weightedOddExpArtanh_holdsF Interp.real PowerExt.real PowerCalc.real _root_.OSR.Rubi.Section7.ArtanhExp.real InvCalc.real
    PowerAlg.real

/-- 7.3.6 #18: rewriting as another integral. -/
theorem atanhExpSplitNondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ae : Toolkit.ArtanhExp I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule18_nondegenerate.conditions
      rule18_nondegenerate.body rule18_nondegenerate.result
      rule18_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule18_nondegenerate, rule18, CondF, DefinedF, evalF,
    recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hio1, hi1⟩ := hcs
  have hv1 : d = -(a ^ 2 * c) := by linear_combination he1
  subst hv1
  clear he1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(a * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(a * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hae := fun x (hp : P.powDefined (c + (-(a ^ 2 * c)) * x ^ 2) p)
    (ha : I.fnDefined Op1.arctanh (a * x)) =>
    ae.split (c) (a * x) p (n * 2⁻¹) ha (by rwa [show (c) * (1 + -((a * x) ^ 2)) = c +
      (-(a ^ 2 * c)) * x ^ 2 by ring])
  have hm : ∀ᶠ x in 𝓝 t, P.powDefined (1 + -(a * x)) (p + -(n * 2⁻¹)) := (hba.and hbb).mono fun x h
    => by
    have h := (hae x h.1 h.2).1
    rwa [show 1 + -(a * x) = 1 + -(a * x) by ring] at h
  have hq : ∀ᶠ x in 𝓝 t, P.powDefined (1 + a * x) (p + n * 2⁻¹) := (hba.and hbb).mono fun x h => by
    have h := (hae x h.1 h.2).2.1
    rwa [show 1 + (a * x) = 1 + a * x by ring] at h
  have hc := (hae t hba.self_of_nhds hbb.self_of_nhds).2.2.1
  have hr := (hae t hba.self_of_nhds hbb.self_of_nhds).2.2.2
  rw [show 2 * (n * 2⁻¹) = n by ring, show (c) * (1 + -((a * t) ^ 2)) = c + (-(a ^ 2 * c)) * t ^ 2
    by ring,
    show 1 + -(a * t) = 1 + -(a * t) by ring, show 1 + (a * t) = 1 + a * t by ring] at hr
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  linear_combination -hr

theorem rule18_nondegenerate_fractional_real : rule18_nondegenerate.HoldsF .real :=
  atanhExpSplitNondeg_holdsF Interp.real PowerExt.real PowerCalc.real _root_.OSR.Rubi.Section7.ArtanhExp.real InvCalc.real

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 7.3.6 #4: `exp (n artanh (a x))` is `(1 + a x)^(n/2) (1 - a x)^(-n/2)`. -/
theorem rule4_fractional_real : rule4.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule4.conditions
    rule4.body rule4.result rule4.integrals
  intro env hcs t hF
  simp [rule4, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_exp_eq, Toolkit.real_arctanh_eq, Toolkit.real_arctanh_defined_iff] at *
  obtain ⟨h1, hu⟩ := hF
  have hp := hu.mono fun x h => S7_3.pos_of h
  refine ⟨⟨⟨h1, hp.mono fun x h => Or.inl h.1⟩, hp.mono fun x h => Or.inl h.2,
    hp.mono fun x h => Or.inl (Real.rpow_pos_of_pos h.2 _).ne'⟩, fun Φ h => ?_⟩
  obtain ⟨s, r⟩ := hp.self_of_nhds
  refine h.congr_deriv ?_
  rw [S7_3.exp_artanh n s r]
  ring

/-- 7.3.6 #3: `exp (n artanh (a x))` is `(1 + a x)^(n/2) (1 - a x)^(-n/2)`. -/
theorem rule3_exponent_fractional_real : rule3_exponent.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule3_exponent.conditions
    rule3_exponent.body rule3_exponent.result
      rule3_exponent.integrals
  intro env hcs t hF
  simp [rule3_exponent, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "n" = n at *
  simp only [K.pow_neg_one] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_exp_eq, Toolkit.real_arctanh_eq, Toolkit.real_arctanh_defined_iff] at *
  have hu := hF
  have hp := hu.mono fun x h => S7_3.pos_of h
  refine ⟨⟨hp.mono fun x h => Or.inl h.1, hp.mono fun x h => Or.inl h.2,
    hp.mono fun x h => Or.inl (Real.rpow_pos_of_pos h.2 _).ne'⟩, fun Φ h => ?_⟩
  obtain ⟨s, r⟩ := hp.self_of_nhds
  refine h.congr_deriv ?_
  rw [S7_3.exp_artanh n s r]

theorem rule11_linear {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (L : FunLaws I P) :
    AntiderivRecHoldsF I P "x" rule11.conditions rule11.body rule11.result rule11.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule11, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "u" = u, env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨⟨hx, hC⟩, hA⟩ := hF
  obtain ⟨h1, h2, h3, h4⟩ := L.exp_arctanh_half n hA
  have e : 1 + -1 * a * x = 1 + -(a * x) := by ring
  rw [e]
  exact ⟨⟨⟨⟨hx, hC⟩, h1⟩, h2, h3⟩, by rw [h4]; ring⟩

theorem rule11_fractional_real : rule11.HoldsF .real := rule11_linear FunLaws.real

theorem rule11_fractional_complex : rule11.HoldsF .complex := rule11_linear FunLaws.complex

/-- 7.3.6 #16: `(c + d x²)^p exp (n artanh (a x))` with `d = -a² c`. -/
theorem rule16_exponent_fractional_real : rule16_exponent.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    rule16_exponent.conditions
    rule16_exponent.body rule16_exponent.result
      rule16_exponent.integrals
  intro env hcs t hF
  simp [rule16_exponent, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_exp_eq, Toolkit.real_arctanh_eq, Toolkit.real_arctanh_defined_iff, Toolkit.real_lt_iff] at *
  obtain ⟨h2, hu⟩ := hF
  obtain ⟨hcd, hc, -, -, -⟩ := hcs
  have hi : ∃ k : ℤ, p = k := hc.imp fun k h => (Interp.real.toInt?_eq _ _).1 h
  have hc' : (∃ k : ℤ, p = k) ∨ 0 < c := Or.inl hi
  have hp := hu.mono fun x h => S7_3.pos_of h
  have hd : d = -(a ^ 2 * c) := by linarith
  have fac : ∀ x, c + d * x ^ 2 = c * ((1 + a * x) * (1 + -(a * x))) := by
    intro x
    rw [hd]
    ring
  simp only [fac] at h2
  have c0 : c ≠ 0 := by
    have h := K.ne_zero _ _ h2.self_of_nhds
    exact left_ne_zero_of_mul h
  refine ⟨⟨hp.mono fun x h => Or.inl (by rw [S7_3.sq_fac]; exact mul_pos h.1 h.2), hp.mono fun x h =>
    Or.inl h.1⟩, fun Φ h => ⟨?_, ?_⟩⟩
  · exact hc'.elim (fun h => Or.inr ⟨c0, h⟩) Or.inl
  obtain ⟨s, r⟩ := hp.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [S7_3.exp_artanh n s r, fac, mul_pw hc' (mul_pos s r), S7_3.sq_fac, Real.mul_rpow s.le r.le,
    Real.mul_rpow s.le r.le]
  have en : ∀ w : ℝ, 0 < w → w ^ n = w ^ (n * 2⁻¹) * w ^ (n * 2⁻¹) := fun w hw => by
    rw [← Real.rpow_add hw]
    congr 1
    ring
  rw [en _ s]
  have s1 := (Real.rpow_pos_of_pos s (n * 2⁻¹)).ne'
  have r1 := (Real.rpow_pos_of_pos r (n * 2⁻¹)).ne'
  simp only [Real.rpow_add s, Real.rpow_add r, Real.rpow_neg s.le, Real.rpow_neg r.le]
  generalize (1 + a * t) ^ (n * 2⁻¹) = A at *
  generalize (1 + -(a * t)) ^ (n * 2⁻¹) = B at *
  field_simp

/-- 7.3.6 #17: `(c + d x²)^p exp (n artanh (a x))` with `d = -a² c`. -/
theorem rule17_exponent_fractional_real : rule17_exponent.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    rule17_exponent.conditions
    rule17_exponent.body rule17_exponent.result
      rule17_exponent.integrals
  intro env hcs t hF
  simp [rule17_exponent, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_exp_eq, Toolkit.real_arctanh_eq, Toolkit.real_arctanh_defined_iff, Toolkit.real_lt_iff] at *
  obtain ⟨h2, hu⟩ := hF
  obtain ⟨hcd, hc, -, -, -⟩ := hcs
  have hi : ∃ k : ℤ, p = k := hc.imp fun k h => (Interp.real.toInt?_eq _ _).1 h
  have hc' : (∃ k : ℤ, p = k) ∨ 0 < c := Or.inl hi
  have hp := hu.mono fun x h => S7_3.pos_of h
  have hd : d = -(a ^ 2 * c) := by linarith
  have fac : ∀ x, c + d * x ^ 2 = c * ((1 + a * x) * (1 + -(a * x))) := by
    intro x
    rw [hd]
    ring
  simp only [fac] at h2
  have c0 : c ≠ 0 := by
    have h := K.ne_zero _ _ h2.self_of_nhds
    exact left_ne_zero_of_mul h
  refine ⟨⟨hp.mono fun x h => Or.inl (by rw [S7_3.sq_fac]; exact mul_pos h.1 h.2), hp.mono fun x h =>
    Or.inl h.2, hp.mono fun x h => Or.inl (Real.rpow_pos_of_pos h.2 _).ne'⟩, fun Φ h => ⟨?_, ?_⟩⟩
  · exact hc'.elim (fun h => Or.inr ⟨c0, h⟩) Or.inl
  obtain ⟨s, r⟩ := hp.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [S7_3.exp_artanh n s r, fac, mul_pw hc' (mul_pos s r), S7_3.sq_fac, Real.mul_rpow s.le r.le,
    Real.mul_rpow s.le r.le]
  have en : ∀ w : ℝ, 0 < w → w ^ n = w ^ (n * 2⁻¹) * w ^ (n * 2⁻¹) := fun w hw => by
    rw [← Real.rpow_add hw]
    congr 1
    ring
  rw [en _ r]
  have s1 := (Real.rpow_pos_of_pos s (n * 2⁻¹)).ne'
  have r1 := (Real.rpow_pos_of_pos r (n * 2⁻¹)).ne'
  simp only [Real.rpow_add s, Real.rpow_add r]
  generalize (1 + a * t) ^ (n * 2⁻¹) = A at *
  generalize (1 + -(a * t)) ^ (n * 2⁻¹) = B at *
  field_simp

/-- 7.3.6 #10: `1 ± a x` is `±a x (1 ± 1/(a x))`, with the integer power `n/2`. -/
theorem rule10_exponent_fractional_real : rule10_exponent.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    rule10_exponent.conditions
    rule10_exponent.body rule10_exponent.result
      rule10_exponent.integrals
  intro env hcs t hF
  simp [rule10_exponent, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "u" = u at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_exp_eq, Toolkit.real_arctanh_eq, Toolkit.real_arctanh_defined_iff, Toolkit.real_lt_iff] at *
  obtain ⟨⟨h0, h1⟩, hu⟩ := hF
  obtain ⟨hcd, hni, ⟨k, hk⟩, hc⟩ := hcs
  have hk := (Interp.real.toInt?_eq _ _).1 hk
  have c0 : c ≠ 0 := hc.ne'
  have a0 : a ≠ 0 := by
    rintro rfl
    have : c ^ 2 = 0 := by linarith
    exact c0 (pow_eq_zero_iff two_ne_zero |>.1 this)
  have hx : ∀ᶠ x in 𝓝 t, x ≠ 0 := h0.mono fun x h => h.elim id fun h => h.elim (fun h => h.ne')
    fun h => h.1
  have hp := hu.mono fun x h => S7_3.pos_of h
  have e0 : ∀ x, x ≠ 0 → c + d * x⁻¹ = c * (1 + d * (c * x)⁻¹) := by
    intro x h
    field_simp
  have hw : ∀ᶠ x in 𝓝 t, 0 < 1 + d * (c * x)⁻¹ := by
    filter_upwards [h1, hx] with x h h'
    have h := h.resolve_right fun h => h.2.elim fun k hk =>
      hni k ((Interp.real.toInt?_eq _ _).2 hk)
    rw [e0 x h'] at h
    exact pos_of_mul_pos_right h hc.le
  have es : ∀ x, x ≠ 0 → 1 + (a * x)⁻¹ = (1 + a * x) * (a * x)⁻¹ := by
    intro x h
    field_simp
    ring
  have er : ∀ x, x ≠ 0 → 1 + -(a * x)⁻¹ = -1 * ((1 + -(a * x)) * (a * x)⁻¹) := by
    intro x h
    field_simp
    ring
  have hs : ∀ᶠ x in 𝓝 t, 1 + (a * x)⁻¹ ≠ 0 := by
    filter_upwards [hx, hp] with x h h'
    rw [es x h]
    exact mul_ne_zero h'.1.ne' (inv_ne_zero (mul_ne_zero a0 h))
  have hr : ∀ᶠ x in 𝓝 t, 1 + -(a * x)⁻¹ ≠ 0 := by
    filter_upwards [hx, hp] with x h h'
    rw [er x h]
    exact mul_ne_zero (by norm_num) (mul_ne_zero h'.2.ne' (inv_ne_zero (mul_ne_zero a0 h)))
  have ha : ∀ᶠ x in 𝓝 t, ¬a = 0 ∧ ¬x = 0 ∨ (0 < a * x ∨ a * x ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k) :=
    hx.mono fun x h => Or.inl ⟨a0, h⟩
  refine ⟨⟨⟨⟨hx.mono fun x h => Or.inl ⟨c0, h⟩, hw.mono fun x h => Or.inl h⟩, ha,
    hs.mono fun x h => Or.inr ⟨h, k, hk⟩⟩, ⟨ha, hr.mono fun x h => Or.inr ⟨h, k, hk⟩⟩,
    hr.mono fun x h => Or.inl ?_⟩, fun Φ h => ⟨⟨Or.inr ⟨by norm_num, k, hk⟩, Or.inl hc⟩, ?_⟩⟩
  · rw [hk, Real.rpow_intCast]
    exact zpow_ne_zero _ h
  obtain ⟨s, r⟩ := hp.self_of_nhds
  have t0 := hx.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [S7_3.exp_artanh n s r, e0 t t0, Real.mul_rpow hc.le hw.self_of_nhds.le, es t t0, er t t0]
  simp only [hk, Real.rpow_intCast, mul_zpow]
  have s1 := zpow_ne_zero k s.ne'
  have r1 := zpow_ne_zero k r.ne'
  have w1 := zpow_ne_zero k (inv_ne_zero (mul_ne_zero a0 t0))
  have m1 := zpow_ne_zero k (show (-1 : ℝ) ≠ 0 by norm_num)
  generalize (1 + a * t) ^ k = A at *
  generalize (1 + -(a * t)) ^ k = B at *
  generalize (a * t)⁻¹ ^ k = C at *
  generalize (-1 : ℝ) ^ k = D at *
  generalize (1 + d * (c * t)⁻¹) ^ p = E
  generalize c ^ p = G
  field_simp

end

end OSR.Rubi.S7_3_6

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S7_3_6.rule9_complex : OSR.Rubi.S7_3_6.rule9.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S7_3_6.rule9_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_6.rule9, OSR.Rubi.S7_3_6.rule9_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_6.rule9_nondegenerate_complex

theorem OSR.Rubi.S7_3_6.rule9_real : OSR.Rubi.S7_3_6.rule9.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_6.rule9_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_6.rule9, OSR.Rubi.S7_3_6.rule9_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_6.rule9_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S7_3_6

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule6_exponential_linear [CharZero 𝕜] (L : FunLaws I P) :
    AntiderivRecHoldsF I P "x" rule6_exponential.conditions rule6_exponential.body rule6_exponential.result rule6_exponential.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule6_exponential, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "p" = p,
      env "n" = n, env "a" = a at *
  obtain ⟨hq, ⟨k, hk⟩, -, -, -, -, hc0, -⟩ := hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  obtain rfl : n = ((2 * k + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hk
  have hv := L.pow.ne_zero _ _ h2
  obtain ⟨d1, d2, d3, h4⟩ := L.exp_arctanh_half ((2 * k + 1 : ℤ) : 𝕜) h3
  have h11 : I.lt 0 (1 : 𝕜) := by simpa using L.lt_nat 1 one_ne_zero
  have h12 := L.conj (1 + a * x) (1 + -(a * x)) 1 1 (((2 * k + 1 : ℤ) : 𝕜) * 2⁻¹)
    (.inr ⟨h11, h11⟩) (by ring)
  have h13 := h12.1.2 ⟨d1, d2⟩
  have h14 : c + d * x = c * (1 + -(a * x)) := by linear_combination x * hq
  have h15 : 1 + -(a * x) ≠ 0 := fun h => hv (by rw [h14, h, mul_zero])
  have p1 := L.shift (e := p + -1 * ((2 * k + 1 : ℤ) : 𝕜)) 1 (-(2 * k + 1)) h2 rfl
    (by push_cast; ring) rfl
  have p2 := L.int_pow (e := ((2 * k + 1 : ℤ) : 𝕜)) (2 * k + 1) hc0 rfl rfl
  have p3 := L.shift (e := ((2 * k + 1 : ℤ) : 𝕜)) 2 0 d2 rfl (by push_cast; ring) rfl
  have p4 := L.int_pow (e := ((2 * k + 1 : ℤ) : 𝕜)) (2 * k + 1) h15 rfl rfl
  have h16 := p4.2.symm.trans p3.2
  rw [show 1 + -1 * a ^ 2 * x ^ 2 = (1 + a * x) * (1 + -(a * x)) by ring, h12.2 h13, h4, p1.2, p2.2]
  refine ⟨⟨⟨h1, p1.1⟩, h13⟩, p2.1, ?_⟩
  have h17 : (c + d * x) ^ (-(2 * k + 1)) =
      (c ^ (2 * k + 1))⁻¹ * (P.pow (1 + -(a * x)) (((2 * k + 1 : ℤ) : 𝕜) * 2⁻¹) ^ 2)⁻¹ := by
    rw [h14, zpow_neg, mul_zpow, h16, zpow_zero, mul_one, mul_inv, zpow_ofNat]
  have h18 : c ^ (2 * k + 1) ≠ 0 := zpow_ne_zero _ hc0
  rw [h17, zpow_one]
  field_simp

theorem rule6_exponential_fractional_real : rule6_exponential.HoldsF .real := rule6_exponential_linear FunLaws.real

theorem rule6_exponential_fractional_complex : rule6_exponential.HoldsF .complex := rule6_exponential_linear FunLaws.complex

theorem rule6_linear [CharZero 𝕜] (L : FunLaws I P) :
    AntiderivRecHoldsF I P "x" rule6.conditions rule6.body rule6.result rule6.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule6, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "p" = p,
      env "n" = n, env "a" = a at *
  obtain ⟨hq, ⟨k, hk⟩, -, -, -, -, hc0, -⟩ := hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  obtain rfl : n = ((2 * k + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hk
  have hv := L.pow.ne_zero _ _ h2
  obtain ⟨d1, d2, d3, h4⟩ := L.exp_arctanh_half ((2 * k + 1 : ℤ) : 𝕜) h3
  have h11 : I.lt 0 (1 : 𝕜) := by simpa using L.lt_nat 1 one_ne_zero
  have h12 := L.conj (1 + a * x) (1 + -(a * x)) 1 1 (((2 * k + 1 : ℤ) : 𝕜) * 2⁻¹)
    (.inr ⟨h11, h11⟩) (by ring)
  have h13 := h12.1.2 ⟨d1, d2⟩
  have h14 : c + d * x = c * (1 + -(a * x)) := by linear_combination x * hq
  have h15 : 1 + -(a * x) ≠ 0 := fun h => hv (by rw [h14, h, mul_zero])
  have p1 := L.shift (e := p + -1 * ((2 * k + 1 : ℤ) : 𝕜)) 1 (-(2 * k + 1)) h2 rfl
    (by push_cast; ring) rfl
  have p2 := L.int_pow (e := ((2 * k + 1 : ℤ) : 𝕜)) (2 * k + 1) hc0 rfl rfl
  have p3 := L.shift (e := ((2 * k + 1 : ℤ) : 𝕜)) 2 0 d2 rfl (by push_cast; ring) rfl
  have p4 := L.int_pow (e := ((2 * k + 1 : ℤ) : 𝕜)) (2 * k + 1) h15 rfl rfl
  have h16 := p4.2.symm.trans p3.2
  rw [show 1 + -1 * a ^ 2 * x ^ 2 = (1 + a * x) * (1 + -(a * x)) by ring, h12.2 h13, h4, p1.2, p2.2]
  refine ⟨⟨⟨h1, p1.1⟩, h13⟩, p2.1, ?_⟩
  have h17 : (c + d * x) ^ (-(2 * k + 1)) =
      (c ^ (2 * k + 1))⁻¹ * (P.pow (1 + -(a * x)) (((2 * k + 1 : ℤ) : 𝕜) * 2⁻¹) ^ 2)⁻¹ := by
    rw [h14, zpow_neg, mul_zpow, h16, zpow_zero, mul_one, mul_inv, zpow_ofNat]
  have h18 : c ^ (2 * k + 1) ≠ 0 := zpow_ne_zero _ hc0
  rw [h17, zpow_one]
  field_simp

theorem rule6_fractional_real : rule6.HoldsF .real := rule6_linear FunLaws.real

theorem rule6_fractional_complex : rule6.HoldsF .complex := rule6_linear FunLaws.complex

theorem rule7_linear [CharZero 𝕜] (L : FunLaws I P) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body rule7.result rule7.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule7, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "u" = u, env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨-, hc0, H1, H2, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨d1, d2, d3, h3⟩ := L.exp_arctanh_half n h2
  rw [show c + d * x = c * (1 + d * x * c⁻¹) by field_simp] at h1 ⊢
  obtain ⟨e1, e2, e3⟩ := L.scale c _ p hc0 h1
  rw [show -1 * a * x = -(a * x) by ring, h3, e3]
  exact ⟨⟨⟨⟨H2, e2⟩, d1⟩, d2, d3⟩, e1, by ring⟩

theorem rule7_fractional_real : rule7.HoldsF .real := rule7_linear FunLaws.real

theorem rule7_fractional_complex : rule7.HoldsF .complex := rule7_linear FunLaws.complex

theorem rule8_linear [CharZero 𝕜] (L : FunLaws I P) :
    AntiderivRecHoldsF I P "x" rule8.conditions rule8.body rule8.result rule8.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule8, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "u" = u, env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨d1, d2, d3, h3⟩ := L.exp_arctanh_half n h2
  rw [show -1 * a * x = -(a * x) by ring, h3]
  exact ⟨⟨⟨h1, d1⟩, d2, d3⟩, by ring⟩

theorem rule8_fractional_real : rule8.HoldsF .real := rule8_linear FunLaws.real

theorem rule8_fractional_complex : rule8.HoldsF .complex := rule8_linear FunLaws.complex

theorem rule19_exponent_linear [CharZero 𝕜] (L : FunLaws I P) :
    AntiderivRecHoldsF I P "x" rule19_exponent.conditions rule19_exponent.body rule19_exponent.result rule19_exponent.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule19_exponent, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨hq, -, -, ⟨k, hk⟩, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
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
  refine ⟨⟨p1.1, p3.1⟩, p2.1, ?_⟩
  have h7 : c ^ k ≠ 0 := zpow_ne_zero k hc0
  have h8 : (1 + a * x) ^ k ≠ 0 := zpow_ne_zero k h3
  have h9 : (1 + -(a * x)) ^ k ≠ 0 := zpow_ne_zero k h4
  rw [zpow_neg, h6, mul_zpow, mul_zpow, mul_zpow, inv_zpow, zpow_add₀ h3, zpow_one]
  field_simp

theorem rule19_exponent_fractional_real : rule19_exponent.HoldsF .real := rule19_exponent_linear FunLaws.real

theorem rule19_exponent_fractional_complex : rule19_exponent.HoldsF .complex := rule19_exponent_linear FunLaws.complex

theorem rule20_exponent_linear [CharZero 𝕜] (L : FunLaws I P) :
    AntiderivRecHoldsF I P "x" rule20_exponent.conditions rule20_exponent.body rule20_exponent.result rule20_exponent.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule20_exponent, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨hq, -, -, ⟨k, hk⟩, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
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
  refine ⟨⟨p1.1, p3.1, zpow_ne_zero _ h4⟩, ⟨p2.1, h7⟩, ?_⟩
  rw [h6, mul_zpow, mul_zpow, mul_zpow, inv_zpow, zpow_add₀ h4, zpow_one]
  field_simp

theorem rule20_exponent_fractional_real : rule20_exponent.HoldsF .real := rule20_exponent_linear FunLaws.real

theorem rule20_exponent_fractional_complex : rule20_exponent.HoldsF .complex := rule20_exponent_linear FunLaws.complex

theorem rule5_linear [CharZero 𝕜] (L : FunLaws I P) :
    AntiderivRecHoldsF I P "x" rule5.conditions rule5.body rule5.result rule5.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule5, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨hq, ⟨k, hk⟩, -, hc0, -⟩ := hc
  obtain ⟨h2, h3⟩ := hF
  obtain rfl : n = ((2 * k + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hk
  have hv := L.pow.ne_zero _ _ h2
  obtain ⟨d1, d2, d3, h4⟩ := L.exp_arctanh_half ((2 * k + 1 : ℤ) : 𝕜) h3
  have h11 : I.lt 0 (1 : 𝕜) := by simpa using L.lt_nat 1 one_ne_zero
  have h12 := L.conj (1 + a * x) (1 + -(a * x)) 1 1 (((2 * k + 1 : ℤ) : 𝕜) * 2⁻¹)
    (.inr ⟨h11, h11⟩) (by ring)
  have h13 := h12.1.2 ⟨d1, d2⟩
  have h14 : c + d * x = c * (1 + -(a * x)) := by linear_combination x * hq
  have h15 : 1 + -(a * x) ≠ 0 := fun h => hv (by rw [h14, h, mul_zero])
  have p1 := L.shift (e := p + -1 * ((2 * k + 1 : ℤ) : 𝕜)) 1 (-(2 * k + 1)) h2 rfl
    (by push_cast; ring) rfl
  have p2 := L.int_pow (e := ((2 * k + 1 : ℤ) : 𝕜)) (2 * k + 1) hc0 rfl rfl
  have p3 := L.shift (e := ((2 * k + 1 : ℤ) : 𝕜)) 2 0 d2 rfl (by push_cast; ring) rfl
  have p4 := L.int_pow (e := ((2 * k + 1 : ℤ) : 𝕜)) (2 * k + 1) h15 rfl rfl
  have h16 := p4.2.symm.trans p3.2
  rw [show 1 + -1 * a ^ 2 * x ^ 2 = (1 + a * x) * (1 + -(a * x)) by ring, h12.2 h13, h4, p1.2, p2.2]
  refine ⟨⟨p1.1, h13⟩, p2.1, ?_⟩
  have h17 : (c + d * x) ^ (-(2 * k + 1)) =
      (c ^ (2 * k + 1))⁻¹ * (P.pow (1 + -(a * x)) (((2 * k + 1 : ℤ) : 𝕜) * 2⁻¹) ^ 2)⁻¹ := by
    rw [h14, zpow_neg, mul_zpow, h16, zpow_zero, mul_one, mul_inv, zpow_ofNat]
  have h18 : c ^ (2 * k + 1) ≠ 0 := zpow_ne_zero _ hc0
  rw [h17, zpow_one]
  field_simp

theorem rule5_fractional_real : rule5.HoldsF .real := rule5_linear FunLaws.real

theorem rule5_fractional_complex : rule5.HoldsF .complex := rule5_linear FunLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule14_exponent_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule14_exponent.conditions rule14_exponent.body
        rule14_exponent.result rule14_exponent.integrals := by
  refine L.reduction (derivative% rule14_exponent) rfl (by decide) fun env hc x hF => ?_
  simp only [rule14_exponent, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨hq1, Ho1, Ho2, H1, ⟨k1, hi1⟩, H2, H3, H4⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : d = -(a ^ 2 * c) := by linear_combination hq1
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := c + (-(a ^ 2 * c))
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (c + (-(a ^ 2 * c)) * x ^ 2) ((k1 : 𝕜) / 2)
      * (c + (-(a ^ 2 * c)) * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + (-(a ^ 2 * c))
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (c + (-(a ^ 2 * c))
      * x ^ 2) ((k1 : 𝕜) / 2)) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨hp1.1, H6⟩, ⟨⟨⟨⟨hp1.1, H6⟩, mul_ne_zero (mul_ne_zero (H4) (H2)) (H1)⟩,
      mul_ne_zero (H2) (H1)⟩, fun _ => FnDeriv.arctanh ic H6 rfl⟩, ?_⟩
  have hn1 : a * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H6)
      (by linear_combination (-(a * x) - 1) * h)
  have hn2 : a * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H6)
      (by linear_combination (-(a * x) + 1) * h)
  have hn3 : 1 + -(a * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(a * x) ^ 2 = (-1) * (a * x - 1) * (a * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  generalize P.pow (c + (-(a ^ 2 * c)) * x ^ 2) ((k1 : 𝕜) / 2) = X1 at *
  generalize I.fn .arctanh (a * x) = X2 at *
  generalize I.exp (n * X2) = X3 at *
  generalize eD1 : 1 + -(a * x) ^ 2 = D1 at *
  generalize eD2 : n ^ 2 + -1 * 4 * ((k1 : 𝕜) / 2 + 1) ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule14_exponent_fractional_real : rule14_exponent.HoldsF .real :=
    rule14_exponent_reduction Laws.real .real

theorem rule14_exponent_fractional_complex : rule14_exponent.HoldsF .complex :=
    rule14_exponent_reduction Laws.complex .complex

theorem rule23_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule23.conditions rule23.body rule23.result rule23.integrals := by
  refine L.reduction (derivative% rule23) rfl (by decide) fun env hc x hF => ?_
  simp only [rule23, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨hq1, Ho1, Ho2, ⟨k1, hi1⟩, H1, H2, H3⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : d = -(a ^ 2 * c) := by linear_combination hq1
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := c + (-(a ^ 2 * c))
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (c + (-(a ^ 2 * c)) * x ^ 2) ((k1 : 𝕜) / 2)
      * (c + (-(a ^ 2 * c)) * x ^ 2)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + (-(a ^ 2 * c))
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (c + (-(a ^ 2 * c))
      * x ^ 2) ((k1 : 𝕜) / 2)) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : (k1 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : 2 * (-(a ^ 2 * c)) * ((k1 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show 2 * (-(a ^ 2 * c)) * ((k1 : 𝕜) / 2 + 1) = (-1) * c * ((k1 : 𝕜) + 2)
        * a ^ 2 by (field_simp)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (hn1)) (pow_ne_zero _ H3)
  refine ⟨⟨H4, H5⟩, ⟨⟨⟨⟨hp1.1, H5⟩, hn2⟩, hn2⟩, fun _ => FnDeriv.arctanh ic H5 rfl⟩, ?_⟩
  have hn3 : a * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H5)
      (by linear_combination (-(a * x) - 1) * h)
  have hn4 : a * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H5)
      (by linear_combination (-(a * x) + 1) * h)
  have hn5 : 1 + -(a * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(a * x) ^ 2 = (-1) * (a * x - 1) * (a * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn3)) (hn4)
  have hn6 : (k1 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + 1 = (1 / 2) * ((k1 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (by norm_num) (hn1)
  generalize P.pow (c + (-(a ^ 2 * c)) * x ^ 2) ((k1 : 𝕜) / 2) = X1 at *
  generalize I.fn .arctanh (a * x) = X2 at *
  generalize I.exp (n * X2) = X3 at *
  generalize eD1 : 1 + -(a * x) ^ 2 = D1 at *
  generalize eD2 : (k1 : 𝕜) / 2 + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule23_fractional_real : rule23.HoldsF .real := rule23_reduction Laws.real .real .real

theorem rule23_fractional_complex : rule23.HoldsF .complex :=
    rule23_reduction Laws.complex .complex .complex

theorem rule26_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule26.conditions rule26.body rule26.result rule26.integrals := by
  refine L.reduction (derivative% rule26) rfl (by decide) fun env hc x hF => ?_
  simp only [rule26, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨hq1, Ho1, Ho2, H1, ⟨k1, hi1⟩, H2, H3, H4⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : d = -(a ^ 2 * c) := by linear_combination hq1
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := c + (-(a ^ 2 * c))
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (c + (-(a ^ 2 * c)) * x ^ 2) ((k1 : 𝕜) / 2)
      * (c + (-(a ^ 2 * c)) * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + (-(a ^ 2 * c))
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (c + (-(a ^ 2 * c))
      * x ^ 2) ((k1 : 𝕜) / 2)) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨hp1.1, H6⟩, ⟨⟨⟨⟨hp1.1, H6⟩, mul_ne_zero (mul_ne_zero (H4) (H3)) (H1)⟩,
      mul_ne_zero (H3) (H1)⟩, fun _ => FnDeriv.arctanh ic H6 rfl⟩, ?_⟩
  have hn1 : a * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H6)
      (by linear_combination (-(a * x) - 1) * h)
  have hn2 : a * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H6)
      (by linear_combination (-(a * x) + 1) * h)
  have hn3 : 1 + -(a * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(a * x) ^ 2 = (-1) * (a * x - 1) * (a * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  generalize P.pow (c + (-(a ^ 2 * c)) * x ^ 2) ((k1 : 𝕜) / 2) = X1 at *
  generalize I.fn .arctanh (a * x) = X2 at *
  generalize I.exp (n * X2) = X3 at *
  generalize eD1 : 1 + -(a * x) ^ 2 = D1 at *
  generalize eD2 : n ^ 2 + -1 * 4 * ((k1 : 𝕜) / 2 + 1) ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule26_fractional_real : rule26.HoldsF .real := rule26_reduction Laws.real .real

theorem rule26_fractional_complex : rule26.HoldsF .complex := rule26_reduction Laws.complex .complex

end

end OSR.Rubi.S7_3_6
