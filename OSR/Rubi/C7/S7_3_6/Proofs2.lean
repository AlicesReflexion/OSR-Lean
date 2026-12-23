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
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.InverseHyperbolic
public import OSR.Toolkit.InverseHyperbolicTangent
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RealRule
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigonometricValues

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

theorem rule29_nondegenerate_real : rule29_nondegenerate.Holds .real := by
  apply SymDeriv.antiderivRec_lin1_def (I:=Interp.real) rule29.body rule29.integrals[0]!.2 (Toolkit.Statements.lp50HyperRules_pow (.var "c") (.var "p")) (by decide)
  intro env gs t source
  have g0 := gs _ (show rule29_nondegenerate.conditions[0]! ∈ rule29_nondegenerate.conditions by simp [rule29_nondegenerate,rule29])
  have gh := gs _ (show rule29_nondegenerate.conditions[2]! ∈ rule29_nondegenerate.conditions by simp [rule29_nondegenerate,rule29])
  norm_num [rule29_nondegenerate,rule29,Defined,eval,Interp.real,Cond.Holds] at gh g0
  obtain ⟨k,hk⟩ := gh
  have ek := (intValue?_eq _ _).1 hk
  have EE : env "d"= -(env "a")^2*(env "c") := by linarith
  rcases hp:intValue? (env "p") with _ | p
  · have hs:=source.self_of_nhds
    simp [rule29_nondegenerate,rule29,Defined,eval,Interp.real,hp] at hs
  rcases hm:intValue? (env "m") with _ | m
  · have hs:=source.self_of_nhds
    simp [rule29_nondegenerate,rule29,Defined,eval,Interp.real,hm] at hs
  have ep := (intValue?_eq _ _).1 hp
  have hp1 : intValue? (env "p"+env "n"*(1/2))=some (p+k) := (intValue?_eq _ _).2 (by push_cast;linarith)
  have hm1 : intValue? (env "p"+ -(env "n"*(1/2)))=some (p-k) := (intValue?_eq _ _).2 (by push_cast;linarith)
  have point (z:ℝ) (hz:Defined Interp.real (Function.update env "x" z) rule29.body) :
      (-1<env "a"*z ∧ env "a"*z<1) ∧ (p<0 → env "c"≠0) ∧ (m<0 → z≠0) := by
    norm_num [rule29_nondegenerate,rule29,Defined,eval,Interp.real,hp,hm] at hz
    have hc : p<0 → env "c"≠0 := by intro h zc;rw [EE,zc] at hz;simp [h] at hz
    exact ⟨by tauto,hc,by tauto⟩
  have q := point t source.self_of_nhds
  refine ⟨?_,?_,?_⟩
  · norm_num [rule29_nondegenerate,rule29,Defined,eval,Interp.real,hp]
    exact q.2.1
  · filter_upwards [source] with z hz
    have v := point z hz
    have P : 0<1+env "a"*z := by linarith [v.1.1]
    have M : 0<1+ -(env "a"*z) := by linarith [v.1.2]
    norm_num [rule29_nondegenerate,rule29,Defined,eval,Interp.real,hp,hm,hp1,hm1,P.ne',M.ne']
    exact v.2.2
  · norm_num [rule29_nondegenerate,rule29,Defined,eval,Interp.real,hp,hm,hp1,hm1]
    have val := splitValue p k (t:=t) (a:=env "a") (n:=env "n") (by simpa only [one_div] using ek) EE q.1.1 q.1.2
    linear_combination t^m * val

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem reciprocalOddDerivative (a n t:ℝ) (j m:ℤ) (Φ:ℝ→ℝ) (hn:n=2*(j:ℝ)+1) (ht:t≠0)
    (lo:-1<t⁻¹*a⁻¹) (hi:t⁻¹*a⁻¹<1)
    (s:HasDerivAt Φ ((1+t⁻¹*a⁻¹)^(j+1) / ((t⁻¹)^(m+2)*(1-(t⁻¹*a⁻¹))^j*Real.sqrt (1-(t⁻¹)^2*(a^2)⁻¹))) t⁻¹) :
    HasDerivAt (fun z=> -Φ z⁻¹) (t^m*Real.exp (n*Real.artanh (t⁻¹*a⁻¹))) t := by
  have M : 0<1-t⁻¹*a⁻¹ := by linarith
  have P : 0<1+t⁻¹*a⁻¹ := by linarith
  have S : 0<Real.sqrt (1-(t⁻¹*a⁻¹)^2) := Real.sqrt_pos.mpr (by nlinarith [mul_pos M P])
  apply ((s.comp t (hasDerivAt_inv ht)).neg).congr_deriv
  rw [Toolkit.oddExpValue hn lo hi,show (t⁻¹)^2*(a^2)⁻¹=(t⁻¹*a⁻¹)^2 by simp only [mul_pow,inv_pow]]
  rw [inv_zpow,zpow_add₀ ht]
  norm_num
  field_simp [ht,zpow_ne_zero j M.ne',zpow_ne_zero m ht,S.ne']

theorem rule48_real : rule48.Holds .real := by
  change AntiderivSubstHolds Interp.real "x" rule48.conditions rule48.body rule48.result rule48.integrals rule48.substs
  intro env gs t source
  have g0 := gs _ (show rule48.conditions[0]! ∈ rule48.conditions by simp [rule48])
  norm_num [rule48,Defined,eval,Interp.real,Cond.Holds] at g0
  obtain ⟨j,hj⟩ := g0
  have hn : env "n"=2*(j:ℝ)+1 := by linarith [(intValue?_eq _ _).1 hj]
  have hJ : intValue? ((env "n"+1)*(1/2))=some (j+1) := (intValue?_eq _ _).2 (by push_cast;linarith)
  have hs:=source.self_of_nhds
  norm_num [rule48,Defined,eval,Interp.real] at hs
  have ht:t≠0 := by tauto
  have hi:t⁻¹*(env "a")⁻¹<1 := by tauto
  have lo:-1<t⁻¹*(env "a")⁻¹ := by tauto
  have cont:Continuous (fun z:ℝ=>z*(env "a")⁻¹) := by fun_prop
  have good := (cont.continuousAt.eventually (Ioo_mem_nhds lo hi)).and
    ((continuousAt_id (x:=t⁻¹)).eventually_ne (inv_ne_zero ht))
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j0 hj0
    simp only [rule48,List.mem_singleton] at hj0
    subst j0
    constructor
    · filter_upwards [source] with z hz
      norm_num [rule48,Defined,eval,Interp.real] at hz ⊢
      tauto
    · have E:substAt Interp.real env rule48.substs "x" "I1" t=t⁻¹ := by norm_num [rule48,Defined,eval,Interp.real,substAt]
      rw [E]
      filter_upwards [good] with z G
      obtain ⟨⟨gl,gh⟩,gz⟩:=G
      change z≠0 at gz
      change -1<z*(env "a")⁻¹ at gl
      change z*(env "a")⁻¹<1 at gh
      have P : 0<1+z*(env "a")⁻¹ := by linarith
      have N : 0<1+ -(z*(env "a")⁻¹) := by linarith
      have R : 0<1+ -(z^2*((env "a")⁻¹)^2) := by nlinarith [mul_pos P N]
      rw [inv_pow] at R
      have hA : env "a"≠0 := by tauto
      norm_num [rule48,Defined,eval,Interp.real,hj,hJ,gz,hA,P.ne',N.ne',R.le,R.ne',zpow_ne_zero _ gz,zpow_ne_zero _ N.ne',Real.sqrt_ne_zero'.mpr R]
  · filter_upwards with z
    norm_num [rule48,Defined,eval,Interp.real,substEnv]
  · have sr := slopes _ (show rule48.integrals[0]! ∈ rule48.integrals by simp [rule48])
    norm_num [rule48,Defined,eval,Interp.real,substAt,substEnv,hj,hJ] at sr ⊢
    have result := reciprocalOddDerivative (env "a") (env "n") t j 0 (Φ "I1") hn ht lo hi (by
      simpa only [sub_eq_add_neg,div_eq_mul_inv,mul_inv_rev,inv_pow,inv_zpow,inv_inv,neg_mul,zero_add,zpow_ofNat] using sr)
    simpa only [zpow_zero,one_mul,Function.comp_apply] using result

theorem rule49_real : rule49.Holds .real := by
  change AntiderivSubstHolds Interp.real "x" rule49.conditions rule49.body rule49.result rule49.integrals rule49.substs
  intro env gs t source
  have g0 := gs _ (show rule49.conditions[0]! ∈ rule49.conditions by simp [rule49])
  norm_num [rule49,Defined,eval,Interp.real,Cond.Holds] at g0
  obtain ⟨j,hj⟩ := g0
  have hn : env "n"=2*(j:ℝ)+1 := by linarith [(intValue?_eq _ _).1 hj]
  have hJ : intValue? ((env "n"+1)*(1/2))=some (j+1) := (intValue?_eq _ _).2 (by push_cast;linarith)
  obtain ⟨m,hm⟩ := (gs _ (show Cond.int (.var "m") ∈ rule49.conditions by simp [rule49])).2
  change intValue? (env "m")=some m at hm
  have hm2 : intValue? (env "m"+2)=some (m+2) := (intValue?_eq _ _).2 (by push_cast;linarith [(intValue?_eq _ _).1 hm])
  have hs:=source.self_of_nhds
  norm_num [rule49,Defined,eval,Interp.real,hm,hm2] at hs
  have ht:t≠0 := by tauto
  have hi:t⁻¹*(env "a")⁻¹<1 := by tauto
  have lo:-1<t⁻¹*(env "a")⁻¹ := by tauto
  have cont:Continuous (fun z:ℝ=>z*(env "a")⁻¹) := by fun_prop
  have good := (cont.continuousAt.eventually (Ioo_mem_nhds lo hi)).and
    ((continuousAt_id (x:=t⁻¹)).eventually_ne (inv_ne_zero ht))
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j0 hj0
    simp only [rule49,List.mem_singleton] at hj0
    subst j0
    constructor
    · filter_upwards [source] with z hz
      norm_num [rule49,Defined,eval,Interp.real,hm,hm2] at hz ⊢
      tauto
    · have E:substAt Interp.real env rule49.substs "x" "I1" t=t⁻¹ := by norm_num [rule49,Defined,eval,Interp.real,substAt]
      rw [E]
      filter_upwards [good] with z G
      obtain ⟨⟨gl,gh⟩,gz⟩:=G
      change z≠0 at gz
      change -1<z*(env "a")⁻¹ at gl
      change z*(env "a")⁻¹<1 at gh
      have P : 0<1+z*(env "a")⁻¹ := by linarith
      have N : 0<1+ -(z*(env "a")⁻¹) := by linarith
      have R : 0<1+ -(z^2*((env "a")⁻¹)^2) := by nlinarith [mul_pos P N]
      rw [inv_pow] at R
      have hA : env "a"≠0 := by tauto
      norm_num [rule49,Defined,eval,Interp.real,hm,hm2,hj,hJ,gz,hA,P.ne',N.ne',R.le,R.ne',zpow_ne_zero _ gz,zpow_ne_zero _ N.ne',Real.sqrt_ne_zero'.mpr R]
  · filter_upwards with z
    norm_num [rule49,Defined,eval,Interp.real,substEnv]
  · have sr := slopes _ (show rule49.integrals[0]! ∈ rule49.integrals by simp [rule49])
    norm_num [rule49,Defined,eval,Interp.real,substAt,substEnv,hj,hJ,hm,hm2] at sr ⊢
    simp only [show (-2 + -m) = -(m+2) by omega,zpow_neg,inv_inv] at sr
    have result := reciprocalOddDerivative (env "a") (env "n") t j m (Φ "I1") hn ht lo hi (by
      simpa only [sub_eq_add_neg,div_eq_mul_inv,mul_inv_rev,inv_pow,inv_zpow,inv_inv,neg_mul] using sr)
    simpa only [Function.comp_apply] using result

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

theorem rule41_nondegenerate_real : rule41_nondegenerate.Holds .real :=
  single (step _ (Or.inl rfl))

theorem rule43_nondegenerate_real : rule43_nondegenerate.Holds .real :=
  single (step _ (Or.inr rfl))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted Filter Topology

theorem quadratic_step : WeightedStep .real rule33_nondegenerate.conditions
    rule33_nondegenerate.body rule33_nondegenerate.integrals[0]!.2 Toolkit.lp56Quadratic_coeff := by
  intro env gs x u src
  have rel := gs rule33_nondegenerate.conditions[0] (List.getElem_mem ..)
  have hg := gs rule33_nondegenerate.conditions[2] (List.getElem_mem ..)
  simp [rule33_nondegenerate,Toolkit.quadraticAtanh,Cond.Holds,Defined,eval,Interp.real] at rel hg
  obtain ⟨j,hj⟩ := hg
  simp [rule33_nondegenerate,Toolkit.quadraticAtanh,weightedEnv,Defined,eval,Interp.real] at src
  obtain ⟨⟨k,hk,hkn⟩,hz⟩ := src
  have hP := (intValue?_eq ..).1 hk
  have hN := (intValue?_eq ..).1 hj
  have plus : intValue? (env "p" + env "n"*2⁻¹) = some (k+j) :=
    (intValue?_eq ..).2 (by rw [hP,hN];push_cast;rfl)
  have minus : intValue? (env "p" + -(env "n"*2⁻¹)) = some (k-j) :=
    (intValue?_eq ..).2 (by rw [hP,hN];push_cast;ring)
  have hC : k<0 → env "c" ≠ 0 := by
    intro h hc
    have dd : env "d" = 0 := by simpa [hc] using rel
    exact hkn h (by simp [hc,dd])
  have hp : 1+env "a"*x ≠ 0 := by linarith [hz.1]
  have hm : 1+ -(env "a"*x) ≠ 0 := by linarith [hz.2]
  have val := Toolkit.lp56Quadratic_factor _ _ _ _ _ k j rel hN hz
  simp only [neg_mul] at val
  simp [rule33_nondegenerate,Toolkit.quadraticAtanh,weightedEnv,Defined,eval,Interp.real,
    hk,plus,minus,hp,hm]
  refine ⟨hC,?_⟩
  linear_combination u * val

theorem rule33_nondegenerate_real : rule33_nondegenerate.Holds .real :=
  scaled (by decide) quadratic_step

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

/-- 7.3.6 #29: rewriting as another integral. -/
theorem atanhWeightedExpSplitNondeg_holdsF (I : Interp 𝕜) (P : PowerExt I)
  (K : PowerCalc I P)
    (ae : Toolkit.ArtanhExp I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule29_nondegenerate.conditions
      rule29_nondegenerate.body
        rule29_nondegenerate.result
      rule29_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule29_nondegenerate, rule29, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, hio1, hi1⟩ := hcs
  have hv1 : d = -(a ^ 2 * c) := by linear_combination he1
  subst hv1
  clear he1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(a * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(a * x) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hae := fun x (hp : P.powDefined (c + (-(a ^ 2 * c)) * x ^ 2) p)
    (ha : I.fnDefined Op1.arctanh (a * x)) =>
    ae.split (c) (a * x) p (n * 2⁻¹) ha (by rwa [show (c) * (1 + -((a * x) ^ 2)) = c +
      (-(a ^ 2 * c)) * x ^ 2 by ring])
  have hm : ∀ᶠ x in 𝓝 t, P.powDefined (1 + -(a * x)) (p + -(n * 2⁻¹)) := (hbb.and hbc).mono fun x h
    => by
    have h := (hae x h.1 h.2).1
    rwa [show 1 + -(a * x) = 1 + -(a * x) by ring] at h
  have hq : ∀ᶠ x in 𝓝 t, P.powDefined (1 + a * x) (p + n * 2⁻¹) := (hbb.and hbc).mono fun x h => by
    have h := (hae x h.1 h.2).2.1
    rwa [show 1 + (a * x) = 1 + a * x by ring] at h
  have hc := (hae t hbb.self_of_nhds hbc.self_of_nhds).2.2.1
  have hr := (hae t hbb.self_of_nhds hbc.self_of_nhds).2.2.2
  rw [show 2 * (n * 2⁻¹) = n by ring, show (c) * (1 + -((a * t) ^ 2)) = c + (-(a ^ 2 * c)) * t ^ 2
    by ring,
    show 1 + -(a * t) = 1 + -(a * t) by ring, show 1 + (a * t) = 1 + a * t by ring] at hr
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  linear_combination -P.pow t m * hr

theorem rule29_nondegenerate_fractional_real : rule29_nondegenerate.HoldsF
  .real :=
  atanhWeightedExpSplitNondeg_holdsF Interp.real PowerExt.real PowerCalc.real _root_.OSR.Rubi.Section7.ArtanhExp.real
    InvCalc.real

/-- 7.3.6 #33: rewriting as another integral. -/
theorem quadraticAtanhGuarded_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ae : Toolkit.ArtanhExp I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule33_nondegenerate.conditions
      rule33_nondegenerate.body rule33_nondegenerate.result
      rule33_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule33_nondegenerate, Toolkit.quadraticAtanh, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "u" = u at *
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
  linear_combination -u * hr

theorem rule33_nondegenerate_fractional_real : rule33_nondegenerate.HoldsF .real :=
  quadraticAtanhGuarded_holdsF Interp.real PowerExt.real PowerCalc.real _root_.OSR.Rubi.Section7.ArtanhExp.real InvCalc.real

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

/-- 7.3.6 #26: `(c + d x²)^p exp (n artanh (a x))` with `d = -a² c`. -/
theorem rule27_fractional_real : rule27.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule27.conditions
    rule27.body rule27.result
      rule27.integrals
  intro env hcs t hF
  simp [rule27, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_exp_eq, Toolkit.real_arctanh_eq, Toolkit.real_arctanh_defined_iff, Toolkit.real_lt_iff] at *
  obtain ⟨⟨h1, h2⟩, hu⟩ := hF
  obtain ⟨hcd, hc, -, -, -⟩ := hcs
  have hc' : (∃ k : ℤ, p = k) ∨ 0 < c :=
    hc.imp (fun h => h.imp fun k h => (Interp.real.toInt?_eq _ _).1 h) id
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
  refine ⟨⟨⟨h1, hp.mono fun x h => Or.inl (by rw [S7_3.sq_fac]; exact mul_pos h.1 h.2)⟩, hp.mono fun x h
    => Or.inl h.1⟩, fun Φ h => ⟨?_, ?_⟩⟩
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

/-- 7.3.6 #27: `(c + d x²)^p exp (n artanh (a x))` with `d = -a² c`. -/
theorem rule28_fractional_real : rule28.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule28.conditions
    rule28.body rule28.result
      rule28.integrals
  intro env hcs t hF
  simp [rule28, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_exp_eq, Toolkit.real_arctanh_eq, Toolkit.real_arctanh_defined_iff, Toolkit.real_lt_iff] at *
  obtain ⟨⟨h1, h2⟩, hu⟩ := hF
  obtain ⟨hcd, hc, -, -, -⟩ := hcs
  have hc' : (∃ k : ℤ, p = k) ∨ 0 < c :=
    hc.imp (fun h => h.imp fun k h => (Interp.real.toInt?_eq _ _).1 h) id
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
  refine ⟨⟨⟨h1, hp.mono fun x h => Or.inl (by rw [S7_3.sq_fac]; exact mul_pos h.1 h.2)⟩, hp.mono fun x h
    => Or.inl h.2, hp.mono fun x h => Or.inl (Real.rpow_pos_of_pos h.2 _).ne'⟩, fun Φ h => ⟨?_, ?_⟩⟩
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

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule44_fractional_real : rule44.HoldsF .real := by
  refine Laws.real.linear (by decide) fun env hc x hF => ?_
  simp [rule44, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed] at hc hF ⊢
  obtain ⟨h1, h2, hp, -, h3, -, h4, -, -, -, h5⟩ := hc
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
    env "p" = p, env "u" = u at *
  obtain ⟨hQ, hz⟩ := hF
  have hz : -1 < a + b * x ∧ a + b * x < 1 := hz
  have hD : 1 + -a ^ 2 ≠ 0 := fun h => mul_ne_zero (pow_ne_zero 2 h5) h3 (by rw [h] at h2; linarith)
  have hp : (∃ k : ℤ, p = k) ∨ 0 < c * (1 + -a ^ 2)⁻¹ := hp.imp_right fun h => h.2
  have hκ := mul_ne_zero h3 (inv_ne_zero hD)
  have p₁ : 0 < 1 + -a + -(b * x) := by linarith [hz.2]
  have p₂ : 0 < 1 + a + b * x := by linarith [hz.1]
  have hd : d * (1 + -a ^ 2) = -(2 * a * b * c) := by
    apply mul_left_cancel₀ h5
    linear_combination (1 + -a ^ 2) * h1 + 2 * a * h2
  have e1 : c + d * x + e * x ^ 2 =
      c * (1 + -a ^ 2)⁻¹ * ((1 + -a + -(b * x)) * (1 + a + b * x)) := by
    field_simp
    linear_combination x * hd + x ^ 2 * h2
  have e2 : Interp.real.exp (n * Interp.real.fn .arctanh (a + b * x)) =
      (1 + a + b * x) ^ (n * 2⁻¹) * ((1 + -a + -(b * x)) ^ (n * 2⁻¹))⁻¹ := by
    refine (RealRule.exp_artanh hz.1 hz.2 n).trans ?_
    rw [show 1 + (a + b * x) = 1 + a + b * x by
        ring, show 1 - (a + b * x) = 1 + -a + -(b * x) by ring]
  refine ⟨⟨.inl p₁, .inl p₂⟩, ⟨hD, RealRule.defined_of hp hκ⟩, ?_⟩
  simp only [RealRule.pow_eq] at *
  rw [e2, e1, RealRule.mul_base hp (mul_pos p₁ p₂), Real.mul_rpow p₁.le p₂.le,
    Real.rpow_add p₁, Real.rpow_neg p₁.le, Real.rpow_add p₂]
  ring

end

end OSR.Rubi.S7_3_6
