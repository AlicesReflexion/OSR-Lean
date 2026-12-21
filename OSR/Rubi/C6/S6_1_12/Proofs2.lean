module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.BoundsHyperbolicDeriv
public import OSR.Handoff.HyperbolicRepairSolve
public import OSR.Handoff.Lp47AlgebraWeighted
public import OSR.Handoff.NextInvSupport
public import OSR.Handoff.Trig4Support
public import OSR.Handoff.TrinomialSupport
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C6.S6.Lemmas
public import OSR.Rubi.C6.S6_1_12.Lemmas
public import OSR.Rubi.C6.S6_1_12.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.HyperbolicNonzeroB
public import OSR.Toolkit.IntegrationRec122
public import OSR.Toolkit.LocalSimp.BoundsHyperbolic
public import OSR.Toolkit.LocalSimp.IntegrationBounds
public import OSR.Toolkit.LocalSimp.Lp37Reciprocal
public import OSR.Toolkit.Lp37Reciprocal
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Statements.IntegrationBounds

@[expose] public section
noncomputable section

/-! # Rubi section 6.1.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S6_1_12

section
open Calculus

def rule37 : CRule := { Toolkit.rubi6112r35 with
  conditions := [(Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "m")), (Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "n")), (.gt (Toolkit.Statements.Helpers.integrationBounds_v "p") (Toolkit.Statements.Helpers.integrationBounds_z 1)), (.gt (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_v "n")) (Toolkit.Statements.Helpers.integrationBounds_z 0)),
    (.gt (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_z 1)) (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_v "n")))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.boundsHyperbolic_readZero _root_.OSR.Toolkit.boundsHyperbolic_readTwo _root_.OSR.Toolkit.readThree _root_.OSR.Toolkit.boundsHyperbolic_readOne _root_.OSR.Toolkit.readMinusThree _root_.OSR.Toolkit.boundsHyperbolic_readMinusOne
open OSR OSR.Calculus Filter Topology

/-- counterexample: at b = 0 the conditions hold and the integrand is defined near a positive x, but the result contains a negative power of zero (Lean theorem OSR.BoundsHyperbolic.r35_counterexample_real). -/
theorem rule37_counterexample_real : ¬ rule37.Holds .real := by
  apply badOutput rule37 rfl (sample 2)
  · intro i hi
    simp only [rule37, Toolkit.rubi6112r35, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals rfl
  · norm_num [rule37, Toolkit.rubi6112r35, Cond.Holds, Defined, eval, Interp.real, sample]
  · apply Eventually.of_forall
    intro w
    norm_num [rule37, Toolkit.rubi6112r35, Defined, eval, Interp.real, sample,
      sinh_one_ne, (Real.cosh_pos (1:ℝ)).ne']
  · intro Φ
    norm_num [rule37, Toolkit.rubi6112r35, Defined, eval, Interp.real, recEnv, sample]

end

section
open Calculus

def rule38 : CRule := { Toolkit.rubi6112r36 with
  conditions := [(Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "m")), (Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "n")), (.gt (Toolkit.Statements.Helpers.integrationBounds_v "p") (Toolkit.Statements.Helpers.integrationBounds_z 1)), (.gt (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_v "n")) (Toolkit.Statements.Helpers.integrationBounds_z 0)),
    (.gt (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_z 1)) (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_v "n")))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.boundsHyperbolic_readZero _root_.OSR.Toolkit.boundsHyperbolic_readTwo _root_.OSR.Toolkit.readThree _root_.OSR.Toolkit.boundsHyperbolic_readOne _root_.OSR.Toolkit.readMinusThree _root_.OSR.Toolkit.boundsHyperbolic_readMinusOne
open OSR OSR.Calculus Filter Topology

/-- counterexample: at b = 0 the conditions hold and the integrand is defined near a positive x, but the result contains a negative power of zero (Lean theorem OSR.BoundsHyperbolic.r36_counterexample_real). -/
theorem rule38_counterexample_real : ¬ rule38.Holds .real := by
  apply badOutput rule38 rfl (sample 2)
  · intro i hi
    simp only [rule38, Toolkit.rubi6112r36, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals rfl
  · norm_num [rule38, Toolkit.rubi6112r36, Cond.Holds, Defined, eval, Interp.real, sample]
  · apply Eventually.of_forall
    intro w
    norm_num [rule38, Toolkit.rubi6112r36, Defined, eval, Interp.real, sample,
      sinh_one_ne, (Real.cosh_pos (1:ℝ)).ne']
  · intro Φ
    norm_num [rule38, Toolkit.rubi6112r36, Defined, eval, Interp.real, recEnv, sample]

end

section
open Calculus

def rule47 : CRule := { Toolkit.rubi6112r43 with
  conditions := [(Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "m")), (Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "n")), (.gt (Toolkit.Statements.Helpers.integrationBounds_z (-1)) (Toolkit.Statements.Helpers.integrationBounds_v "p")), (.ne (Toolkit.Statements.Helpers.integrationBounds_v "p") (Toolkit.Statements.Helpers.integrationBounds_z (-2))), (.gt
    (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_v "n")) (Toolkit.Statements.Helpers.integrationBounds_z 0)), (.gt (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_z 1)) (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_v "n")))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.boundsHyperbolic_readZero _root_.OSR.Toolkit.boundsHyperbolic_readTwo _root_.OSR.Toolkit.readThree _root_.OSR.Toolkit.boundsHyperbolic_readOne _root_.OSR.Toolkit.readMinusThree _root_.OSR.Toolkit.boundsHyperbolic_readMinusOne
open OSR OSR.Calculus Filter Topology

/-- counterexample: at b = 0 the conditions hold and the integrand is defined near a positive x, but the result contains a negative power of zero (Lean theorem OSR.BoundsHyperbolic.r43_counterexample_real). -/
theorem rule47_counterexample_real : ¬ rule47.Holds .real := by
  apply badOutput rule47 rfl (sample (-3))
  · intro i hi
    simp only [rule47, Toolkit.rubi6112r43, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals rfl
  · norm_num [rule47, Toolkit.rubi6112r43, Cond.Holds, Defined, eval, Interp.real, sample]
  · apply Eventually.of_forall
    intro w
    norm_num [rule47, Toolkit.rubi6112r43, Defined, eval, Interp.real, sample,
      sinh_one_ne, (Real.cosh_pos (1:ℝ)).ne']
  · intro Φ
    norm_num [rule47, Toolkit.rubi6112r43, Defined, eval, Interp.real, recEnv, sample]

end

section
open Calculus

def rule48 : CRule := { Toolkit.rubi6112r44 with
  conditions := [(Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "m")), (Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "n")), (.gt (Toolkit.Statements.Helpers.integrationBounds_z (-1)) (Toolkit.Statements.Helpers.integrationBounds_v "p")), (.ne (Toolkit.Statements.Helpers.integrationBounds_v "p") (Toolkit.Statements.Helpers.integrationBounds_z (-2))), (.gt
    (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_v "n")) (Toolkit.Statements.Helpers.integrationBounds_z 0)), (.gt (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_z 1)) (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_v "n")))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.boundsHyperbolic_readZero _root_.OSR.Toolkit.boundsHyperbolic_readTwo _root_.OSR.Toolkit.readThree _root_.OSR.Toolkit.boundsHyperbolic_readOne _root_.OSR.Toolkit.readMinusThree _root_.OSR.Toolkit.boundsHyperbolic_readMinusOne
open OSR OSR.Calculus Filter Topology

/-- counterexample: at b = 0 the conditions hold and the integrand is defined near a positive x, but the result contains a negative power of zero (Lean theorem OSR.BoundsHyperbolic.r44_counterexample_real). -/
theorem rule48_counterexample_real : ¬ rule48.Holds .real := by
  apply badOutput rule48 rfl (sample (-3))
  · intro i hi
    simp only [rule48, Toolkit.rubi6112r44, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals rfl
  · norm_num [rule48, Toolkit.rubi6112r44, Cond.Holds, Defined, eval, Interp.real, sample]
  · apply Eventually.of_forall
    intro w
    norm_num [rule48, Toolkit.rubi6112r44, Defined, eval, Interp.real, sample,
      sinh_one_ne, (Real.cosh_pos (1:ℝ)).ne']
  · intro Φ
    norm_num [rule48, Toolkit.rubi6112r44, Defined, eval, Interp.real, recEnv, sample]

end

section
open Calculus

def rule39 : CRule := { Toolkit.rubi6112r37 with
  conditions := [(Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "m")), (Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "n")), (.gt (Toolkit.Statements.Helpers.integrationBounds_v "p") (Toolkit.Statements.Helpers.integrationBounds_z 1)), (.gt (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_v "n")) (Toolkit.Statements.Helpers.integrationBounds_z 0)),
    (.gt (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_z 1) (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z (-1)) (Toolkit.Statements.Helpers.integrationBounds_v "m"))) (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_v "n"))), (.ne (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_v "n")) (Toolkit.Statements.Helpers.integrationBounds_z 1)) (Toolkit.Statements.Helpers.integrationBounds_z
    0))] }

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
set_option maxHeartbeats 1300000
local syntax "descending" ident ident ident ident ident term:max simpArgs : tactic
macro_rules
| `(tactic| descending $r:ident $s:ident $c:ident $ds:ident $dc:ident $sgn:term [$rules,*]) => `(tactic|
  (intro env hc t hF
   have gp := hc _ (show ($r).conditions[2]! ∈ ($r).conditions by simp [$rules,*])
   have gn := hc _ (show ($r).conditions[3]! ∈ ($r).conditions by simp [$rules,*])
   have gb := hc _ (show ($r).conditions[4]! ∈ ($r).conditions by simp [$rules,*])
   have gd := hc _ (show ($r).conditions[5]! ∈ ($r).conditions by simp [$rules,*])
   norm_num [$rules,*, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.real] at gp gn gb gd
   rcases hm : intValue? (env "m") with _ | m
   · have h := hF.self_of_nhds
     norm_num [$rules,*,_root_.OSR.Defined,_root_.OSR.eval,_root_.OSR.Interp.real,hm] at h
   rcases hn : intValue? (env "n") with _ | n
   · have h := hF.self_of_nhds
     norm_num [$rules,*,_root_.OSR.Defined,_root_.OSR.eval,_root_.OSR.Interp.real,hn] at h
   rcases hp : intValue? (env "p") with _ | p
   · have h := hF.self_of_nhds
     norm_num [$rules,*,_root_.OSR.Defined,_root_.OSR.eval,_root_.OSR.Interp.real,hp] at h
   have em := (intValue?_eq _ _).mp hm
   have en := (intValue?_eq _ _).mp hn
   have ep := (intValue?_eq _ _).mp hp
   have plen : (1:ℤ) < p := by exact_mod_cast (show (1:ℝ) < (p:ℝ) by linarith)
   let k := (p-2).toNat
   have pk : p = (k:ℤ)+2 := by dsimp [k]; omega
   have npos : (0:ℤ)<n := by exact_mod_cast (show (0:ℝ)<(n:ℝ) by linarith)
   have msmall : (m:ℝ)< -1 := by
     have : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show (1:ℤ)≤n by omega)
     linarith
   have dm : (m:ℝ)+1≠0 := by linarith
   have dmn : (m:ℝ)+(n:ℝ)+1≠0 := by simpa [em,en] using gd
   have mneg : m<0 := by exact_mod_cast (show (m:ℝ)<0 by linarith)
   have ht := hF.self_of_nhds
   norm_num [$rules,*,_root_.OSR.Defined,_root_.OSR.eval,_root_.OSR.Interp.real,hm,hn,hp,mneg] at ht
   have tz : t ≠ 0 := by tauto
   have nt : ∀ᶠ x in 𝓝 t, x ≠ 0 := continuousAt_id.eventually_ne tz
   have pcast : env "p" = (k:ℝ)+2 := by rw [ep,pk]; push_cast; rfl
   have minus : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
   have two : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
   have m1 : intValue? (env "m"+1)=some (m+1) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
   have mn1 : intValue? (env "m"+env "n"+1)=some (m+n+1) := (intValue?_eq _ _).2 (by rw [em,en]; push_cast; ring)
   have m2n : intValue? (env "m"+2*env "n")=some (m+2*n) := (intValue?_eq _ _).2 (by rw [em,en]; push_cast; ring)
   have p1 : intValue? (env "p"+ -1)=some ((k:ℤ)+1) := (intValue?_eq _ _).2 (by rw [pcast]; push_cast; ring)
   have p2 : intValue? (env "p"+ -2)=some (k:ℤ) := (intValue?_eq _ _).2 (by rw [pcast]; push_cast; ring)
   have j0 : ¬ (k:ℤ)<0 := by omega
   have j1 : ¬ (k:ℤ)+1<0 := by omega
   have j2 : ¬ p<0 := by omega
   have ed : env "m"+1≠0 := by rwa [em]
   have edn : env "m"+env "n"+1≠0 := by rwa [em,en]
   constructor
   · intro i hi
     simp only [$rules,*,List.mem_cons,List.not_mem_nil,or_false] at hi
     rcases hi with h | h <;> subst i <;> filter_upwards [nt] with x nx <;>
       norm_num [$rules,*,_root_.OSR.Defined,_root_.OSR.eval,_root_.OSR.Interp.real,hm,hn,hp,m2n,p2,j0,j2,nx]
   intro Φ hΦ
   have h1 := hΦ _ (show ($r).integrals[0]! ∈ ($r).integrals by simp [$rules,*])
   have h2 := hΦ _ (show ($r).integrals[1]! ∈ ($r).integrals by simp [$rules,*])
   constructor
   · filter_upwards [nt] with x nx
     norm_num [$rules,*,recEnv,_root_.OSR.Defined,_root_.OSR.eval,_root_.OSR.Interp.real,hm,hn,hp,m1,mn1,p1,minus,two,j1,j2,ed,edn,nx]
   have nat2 (z:ℝ) : z^p=z^(k+2) := by rw [pk]; exact zpow_natCast z (k+2)
   have nat1 (z:ℝ) : z^((k:ℤ)+1)=z^(k+1) := zpow_natCast z (k+1)
   norm_num [$rules,*,_root_.OSR.eval,_root_.OSR.Interp.real,hp,hn,m2n,p2,nat2] at h1 h2
   have ident : ∀ w:ℝ, ($c w)^2=($s w)^2+$sgn := by
     intro w
     first | linear_combination Real.cosh_sq_sub_sinh_sq w | linear_combination -Real.cosh_sq_sub_sinh_sq w
   have D := _root_.OSR.BoundsHyperbolic.descendingDeriv $s $c $sgn $ds $dc ident (env "a") (env "b") t m n k tz dm dmn _ _ h1 h2
   norm_num [$rules,*,_root_.OSR.eval,_root_.OSR.Interp.real,recEnv,hm,hn,hp,m1,mn1,p1,minus,two,nat1,nat2]
   simp only [em,en,pcast] 
   convert D using 1 <;> first | (funext x; simp only [mul_inv_rev]; ring) | ring))

theorem rule39_real : rule39.Holds .real := by
  descending rule39 Real.sinh Real.cosh Real.hasDerivAt_sinh Real.hasDerivAt_cosh (1:ℝ) [rule39, Toolkit.rubi6112r37]

end

section
open Calculus

def rule40 : CRule := { Toolkit.rubi6112r38 with
  conditions := [(Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "m")), (Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "n")), (.gt (Toolkit.Statements.Helpers.integrationBounds_v "p") (Toolkit.Statements.Helpers.integrationBounds_z 1)), (.gt (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_v "n")) (Toolkit.Statements.Helpers.integrationBounds_z 0)),
    (.gt (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_z 1) (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z (-1)) (Toolkit.Statements.Helpers.integrationBounds_v "m"))) (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_v "n"))), (.ne (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_v "n")) (Toolkit.Statements.Helpers.integrationBounds_z 1)) (Toolkit.Statements.Helpers.integrationBounds_z
    0))] }

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
set_option maxHeartbeats 1300000
local syntax "descending" ident ident ident ident ident term:max simpArgs : tactic
macro_rules
| `(tactic| descending $r:ident $s:ident $c:ident $ds:ident $dc:ident $sgn:term [$rules,*]) => `(tactic|
  (intro env hc t hF
   have gp := hc _ (show ($r).conditions[2]! ∈ ($r).conditions by simp [$rules,*])
   have gn := hc _ (show ($r).conditions[3]! ∈ ($r).conditions by simp [$rules,*])
   have gb := hc _ (show ($r).conditions[4]! ∈ ($r).conditions by simp [$rules,*])
   have gd := hc _ (show ($r).conditions[5]! ∈ ($r).conditions by simp [$rules,*])
   norm_num [$rules,*, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.real] at gp gn gb gd
   rcases hm : intValue? (env "m") with _ | m
   · have h := hF.self_of_nhds
     norm_num [$rules,*,_root_.OSR.Defined,_root_.OSR.eval,_root_.OSR.Interp.real,hm] at h
   rcases hn : intValue? (env "n") with _ | n
   · have h := hF.self_of_nhds
     norm_num [$rules,*,_root_.OSR.Defined,_root_.OSR.eval,_root_.OSR.Interp.real,hn] at h
   rcases hp : intValue? (env "p") with _ | p
   · have h := hF.self_of_nhds
     norm_num [$rules,*,_root_.OSR.Defined,_root_.OSR.eval,_root_.OSR.Interp.real,hp] at h
   have em := (intValue?_eq _ _).mp hm
   have en := (intValue?_eq _ _).mp hn
   have ep := (intValue?_eq _ _).mp hp
   have plen : (1:ℤ) < p := by exact_mod_cast (show (1:ℝ) < (p:ℝ) by linarith)
   let k := (p-2).toNat
   have pk : p = (k:ℤ)+2 := by dsimp [k]; omega
   have npos : (0:ℤ)<n := by exact_mod_cast (show (0:ℝ)<(n:ℝ) by linarith)
   have msmall : (m:ℝ)< -1 := by
     have : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show (1:ℤ)≤n by omega)
     linarith
   have dm : (m:ℝ)+1≠0 := by linarith
   have dmn : (m:ℝ)+(n:ℝ)+1≠0 := by simpa [em,en] using gd
   have mneg : m<0 := by exact_mod_cast (show (m:ℝ)<0 by linarith)
   have ht := hF.self_of_nhds
   norm_num [$rules,*,_root_.OSR.Defined,_root_.OSR.eval,_root_.OSR.Interp.real,hm,hn,hp,mneg] at ht
   have tz : t ≠ 0 := by tauto
   have nt : ∀ᶠ x in 𝓝 t, x ≠ 0 := continuousAt_id.eventually_ne tz
   have pcast : env "p" = (k:ℝ)+2 := by rw [ep,pk]; push_cast; rfl
   have minus : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
   have two : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
   have m1 : intValue? (env "m"+1)=some (m+1) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
   have mn1 : intValue? (env "m"+env "n"+1)=some (m+n+1) := (intValue?_eq _ _).2 (by rw [em,en]; push_cast; ring)
   have m2n : intValue? (env "m"+2*env "n")=some (m+2*n) := (intValue?_eq _ _).2 (by rw [em,en]; push_cast; ring)
   have p1 : intValue? (env "p"+ -1)=some ((k:ℤ)+1) := (intValue?_eq _ _).2 (by rw [pcast]; push_cast; ring)
   have p2 : intValue? (env "p"+ -2)=some (k:ℤ) := (intValue?_eq _ _).2 (by rw [pcast]; push_cast; ring)
   have j0 : ¬ (k:ℤ)<0 := by omega
   have j1 : ¬ (k:ℤ)+1<0 := by omega
   have j2 : ¬ p<0 := by omega
   have ed : env "m"+1≠0 := by rwa [em]
   have edn : env "m"+env "n"+1≠0 := by rwa [em,en]
   constructor
   · intro i hi
     simp only [$rules,*,List.mem_cons,List.not_mem_nil,or_false] at hi
     rcases hi with h | h <;> subst i <;> filter_upwards [nt] with x nx <;>
       norm_num [$rules,*,_root_.OSR.Defined,_root_.OSR.eval,_root_.OSR.Interp.real,hm,hn,hp,m2n,p2,j0,j2,nx]
   intro Φ hΦ
   have h1 := hΦ _ (show ($r).integrals[0]! ∈ ($r).integrals by simp [$rules,*])
   have h2 := hΦ _ (show ($r).integrals[1]! ∈ ($r).integrals by simp [$rules,*])
   constructor
   · filter_upwards [nt] with x nx
     norm_num [$rules,*,recEnv,_root_.OSR.Defined,_root_.OSR.eval,_root_.OSR.Interp.real,hm,hn,hp,m1,mn1,p1,minus,two,j1,j2,ed,edn,nx]
   have nat2 (z:ℝ) : z^p=z^(k+2) := by rw [pk]; exact zpow_natCast z (k+2)
   have nat1 (z:ℝ) : z^((k:ℤ)+1)=z^(k+1) := zpow_natCast z (k+1)
   norm_num [$rules,*,_root_.OSR.eval,_root_.OSR.Interp.real,hp,hn,m2n,p2,nat2] at h1 h2
   have ident : ∀ w:ℝ, ($c w)^2=($s w)^2+$sgn := by
     intro w
     first | linear_combination Real.cosh_sq_sub_sinh_sq w | linear_combination -Real.cosh_sq_sub_sinh_sq w
   have D := _root_.OSR.BoundsHyperbolic.descendingDeriv $s $c $sgn $ds $dc ident (env "a") (env "b") t m n k tz dm dmn _ _ h1 h2
   norm_num [$rules,*,_root_.OSR.eval,_root_.OSR.Interp.real,recEnv,hm,hn,hp,m1,mn1,p1,minus,two,nat1,nat2]
   simp only [em,en,pcast] 
   convert D using 1 <;> first | (funext x; simp only [mul_inv_rev]; ring) | ring))

theorem rule40_real : rule40.Holds .real := by
  descending rule40 Real.cosh Real.sinh Real.hasDerivAt_cosh Real.hasDerivAt_sinh (-1:ℝ) [rule40, Toolkit.rubi6112r38]

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
set_option maxHeartbeats 1500000
local syntax "repair" term:max ident ident ident ident ident term:max simpArgs : tactic
macro_rules
| `(tactic| repair $mode:term $r:ident $S:ident $C:ident $ds:ident $dc:ident $sgn:term [$defs,*]) => `(tactic|
  (intro env hc t hF
   let family : ℕ := $mode
   have G := hc
   norm_num [_root_.OSR.Toolkit.withNonzeroB,$defs,*,_root_.OSR.Cond.Holds,_root_.OSR.Defined,_root_.OSR.eval,_root_.OSR.Interp.real] at G
   rcases hm : intValue? (env "m") with _ | m
   · have h := hF.self_of_nhds
     norm_num [_root_.OSR.Toolkit.withNonzeroB,$defs,*,_root_.OSR.Defined,_root_.OSR.eval,_root_.OSR.Interp.real,hm] at h
   rcases hn : intValue? (env "n") with _ | n
   · have h := hF.self_of_nhds
     norm_num [_root_.OSR.Toolkit.withNonzeroB,$defs,*,_root_.OSR.Defined,_root_.OSR.eval,_root_.OSR.Interp.real,hn] at h
   rcases hp : intValue? (env "p") with _ | p
   · have h := hF.self_of_nhds
     norm_num [_root_.OSR.Toolkit.withNonzeroB,$defs,*,_root_.OSR.Defined,_root_.OSR.eval,_root_.OSR.Interp.real,hp] at h
   have em := (intValue?_eq _ _).mp hm
   have en := (intValue?_eq _ _).mp hn
   have ep := (intValue?_eq _ _).mp hp
   have hb : env "b" ≠ 0 := by tauto
   have hnpos : 0 < n := by exact_mod_cast (show (0:ℝ) < (n:ℝ) by grind)
   have hmn : n ≤ m := by
     have : (n:ℝ) < (m:ℝ)+1 := by grind
     exact Int.le_of_lt_add_one (by exact_mod_cast this)
   have hwide : family ≠ 2 → 2 * n ≤ m := by
     intro mode
     first
     | exact False.elim (mode (by decide))
     | have bound : (2:ℝ)*(n:ℝ) < (m:ℝ)+1 := by grind
       have lim : 2*n < m+1 := by exact_mod_cast bound
       omega
   have plus : family = 0 → 2 ≤ p := by
     intro mode
     first
     | omega
     | have bound : (1:ℝ) < (p:ℝ) := by grind
       have lim : (1:ℤ) < p := by exact_mod_cast bound
       omega
   have lower : family = 1 → p < -2 := by
     intro mode
     first
     | omega
     | have bound : (p:ℝ) < -1 := by grind
       have lim : p < -1 := by exact_mod_cast bound
       have nex : (p:ℝ) ≠ -2 := by grind
       have nexi : p ≠ -2 := by exact_mod_cast nex
       omega
   have nepm : env "p"+1 ≠ 0 := by
     first | (have h := plus (by decide); grind) | (have h := lower (by decide); grind) | grind
   have nzN : env "n" ≠ 0 := by grind
   have dm : ¬ m-n < 0 := by omega
   have dm1 : ¬ m-n+1 < 0 := by omega
   have dn : ¬ n < 0 := by omega
   have rd : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
   have r2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
   have iMN : intValue? (env "m" + -env "n") = some (m-n) := (intValue?_eq _ _).2 (by rw [em,en]; push_cast; ring)
   have iMN1 : intValue? (env "m" + -env "n"+1) = some (m-n+1) := (intValue?_eq _ _).2 (by rw [em,en]; push_cast; ring)
   have iM2 : intValue? (env "m" + -(2*env "n")) = some (m-2*n) := (intValue?_eq _ _).2 (by rw [em,en]; push_cast; ring)
   have iM21 : intValue? (env "m" + -(2*env "n")+1) = some (m-2*n+1) := (intValue?_eq _ _).2 (by rw [em,en]; push_cast; ring)
   have pp : intValue? (env "p"+1) = some (p+1) := (intValue?_eq _ _).2 (by rw [ep]; push_cast; ring)
   have pp2 : intValue? (env "p"+2) = some (p+2) := (intValue?_eq _ _).2 (by rw [ep]; push_cast; ring)
   have pm : intValue? (env "p"+ -1) = some (p-1) := (intValue?_eq _ _).2 (by rw [ep]; push_cast; ring)
   have pm2 : intValue? (env "p"+ -2) = some (p-2) := (intValue?_eq _ _).2 (by rw [ep]; push_cast; ring)
   have hs : ∀ᶠ x in 𝓝 t, p < 0 → $S (env "a"+env "b"*x^n) ≠ 0 := by
     filter_upwards [hF] with x hx
     norm_num [_root_.OSR.Toolkit.withNonzeroB,$defs,*,_root_.OSR.Defined,_root_.OSR.eval,_root_.OSR.Interp.real,hm,hn,hp] at hx ⊢
     all_goals tauto
   constructor
   · intro i hi
     simp only [_root_.OSR.Toolkit.withNonzeroB,$defs,*,List.mem_cons,List.not_mem_nil,or_false] at hi
     first | (rcases hi with h | h <;> subst i) | subst i
     all_goals
       filter_upwards [hs] with x hx
       try simp at hx
       norm_num [_root_.OSR.Toolkit.withNonzeroB,$defs,*,_root_.OSR.Defined,_root_.OSR.eval,_root_.OSR.Interp.real,hm,hn,hp,pp,pp2,pm2,iMN,iM2,dn,dm]
       all_goals first | (have h := plus (by decide); have j := hwide (by decide); grind) |
         (have j := hwide (by decide); grind) | grind
   intro Φ hΦ
   have P := hΦ _ (show ($r).integrals[0]! ∈ ($r).integrals by simp [$defs,*])
   constructor
   · filter_upwards [hs] with x hx
     try simp at hx
     norm_num [_root_.OSR.Toolkit.withNonzeroB,$defs,*,recEnv,_root_.OSR.Defined,_root_.OSR.eval,_root_.OSR.Interp.real,hm,hn,hp,rd,r2,
       iMN1,iM21,pp,pp2,pm,dn,dm1,hb,nzN,nepm]
     all_goals first | (have h := plus (by decide); have j := hwide (by decide); grind) |
       (have h := lower (by decide); have j := hwide (by decide); grind) | grind
   have nR : (n:ℝ) ≠ 0 := by exact_mod_cast hnpos.ne'
   have ht := hs.self_of_nhds
   norm_num [_root_.OSR.Toolkit.withNonzeroB,$defs,*,_root_.OSR.eval,_root_.OSR.Interp.real,hn,hp,iMN,pp,pp2,pm2,hm] at P
   norm_num [_root_.OSR.Toolkit.withNonzeroB,$defs,*,recEnv,_root_.OSR.eval,_root_.OSR.Interp.real,hm,hn,hp,rd,r2,
     iMN1,iM21,pp,pp2,pm]
   simp only [em,en,ep]
   first
   | (have : family=2 := by decide
      have A := _root_.OSR.HyperbolicRepair.oneStep $S $C $ds (env "a") (env "b") t m n p hnpos hmn (by by_cases h : p < 0; exact Or.inl (ht h); exact Or.inr (by omega))
      have neq : (p:ℝ)+1 ≠ 0 := by simpa [ep] using nepm
      have d := _root_.OSR.HyperbolicRepair.eliminateOne (mul_ne_zero (mul_ne_zero hb nR) neq) A P
      convert d using 1 <;> first | (funext x; simp only [mul_inv_rev]; ring) | ring)
   | (have sm := hwide (by decide)
      have I : ∀ z:ℝ, ($C z)^2=($S z)^2+$sgn := by
        intro z
        first | linear_combination Real.cosh_sq_sub_sinh_sq z | linear_combination -Real.cosh_sq_sub_sinh_sq z
      have Q := hΦ _ (show ($r).integrals[1]! ∈ ($r).integrals by simp [$defs,*])
      norm_num [_root_.OSR.Toolkit.withNonzeroB,$defs,*,_root_.OSR.eval,_root_.OSR.Interp.real,hn,hp,iM2,pp2] at Q
      first
      | (have high := plus (by decide)
         have J := _root_.OSR.HyperbolicRepair.boundaryTerms $S $C $sgn $ds $dc I (env "a") (env "b") t m n p hnpos sm (Or.inr high)
         have pR : (p:ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
         have d := _root_.OSR.HyperbolicRepair.solveUpper (mul_ne_zero hb nR) pR J.1 J.2 P Q
         convert d using 1 <;> first | (funext x; simp only [mul_inv_rev,mul_pow,inv_pow]; ring) | ring)
      | (have low := lower (by decide)
         have J := _root_.OSR.HyperbolicRepair.boundaryTerms $S $C $sgn $ds $dc I (env "a") (env "b") t m n (p+2) hnpos sm (Or.inl (ht (by omega)))
         simp only [show p+2-1=p+1 by omega,add_sub_cancel_right,Int.cast_add,Int.cast_ofNat] at J
         have qR : (p:ℝ)+2 ≠ 0 := by exact_mod_cast (show p+2 ≠ 0 by omega)
         have q1 : (p:ℝ)+2-1 ≠ 0 := by exact_mod_cast (show p+2-1 ≠ 0 by omega)
         have d := _root_.OSR.HyperbolicRepair.solveLower (mul_ne_zero hb nR) qR q1 (by norm_num : (($sgn) : ℝ)^2=1) J.1 J.2 P Q
         convert d using 1 <;> first | (funext x; simp only [mul_inv_rev,mul_pow,inv_pow]; ring) | ring))))

theorem r35_nonzeroB_real : (Toolkit.withNonzeroB rule37).Holds .real := by
  repair 0 rule37 Real.sinh Real.cosh Real.hasDerivAt_sinh Real.hasDerivAt_cosh (1:ℝ)
    [rule37, Toolkit.rubi6112r35]

theorem r36_nonzeroB_real : (Toolkit.withNonzeroB rule38).Holds .real := by
  repair 0 rule38 Real.cosh Real.sinh Real.hasDerivAt_cosh Real.hasDerivAt_sinh (-1:ℝ)
    [rule38, Toolkit.rubi6112r36]

theorem r43_nonzeroB_real : (Toolkit.withNonzeroB rule47).Holds .real := by
  repair 1 rule47 Real.sinh Real.cosh Real.hasDerivAt_sinh Real.hasDerivAt_cosh (1:ℝ)
    [rule47, Toolkit.rubi6112r43]

theorem r44_nonzeroB_real : (Toolkit.withNonzeroB rule48).Holds .real := by
  repair 1 rule48 Real.cosh Real.sinh Real.hasDerivAt_cosh Real.hasDerivAt_sinh (-1:ℝ)
    [rule48, Toolkit.rubi6112r44]

end

section
open OSR OSR.Calculus

def rule37_nondegenerate : CRule :=
  { rule37 with
    id := "integration.rubi_6_1_12_r35_nondegenerate"
    conditions := rule37.conditions ++ [.ne (.var "b") (.int 0)] }

theorem rule37_nondegenerate_real : rule37_nondegenerate.Holds .real := by
  intro env guards
  apply r35_nonzeroB_real env
  intro c hc
  apply guards c
  change c ∈ _ ++ [Cond.ne (.var "b") (.int 0)]
  apply List.mem_append.mpr
  rcases List.mem_cons.mp hc with heq | hmem
  · exact Or.inr (List.mem_singleton.mpr heq)
  · exact Or.inl hmem

def rule38_nondegenerate : CRule :=
  { rule38 with
    id := "integration.rubi_6_1_12_r36_nondegenerate"
    conditions := rule38.conditions ++ [.ne (.var "b") (.int 0)] }

theorem rule38_nondegenerate_real : rule38_nondegenerate.Holds .real := by
  intro env guards
  apply r36_nonzeroB_real env
  intro c hc
  apply guards c
  change c ∈ _ ++ [Cond.ne (.var "b") (.int 0)]
  apply List.mem_append.mpr
  rcases List.mem_cons.mp hc with heq | hmem
  · exact Or.inr (List.mem_singleton.mpr heq)
  · exact Or.inl hmem

def rule47_nondegenerate : CRule :=
  { rule47 with
    id := "integration.rubi_6_1_12_r43_nondegenerate"
    conditions := rule47.conditions ++ [.ne (.var "b") (.int 0)] }

theorem rule47_nondegenerate_real : rule47_nondegenerate.Holds .real := by
  intro env guards
  apply r43_nonzeroB_real env
  intro c hc
  apply guards c
  change c ∈ _ ++ [Cond.ne (.var "b") (.int 0)]
  apply List.mem_append.mpr
  rcases List.mem_cons.mp hc with heq | hmem
  · exact Or.inr (List.mem_singleton.mpr heq)
  · exact Or.inl hmem

def rule48_nondegenerate : CRule :=
  { rule48 with
    id := "integration.rubi_6_1_12_r44_nondegenerate"
    conditions := rule48.conditions ++ [.ne (.var "b") (.int 0)] }

theorem rule48_nondegenerate_real : rule48_nondegenerate.Holds .real := by
  intro env guards
  apply r44_nonzeroB_real env
  intro c hc
  apply guards c
  change c ∈ _ ++ [Cond.ne (.var "b") (.int 0)]
  apply List.mem_append.mpr
  rcases List.mem_cons.mp hc with heq | hmem
  · exact Or.inr (List.mem_singleton.mpr heq)
  · exact Or.inl hmem

end

section
attribute [local simp] _root_.OSR.Toolkit.lp37Reciprocal_readTwo _root_.OSR.Toolkit.lp37Reciprocal_readNeg _root_.OSR.Toolkit.lp37Reciprocal_readInv _root_.OSR.Toolkit.lp37Reciprocal_readCast _root_.OSR.Toolkit.readAddTwo
open OSR OSR.Calculus Filter Topology

theorem rule49_source_real : rule49_source.Holds .real := by
  apply Toolkit.invert rule49_source.body (rule49_source.integrals[0]!).2
  intro env guards w hw
  have gp := guards _ (show rule49_source.conditions[0]! ∈ rule49_source.conditions by simp [rule49_source])
  obtain ⟨kp, hkp⟩ := gp.2
  have ep : env "p" = (kp:ℝ) := (intValue?_eq _ _).1 hkp
  have gn := guards _ (show rule49_source.conditions[1]! ∈ rule49_source.conditions by simp [rule49_source])
  obtain ⟨kn, hkn⟩ := gn.2
  have en : env "n" = (kn:ℝ) := (intValue?_eq _ _).1 hkn
  have gnegative := guards _ (show rule49_source.conditions[2]! ∈ rule49_source.conditions by simp [rule49_source])
  have hn : kn < 0 := by
    have h : env "n" < 0 := by simpa [eval, Interp.real] using gnegative.2.2
    rw [en] at h
    exact_mod_cast h
  have gm := guards _ (show rule49_source.conditions[3]! ∈ rule49_source.conditions by simp [rule49_source])
  obtain ⟨km, hkm⟩ := gm.2
  have em : env "m" = (km:ℝ) := (intValue?_eq _ _).1 hkm
  simp [rule49_source, Defined, eval, Interp.real, ep, en, em, hn] at hw ⊢
  have hw0 : w ≠ 0 := by tauto
  refine ⟨hw0, ?_, ?_⟩
  · simp [hw0, zpow_ne_zero _ hw0]
    exact hw.2.2
  · rw [show -2 + -km = -(km+2) by omega, zpow_neg, inv_inv, zpow_add₀ hw0]
    simp only [zpow_ofNat]
    ring

theorem rule50_source_real : rule50_source.Holds .real := by
  apply Toolkit.invert rule50_source.body (rule50_source.integrals[0]!).2
  intro env guards w hw
  have gp := guards _ (show rule50_source.conditions[0]! ∈ rule50_source.conditions by simp [rule50_source])
  obtain ⟨kp, hkp⟩ := gp.2
  have ep : env "p" = (kp:ℝ) := (intValue?_eq _ _).1 hkp
  have gn := guards _ (show rule50_source.conditions[1]! ∈ rule50_source.conditions by simp [rule50_source])
  obtain ⟨kn, hkn⟩ := gn.2
  have en : env "n" = (kn:ℝ) := (intValue?_eq _ _).1 hkn
  have gnegative := guards _ (show rule50_source.conditions[2]! ∈ rule50_source.conditions by simp [rule50_source])
  have hn : kn < 0 := by
    have h : env "n" < 0 := by simpa [eval, Interp.real] using gnegative.2.2
    rw [en] at h
    exact_mod_cast h
  have gm := guards _ (show rule50_source.conditions[3]! ∈ rule50_source.conditions by simp [rule50_source])
  obtain ⟨km, hkm⟩ := gm.2
  have em : env "m" = (km:ℝ) := (intValue?_eq _ _).1 hkm
  simp [rule50_source, Defined, eval, Interp.real, ep, en, em, hn] at hw ⊢
  have hw0 : w ≠ 0 := by tauto
  refine ⟨hw0, ?_, ?_⟩
  · simp [hw0, zpow_ne_zero _ hw0]
    exact hw.2.2
  · rw [show -2 + -km = -(km+2) by omega, zpow_neg, inv_inv, zpow_add₀ hw0]
    simp only [zpow_ofNat]
    ring

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_6_1_12_r41 with non-degeneracy conditions (numerically checked) -/
def rule45_nondegenerate : CRule where
  id := "integration.rubi_6_1_12_r41_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:41"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "n")) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "p") (.int 2))) (.pow (.app2 .add (.var "p") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2)))))]
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .ne (.var "p") (.int (-2)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 9727
  description := "RUBI 6.1.12 #41"
  provenance := migrated "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:41" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#41"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.Trig4Proofs Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]))
local macro "trigDomain" : tactic =>
  `(tactic| ((repeat' apply And.intro) <;> trigLeaf))
local macro "castExponent" : tactic =>
  `(tactic| first | ring1 | (push_cast; ring1))
local macro "negativeDomain" h:term : tactic =>
  `(tactic| first | assumption | (exfalso; omega) | (apply $h; omega))
local macro "nextPower" h:term : tactic =>
  `(tactic| first | (left; assumption) | (right; omega) | (exact ($h).elim Or.inl (by intro hk; right; omega)))
local macro "trigObligation" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> trigDomain))

set_option maxHeartbeats 1600000 in
theorem rule45_nondegenerate_real : rule45_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule45_nondegenerate.conditions rule45_nondegenerate.body rule45_nondegenerate.result rule45_nondegenerate.integrals
  refine antiderivRec_open Calc.real _ (leftTerm rule45_nondegenerate.result) (rule45_nondegenerate.integrals[0]!.2) (lastCoefficient rule45_nondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rule45_nondegenerate, Defined, eval, hm] at h
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rule45_nondegenerate, Defined, eval, hn] at h
  have en := (Interp.real.toInt?_eq _ _).mp hn
  rcases hp : Interp.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rule45_nondegenerate, Defined, eval, hp] at h
  have ep := (Interp.real.toInt?_eq _ _).mp hp
  have intN3 : Interp.real.toInt? (-3:ℝ) = some (-3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intN2 : Interp.real.toInt? (-2:ℝ) = some (-2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intN1 : Interp.real.toInt? (-1:ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : Interp.real.toInt? (0:ℝ) = some (0) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : Interp.real.toInt? (1:ℝ) = some (1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : Interp.real.toInt? (2:ℝ) = some (2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : Interp.real.toInt? (3:ℝ) = some (3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : Interp.real.toInt? (4:ℝ) = some (4) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have u0 : Interp.real.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have u1 : Interp.real.toInt? ((env "p" + (1))) = some (p + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u2 : Interp.real.toInt? (((env "p" + (1)) + (-1))) = some p :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u3 : Interp.real.toInt? ((env "p" + (2))) = some (p + 2) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u4 : Interp.real.toInt? (((env "p" + (2)) + (-1))) = some (p + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have g0 := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rule45_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g0
  have hmn : m = 2*n-1 := by
    have hr : (m:ℝ) = 2*n-1 := by rw [← em, ← en]; linarith [g0]
    exact_mod_cast hr
  have g1 := hc (.gt (.int (-1)) (.var "p")) (by simp [rule45_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g1
  have G1 : (p:ℤ) < (-1) := by
    change (env "p":ℝ) < (-1) at g1
    rw [ep] at g1
    exact_mod_cast g1
  have g2 := hc (.ne (.var "p") (.int (-2))) (by simp [rule45_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g2
  have hp2 : p ≠ -2 := by intro heq; rw [ep, heq] at g2; norm_num at g2
  have hgden : env "p" + 2 ≠ 0 := by intro h; apply g2; linarith
  have g3 := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rule45_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g3
  have hd := hF.self_of_nhds
  trigSimp [rule45_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at hd
  have src0 : m<0 → (t) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd0S4 : m<0 → (t)≠0 := by
    intro h
    negativeDomain src0
  have od0S4 : (t)≠0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (nd0S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S4 od0S4
  have src1 : p<0 → (Interp.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n)))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd1S5 : (p + 1)<0 → (Interp.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))≠0 := by
    intro h
    negativeDomain src1
  have od1S5 : (Interp.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))≠0 ∨ 0 ≤ (p + 1) := by by_cases h : (p + 1)<0; exact Or.inl (nd1S5 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S5 od1S5
  have nd1S6 : (p + 2)<0 → (Interp.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))≠0 := by
    intro h
    negativeDomain src1
  have od1S6 : (Interp.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))≠0 ∨ 0 ≤ (p + 2) := by by_cases h : (p + 2)<0; exact Or.inl (nd1S6 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S6 od1S6
  have src2 : n<0 → (t) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd2S4 : n<0 → (t)≠0 := by
    intro h
    negativeDomain src2
  have od2S4 : (t)≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (nd2S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd2S4 od2S4
  have sinhDef (x : ℝ) : Interp.real.fnDefined .sinh x := trivial
  have coshDef (x : ℝ) : Interp.real.fnDefined .cosh x := trivial
  clear hc hF
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trigObligation (trigSimp [rule45_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigObligation (trigSimp [rule45_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigObligation (trigSimp [rule45_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigObligation (trigSimp [rule45_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigObligation (trigSimp [rule45_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigSimp [rule45_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef, d]
    have s0 : (Interp.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))^(p+1) = (Interp.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))^p*(Interp.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n)))))) := consecutive _ _ (Or.inr (by omega))
    have s1 : (Interp.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))^(p+2) = (Interp.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))^(p+1)*(Interp.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n)))))) := by
      simpa only [show p+1+1 = p+2 by omega] using consecutive (Interp.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n)))))) (p+1) (Or.inr (by omega))
    have hyp : (Interp.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n))))))^2 - (Interp.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))^2 = 1 := Real.cosh_sq_sub_sinh_sq _
    simp only [s1,s0,hmn,TrinomialProofs.doublePred] at ⊢
    generalize (Interp.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))^p = P
    generalize t^(n-1) = T
    field_simp
    grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_6_1_12_r42 with non-degeneracy conditions (numerically checked) -/
def rule46_nondegenerate : CRule where
  id := "integration.rubi_6_1_12_r42_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:42"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.var "n"))) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "n") (.pow (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.int 2)) (.pow (.app2 .add (.var "p") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2)))))]
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .ne (.var "p") (.int (-2)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 9728
  description := "RUBI 6.1.12 #42"
  provenance := migrated "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:42" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#42"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.Trig4Proofs Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]))
local macro "trigDomain" : tactic =>
  `(tactic| ((repeat' apply And.intro) <;> trigLeaf))
local macro "castExponent" : tactic =>
  `(tactic| first | ring1 | (push_cast; ring1))
local macro "negativeDomain" h:term : tactic =>
  `(tactic| first | assumption | (exfalso; omega) | (apply $h; omega))
local macro "nextPower" h:term : tactic =>
  `(tactic| first | (left; assumption) | (right; omega) | (exact ($h).elim Or.inl (by intro hk; right; omega)))
local macro "trigObligation" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> trigDomain))

set_option maxHeartbeats 1600000 in
theorem rule46_nondegenerate_real : rule46_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule46_nondegenerate.conditions rule46_nondegenerate.body rule46_nondegenerate.result rule46_nondegenerate.integrals
  refine antiderivRec_open Calc.real _ (leftTerm rule46_nondegenerate.result) (rule46_nondegenerate.integrals[0]!.2) (lastCoefficient rule46_nondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rule46_nondegenerate, Defined, eval, hm] at h
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rule46_nondegenerate, Defined, eval, hn] at h
  have en := (Interp.real.toInt?_eq _ _).mp hn
  rcases hp : Interp.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rule46_nondegenerate, Defined, eval, hp] at h
  have ep := (Interp.real.toInt?_eq _ _).mp hp
  have intN3 : Interp.real.toInt? (-3:ℝ) = some (-3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intN2 : Interp.real.toInt? (-2:ℝ) = some (-2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intN1 : Interp.real.toInt? (-1:ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : Interp.real.toInt? (0:ℝ) = some (0) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : Interp.real.toInt? (1:ℝ) = some (1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : Interp.real.toInt? (2:ℝ) = some (2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : Interp.real.toInt? (3:ℝ) = some (3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : Interp.real.toInt? (4:ℝ) = some (4) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have u0 : Interp.real.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have u1 : Interp.real.toInt? ((env "p" + (1))) = some (p + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u2 : Interp.real.toInt? (((env "p" + (1)) + (-1))) = some p :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u3 : Interp.real.toInt? ((env "p" + (2))) = some (p + 2) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u4 : Interp.real.toInt? (((env "p" + (2)) + (-1))) = some (p + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have g0 := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rule46_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g0
  have hmn : m = 2*n-1 := by
    have hr : (m:ℝ) = 2*n-1 := by rw [← em, ← en]; linarith [g0]
    exact_mod_cast hr
  have g1 := hc (.gt (.int (-1)) (.var "p")) (by simp [rule46_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g1
  have G1 : (p:ℤ) < (-1) := by
    change (env "p":ℝ) < (-1) at g1
    rw [ep] at g1
    exact_mod_cast g1
  have g2 := hc (.ne (.var "p") (.int (-2))) (by simp [rule46_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g2
  have hp2 : p ≠ -2 := by intro heq; rw [ep, heq] at g2; norm_num at g2
  have hgden : env "p" + 2 ≠ 0 := by intro h; apply g2; linarith
  have g3 := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rule46_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g3
  have hd := hF.self_of_nhds
  trigSimp [rule46_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at hd
  have src0 : m<0 → (t) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd0S4 : m<0 → (t)≠0 := by
    intro h
    negativeDomain src0
  have od0S4 : (t)≠0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (nd0S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S4 od0S4
  have src1 : p<0 → (Interp.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n)))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd1S5 : (p + 1)<0 → (Interp.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n))))))≠0 := by
    intro h
    negativeDomain src1
  have od1S5 : (Interp.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n))))))≠0 ∨ 0 ≤ (p + 1) := by by_cases h : (p + 1)<0; exact Or.inl (nd1S5 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S5 od1S5
  have nd1S6 : (p + 2)<0 → (Interp.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n))))))≠0 := by
    intro h
    negativeDomain src1
  have od1S6 : (Interp.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n))))))≠0 ∨ 0 ≤ (p + 2) := by by_cases h : (p + 2)<0; exact Or.inl (nd1S6 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S6 od1S6
  have src2 : n<0 → (t) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd2S4 : n<0 → (t)≠0 := by
    intro h
    negativeDomain src2
  have od2S4 : (t)≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (nd2S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd2S4 od2S4
  have sinhDef (x : ℝ) : Interp.real.fnDefined .sinh x := trivial
  have coshDef (x : ℝ) : Interp.real.fnDefined .cosh x := trivial
  clear hc hF
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trigObligation (trigSimp [rule46_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigObligation (trigSimp [rule46_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigObligation (trigSimp [rule46_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigObligation (trigSimp [rule46_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigObligation (trigSimp [rule46_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigSimp [rule46_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef, d]
    have s0 : (Interp.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n))))))^(p+1) = (Interp.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n))))))^p*(Interp.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n)))))) := consecutive _ _ (Or.inr (by omega))
    have s1 : (Interp.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n))))))^(p+2) = (Interp.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n))))))^(p+1)*(Interp.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n)))))) := by
      simpa only [show p+1+1 = p+2 by omega] using consecutive (Interp.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n)))))) (p+1) (Or.inr (by omega))
    have hyp : (Interp.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n))))))^2 - (Interp.real.fn .sinh ((env "a" + (env "b" * ((t) ^ (n))))))^2 = 1 := Real.cosh_sq_sub_sinh_sq _
    simp only [s1,s0,hmn,TrinomialProofs.doublePred] at ⊢
    generalize (Interp.real.fn .cosh ((env "a" + (env "b" * ((t) ^ (n))))))^p = P
    generalize t^(n-1) = T
    field_simp
    grobner

end

section
open Calculus

def rule27 : CRule := { Toolkit.rubi6112r25 with
  conditions := [(Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "n")), (.gt (Toolkit.Statements.Helpers.integrationBounds_v "n") (Toolkit.Statements.Helpers.integrationBounds_z 0)), (.gt (Toolkit.Statements.Helpers.integrationBounds_v "n") (Toolkit.Statements.Helpers.integrationBounds_z 0)), (.gt (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_z 1)) (Toolkit.Statements.Helpers.integrationBounds_v
    "n"))] }

def rule28 : CRule := { Toolkit.rubi6112r26 with
  conditions := [(Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "n")), (.gt (Toolkit.Statements.Helpers.integrationBounds_v "n") (Toolkit.Statements.Helpers.integrationBounds_z 0)), (.gt (Toolkit.Statements.Helpers.integrationBounds_v "n") (Toolkit.Statements.Helpers.integrationBounds_z 0)), (.gt (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_z 1)) (Toolkit.Statements.Helpers.integrationBounds_v
    "n"))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.integrationBounds_iv0 _root_.OSR.Toolkit.integrationBounds_iv1 _root_.OSR.Toolkit.integrationBounds_iv2 _root_.OSR.Toolkit.integrationBounds_iv3 _root_.OSR.Toolkit.integrationBounds_iv4 _root_.OSR.Toolkit.iv5 _root_.OSR.Toolkit.iv6 _root_.OSR.Toolkit.iv7 _root_.OSR.Toolkit.iv8 _root_.OSR.Toolkit.iv9 _root_.OSR.Toolkit.iv10 _root_.OSR.Toolkit.iv11 _root_.OSR.Toolkit.iv12 _root_.OSR.Toolkit.integrationBounds_ivm1 _root_.OSR.Toolkit.integrationBounds_ivm2 _root_.OSR.Toolkit.integrationBounds_ivm3 _root_.OSR.Toolkit.integrationBounds_ivm4 _root_.OSR.Toolkit.integrationBounds_ivm5 _root_.OSR.Toolkit.integrationBounds_ivm6 _root_.OSR.Toolkit.integrationBounds_ivm7 _root_.OSR.Toolkit.integrationBounds_ivm8 _root_.OSR.Toolkit.integrationBounds_ivm9 _root_.OSR.Toolkit.integrationBounds_ivm10 _root_.OSR.Toolkit.integrationBounds_ivm11 _root_.OSR.Toolkit.integrationBounds_ivm12 _root_.OSR.Toolkit.integrationBounds_ivnat _root_.OSR.Toolkit.integrationBounds_ivneg
open Calculus
open Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule27_counterexample_real : ¬ rule27.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule27.conditions rule27.body rule27.result rule27.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "m" ∨ s = "n" then 1 else 0) (1 : ℝ) (by simp [rule27, Toolkit.rubi6112r25, Cond.Holds, Defined, eval, Interp.real] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (Eventually.of_forall fun w => by simp [rule27, Toolkit.rubi6112r25, Defined, eval, Interp.real] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (fun h w => w * (((rule27.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "m" ∨ s = "n" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule27, Toolkit.rubi6112r25, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule27, Toolkit.rubi6112r25, Defined, eval, Interp.real, recEnv] at h <;> norm_num at h

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule28_counterexample_real : ¬ rule28.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule28.conditions rule28.body rule28.result rule28.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "m" ∨ s = "n" then 1 else 0) (1 : ℝ) (by simp [rule28, Toolkit.rubi6112r26, Cond.Holds, Defined, eval, Interp.real] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (Eventually.of_forall fun w => by simp [rule28, Toolkit.rubi6112r26, Defined, eval, Interp.real] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (fun h w => w * (((rule28.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "m" ∨ s = "n" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule28, Toolkit.rubi6112r26, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule28, Toolkit.rubi6112r26, Defined, eval, Interp.real, recEnv] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at b = 1, p = 2 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 0 (Lean theorems rubi6112r31_counterexample_real and rubi6112r31_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule33_counterexample_real : ¬ rule33.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule33.conditions rule33.body rule33.result rule33.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "b" then 1 else if s = "p" then 2 else 0) (0 : ℝ) (by simp [rule33, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec122_iv0, Toolkit.integrationRec122_iv1, Toolkit.integrationRec122_iv2, Toolkit.integrationRec122_iv3, Toolkit.integrationRec122_iv4, Toolkit.integrationRec122_ivm1, Toolkit.integrationRec122_ivm2, Toolkit.integrationRec122_ivm3, Toolkit.integrationRec122_ivm4, Toolkit.integrationRec122_ivm5, Toolkit.integrationRec122_ivm6, Toolkit.integrationRec122_ivm7, Toolkit.integrationRec122_ivm8, Toolkit.integrationRec122_ivm9, Toolkit.integrationRec122_ivm10, Toolkit.integrationRec122_ivm11, Toolkit.integrationRec122_ivm12, Toolkit.integrationRec122_ivnat, Toolkit.integrationRec122_ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec122_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec122_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (Eventually.of_forall fun w => by simp [rule33, Defined, eval, Interp.real, Toolkit.integrationRec122_iv0, Toolkit.integrationRec122_iv1, Toolkit.integrationRec122_iv2, Toolkit.integrationRec122_iv3, Toolkit.integrationRec122_iv4, Toolkit.integrationRec122_ivm1, Toolkit.integrationRec122_ivm2, Toolkit.integrationRec122_ivm3, Toolkit.integrationRec122_ivm4, Toolkit.integrationRec122_ivm5, Toolkit.integrationRec122_ivm6, Toolkit.integrationRec122_ivm7, Toolkit.integrationRec122_ivm8, Toolkit.integrationRec122_ivm9, Toolkit.integrationRec122_ivm10, Toolkit.integrationRec122_ivm11, Toolkit.integrationRec122_ivm12, Toolkit.integrationRec122_ivnat, Toolkit.integrationRec122_ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec122_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec122_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (fun h w => w * (((rule33.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "b" then 1 else if s = "p" then 2 else 0) "x" (0 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule33, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule33, Defined, eval, Interp.real, Toolkit.integrationRec122_iv0, Toolkit.integrationRec122_iv1, Toolkit.integrationRec122_iv2, Toolkit.integrationRec122_iv3, Toolkit.integrationRec122_iv4, Toolkit.integrationRec122_ivm1, Toolkit.integrationRec122_ivm2, Toolkit.integrationRec122_ivm3, Toolkit.integrationRec122_ivm4, Toolkit.integrationRec122_ivm5, Toolkit.integrationRec122_ivm6, Toolkit.integrationRec122_ivm7, Toolkit.integrationRec122_ivm8, Toolkit.integrationRec122_ivm9, Toolkit.integrationRec122_ivm10, Toolkit.integrationRec122_ivm11, Toolkit.integrationRec122_ivm12, Toolkit.integrationRec122_ivnat, Toolkit.integrationRec122_ivneg, recEnv] at h <;> norm_num at h

/-- counterexample: at b = 1, p = 2 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 0 (Lean theorems rubi6112r31_counterexample_real and rubi6112r31_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule33_counterexample_complex : ¬ rule33.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule33.conditions rule33.body rule33.result rule33.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "b" then 1 else if s = "p" then 2 else 0) (0 : ℂ) (by simp [rule33, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec122_iv0, Toolkit.integrationRec122_iv1, Toolkit.integrationRec122_iv2, Toolkit.integrationRec122_iv3, Toolkit.integrationRec122_iv4, Toolkit.integrationRec122_ivm1, Toolkit.integrationRec122_ivm2, Toolkit.integrationRec122_ivm3, Toolkit.integrationRec122_ivm4, Toolkit.integrationRec122_ivm5, Toolkit.integrationRec122_ivm6, Toolkit.integrationRec122_ivm7, Toolkit.integrationRec122_ivm8, Toolkit.integrationRec122_ivm9, Toolkit.integrationRec122_ivm10, Toolkit.integrationRec122_ivm11, Toolkit.integrationRec122_ivm12, Toolkit.integrationRec122_ivnat, Toolkit.integrationRec122_ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec122_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec122_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (Eventually.of_forall fun w => by simp [rule33, Defined, eval, Interp.complex, Toolkit.integrationRec122_iv0, Toolkit.integrationRec122_iv1, Toolkit.integrationRec122_iv2, Toolkit.integrationRec122_iv3, Toolkit.integrationRec122_iv4, Toolkit.integrationRec122_ivm1, Toolkit.integrationRec122_ivm2, Toolkit.integrationRec122_ivm3, Toolkit.integrationRec122_ivm4, Toolkit.integrationRec122_ivm5, Toolkit.integrationRec122_ivm6, Toolkit.integrationRec122_ivm7, Toolkit.integrationRec122_ivm8, Toolkit.integrationRec122_ivm9, Toolkit.integrationRec122_ivm10, Toolkit.integrationRec122_ivm11, Toolkit.integrationRec122_ivm12, Toolkit.integrationRec122_ivnat, Toolkit.integrationRec122_ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec122_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec122_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (fun h w => w * (((rule33.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "b" then 1 else if s = "p" then 2 else 0) "x" (0 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rule33, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule33, Defined, eval, Interp.complex, Toolkit.integrationRec122_iv0, Toolkit.integrationRec122_iv1, Toolkit.integrationRec122_iv2, Toolkit.integrationRec122_iv3, Toolkit.integrationRec122_iv4, Toolkit.integrationRec122_ivm1, Toolkit.integrationRec122_ivm2, Toolkit.integrationRec122_ivm3, Toolkit.integrationRec122_ivm4, Toolkit.integrationRec122_ivm5, Toolkit.integrationRec122_ivm6, Toolkit.integrationRec122_ivm7, Toolkit.integrationRec122_ivm8, Toolkit.integrationRec122_ivm9, Toolkit.integrationRec122_ivm10, Toolkit.integrationRec122_ivm11, Toolkit.integrationRec122_ivm12, Toolkit.integrationRec122_ivnat, Toolkit.integrationRec122_ivneg, recEnv] at h <;> norm_num at h

/-- counterexample: at b = 1, p = 2 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 0 (Lean theorems rubi6112r32_counterexample_real and rubi6112r32_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule34_counterexample_real : ¬ rule34.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule34.conditions rule34.body rule34.result rule34.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "b" then 1 else if s = "p" then 2 else 0) (0 : ℝ) (by simp [rule34, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec122_iv0, Toolkit.integrationRec122_iv1, Toolkit.integrationRec122_iv2, Toolkit.integrationRec122_iv3, Toolkit.integrationRec122_iv4, Toolkit.integrationRec122_ivm1, Toolkit.integrationRec122_ivm2, Toolkit.integrationRec122_ivm3, Toolkit.integrationRec122_ivm4, Toolkit.integrationRec122_ivm5, Toolkit.integrationRec122_ivm6, Toolkit.integrationRec122_ivm7, Toolkit.integrationRec122_ivm8, Toolkit.integrationRec122_ivm9, Toolkit.integrationRec122_ivm10, Toolkit.integrationRec122_ivm11, Toolkit.integrationRec122_ivm12, Toolkit.integrationRec122_ivnat, Toolkit.integrationRec122_ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec122_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec122_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (Eventually.of_forall fun w => by simp [rule34, Defined, eval, Interp.real, Toolkit.integrationRec122_iv0, Toolkit.integrationRec122_iv1, Toolkit.integrationRec122_iv2, Toolkit.integrationRec122_iv3, Toolkit.integrationRec122_iv4, Toolkit.integrationRec122_ivm1, Toolkit.integrationRec122_ivm2, Toolkit.integrationRec122_ivm3, Toolkit.integrationRec122_ivm4, Toolkit.integrationRec122_ivm5, Toolkit.integrationRec122_ivm6, Toolkit.integrationRec122_ivm7, Toolkit.integrationRec122_ivm8, Toolkit.integrationRec122_ivm9, Toolkit.integrationRec122_ivm10, Toolkit.integrationRec122_ivm11, Toolkit.integrationRec122_ivm12, Toolkit.integrationRec122_ivnat, Toolkit.integrationRec122_ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec122_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec122_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (fun h w => w * (((rule34.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "b" then 1 else if s = "p" then 2 else 0) "x" (0 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule34, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule34, Defined, eval, Interp.real, Toolkit.integrationRec122_iv0, Toolkit.integrationRec122_iv1, Toolkit.integrationRec122_iv2, Toolkit.integrationRec122_iv3, Toolkit.integrationRec122_iv4, Toolkit.integrationRec122_ivm1, Toolkit.integrationRec122_ivm2, Toolkit.integrationRec122_ivm3, Toolkit.integrationRec122_ivm4, Toolkit.integrationRec122_ivm5, Toolkit.integrationRec122_ivm6, Toolkit.integrationRec122_ivm7, Toolkit.integrationRec122_ivm8, Toolkit.integrationRec122_ivm9, Toolkit.integrationRec122_ivm10, Toolkit.integrationRec122_ivm11, Toolkit.integrationRec122_ivm12, Toolkit.integrationRec122_ivnat, Toolkit.integrationRec122_ivneg, recEnv] at h <;> norm_num at h

/-- counterexample: at b = 1, p = 2 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 0 (Lean theorems rubi6112r32_counterexample_real and rubi6112r32_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule34_counterexample_complex : ¬ rule34.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule34.conditions rule34.body rule34.result rule34.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "b" then 1 else if s = "p" then 2 else 0) (0 : ℂ) (by simp [rule34, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec122_iv0, Toolkit.integrationRec122_iv1, Toolkit.integrationRec122_iv2, Toolkit.integrationRec122_iv3, Toolkit.integrationRec122_iv4, Toolkit.integrationRec122_ivm1, Toolkit.integrationRec122_ivm2, Toolkit.integrationRec122_ivm3, Toolkit.integrationRec122_ivm4, Toolkit.integrationRec122_ivm5, Toolkit.integrationRec122_ivm6, Toolkit.integrationRec122_ivm7, Toolkit.integrationRec122_ivm8, Toolkit.integrationRec122_ivm9, Toolkit.integrationRec122_ivm10, Toolkit.integrationRec122_ivm11, Toolkit.integrationRec122_ivm12, Toolkit.integrationRec122_ivnat, Toolkit.integrationRec122_ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec122_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec122_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (Eventually.of_forall fun w => by simp [rule34, Defined, eval, Interp.complex, Toolkit.integrationRec122_iv0, Toolkit.integrationRec122_iv1, Toolkit.integrationRec122_iv2, Toolkit.integrationRec122_iv3, Toolkit.integrationRec122_iv4, Toolkit.integrationRec122_ivm1, Toolkit.integrationRec122_ivm2, Toolkit.integrationRec122_ivm3, Toolkit.integrationRec122_ivm4, Toolkit.integrationRec122_ivm5, Toolkit.integrationRec122_ivm6, Toolkit.integrationRec122_ivm7, Toolkit.integrationRec122_ivm8, Toolkit.integrationRec122_ivm9, Toolkit.integrationRec122_ivm10, Toolkit.integrationRec122_ivm11, Toolkit.integrationRec122_ivm12, Toolkit.integrationRec122_ivnat, Toolkit.integrationRec122_ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec122_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec122_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (fun h w => w * (((rule34.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "b" then 1 else if s = "p" then 2 else 0) "x" (0 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rule34, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule34, Defined, eval, Interp.complex, Toolkit.integrationRec122_iv0, Toolkit.integrationRec122_iv1, Toolkit.integrationRec122_iv2, Toolkit.integrationRec122_iv3, Toolkit.integrationRec122_iv4, Toolkit.integrationRec122_ivm1, Toolkit.integrationRec122_ivm2, Toolkit.integrationRec122_ivm3, Toolkit.integrationRec122_ivm4, Toolkit.integrationRec122_ivm5, Toolkit.integrationRec122_ivm6, Toolkit.integrationRec122_ivm7, Toolkit.integrationRec122_ivm8, Toolkit.integrationRec122_ivm9, Toolkit.integrationRec122_ivm10, Toolkit.integrationRec122_ivm11, Toolkit.integrationRec122_ivm12, Toolkit.integrationRec122_ivnat, Toolkit.integrationRec122_ivneg, recEnv] at h <;> norm_num at h

/-- counterexample: at a = 1, m = 1, n = 1, p = -3 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorem rubi6112r41_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule45_counterexample_real : ¬ rule45.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule45.conditions rule45.body rule45.result rule45.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "p" then -3 else if s = "a" ∨ s = "m" ∨ s = "n" then 1 else 0) (1 : ℝ) (by simp [rule45, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec122_iv0, Toolkit.integrationRec122_iv1, Toolkit.integrationRec122_iv2, Toolkit.integrationRec122_iv3, Toolkit.integrationRec122_iv4, Toolkit.integrationRec122_ivm1, Toolkit.integrationRec122_ivm2, Toolkit.integrationRec122_ivm3, Toolkit.integrationRec122_ivm4, Toolkit.integrationRec122_ivm5, Toolkit.integrationRec122_ivm6, Toolkit.integrationRec122_ivm7, Toolkit.integrationRec122_ivm8, Toolkit.integrationRec122_ivm9, Toolkit.integrationRec122_ivm10, Toolkit.integrationRec122_ivm11, Toolkit.integrationRec122_ivm12, Toolkit.integrationRec122_ivnat, Toolkit.integrationRec122_ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec122_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec122_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (Eventually.of_forall fun w => by simp [rule45, Defined, eval, Interp.real, Toolkit.integrationRec122_iv0, Toolkit.integrationRec122_iv1, Toolkit.integrationRec122_iv2, Toolkit.integrationRec122_iv3, Toolkit.integrationRec122_iv4, Toolkit.integrationRec122_ivm1, Toolkit.integrationRec122_ivm2, Toolkit.integrationRec122_ivm3, Toolkit.integrationRec122_ivm4, Toolkit.integrationRec122_ivm5, Toolkit.integrationRec122_ivm6, Toolkit.integrationRec122_ivm7, Toolkit.integrationRec122_ivm8, Toolkit.integrationRec122_ivm9, Toolkit.integrationRec122_ivm10, Toolkit.integrationRec122_ivm11, Toolkit.integrationRec122_ivm12, Toolkit.integrationRec122_ivnat, Toolkit.integrationRec122_ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec122_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec122_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (fun h w => w * (((rule45.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "p" then -3 else if s = "a" ∨ s = "m" ∨ s = "n" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule45, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule45, Defined, eval, Interp.real, Toolkit.integrationRec122_iv0, Toolkit.integrationRec122_iv1, Toolkit.integrationRec122_iv2, Toolkit.integrationRec122_iv3, Toolkit.integrationRec122_iv4, Toolkit.integrationRec122_ivm1, Toolkit.integrationRec122_ivm2, Toolkit.integrationRec122_ivm3, Toolkit.integrationRec122_ivm4, Toolkit.integrationRec122_ivm5, Toolkit.integrationRec122_ivm6, Toolkit.integrationRec122_ivm7, Toolkit.integrationRec122_ivm8, Toolkit.integrationRec122_ivm9, Toolkit.integrationRec122_ivm10, Toolkit.integrationRec122_ivm11, Toolkit.integrationRec122_ivm12, Toolkit.integrationRec122_ivnat, Toolkit.integrationRec122_ivneg, recEnv] at h <;> norm_num at h

/-- counterexample: at m = 1, n = 1, p = -3 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi6112r42_counterexample_real and rubi6112r42_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule46_counterexample_real : ¬ rule46.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule46.conditions rule46.body rule46.result rule46.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "p" then -3 else if s = "m" ∨ s = "n" then 1 else 0) (1 : ℝ) (by simp [rule46, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec122_iv0, Toolkit.integrationRec122_iv1, Toolkit.integrationRec122_iv2, Toolkit.integrationRec122_iv3, Toolkit.integrationRec122_iv4, Toolkit.integrationRec122_ivm1, Toolkit.integrationRec122_ivm2, Toolkit.integrationRec122_ivm3, Toolkit.integrationRec122_ivm4, Toolkit.integrationRec122_ivm5, Toolkit.integrationRec122_ivm6, Toolkit.integrationRec122_ivm7, Toolkit.integrationRec122_ivm8, Toolkit.integrationRec122_ivm9, Toolkit.integrationRec122_ivm10, Toolkit.integrationRec122_ivm11, Toolkit.integrationRec122_ivm12, Toolkit.integrationRec122_ivnat, Toolkit.integrationRec122_ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec122_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec122_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (Eventually.of_forall fun w => by simp [rule46, Defined, eval, Interp.real, Toolkit.integrationRec122_iv0, Toolkit.integrationRec122_iv1, Toolkit.integrationRec122_iv2, Toolkit.integrationRec122_iv3, Toolkit.integrationRec122_iv4, Toolkit.integrationRec122_ivm1, Toolkit.integrationRec122_ivm2, Toolkit.integrationRec122_ivm3, Toolkit.integrationRec122_ivm4, Toolkit.integrationRec122_ivm5, Toolkit.integrationRec122_ivm6, Toolkit.integrationRec122_ivm7, Toolkit.integrationRec122_ivm8, Toolkit.integrationRec122_ivm9, Toolkit.integrationRec122_ivm10, Toolkit.integrationRec122_ivm11, Toolkit.integrationRec122_ivm12, Toolkit.integrationRec122_ivnat, Toolkit.integrationRec122_ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec122_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec122_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (fun h w => w * (((rule46.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "p" then -3 else if s = "m" ∨ s = "n" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rule46, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule46, Defined, eval, Interp.real, Toolkit.integrationRec122_iv0, Toolkit.integrationRec122_iv1, Toolkit.integrationRec122_iv2, Toolkit.integrationRec122_iv3, Toolkit.integrationRec122_iv4, Toolkit.integrationRec122_ivm1, Toolkit.integrationRec122_ivm2, Toolkit.integrationRec122_ivm3, Toolkit.integrationRec122_ivm4, Toolkit.integrationRec122_ivm5, Toolkit.integrationRec122_ivm6, Toolkit.integrationRec122_ivm7, Toolkit.integrationRec122_ivm8, Toolkit.integrationRec122_ivm9, Toolkit.integrationRec122_ivm10, Toolkit.integrationRec122_ivm11, Toolkit.integrationRec122_ivm12, Toolkit.integrationRec122_ivnat, Toolkit.integrationRec122_ivneg, recEnv] at h <;> norm_num at h

/-- counterexample: at m = 1, n = 1, p = -3 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi6112r42_counterexample_real and rubi6112r42_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule46_counterexample_complex : ¬ rule46.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule46.conditions rule46.body rule46.result rule46.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "p" then -3 else if s = "m" ∨ s = "n" then 1 else 0) (1 : ℂ) (by simp [rule46, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec122_iv0, Toolkit.integrationRec122_iv1, Toolkit.integrationRec122_iv2, Toolkit.integrationRec122_iv3, Toolkit.integrationRec122_iv4, Toolkit.integrationRec122_ivm1, Toolkit.integrationRec122_ivm2, Toolkit.integrationRec122_ivm3, Toolkit.integrationRec122_ivm4, Toolkit.integrationRec122_ivm5, Toolkit.integrationRec122_ivm6, Toolkit.integrationRec122_ivm7, Toolkit.integrationRec122_ivm8, Toolkit.integrationRec122_ivm9, Toolkit.integrationRec122_ivm10, Toolkit.integrationRec122_ivm11, Toolkit.integrationRec122_ivm12, Toolkit.integrationRec122_ivnat, Toolkit.integrationRec122_ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec122_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec122_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (Eventually.of_forall fun w => by simp [rule46, Defined, eval, Interp.complex, Toolkit.integrationRec122_iv0, Toolkit.integrationRec122_iv1, Toolkit.integrationRec122_iv2, Toolkit.integrationRec122_iv3, Toolkit.integrationRec122_iv4, Toolkit.integrationRec122_ivm1, Toolkit.integrationRec122_ivm2, Toolkit.integrationRec122_ivm3, Toolkit.integrationRec122_ivm4, Toolkit.integrationRec122_ivm5, Toolkit.integrationRec122_ivm6, Toolkit.integrationRec122_ivm7, Toolkit.integrationRec122_ivm8, Toolkit.integrationRec122_ivm9, Toolkit.integrationRec122_ivm10, Toolkit.integrationRec122_ivm11, Toolkit.integrationRec122_ivm12, Toolkit.integrationRec122_ivnat, Toolkit.integrationRec122_ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec122_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec122_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (fun h w => w * (((rule46.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "p" then -3 else if s = "m" ∨ s = "n" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rule46, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rule46, Defined, eval, Interp.complex, Toolkit.integrationRec122_iv0, Toolkit.integrationRec122_iv1, Toolkit.integrationRec122_iv2, Toolkit.integrationRec122_iv3, Toolkit.integrationRec122_iv4, Toolkit.integrationRec122_ivm1, Toolkit.integrationRec122_ivm2, Toolkit.integrationRec122_ivm3, Toolkit.integrationRec122_ivm4, Toolkit.integrationRec122_ivm5, Toolkit.integrationRec122_ivm6, Toolkit.integrationRec122_ivm7, Toolkit.integrationRec122_ivm8, Toolkit.integrationRec122_ivm9, Toolkit.integrationRec122_ivm10, Toolkit.integrationRec122_ivm11, Toolkit.integrationRec122_ivm12, Toolkit.integrationRec122_ivnat, Toolkit.integrationRec122_ivneg, recEnv] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule29_real : rule29.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule29.conditions rule29.body rule29.result rule29.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule29, Defined, eval, Interp.real, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule29, Defined, eval, Interp.real, hk_m, hk_n] at h
  have hkm : env "m" = (km : ℝ) := (intValue?_eq _ _).1 hk_m
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq _ _).1 hk_n
  have m1 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq _ _).2 (by rw [hkm]; push_cast; ring)
  have mn : intValue? (env "m" + env "n") = some (km + kn) := (intValue?_eq _ _).2 (by rw [hkm, hkn]; push_cast; ring)
  have hn0 : 0 < kn := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule29])
    simp only [Cond.Holds, Defined, eval, true_and] at h
    rw [hkn] at h; simp [Interp.real] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hm1 : km < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rule29])
    simp only [Cond.Holds, Defined, eval, true_and] at h
    rw [hkm] at h; simp [Interp.real] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hpt : ∀ w, Defined Interp.real (Function.update env "x" w) rule29.body → env "e" * w ≠ 0 := by
    intro w hw; simp [rule29, Defined, eval, Interp.real, hk_m, hk_n] at hw
    have hneg : km < 0 := by omega
    simp only [ne_eq, mul_eq_zero, not_or]; tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule29, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h0 := hpt w hw
    simp [rule29, Defined, eval, Interp.real, hk_m, hk_n, mn] at hw ⊢
    have he : env "e" ≠ 0 := fun h => h0 (by rw [h, zero_mul])
    have hw0 : w ≠ 0 := fun h => h0 (by rw [h, mul_zero])
    tauto
  · filter_upwards [hF] with w hw
    have h0 := hpt w hw
    simp [rule29, Defined, eval, recEnv, Interp.real, hk_m, hk_n, m1, im1] at hw ⊢
    have hm : env "m" + 1 ≠ 0 := by rw [hkm]; norm_cast; omega
    have he : env "e" ≠ 0 := fun h => h0 (by rw [h, zero_mul])
    have hEk : env "e" ^ kn ≠ 0 := zpow_ne_zero _ he
    first | tauto | simp_all | (trace_state; sorry)
  · simp only [rule29, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have h0 := hpt t hF.self_of_nhds
    have he : env "e" ≠ 0 := fun h => h0 (by rw [h, zero_mul])
    have ht0 : t ≠ 0 := fun h => h0 (by rw [h, mul_zero])
    simp [rule29, eval, Interp.real, hk_m, hk_n, mn] at hΦ
    have hlin : HasDerivAt (fun v : ℝ => env "e" * v) (env "e") t := by
      simpa using (hasDerivAt_id t).const_mul (env "e")
    have hX := (hasDerivAt_zpow (km + 1) (env "e" * t) (Or.inl h0)).comp t hlin
    have hu := ((hasDerivAt_zpow kn t (Or.inr hn0.le)).const_mul (env "d")).const_add (env "c")
    have hS := (Real.hasDerivAt_sinh _).comp t hu
    have hF0 := ((hX.mul hS).mul_const (env "e" * (env "m" + 1))⁻¹).add
      (hΦ.const_mul (-(env "d" * env "n") * (env "e" ^ kn * (env "m" + 1))⁻¹))
    convert hF0 using 1
    · funext v; simp [rule29, eval, recEnv, Interp.real, hk_m, hk_n, m1, mn, im1, Function.comp_def]; try ring
    · simp [rule29, eval, Interp.real, hk_m, hk_n, Function.comp_def]
      rw [hkm, hkn]
      have hm : (km : ℝ) + 1 ≠ 0 := by norm_cast; omega
      have hP : (env "e" * t) ^ km ≠ 0 := zpow_ne_zero _ h0
      rw [show (env "e" * t) ^ (km + kn) = (env "e" * t) ^ km * (env "e" ^ kn * t ^ kn) by rw [zpow_add₀ h0, mul_zpow (env "e") t kn]]
      rw [show (env "e" * t) ^ (km + 1) = (env "e" * t) ^ km * (env "e" * t) from zpow_add_one₀ h0 _]
      rw [zpow_sub_one₀ ht0]
      push_cast
      generalize (env "e" * t) ^ km = P at *
      generalize Real.sinh (env "c" + env "d" * t ^ kn) = S
      generalize Real.cosh (env "c" + env "d" * t ^ kn) = C
      have hE : env "e" ^ kn ≠ 0 := zpow_ne_zero _ he
      have hT : t ^ kn ≠ 0 := zpow_ne_zero _ ht0
      field_simp
      ring

theorem rule29_complex : rule29.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule29.conditions rule29.body rule29.result rule29.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule29, Defined, eval, Interp.complex, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule29, Defined, eval, Interp.complex, hk_m, hk_n] at h
  have hkm : env "m" = (km : ℂ) := (intValue?_eq _ _).1 hk_m
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq _ _).1 hk_n
  have m1 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq _ _).2 (by rw [hkm]; push_cast; ring)
  have mn : intValue? (env "m" + env "n") = some (km + kn) := (intValue?_eq _ _).2 (by rw [hkm, hkn]; push_cast; ring)
  have hn0 : 0 < kn := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule29])
    simp only [Cond.Holds, Defined, eval, true_and] at h
    rw [hkn] at h; simp [Interp.complex] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hm1 : km < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rule29])
    simp only [Cond.Holds, Defined, eval, true_and] at h
    rw [hkm] at h; simp [Interp.complex] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hpt : ∀ w, Defined Interp.complex (Function.update env "x" w) rule29.body → env "e" * w ≠ 0 := by
    intro w hw; simp [rule29, Defined, eval, Interp.complex, hk_m, hk_n] at hw
    have hneg : km < 0 := by omega
    simp only [ne_eq, mul_eq_zero, not_or]; tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule29, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h0 := hpt w hw
    simp [rule29, Defined, eval, Interp.complex, hk_m, hk_n, mn] at hw ⊢
    have he : env "e" ≠ 0 := fun h => h0 (by rw [h, zero_mul])
    have hw0 : w ≠ 0 := fun h => h0 (by rw [h, mul_zero])
    tauto
  · filter_upwards [hF] with w hw
    have h0 := hpt w hw
    simp [rule29, Defined, eval, recEnv, Interp.complex, hk_m, hk_n, m1, im1] at hw ⊢
    have hm : env "m" + 1 ≠ 0 := by rw [hkm]; norm_cast; omega
    have he : env "e" ≠ 0 := fun h => h0 (by rw [h, zero_mul])
    have hEk : env "e" ^ kn ≠ 0 := zpow_ne_zero _ he
    first | tauto | simp_all | (trace_state; sorry)
  · simp only [rule29, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have h0 := hpt t hF.self_of_nhds
    have he : env "e" ≠ 0 := fun h => h0 (by rw [h, zero_mul])
    have ht0 : t ≠ 0 := fun h => h0 (by rw [h, mul_zero])
    simp [rule29, eval, Interp.complex, hk_m, hk_n, mn] at hΦ
    have hlin : HasDerivAt (fun v : ℂ => env "e" * v) (env "e") t := by
      simpa using (hasDerivAt_id t).const_mul (env "e")
    have hX := (hasDerivAt_zpow (km + 1) (env "e" * t) (Or.inl h0)).comp t hlin
    have hu := ((hasDerivAt_zpow kn t (Or.inr hn0.le)).const_mul (env "d")).const_add (env "c")
    have hS := (Complex.hasDerivAt_sinh _).comp t hu
    have hF0 := ((hX.mul hS).mul_const (env "e" * (env "m" + 1))⁻¹).add
      (hΦ.const_mul (-(env "d" * env "n") * (env "e" ^ kn * (env "m" + 1))⁻¹))
    convert hF0 using 1
    · funext v; simp [rule29, eval, recEnv, Interp.complex, hk_m, hk_n, m1, mn, im1, Function.comp_def]; try ring
    · simp [rule29, eval, Interp.complex, hk_m, hk_n, Function.comp_def]
      rw [hkm, hkn]
      have hm : (km : ℂ) + 1 ≠ 0 := by norm_cast; omega
      have hP : (env "e" * t) ^ km ≠ 0 := zpow_ne_zero _ h0
      rw [show (env "e" * t) ^ (km + kn) = (env "e" * t) ^ km * (env "e" ^ kn * t ^ kn) by rw [zpow_add₀ h0, mul_zpow (env "e") t kn]]
      rw [show (env "e" * t) ^ (km + 1) = (env "e" * t) ^ km * (env "e" * t) from zpow_add_one₀ h0 _]
      rw [zpow_sub_one₀ ht0]
      push_cast
      generalize (env "e" * t) ^ km = P at *
      generalize Complex.sinh (env "c" + env "d" * t ^ kn) = S
      generalize Complex.cosh (env "c" + env "d" * t ^ kn) = C
      have hE : env "e" ^ kn ≠ 0 := zpow_ne_zero _ he
      have hT : t ^ kn ≠ 0 := zpow_ne_zero _ ht0
      field_simp
      ring

theorem rule30_real : rule30.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule30.conditions rule30.body rule30.result rule30.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule30, Defined, eval, Interp.real, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule30, Defined, eval, Interp.real, hk_m, hk_n] at h
  have hkm : env "m" = (km : ℝ) := (intValue?_eq _ _).1 hk_m
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq _ _).1 hk_n
  have m1 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq _ _).2 (by rw [hkm]; push_cast; ring)
  have mn : intValue? (env "m" + env "n") = some (km + kn) := (intValue?_eq _ _).2 (by rw [hkm, hkn]; push_cast; ring)
  have hn0 : 0 < kn := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule30])
    simp only [Cond.Holds, Defined, eval, true_and] at h
    rw [hkn] at h; simp [Interp.real] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hm1 : km < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rule30])
    simp only [Cond.Holds, Defined, eval, true_and] at h
    rw [hkm] at h; simp [Interp.real] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hpt : ∀ w, Defined Interp.real (Function.update env "x" w) rule30.body → env "e" * w ≠ 0 := by
    intro w hw; simp [rule30, Defined, eval, Interp.real, hk_m, hk_n] at hw
    have hneg : km < 0 := by omega
    simp only [ne_eq, mul_eq_zero, not_or]; tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule30, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h0 := hpt w hw
    simp [rule30, Defined, eval, Interp.real, hk_m, hk_n, mn] at hw ⊢
    have he : env "e" ≠ 0 := fun h => h0 (by rw [h, zero_mul])
    have hw0 : w ≠ 0 := fun h => h0 (by rw [h, mul_zero])
    tauto
  · filter_upwards [hF] with w hw
    have h0 := hpt w hw
    simp [rule30, Defined, eval, recEnv, Interp.real, hk_m, hk_n, m1, im1] at hw ⊢
    have hm : env "m" + 1 ≠ 0 := by rw [hkm]; norm_cast; omega
    have he : env "e" ≠ 0 := fun h => h0 (by rw [h, zero_mul])
    have hEk : env "e" ^ kn ≠ 0 := zpow_ne_zero _ he
    first | tauto | simp_all | (trace_state; sorry)
  · simp only [rule30, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have h0 := hpt t hF.self_of_nhds
    have he : env "e" ≠ 0 := fun h => h0 (by rw [h, zero_mul])
    have ht0 : t ≠ 0 := fun h => h0 (by rw [h, mul_zero])
    simp [rule30, eval, Interp.real, hk_m, hk_n, mn] at hΦ
    have hlin : HasDerivAt (fun v : ℝ => env "e" * v) (env "e") t := by
      simpa using (hasDerivAt_id t).const_mul (env "e")
    have hX := (hasDerivAt_zpow (km + 1) (env "e" * t) (Or.inl h0)).comp t hlin
    have hu := ((hasDerivAt_zpow kn t (Or.inr hn0.le)).const_mul (env "d")).const_add (env "c")
    have hS := (Real.hasDerivAt_cosh _).comp t hu
    have hF0 := ((hX.mul hS).mul_const (env "e" * (env "m" + 1))⁻¹).add
      (hΦ.const_mul (-(env "d" * env "n") * (env "e" ^ kn * (env "m" + 1))⁻¹))
    convert hF0 using 1
    · funext v; simp [rule30, eval, recEnv, Interp.real, hk_m, hk_n, m1, mn, im1, Function.comp_def]; try ring
    · simp [rule30, eval, Interp.real, hk_m, hk_n, Function.comp_def]
      rw [hkm, hkn]
      have hm : (km : ℝ) + 1 ≠ 0 := by norm_cast; omega
      have hP : (env "e" * t) ^ km ≠ 0 := zpow_ne_zero _ h0
      rw [show (env "e" * t) ^ (km + kn) = (env "e" * t) ^ km * (env "e" ^ kn * t ^ kn) by rw [zpow_add₀ h0, mul_zpow (env "e") t kn]]
      rw [show (env "e" * t) ^ (km + 1) = (env "e" * t) ^ km * (env "e" * t) from zpow_add_one₀ h0 _]
      rw [zpow_sub_one₀ ht0]
      push_cast
      generalize (env "e" * t) ^ km = P at *
      generalize Real.cosh (env "c" + env "d" * t ^ kn) = S
      generalize Real.sinh (env "c" + env "d" * t ^ kn) = C
      have hE : env "e" ^ kn ≠ 0 := zpow_ne_zero _ he
      have hT : t ^ kn ≠ 0 := zpow_ne_zero _ ht0
      field_simp
      ring

theorem rule30_complex : rule30.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule30.conditions rule30.body rule30.result rule30.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule30, Defined, eval, Interp.complex, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule30, Defined, eval, Interp.complex, hk_m, hk_n] at h
  have hkm : env "m" = (km : ℂ) := (intValue?_eq _ _).1 hk_m
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq _ _).1 hk_n
  have m1 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq _ _).2 (by rw [hkm]; push_cast; ring)
  have mn : intValue? (env "m" + env "n") = some (km + kn) := (intValue?_eq _ _).2 (by rw [hkm, hkn]; push_cast; ring)
  have hn0 : 0 < kn := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule30])
    simp only [Cond.Holds, Defined, eval, true_and] at h
    rw [hkn] at h; simp [Interp.complex] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hm1 : km < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rule30])
    simp only [Cond.Holds, Defined, eval, true_and] at h
    rw [hkm] at h; simp [Interp.complex] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hpt : ∀ w, Defined Interp.complex (Function.update env "x" w) rule30.body → env "e" * w ≠ 0 := by
    intro w hw; simp [rule30, Defined, eval, Interp.complex, hk_m, hk_n] at hw
    have hneg : km < 0 := by omega
    simp only [ne_eq, mul_eq_zero, not_or]; tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule30, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h0 := hpt w hw
    simp [rule30, Defined, eval, Interp.complex, hk_m, hk_n, mn] at hw ⊢
    have he : env "e" ≠ 0 := fun h => h0 (by rw [h, zero_mul])
    have hw0 : w ≠ 0 := fun h => h0 (by rw [h, mul_zero])
    tauto
  · filter_upwards [hF] with w hw
    have h0 := hpt w hw
    simp [rule30, Defined, eval, recEnv, Interp.complex, hk_m, hk_n, m1, im1] at hw ⊢
    have hm : env "m" + 1 ≠ 0 := by rw [hkm]; norm_cast; omega
    have he : env "e" ≠ 0 := fun h => h0 (by rw [h, zero_mul])
    have hEk : env "e" ^ kn ≠ 0 := zpow_ne_zero _ he
    first | tauto | simp_all | (trace_state; sorry)
  · simp only [rule30, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have h0 := hpt t hF.self_of_nhds
    have he : env "e" ≠ 0 := fun h => h0 (by rw [h, zero_mul])
    have ht0 : t ≠ 0 := fun h => h0 (by rw [h, mul_zero])
    simp [rule30, eval, Interp.complex, hk_m, hk_n, mn] at hΦ
    have hlin : HasDerivAt (fun v : ℂ => env "e" * v) (env "e") t := by
      simpa using (hasDerivAt_id t).const_mul (env "e")
    have hX := (hasDerivAt_zpow (km + 1) (env "e" * t) (Or.inl h0)).comp t hlin
    have hu := ((hasDerivAt_zpow kn t (Or.inr hn0.le)).const_mul (env "d")).const_add (env "c")
    have hS := (Complex.hasDerivAt_cosh _).comp t hu
    have hF0 := ((hX.mul hS).mul_const (env "e" * (env "m" + 1))⁻¹).add
      (hΦ.const_mul (-(env "d" * env "n") * (env "e" ^ kn * (env "m" + 1))⁻¹))
    convert hF0 using 1
    · funext v; simp [rule30, eval, recEnv, Interp.complex, hk_m, hk_n, m1, mn, im1, Function.comp_def]; try ring
    · simp [rule30, eval, Interp.complex, hk_m, hk_n, Function.comp_def]
      rw [hkm, hkn]
      have hm : (km : ℂ) + 1 ≠ 0 := by norm_cast; omega
      have hP : (env "e" * t) ^ km ≠ 0 := zpow_ne_zero _ h0
      rw [show (env "e" * t) ^ (km + kn) = (env "e" * t) ^ km * (env "e" ^ kn * t ^ kn) by rw [zpow_add₀ h0, mul_zpow (env "e") t kn]]
      rw [show (env "e" * t) ^ (km + 1) = (env "e" * t) ^ km * (env "e" * t) from zpow_add_one₀ h0 _]
      rw [zpow_sub_one₀ ht0]
      push_cast
      generalize (env "e" * t) ^ km = P at *
      generalize Complex.cosh (env "c" + env "d" * t ^ kn) = S
      generalize Complex.sinh (env "c" + env "d" * t ^ kn) = C
      have hE : env "e" ^ kn ≠ 0 := zpow_ne_zero _ he
      have hT : t ^ kn ≠ 0 := zpow_ne_zero _ ht0
      field_simp
      ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule31_real : rule31.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule31.conditions rule31.body rule31.result rule31.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule31, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule31, Defined, eval, Interp.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule31, Defined, eval, recEnv, Interp.real, i2, im1]
  · simp only [rule31, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rule31, eval, recEnv, Interp.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Real.sinh_eq, Real.cosh_eq]
    first | ring_nf | (trace_state; sorry)

theorem rule31_complex : rule31.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule31.conditions rule31.body rule31.result rule31.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule31, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule31, Defined, eval, Interp.complex, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule31, Defined, eval, recEnv, Interp.complex, i2, im1]
  · simp only [rule31, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rule31, eval, recEnv, Interp.complex, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Complex.sinh, Complex.cosh]
    first | ring_nf | (trace_state; sorry)

theorem rule32_real : rule32.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule32.conditions rule32.body rule32.result rule32.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule32, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule32, Defined, eval, Interp.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule32, Defined, eval, recEnv, Interp.real, i2, im1]
  · simp only [rule32, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rule32, eval, recEnv, Interp.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Real.sinh_eq, Real.cosh_eq]
    first | ring_nf | (trace_state; sorry)

theorem rule32_complex : rule32.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule32.conditions rule32.body rule32.result rule32.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule32, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule32, Defined, eval, Interp.complex, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule32, Defined, eval, recEnv, Interp.complex, i2, im1]
  · simp only [rule32, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rule32, eval, recEnv, Interp.complex, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Complex.sinh, Complex.cosh]
    first | ring_nf | (trace_state; sorry)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem gap_real (m n : ℝ) (hm : ∃ k, Interp.real.toInt? m = some k)
    (hn : ∃ k, Interp.real.toInt? n = some k) (h1 : Interp.real.lt 0 (2 * n))
    (h2 : Interp.real.lt (2 * n) (1 + -m)) : m + 1 ≠ 0 := by
  obtain ⟨j, hj⟩ := hn
  have hj := (Interp.real.toInt?_eq _ _).1 hj
  have h1 : (0 : ℝ) < 2 * n := h1
  have h2 : 2 * n < 1 + -m := h2
  intro h
  have h3 : (0 : ℝ) < j := by rw [← hj]; linarith
  have h4 : (j : ℝ) < 1 := by rw [← hj]; linarith
  have h3 : 0 < j := by exact_mod_cast h3
  have h4 : j < 1 := by exact_mod_cast h4
  omega

theorem gap_complex (m n : ℂ) (hm : ∃ k, Interp.complex.toInt? m = some k)
    (hn : ∃ k, Interp.complex.toInt? n = some k) (h1 : Interp.complex.lt 0 (2 * n))
    (h2 : Interp.complex.lt (2 * n) (1 + -m)) : m + 1 ≠ 0 := by
  obtain ⟨j, hj⟩ := hn
  have hj := (Interp.complex.toInt?_eq _ _).1 hj
  obtain ⟨-, -, h1⟩ : (0 : ℂ).im = 0 ∧ (2 * n).im = 0 ∧ (0 : ℂ).re < (2 * n).re := h1
  obtain ⟨-, -, h2⟩ : (2 * n).im = 0 ∧ (1 + -m).im = 0 ∧ (2 * n).re < (1 + -m).re := h2
  intro h
  have hm : m = -1 := by linear_combination h
  subst hm hj
  norm_num at h1 h2
  have h3 : 0 < j := by exact_mod_cast h1
  have h4 : (j : ℝ) < 1 := by linarith
  have h4 : j < 1 := by exact_mod_cast h4
  omega

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 6.1.12 #27: rewriting as another integral. -/
theorem rubi6112r27_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule29.conditions
      rule29.body rule29.result
      rule29.integrals := by
  intro env hcs t hF
  simp [rule29, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hi1, ho1, hl1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbi : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) n :=
    hb1.mono fun x h => K.defined_toInt (K.ne_zero _ _ h) hi1
  have hbi0 := hb10
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + n) :=
    (hb1.and hbi).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (1) (0) (m + n) h h2
      (by push_cast; ring)).1
  have hmi : (∃ k : ℤ, n = k) ∨ I.lt 0 e :=
    Or.inl <| Exists.imp (fun k hk => (I.toInt?_eq _ _).1 hk) hi1
  obtain ⟨hme, hmp⟩ := al.mul_base e t n hmi hbi.self_of_nhds hb2.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (c + d * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hg1 : ¬e = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬P.pow (e) (n) = 0 := by exact al.ne_zero _ _ (by tauto)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => e * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (chain (f := fun v => c + d * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hbiw := al.ne_zero _ _ hbi.self_of_nhds
  have hp2 : P.pow (e * t) (m + n) = P.pow (e * t) m * P.pow (e * t) n := by
    have h := (PowerAlg.combo K al (1) (1) (0) (m + n) hb1.self_of_nhds hbi.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2]
  simp only [hmp]
  clear hb1 hb2 hb3 hbi hd1 hd2 h1 hp1 hp2
  have hsc0 := fc.hsq (c + d * P.pow t n)
  generalize I.fn Op1.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (c + d * P.pow t n) = ch1 at *
  generalize P.pow (e * t) (m + 1) = W1 at *
  generalize P.pow (e * t) (m + n) = W2 at *
  generalize P.pow (e * t) m = W3 at *
  generalize P.pow t n = W4 at *
  generalize P.pow e n = W5 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rule29_fractional_real : rule29.HoldsF .real :=
  rubi6112r27_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    OrdCalc.real S6.real_ord

theorem rule29_fractional_complex : rule29.HoldsF .complex :=
  rubi6112r27_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex OrdCalc.complex S6.complex_ord

omit [CharZero 𝕜] in
/-- 6.1.12 #28: rewriting as another integral. -/
theorem rubi6112r28_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule30.conditions
      rule30.body rule30.result
      rule30.integrals := by
  intro env hcs t hF
  simp [rule30, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hi1, ho1, hl1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbi : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) n :=
    hb1.mono fun x h => K.defined_toInt (K.ne_zero _ _ h) hi1
  have hbi0 := hb10
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + n) :=
    (hb1.and hbi).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (1) (0) (m + n) h h2
      (by push_cast; ring)).1
  have hmi : (∃ k : ℤ, n = k) ∨ I.lt 0 e :=
    Or.inl <| Exists.imp (fun k hk => (I.toInt?_eq _ _).1 hk) hi1
  obtain ⟨hme, hmp⟩ := al.mul_base e t n hmi hbi.self_of_nhds hb2.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (c + d * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hg1 : ¬e = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬P.pow (e) (n) = 0 := by exact al.ne_zero _ _ (by tauto)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => e * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (chain (f := fun v => c + d * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hbiw := al.ne_zero _ _ hbi.self_of_nhds
  have hp2 : P.pow (e * t) (m + n) = P.pow (e * t) m * P.pow (e * t) n := by
    have h := (PowerAlg.combo K al (1) (1) (0) (m + n) hb1.self_of_nhds hbi.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2]
  simp only [hmp]
  clear hb1 hb2 hb3 hbi hd1 hd2 h1 hp1 hp2
  have hsc0 := fc.hsq (c + d * P.pow t n)
  generalize I.fn Op1.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (c + d * P.pow t n) = ch1 at *
  generalize P.pow (e * t) (m + 1) = W1 at *
  generalize P.pow (e * t) (m + n) = W2 at *
  generalize P.pow (e * t) m = W3 at *
  generalize P.pow t n = W4 at *
  generalize P.pow e n = W5 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rule30_fractional_real : rule30.HoldsF .real :=
  rubi6112r28_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    OrdCalc.real S6.real_ord

theorem rule30_fractional_complex : rule30.HoldsF .complex :=
  rubi6112r28_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex OrdCalc.complex S6.complex_ord

/-- 6.1.12 #29: splitting into two integrals. -/
theorem rubi6112r29_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule31.conditions
      rule31.body rule31.result
      rule31.integrals := by
  intro env hcs t hF
  simp [rule31, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hb1 hb2 hb3 h1 h2
  have hx1 := fc.exp_sinh (c + d * P.pow t n) (c + d * P.pow t n) (by ring)
  have hx2 := fc.exp_neg_sinh (-c + (-(d * P.pow t n))) (c + d * P.pow t n) (by ring)
  have hsc0 := fc.hsq (c + d * P.pow t n)
  generalize I.fn Op1.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (c + d * P.pow t n) = ch1 at *
  have hex2 := fc.exp_ne (-c + (-(d * P.pow t n)))
  generalize I.exp (-c + (-(d * P.pow t n))) = ex1 at *
  have hex3 := fc.exp_ne (c + d * P.pow t n)
  generalize I.exp (c + d * P.pow t n) = ex2 at *
  generalize P.pow (e * t) m = W1 at *
  generalize P.pow t n = W2 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  field_simp
  grind

theorem rule31_fractional_real : rule31.HoldsF .real :=
  rubi6112r29_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule31_fractional_complex : rule31.HoldsF .complex :=
  rubi6112r29_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

/-- 6.1.12 #30: splitting into two integrals. -/
theorem rubi6112r30_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule32.conditions
      rule32.body rule32.result
      rule32.integrals := by
  intro env hcs t hF
  simp [rule32, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hb1 hb2 hb3 h1 h2
  have hx1 := fc.exp_sinh (c + d * P.pow t n) (c + d * P.pow t n) (by ring)
  have hx2 := fc.exp_neg_sinh (-c + (-(d * P.pow t n))) (c + d * P.pow t n) (by ring)
  have hsc0 := fc.hsq (c + d * P.pow t n)
  generalize I.fn Op1.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (c + d * P.pow t n) = ch1 at *
  have hex2 := fc.exp_ne (-c + (-(d * P.pow t n)))
  generalize I.exp (-c + (-(d * P.pow t n))) = ex1 at *
  have hex3 := fc.exp_ne (c + d * P.pow t n)
  generalize I.exp (c + d * P.pow t n) = ex2 at *
  generalize P.pow (e * t) m = W1 at *
  generalize P.pow t n = W2 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  field_simp
  grind

theorem rule32_fractional_real : rule32.HoldsF .real :=
  rubi6112r30_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule32_fractional_complex : rule32.HoldsF .complex :=
  rubi6112r30_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

/-- 6.1.12 #41: raising `p` by 2. -/
theorem rubi6112r41Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule45_nondegenerate.conditions
      rule45_nondegenerate.body rule45_nondegenerate.result
      rule45_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule45_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨he1, hl1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sinh (a + b * P.pow x n)) (p + 2) :=
    hb4.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sinh (a + b * P.pow x n)) (p + 1) :=
    hb4.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (a + b * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hg1 : ¬b ^ 2 = 0 := by grind
  have hg2 : ¬n ^ 2 = 0 := by grind
  have hg3 : ¬p + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (chain (f := fun v => a + b * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sinh (a + b * P.pow v n))
    hd2.self_of_nhds (chain (f := fun v => a + b * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_add ((((K.hasDerivAt_comp'
    (f := fun v => I.fn Op1.sinh (a + b * P.pow v n)) hd1.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).const_mul _).mul_const _).fun_neg)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.sinh (a + b * P.pow t n)) (p + 1) = P.pow
    (I.fn Op1.sinh (a + b * P.pow t n)) p * (I.fn Op1.sinh (a + b * P.pow t n)) ^ 1 :=
    K.pow_shift hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.fn Op1.sinh (a + b * P.pow t n)) (p + 2) = P.pow
    (I.fn Op1.sinh (a + b * P.pow t n)) p * (I.fn Op1.sinh (a + b * P.pow t n)) ^ 2 :=
    K.pow_shift hb40 _ _ 2 (by push_cast; ring)
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t m = (P.pow t n) ^ 2 * (t)⁻¹ := by
    have h := (PowerAlg.combo K al (2) (0) (-1) m hb2.self_of_nhds hb2.self_of_nhds
      (by push_cast; linear_combination (1) * he1)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (I.fn Op1.sinh (a + b * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (I.fn Op1.sinh (a + b * P.pow t n)) (p + 2) = W2 at *
  generalize P.pow (I.fn Op1.sinh (a + b * P.pow t n)) p = W3 at *
  have hsc3 := fc.hsq (a + b * P.pow t n)
  generalize I.fn Op1.sinh (a + b * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (a + b * P.pow t n) = ch1 at *
  generalize P.pow t n = W4 at *
  generalize P.pow t m = W5 at *
  generalize hw1 : p + 1 = w1 at *
  generalize hw2 : p + 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rule45_nondegenerate_fractional_real : rule45_nondegenerate.HoldsF .real :=
  rubi6112r41Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    S6.real_ord

theorem rule45_nondegenerate_fractional_complex : rule45_nondegenerate.HoldsF .complex :=
  rubi6112r41Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex S6.complex_ord

/-- 6.1.12 #42: raising `p` by 2. -/
theorem rubi6112r42Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule46_nondegenerate.conditions
      rule46_nondegenerate.body rule46_nondegenerate.result
      rule46_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule46_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨he1, hl1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cosh (a + b * P.pow x n)) (p + 2) :=
    hb4.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cosh (a + b * P.pow x n)) (p + 1) :=
    hb4.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (a + b * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hg1 : ¬b ^ 2 = 0 := by grind
  have hg2 : ¬n ^ 2 = 0 := by grind
  have hg3 : ¬p + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (chain (f := fun v => a + b * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp' (f := fun v => I.fn Op1.cosh (a + b * P.pow v n))
    hd2.self_of_nhds (chain (f := fun v => a + b * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_neg).fun_add (((K.hasDerivAt_comp'
    (f := fun v => I.fn Op1.cosh (a + b * P.pow v n)) hd1.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).const_mul _).mul_const _)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.cosh (a + b * P.pow t n)) (p + 1) = P.pow
    (I.fn Op1.cosh (a + b * P.pow t n)) p * (I.fn Op1.cosh (a + b * P.pow t n)) ^ 1 :=
    K.pow_shift hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.fn Op1.cosh (a + b * P.pow t n)) (p + 2) = P.pow
    (I.fn Op1.cosh (a + b * P.pow t n)) p * (I.fn Op1.cosh (a + b * P.pow t n)) ^ 2 :=
    K.pow_shift hb40 _ _ 2 (by push_cast; ring)
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t m = (P.pow t n) ^ 2 * (t)⁻¹ := by
    have h := (PowerAlg.combo K al (2) (0) (-1) m hb2.self_of_nhds hb2.self_of_nhds
      (by push_cast; linear_combination (1) * he1)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (I.fn Op1.cosh (a + b * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (I.fn Op1.cosh (a + b * P.pow t n)) (p + 2) = W2 at *
  generalize P.pow (I.fn Op1.cosh (a + b * P.pow t n)) p = W3 at *
  have hsc3 := fc.hsq (a + b * P.pow t n)
  generalize I.fn Op1.sinh (a + b * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (a + b * P.pow t n) = ch1 at *
  generalize P.pow t n = W4 at *
  generalize P.pow t m = W5 at *
  generalize hw1 : p + 1 = w1 at *
  generalize hw2 : p + 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rule46_nondegenerate_fractional_real : rule46_nondegenerate.HoldsF .real :=
  rubi6112r42Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    S6.real_ord

theorem rule46_nondegenerate_fractional_complex : rule46_nondegenerate.HoldsF .complex :=
  rubi6112r42Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex S6.complex_ord

/-- 6.1.12 #35: splitting into two integrals. -/
theorem rubi6112r35Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule37_nondegenerate.conditions
      rule37_nondegenerate.body rule37_nondegenerate.result
      rule37_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule37_nondegenerate, Toolkit.rubi6112r35,
    rule37, Toolkit.rubi6112r35, CondF, DefinedF, evalF,
    recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, hi2, hl1, ho1, ho2, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sinh (a + b * P.pow x n)) (p + (-2)) :=
    hb4.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n))) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-2) (0) (m + (-(2 * n))) h h2
      (by push_cast; ring)).1
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n)) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-2) (1) (m + (-(2 * n)) + 1) h h2
      (by push_cast; ring)).1
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-n) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) h h2
      (by push_cast; ring)).1
  have hd5 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sinh (a + b * P.pow x n)) (p + (-1)) :=
    hb4.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (a + b * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hg1 : ¬b ^ 2 = 0 := by grind
  have hg2 : ¬n ^ 2 = 0 := by grind
  have hg3 : ¬p ^ 2 = 0 := by grind
  have hg4 : ¬n = 0 := by grind
  have hg5 : ¬p = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp' (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_mul (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sinh (a + b * P.pow v n))
    hb4.self_of_nhds (chain (f := fun v => a + b * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_add ((((K.hasDerivAt_comp' (f := fun v => v)
    hd4.self_of_nhds (hasDerivAt_id' t)).fun_mul (chain (f := fun v => a + b * P.pow v n)
    (fc.cosh _) (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sinh (a + b * P.pow v n)) hd5.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _)).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.sinh (a + b * P.pow t n)) (p + (-1)) = P.pow
    (I.fn Op1.sinh (a + b * P.pow t n)) p / (I.fn Op1.sinh (a + b * P.pow t n)) ^ 1 := by
    rw [K.pow_shift hb40 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hp2 : P.pow (I.fn Op1.sinh (a + b * P.pow t n)) (p + (-2)) = P.pow
    (I.fn Op1.sinh (a + b * P.pow t n)) p / (I.fn Op1.sinh (a + b * P.pow t n)) ^ 2 := by
    rw [K.pow_shift hb40 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t (m + (-(2 * n)) + 1) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ * t := by
    have h := (PowerAlg.combo K al (1) (-2) (1) (m + (-(2 * n)) + 1) hb1.self_of_nhds
      hb2.self_of_nhds (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  have hp4 : P.pow t (m + (-(2 * n))) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ := by
    have h := (PowerAlg.combo K al (1) (-2) (0) (m + (-(2 * n))) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp5 : P.pow t (m + (-n) + 1) = P.pow t m * (P.pow t n)⁻¹ * t := by
    have h := (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  simp only [hp1, hp2, hp3, hp4, hp5]
  clear hb1 hb2 hb3 hb4 hd1 hd2 hd3 hd4 hd5 h1 h2 hp1 hp2 hp3 hp4 hp5
  generalize P.pow (I.fn Op1.sinh (a + b * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (I.fn Op1.sinh (a + b * P.pow t n)) (p + (-2)) = W2 at *
  generalize P.pow (I.fn Op1.sinh (a + b * P.pow t n)) p = W3 at *
  have hsc3 := fc.hsq (a + b * P.pow t n)
  generalize I.fn Op1.sinh (a + b * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (a + b * P.pow t n) = ch1 at *
  generalize P.pow t (m + (-(2 * n)) + 1) = W4 at *
  generalize P.pow t (m + (-(2 * n))) = W5 at *
  generalize P.pow t (m + (-n) + 1) = W6 at *
  generalize P.pow t m = W7 at *
  generalize P.pow t n = W8 at *
  field_simp
  grind

theorem rule37_nondegenerate_fractional_real : rule37_nondegenerate.HoldsF .real :=
  rubi6112r35Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    OrdCalc.real S6.real_ord

theorem rule37_nondegenerate_fractional_complex : rule37_nondegenerate.HoldsF .complex :=
  rubi6112r35Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex OrdCalc.complex S6.complex_ord

/-- 6.1.12 #36: splitting into two integrals. -/
theorem rubi6112r36Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule38_nondegenerate.conditions
      rule38_nondegenerate.body rule38_nondegenerate.result
      rule38_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule38_nondegenerate, Toolkit.rubi6112r36,
    rule38, Toolkit.rubi6112r36, CondF, DefinedF, evalF,
    recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, hi2, hl1, ho1, ho2, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cosh (a + b * P.pow x n)) (p + (-2)) :=
    hb4.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n))) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-2) (0) (m + (-(2 * n))) h h2
      (by push_cast; ring)).1
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n)) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-2) (1) (m + (-(2 * n)) + 1) h h2
      (by push_cast; ring)).1
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-n) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) h h2
      (by push_cast; ring)).1
  have hd5 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cosh (a + b * P.pow x n)) (p + (-1)) :=
    hb4.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (a + b * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hg1 : ¬b ^ 2 = 0 := by grind
  have hg2 : ¬n ^ 2 = 0 := by grind
  have hg3 : ¬p ^ 2 = 0 := by grind
  have hg4 : ¬n = 0 := by grind
  have hg5 : ¬p = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp' (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_mul (K.hasDerivAt_comp' (f := fun v => I.fn Op1.cosh (a + b * P.pow v n))
    hb4.self_of_nhds (chain (f := fun v => a + b * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_add ((((K.hasDerivAt_comp' (f := fun v => v)
    hd4.self_of_nhds (hasDerivAt_id' t)).fun_mul (chain (f := fun v => a + b * P.pow v n)
    (fc.sinh _) (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.cosh (a + b * P.pow v n)) hd5.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _)).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.cosh (a + b * P.pow t n)) (p + (-1)) = P.pow
    (I.fn Op1.cosh (a + b * P.pow t n)) p / (I.fn Op1.cosh (a + b * P.pow t n)) ^ 1 := by
    rw [K.pow_shift hb40 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hp2 : P.pow (I.fn Op1.cosh (a + b * P.pow t n)) (p + (-2)) = P.pow
    (I.fn Op1.cosh (a + b * P.pow t n)) p / (I.fn Op1.cosh (a + b * P.pow t n)) ^ 2 := by
    rw [K.pow_shift hb40 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t (m + (-(2 * n)) + 1) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ * t := by
    have h := (PowerAlg.combo K al (1) (-2) (1) (m + (-(2 * n)) + 1) hb1.self_of_nhds
      hb2.self_of_nhds (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  have hp4 : P.pow t (m + (-(2 * n))) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ := by
    have h := (PowerAlg.combo K al (1) (-2) (0) (m + (-(2 * n))) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp5 : P.pow t (m + (-n) + 1) = P.pow t m * (P.pow t n)⁻¹ * t := by
    have h := (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  simp only [hp1, hp2, hp3, hp4, hp5]
  clear hb1 hb2 hb3 hb4 hd1 hd2 hd3 hd4 hd5 h1 h2 hp1 hp2 hp3 hp4 hp5
  generalize P.pow (I.fn Op1.cosh (a + b * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (I.fn Op1.cosh (a + b * P.pow t n)) (p + (-2)) = W2 at *
  generalize P.pow (I.fn Op1.cosh (a + b * P.pow t n)) p = W3 at *
  have hsc3 := fc.hsq (a + b * P.pow t n)
  generalize I.fn Op1.sinh (a + b * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (a + b * P.pow t n) = ch1 at *
  generalize P.pow t (m + (-(2 * n)) + 1) = W4 at *
  generalize P.pow t (m + (-(2 * n))) = W5 at *
  generalize P.pow t (m + (-n) + 1) = W6 at *
  generalize P.pow t m = W7 at *
  generalize P.pow t n = W8 at *
  field_simp
  grind

theorem rule38_nondegenerate_fractional_real : rule38_nondegenerate.HoldsF .real :=
  rubi6112r36Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    OrdCalc.real S6.real_ord

theorem rule38_nondegenerate_fractional_complex : rule38_nondegenerate.HoldsF .complex :=
  rubi6112r36Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex OrdCalc.complex S6.complex_ord

/-- 6.1.12 #43: splitting into two integrals. -/
theorem rubi6112r43Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule47_nondegenerate.conditions
      rule47_nondegenerate.body rule47_nondegenerate.result
      rule47_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule47_nondegenerate, Toolkit.rubi6112r43,
    rule47, Toolkit.rubi6112r43, CondF, DefinedF, evalF,
    recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, hi2, hl1, hn1, ho1, ho2, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sinh (a + b * P.pow x n)) (p + 2) :=
    hb4.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n))) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-2) (0) (m + (-(2 * n))) h h2
      (by push_cast; ring)).1
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-n) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) h h2
      (by push_cast; ring)).1
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sinh (a + b * P.pow x n)) (p + 1) :=
    hb4.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd5 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n)) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-2) (1) (m + (-(2 * n)) + 1) h h2
      (by push_cast; ring)).1
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (a + b * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hg1 : ¬n = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  have hg4 : ¬n ^ 2 = 0 := by grind
  have hg5 : ¬p + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp' (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (chain (f := fun v => a + b * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sinh (a + b * P.pow v n))
    hd4.self_of_nhds (chain (f := fun v => a + b * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_add ((((K.hasDerivAt_comp' (f := fun v => v)
    hd5.self_of_nhds (hasDerivAt_id' t)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sinh (a + b * P.pow v n)) hd1.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _)).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.sinh (a + b * P.pow t n)) (p + 1) = P.pow
    (I.fn Op1.sinh (a + b * P.pow t n)) p * (I.fn Op1.sinh (a + b * P.pow t n)) ^ 1 :=
    K.pow_shift hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.fn Op1.sinh (a + b * P.pow t n)) (p + 2) = P.pow
    (I.fn Op1.sinh (a + b * P.pow t n)) p * (I.fn Op1.sinh (a + b * P.pow t n)) ^ 2 :=
    K.pow_shift hb40 _ _ 2 (by push_cast; ring)
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t (m + (-(2 * n)) + 1) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ * t := by
    have h := (PowerAlg.combo K al (1) (-2) (1) (m + (-(2 * n)) + 1) hb1.self_of_nhds
      hb2.self_of_nhds (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  have hp4 : P.pow t (m + (-(2 * n))) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ := by
    have h := (PowerAlg.combo K al (1) (-2) (0) (m + (-(2 * n))) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp5 : P.pow t (m + (-n) + 1) = P.pow t m * (P.pow t n)⁻¹ * t := by
    have h := (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  simp only [hp1, hp2, hp3, hp4, hp5]
  clear hb1 hb2 hb3 hb4 hd1 hd2 hd3 hd4 hd5 h1 h2 hp1 hp2 hp3 hp4 hp5
  generalize P.pow (I.fn Op1.sinh (a + b * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (I.fn Op1.sinh (a + b * P.pow t n)) (p + 2) = W2 at *
  generalize P.pow (I.fn Op1.sinh (a + b * P.pow t n)) p = W3 at *
  have hsc3 := fc.hsq (a + b * P.pow t n)
  generalize I.fn Op1.sinh (a + b * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (a + b * P.pow t n) = ch1 at *
  generalize P.pow t (m + (-(2 * n)) + 1) = W4 at *
  generalize P.pow t (m + (-(2 * n))) = W5 at *
  generalize P.pow t (m + (-n) + 1) = W6 at *
  generalize P.pow t m = W7 at *
  generalize P.pow t n = W8 at *
  generalize hw1 : p + 1 = w1 at *
  generalize hw2 : p + 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rule47_nondegenerate_fractional_real : rule47_nondegenerate.HoldsF .real :=
  rubi6112r43Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    OrdCalc.real S6.real_ord

theorem rule47_nondegenerate_fractional_complex : rule47_nondegenerate.HoldsF .complex :=
  rubi6112r43Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex OrdCalc.complex S6.complex_ord

/-- 6.1.12 #44: splitting into two integrals. -/
theorem rubi6112r44Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule48_nondegenerate.conditions
      rule48_nondegenerate.body rule48_nondegenerate.result
      rule48_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule48_nondegenerate, Toolkit.rubi6112r44,
    rule48, Toolkit.rubi6112r44, CondF, DefinedF, evalF,
    recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, hi2, hl1, hn1, ho1, ho2, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cosh (a + b * P.pow x n)) (p + 2) :=
    hb4.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n))) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-2) (0) (m + (-(2 * n))) h h2
      (by push_cast; ring)).1
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-n) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) h h2
      (by push_cast; ring)).1
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cosh (a + b * P.pow x n)) (p + 1) :=
    hb4.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd5 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n)) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-2) (1) (m + (-(2 * n)) + 1) h h2
      (by push_cast; ring)).1
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (a + b * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hg1 : ¬n = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  have hg4 : ¬n ^ 2 = 0 := by grind
  have hg5 : ¬p + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((((K.hasDerivAt_comp' (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (chain (f := fun v => a + b * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp' (f := fun v => I.fn Op1.cosh (a + b * P.pow v n))
    hd4.self_of_nhds (chain (f := fun v => a + b * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_neg).fun_add ((((K.hasDerivAt_comp' (f := fun v => v)
    hd5.self_of_nhds (hasDerivAt_id' t)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.cosh (a + b * P.pow v n)) hd1.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _)).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.cosh (a + b * P.pow t n)) (p + 1) = P.pow
    (I.fn Op1.cosh (a + b * P.pow t n)) p * (I.fn Op1.cosh (a + b * P.pow t n)) ^ 1 :=
    K.pow_shift hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.fn Op1.cosh (a + b * P.pow t n)) (p + 2) = P.pow
    (I.fn Op1.cosh (a + b * P.pow t n)) p * (I.fn Op1.cosh (a + b * P.pow t n)) ^ 2 :=
    K.pow_shift hb40 _ _ 2 (by push_cast; ring)
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t (m + (-(2 * n)) + 1) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ * t := by
    have h := (PowerAlg.combo K al (1) (-2) (1) (m + (-(2 * n)) + 1) hb1.self_of_nhds
      hb2.self_of_nhds (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  have hp4 : P.pow t (m + (-(2 * n))) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ := by
    have h := (PowerAlg.combo K al (1) (-2) (0) (m + (-(2 * n))) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp5 : P.pow t (m + (-n) + 1) = P.pow t m * (P.pow t n)⁻¹ * t := by
    have h := (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  simp only [hp1, hp2, hp3, hp4, hp5]
  clear hb1 hb2 hb3 hb4 hd1 hd2 hd3 hd4 hd5 h1 h2 hp1 hp2 hp3 hp4 hp5
  generalize P.pow (I.fn Op1.cosh (a + b * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (I.fn Op1.cosh (a + b * P.pow t n)) (p + 2) = W2 at *
  generalize P.pow (I.fn Op1.cosh (a + b * P.pow t n)) p = W3 at *
  have hsc3 := fc.hsq (a + b * P.pow t n)
  generalize I.fn Op1.sinh (a + b * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (a + b * P.pow t n) = ch1 at *
  generalize P.pow t (m + (-(2 * n)) + 1) = W4 at *
  generalize P.pow t (m + (-(2 * n))) = W5 at *
  generalize P.pow t (m + (-n) + 1) = W6 at *
  generalize P.pow t m = W7 at *
  generalize P.pow t n = W8 at *
  generalize hw1 : p + 1 = w1 at *
  generalize hw2 : p + 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rule48_nondegenerate_fractional_real : rule48_nondegenerate.HoldsF .real :=
  rubi6112r44Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    OrdCalc.real S6.real_ord

theorem rule48_nondegenerate_fractional_complex : rule48_nondegenerate.HoldsF .complex :=
  rubi6112r44Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex OrdCalc.complex S6.complex_ord

/-- 6.1.12 #37: splitting into two integrals. -/
theorem rubi_6_1_12_r37_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0)
    (hG : ∀ m n : 𝕜, (∃ k, I.toInt? m = some k) → (∃ k, I.toInt? n = some k) → I.lt 0 (2 * n) →
      I.lt (2 * n) (1 + -m) → m + 1 ≠ 0) :
    AntiderivRecHoldsF I P "x" rule39.conditions
      rule39.body rule39.result
      rule39.integrals := by
  intro env hcs t hF
  simp [rule39, Toolkit.rubi6112r37, CondF, DefinedF, evalF,
    recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, hi2, hl1, ho1, ho2, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 2 * n) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (2) (0) (m + 2 * n) h h2
      (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sinh (a + b * P.pow x n)) (p + (-2)) :=
    hb4.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + n + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (1) (1) (m + n + 1) h h2
      (by push_cast; ring)).1
  have hd5 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sinh (a + b * P.pow x n)) (p + (-1)) :=
    hb4.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (a + b * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hg1 : ¬m + 1 = 0 := by exact hG _ _ hi1 hi2 ho1 ho2
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sinh (a + b * P.pow v n)) hb4.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_add ((((((K.hasDerivAt_comp' (f := fun v => v)
    hd4.self_of_nhds (hasDerivAt_id' t)).const_mul _).fun_mul
    (chain (f := fun v => a + b * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sinh (a + b * P.pow v n))
    hd5.self_of_nhds (chain (f := fun v => a + b * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_neg)).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.sinh (a + b * P.pow t n)) (p + (-1)) = P.pow
    (I.fn Op1.sinh (a + b * P.pow t n)) p / (I.fn Op1.sinh (a + b * P.pow t n)) ^ 1 := by
    rw [K.pow_shift hb40 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hp2 : P.pow (I.fn Op1.sinh (a + b * P.pow t n)) (p + (-2)) = P.pow
    (I.fn Op1.sinh (a + b * P.pow t n)) p / (I.fn Op1.sinh (a + b * P.pow t n)) ^ 2 := by
    rw [K.pow_shift hb40 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t (m + n + 1) = P.pow t m * P.pow t n * t := by
    have h := (PowerAlg.combo K al (1) (1) (1) (m + n + 1) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, pow_one]
  have hp4 : P.pow t (m + 2 * n) = P.pow t m * (P.pow t n) ^ 2 := by
    have h := (PowerAlg.combo K al (1) (2) (0) (m + 2 * n) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp5 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4, hp5]
  clear hb1 hb2 hb3 hb4 hd1 hd2 hd3 hd4 hd5 h1 h2 hp1 hp2 hp3 hp4 hp5
  generalize P.pow (I.fn Op1.sinh (a + b * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (I.fn Op1.sinh (a + b * P.pow t n)) (p + (-2)) = W2 at *
  generalize P.pow (I.fn Op1.sinh (a + b * P.pow t n)) p = W3 at *
  have hsc3 := fc.hsq (a + b * P.pow t n)
  generalize I.fn Op1.sinh (a + b * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (a + b * P.pow t n) = ch1 at *
  generalize P.pow t (m + n + 1) = W4 at *
  generalize P.pow t (m + 2 * n) = W5 at *
  generalize P.pow t (m + 1) = W6 at *
  generalize P.pow t m = W7 at *
  generalize P.pow t n = W8 at *
  generalize hw1 : m + n + 1 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rule39_fractional_real : rule39.HoldsF .real :=
  rubi_6_1_12_r37_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    OrdCalc.real S6.real_ord gap_real

theorem rule39_fractional_complex : rule39.HoldsF .complex :=
  rubi_6_1_12_r37_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex OrdCalc.complex S6.complex_ord gap_complex

/-- 6.1.12 #38: splitting into two integrals. -/
theorem rubi_6_1_12_r38_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0)
    (hG : ∀ m n : 𝕜, (∃ k, I.toInt? m = some k) → (∃ k, I.toInt? n = some k) → I.lt 0 (2 * n) →
      I.lt (2 * n) (1 + -m) → m + 1 ≠ 0) :
    AntiderivRecHoldsF I P "x" rule40.conditions
      rule40.body rule40.result
      rule40.integrals := by
  intro env hcs t hF
  simp [rule40, Toolkit.rubi6112r38, CondF, DefinedF, evalF,
    recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, hi2, hl1, ho1, ho2, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 2 * n) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (2) (0) (m + 2 * n) h h2
      (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cosh (a + b * P.pow x n)) (p + (-2)) :=
    hb4.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + n + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (1) (1) (m + n + 1) h h2
      (by push_cast; ring)).1
  have hd5 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.cosh (a + b * P.pow x n)) (p + (-1)) :=
    hb4.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (a + b * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hg1 : ¬m + 1 = 0 := by exact hG _ _ hi1 hi2 ho1 ho2
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.cosh (a + b * P.pow v n)) hb4.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_add ((((((K.hasDerivAt_comp' (f := fun v => v)
    hd4.self_of_nhds (hasDerivAt_id' t)).const_mul _).fun_mul
    (chain (f := fun v => a + b * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp' (f := fun v => I.fn Op1.cosh (a + b * P.pow v n))
    hd5.self_of_nhds (chain (f := fun v => a + b * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_neg)).fun_add (h1.const_mul _)).fun_add
    ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.cosh (a + b * P.pow t n)) (p + (-1)) = P.pow
    (I.fn Op1.cosh (a + b * P.pow t n)) p / (I.fn Op1.cosh (a + b * P.pow t n)) ^ 1 := by
    rw [K.pow_shift hb40 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hp2 : P.pow (I.fn Op1.cosh (a + b * P.pow t n)) (p + (-2)) = P.pow
    (I.fn Op1.cosh (a + b * P.pow t n)) p / (I.fn Op1.cosh (a + b * P.pow t n)) ^ 2 := by
    rw [K.pow_shift hb40 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t (m + n + 1) = P.pow t m * P.pow t n * t := by
    have h := (PowerAlg.combo K al (1) (1) (1) (m + n + 1) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, pow_one]
  have hp4 : P.pow t (m + 2 * n) = P.pow t m * (P.pow t n) ^ 2 := by
    have h := (PowerAlg.combo K al (1) (2) (0) (m + 2 * n) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp5 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4, hp5]
  clear hb1 hb2 hb3 hb4 hd1 hd2 hd3 hd4 hd5 h1 h2 hp1 hp2 hp3 hp4 hp5
  generalize P.pow (I.fn Op1.cosh (a + b * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (I.fn Op1.cosh (a + b * P.pow t n)) (p + (-2)) = W2 at *
  generalize P.pow (I.fn Op1.cosh (a + b * P.pow t n)) p = W3 at *
  have hsc3 := fc.hsq (a + b * P.pow t n)
  generalize I.fn Op1.sinh (a + b * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (a + b * P.pow t n) = ch1 at *
  generalize P.pow t (m + n + 1) = W4 at *
  generalize P.pow t (m + 2 * n) = W5 at *
  generalize P.pow t (m + 1) = W6 at *
  generalize P.pow t m = W7 at *
  generalize P.pow t n = W8 at *
  generalize hw1 : m + n + 1 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rule40_fractional_real : rule40.HoldsF .real :=
  rubi_6_1_12_r38_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    OrdCalc.real S6.real_ord gap_real

theorem rule40_fractional_complex : rule40.HoldsF .complex :=
  rubi_6_1_12_r38_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex OrdCalc.complex S6.complex_ord gap_complex

end

end OSR.Rubi.S6_1_12
