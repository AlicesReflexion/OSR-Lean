module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.HyperbolicRepairSolve
public import OSR.Handoff.Lp47AlgebraWeighted
public import OSR.Handoff.NextInvSupport
public import OSR.Handoff.Trig4Support
public import OSR.Handoff.TrinomialSupport
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C6.S6_1_12.Lemmas
public import OSR.Rubi.C6.S6_1_12.Stated
public import OSR.Rule
public import OSR.Toolkit.HyperbolicNonzeroB
public import OSR.Toolkit.IntegrationRec122
public import OSR.Toolkit.LocalSimp.BoundsHyperbolic
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Statements.IntegrationBounds
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 6.1.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S6_1_12

section
open Calculus

def rule75 : CRule := { Toolkit.rubi6112r67 with
  conditions := [(.gt (Toolkit.Statements.Helpers.integrationBounds_v "n") (Toolkit.Statements.Helpers.integrationBounds_z 0)), (.gt (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_z 1)) (Toolkit.Statements.Helpers.integrationBounds_v "n")), (.ne (Toolkit.Statements.Helpers.integrationBounds_v "p") (Toolkit.Statements.Helpers.integrationBounds_z (-1)))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.boundsHyperbolic_readZero _root_.OSR.Toolkit.boundsHyperbolic_readTwo _root_.OSR.Toolkit.readThree _root_.OSR.Toolkit.boundsHyperbolic_readOne _root_.OSR.Toolkit.readMinusThree _root_.OSR.Toolkit.boundsHyperbolic_readMinusOne
open OSR OSR.Calculus Filter Topology

/-- counterexample: at b = 0 the conditions hold and the integrand is defined near a positive x, but the result contains a negative power of zero (Lean theorem OSR.BoundsHyperbolic.r67_counterexample_real). -/
theorem rule75_counterexample_real : ¬ rule75.Holds .real := by
  apply badOutput rule75 rfl (sample 2)
  · intro i hi
    simp only [rule75, Toolkit.rubi6112r67, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl
    all_goals rfl
  · norm_num [rule75, Toolkit.rubi6112r67, Cond.Holds, Defined, eval, Interp.real, sample]
  · apply Eventually.of_forall
    intro w
    norm_num [rule75, Toolkit.rubi6112r67, Defined, eval, Interp.real, sample,
      sinh_one_ne, (Real.cosh_pos (1:ℝ)).ne']
  · intro Φ
    norm_num [rule75, Toolkit.rubi6112r67, Defined, eval, Interp.real, recEnv, sample]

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

theorem r67_nonzeroB_real : (Toolkit.withNonzeroB rule75).Holds .real := by
  repair 2 rule75 Real.sinh Real.cosh Real.hasDerivAt_sinh Real.hasDerivAt_cosh (1:ℝ)
    [rule75, Toolkit.rubi6112r67]

end

section
open OSR OSR.Calculus

def rule75_nondegenerate : CRule :=
  { rule75 with
    id := "integration.rubi_6_1_12_r67_nondegenerate"
    conditions := rule75.conditions ++ [.ne (.var "b") (.int 0)] }

theorem rule75_nondegenerate_real : rule75_nondegenerate.Holds .real := by
  intro env guards
  apply r67_nonzeroB_real env
  intro c hc
  apply guards c
  change c ∈ _ ++ [Cond.ne (.var "b") (.int 0)]
  apply List.mem_append.mpr
  rcases List.mem_cons.mp hc with heq | hmem
  · exact Or.inr (List.mem_singleton.mpr heq)
  · exact Or.inl hmem

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at n = 1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi6112r65_counterexample_real and rubi6112r65_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule73_counterexample_real : ¬ rule73.Holds .real := by
  show ¬ AntiderivHoldsUnder Interp.real "x" rule73.conditions rule73.body rule73.result
  refine not_antiderivHoldsUnder (fun s => if s = "n" ∨ s = "p" then 1 else 0) (1 : ℝ) (by simp [rule73, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec122_iv0, Toolkit.integrationRec122_iv1, Toolkit.integrationRec122_iv2, Toolkit.integrationRec122_iv3, Toolkit.integrationRec122_iv4, Toolkit.integrationRec122_ivm1, Toolkit.integrationRec122_ivm2, Toolkit.integrationRec122_ivm3, Toolkit.integrationRec122_ivm4, Toolkit.integrationRec122_ivm5, Toolkit.integrationRec122_ivm6, Toolkit.integrationRec122_ivm7, Toolkit.integrationRec122_ivm8, Toolkit.integrationRec122_ivm9, Toolkit.integrationRec122_ivm10, Toolkit.integrationRec122_ivm11, Toolkit.integrationRec122_ivm12, Toolkit.integrationRec122_ivnat, Toolkit.integrationRec122_ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec122_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec122_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (Eventually.of_forall fun w => by simp [rule73, Defined, eval, Interp.real, Toolkit.integrationRec122_iv0, Toolkit.integrationRec122_iv1, Toolkit.integrationRec122_iv2, Toolkit.integrationRec122_iv3, Toolkit.integrationRec122_iv4, Toolkit.integrationRec122_ivm1, Toolkit.integrationRec122_ivm2, Toolkit.integrationRec122_ivm3, Toolkit.integrationRec122_ivm4, Toolkit.integrationRec122_ivm5, Toolkit.integrationRec122_ivm6, Toolkit.integrationRec122_ivm7, Toolkit.integrationRec122_ivm8, Toolkit.integrationRec122_ivm9, Toolkit.integrationRec122_ivm10, Toolkit.integrationRec122_ivm11, Toolkit.integrationRec122_ivm12, Toolkit.integrationRec122_ivnat, Toolkit.integrationRec122_ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec122_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec122_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) ?_
  intro h
  simp [rule73, Defined, eval, Interp.real, Toolkit.integrationRec122_iv0, Toolkit.integrationRec122_iv1, Toolkit.integrationRec122_iv2, Toolkit.integrationRec122_iv3, Toolkit.integrationRec122_iv4, Toolkit.integrationRec122_ivm1, Toolkit.integrationRec122_ivm2, Toolkit.integrationRec122_ivm3, Toolkit.integrationRec122_ivm4, Toolkit.integrationRec122_ivm5, Toolkit.integrationRec122_ivm6, Toolkit.integrationRec122_ivm7, Toolkit.integrationRec122_ivm8, Toolkit.integrationRec122_ivm9, Toolkit.integrationRec122_ivm10, Toolkit.integrationRec122_ivm11, Toolkit.integrationRec122_ivm12, Toolkit.integrationRec122_ivnat, Toolkit.integrationRec122_ivneg] at h <;> norm_num at h

/-- counterexample: at n = 1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi6112r65_counterexample_real and rubi6112r65_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule73_counterexample_complex : ¬ rule73.Holds .complex := by
  show ¬ AntiderivHoldsUnder Interp.complex "x" rule73.conditions rule73.body rule73.result
  refine not_antiderivHoldsUnder (fun s => if s = "n" ∨ s = "p" then 1 else 0) (1 : ℂ) (by simp [rule73, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec122_iv0, Toolkit.integrationRec122_iv1, Toolkit.integrationRec122_iv2, Toolkit.integrationRec122_iv3, Toolkit.integrationRec122_iv4, Toolkit.integrationRec122_ivm1, Toolkit.integrationRec122_ivm2, Toolkit.integrationRec122_ivm3, Toolkit.integrationRec122_ivm4, Toolkit.integrationRec122_ivm5, Toolkit.integrationRec122_ivm6, Toolkit.integrationRec122_ivm7, Toolkit.integrationRec122_ivm8, Toolkit.integrationRec122_ivm9, Toolkit.integrationRec122_ivm10, Toolkit.integrationRec122_ivm11, Toolkit.integrationRec122_ivm12, Toolkit.integrationRec122_ivnat, Toolkit.integrationRec122_ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec122_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec122_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (Eventually.of_forall fun w => by simp [rule73, Defined, eval, Interp.complex, Toolkit.integrationRec122_iv0, Toolkit.integrationRec122_iv1, Toolkit.integrationRec122_iv2, Toolkit.integrationRec122_iv3, Toolkit.integrationRec122_iv4, Toolkit.integrationRec122_ivm1, Toolkit.integrationRec122_ivm2, Toolkit.integrationRec122_ivm3, Toolkit.integrationRec122_ivm4, Toolkit.integrationRec122_ivm5, Toolkit.integrationRec122_ivm6, Toolkit.integrationRec122_ivm7, Toolkit.integrationRec122_ivm8, Toolkit.integrationRec122_ivm9, Toolkit.integrationRec122_ivm10, Toolkit.integrationRec122_ivm11, Toolkit.integrationRec122_ivm12, Toolkit.integrationRec122_ivnat, Toolkit.integrationRec122_ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec122_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec122_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) ?_
  intro h
  simp [rule73, Defined, eval, Interp.complex, Toolkit.integrationRec122_iv0, Toolkit.integrationRec122_iv1, Toolkit.integrationRec122_iv2, Toolkit.integrationRec122_iv3, Toolkit.integrationRec122_iv4, Toolkit.integrationRec122_ivm1, Toolkit.integrationRec122_ivm2, Toolkit.integrationRec122_ivm3, Toolkit.integrationRec122_ivm4, Toolkit.integrationRec122_ivm5, Toolkit.integrationRec122_ivm6, Toolkit.integrationRec122_ivm7, Toolkit.integrationRec122_ivm8, Toolkit.integrationRec122_ivm9, Toolkit.integrationRec122_ivm10, Toolkit.integrationRec122_ivm11, Toolkit.integrationRec122_ivm12, Toolkit.integrationRec122_ivnat, Toolkit.integrationRec122_ivneg] at h <;> norm_num at h

/-- counterexample: at n = 1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi6112r66_counterexample_real and rubi6112r66_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule74_counterexample_real : ¬ rule74.Holds .real := by
  show ¬ AntiderivHoldsUnder Interp.real "x" rule74.conditions rule74.body rule74.result
  refine not_antiderivHoldsUnder (fun s => if s = "n" ∨ s = "p" then 1 else 0) (1 : ℝ) (by simp [rule74, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec122_iv0, Toolkit.integrationRec122_iv1, Toolkit.integrationRec122_iv2, Toolkit.integrationRec122_iv3, Toolkit.integrationRec122_iv4, Toolkit.integrationRec122_ivm1, Toolkit.integrationRec122_ivm2, Toolkit.integrationRec122_ivm3, Toolkit.integrationRec122_ivm4, Toolkit.integrationRec122_ivm5, Toolkit.integrationRec122_ivm6, Toolkit.integrationRec122_ivm7, Toolkit.integrationRec122_ivm8, Toolkit.integrationRec122_ivm9, Toolkit.integrationRec122_ivm10, Toolkit.integrationRec122_ivm11, Toolkit.integrationRec122_ivm12, Toolkit.integrationRec122_ivnat, Toolkit.integrationRec122_ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec122_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec122_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (Eventually.of_forall fun w => by simp [rule74, Defined, eval, Interp.real, Toolkit.integrationRec122_iv0, Toolkit.integrationRec122_iv1, Toolkit.integrationRec122_iv2, Toolkit.integrationRec122_iv3, Toolkit.integrationRec122_iv4, Toolkit.integrationRec122_ivm1, Toolkit.integrationRec122_ivm2, Toolkit.integrationRec122_ivm3, Toolkit.integrationRec122_ivm4, Toolkit.integrationRec122_ivm5, Toolkit.integrationRec122_ivm6, Toolkit.integrationRec122_ivm7, Toolkit.integrationRec122_ivm8, Toolkit.integrationRec122_ivm9, Toolkit.integrationRec122_ivm10, Toolkit.integrationRec122_ivm11, Toolkit.integrationRec122_ivm12, Toolkit.integrationRec122_ivnat, Toolkit.integrationRec122_ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec122_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec122_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) ?_
  intro h
  simp [rule74, Defined, eval, Interp.real, Toolkit.integrationRec122_iv0, Toolkit.integrationRec122_iv1, Toolkit.integrationRec122_iv2, Toolkit.integrationRec122_iv3, Toolkit.integrationRec122_iv4, Toolkit.integrationRec122_ivm1, Toolkit.integrationRec122_ivm2, Toolkit.integrationRec122_ivm3, Toolkit.integrationRec122_ivm4, Toolkit.integrationRec122_ivm5, Toolkit.integrationRec122_ivm6, Toolkit.integrationRec122_ivm7, Toolkit.integrationRec122_ivm8, Toolkit.integrationRec122_ivm9, Toolkit.integrationRec122_ivm10, Toolkit.integrationRec122_ivm11, Toolkit.integrationRec122_ivm12, Toolkit.integrationRec122_ivnat, Toolkit.integrationRec122_ivneg] at h <;> norm_num at h

/-- counterexample: at n = 1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi6112r66_counterexample_real and rubi6112r66_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule74_counterexample_complex : ¬ rule74.Holds .complex := by
  show ¬ AntiderivHoldsUnder Interp.complex "x" rule74.conditions rule74.body rule74.result
  refine not_antiderivHoldsUnder (fun s => if s = "n" ∨ s = "p" then 1 else 0) (1 : ℂ) (by simp [rule74, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec122_iv0, Toolkit.integrationRec122_iv1, Toolkit.integrationRec122_iv2, Toolkit.integrationRec122_iv3, Toolkit.integrationRec122_iv4, Toolkit.integrationRec122_ivm1, Toolkit.integrationRec122_ivm2, Toolkit.integrationRec122_ivm3, Toolkit.integrationRec122_ivm4, Toolkit.integrationRec122_ivm5, Toolkit.integrationRec122_ivm6, Toolkit.integrationRec122_ivm7, Toolkit.integrationRec122_ivm8, Toolkit.integrationRec122_ivm9, Toolkit.integrationRec122_ivm10, Toolkit.integrationRec122_ivm11, Toolkit.integrationRec122_ivm12, Toolkit.integrationRec122_ivnat, Toolkit.integrationRec122_ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec122_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec122_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (Eventually.of_forall fun w => by simp [rule74, Defined, eval, Interp.complex, Toolkit.integrationRec122_iv0, Toolkit.integrationRec122_iv1, Toolkit.integrationRec122_iv2, Toolkit.integrationRec122_iv3, Toolkit.integrationRec122_iv4, Toolkit.integrationRec122_ivm1, Toolkit.integrationRec122_ivm2, Toolkit.integrationRec122_ivm3, Toolkit.integrationRec122_ivm4, Toolkit.integrationRec122_ivm5, Toolkit.integrationRec122_ivm6, Toolkit.integrationRec122_ivm7, Toolkit.integrationRec122_ivm8, Toolkit.integrationRec122_ivm9, Toolkit.integrationRec122_ivm10, Toolkit.integrationRec122_ivm11, Toolkit.integrationRec122_ivm12, Toolkit.integrationRec122_ivnat, Toolkit.integrationRec122_ivneg] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact Toolkit.integrationRec122_iv2, by norm_num⟩) | (norm_num <;> first | exact ⟨_, Toolkit.integrationRec122_ivm6⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact Toolkit.integrationRec122_iv2) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) ?_
  intro h
  simp [rule74, Defined, eval, Interp.complex, Toolkit.integrationRec122_iv0, Toolkit.integrationRec122_iv1, Toolkit.integrationRec122_iv2, Toolkit.integrationRec122_iv3, Toolkit.integrationRec122_iv4, Toolkit.integrationRec122_ivm1, Toolkit.integrationRec122_ivm2, Toolkit.integrationRec122_ivm3, Toolkit.integrationRec122_ivm4, Toolkit.integrationRec122_ivm5, Toolkit.integrationRec122_ivm6, Toolkit.integrationRec122_ivm7, Toolkit.integrationRec122_ivm8, Toolkit.integrationRec122_ivm9, Toolkit.integrationRec122_ivm10, Toolkit.integrationRec122_ivm11, Toolkit.integrationRec122_ivm12, Toolkit.integrationRec122_ivnat, Toolkit.integrationRec122_ivneg] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule63_real : rule63.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule63.conditions rule63.body rule63.result rule63.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule63, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule63, Defined, eval, Interp.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule63, Defined, eval, recEnv, Interp.real, i2, im1]
  · simp only [rule63, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rule63, eval, recEnv, Interp.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Real.sinh_eq, Real.cosh_eq]
    first | ring_nf | (trace_state; sorry)

theorem rule63_complex : rule63.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule63.conditions rule63.body rule63.result rule63.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule63, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule63, Defined, eval, Interp.complex, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule63, Defined, eval, recEnv, Interp.complex, i2, im1]
  · simp only [rule63, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rule63, eval, recEnv, Interp.complex, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Complex.sinh, Complex.cosh]
    first | ring_nf | (trace_state; sorry)

theorem rule64_real : rule64.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule64.conditions rule64.body rule64.result rule64.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule64, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule64, Defined, eval, Interp.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule64, Defined, eval, recEnv, Interp.real, i2, im1]
  · simp only [rule64, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rule64, eval, recEnv, Interp.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Real.sinh_eq, Real.cosh_eq]
    first | ring_nf | (trace_state; sorry)

theorem rule64_complex : rule64.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule64.conditions rule64.body rule64.result rule64.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule64, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule64, Defined, eval, Interp.complex, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule64, Defined, eval, recEnv, Interp.complex, i2, im1]
  · simp only [rule64, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rule64, eval, recEnv, Interp.complex, i2, im1] at hΦ1 hΦ2 ⊢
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
variable [CharZero 𝕜]

/-- 6.1.12 #55: splitting into two integrals. -/
theorem rubi6112r55_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule63.conditions
      rule63.body rule63.result
      rule63.integrals := by
  intro env _ t hF
  simp [rule63, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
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

theorem rule63_fractional_real : rule63.HoldsF .real :=
  rubi6112r55_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule63_fractional_complex : rule63.HoldsF .complex :=
  rubi6112r55_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 6.1.12 #56: splitting into two integrals. -/
theorem rubi6112r56_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule64.conditions
      rule64.body rule64.result
      rule64.integrals := by
  intro env _ t hF
  simp [rule64, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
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

theorem rule64_fractional_real : rule64.HoldsF .real :=
  rubi6112r56_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule64_fractional_complex : rule64.HoldsF .complex :=
  rubi6112r56_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 6.1.12 #67: raising `p` by 1. -/
theorem rubi6112r67Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule75_nondegenerate.conditions
      rule75_nondegenerate.body rule75_nondegenerate.result
      rule75_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule75_nondegenerate, Toolkit.rubi6112r67,
    rule75, Toolkit.rubi6112r67, CondF, DefinedF, evalF,
    recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, ⟨hb2, hb3⟩, hb4⟩, hb5, hb6⟩ := hF
  obtain ⟨ho1, ho2, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-n)) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-1) (0) (m + (-n)) h h2
      (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn Op1.sinh (a + b * P.pow x n)) (p + 1) :=
    hb4.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-n) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) h h2
      (by push_cast; ring)).1
  have hg1 : ¬n = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.fn Op1.sinh (a + b * P.pow v n)) hd2.self_of_nhds
    (chain (f := fun v => a + b * P.pow v n) (fc.sinh _)
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn Op1.sinh (a + b * P.pow t n)) (p + 1) = P.pow
    (I.fn Op1.sinh (a + b * P.pow t n)) p * (I.fn Op1.sinh (a + b * P.pow t n)) ^ 1 :=
    K.pow_shift hb40 _ _ 1 (by push_cast; ring)
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp2 : P.pow t (m + (-n) + 1) = P.pow t m * (P.pow t n)⁻¹ * t := by
    have h := (PowerAlg.combo K al (1) (-1) (1) (m + (-n) + 1) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  have hp3 : P.pow t (m + (-n)) = P.pow t m * (P.pow t n)⁻¹ := by
    have h := (PowerAlg.combo K al (1) (-1) (0) (m + (-n)) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hb4 hb5 hb6 hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (I.fn Op1.sinh (a + b * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (I.fn Op1.sinh (a + b * P.pow t n)) p = W2 at *
  have hsc2 := fc.hsq (a + b * P.pow t n)
  generalize I.fn Op1.sinh (a + b * P.pow t n) = sh1 at *
  generalize I.fn Op1.cosh (a + b * P.pow t n) = ch1 at *
  generalize P.pow t (m + (-n) + 1) = W3 at *
  generalize P.pow t (m + (-n)) = W4 at *
  generalize P.pow t m = W5 at *
  generalize P.pow t n = W6 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rule75_nondegenerate_fractional_real : rule75_nondegenerate.HoldsF .real :=
  rubi6112r67Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    OrdCalc.real

theorem rule75_nondegenerate_fractional_complex : rule75_nondegenerate.HoldsF .complex :=
  rubi6112r67Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex OrdCalc.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule69_fractional_real : rule69.HoldsF .real :=
  antiderivRecHoldsF_self (by decide)

theorem rule69_fractional_complex : rule69.HoldsF .complex :=
  antiderivRecHoldsF_self (by decide)

theorem rule70_fractional_real : rule70.HoldsF .real :=
  antiderivRecHoldsF_self (by decide)

theorem rule70_fractional_complex : rule70.HoldsF .complex :=
  antiderivRecHoldsF_self (by decide)

end

end OSR.Rubi.S6_1_12
