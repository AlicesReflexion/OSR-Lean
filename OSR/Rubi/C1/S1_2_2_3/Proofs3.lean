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
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1_2_5.Proofs2
public import OSR.Rubi.C1.S1_2_2_3.Lemmas
public import OSR.Rubi.C1.S1_2_2_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.Statements
public import OSR.Toolkit.Syntax
public import OSR.Toolkit.TrinomialProducts
public import OSR.Toolkit.WeakerConditions
public import OSR.Toolkit.DefinedCondition
public import OSR.Toolkit.PowerSplit
public import OSR.Toolkit.SquareRadicand

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_2_3

section
open OSR OSR.Calculus

def rule62_nondegenerate : CRule := {rule62 with
  id := rule62.id ++ "_nondegenerate", conditions := [.ne (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (0)), .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (0)), .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int (2))))) (.int (0))] ++ [.or (.ne (.var "a") (.int 0)) (.gt (.int 0) (.var "b"))]}

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "esimp" simpArgs (location)? : tactic
macro_rules
  | `(tactic| esimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local syntax "projectGuard" simpArgs "from" term : tactic
macro_rules
  | `(tactic| projectGuard [$xs,*] from $h) => `(tactic| simpa [$xs,*] using $h)
variable {K : Type} [NontriviallyNormedField K]

theorem r1223c62Nondeg_proof  : AntiderivRecHolds Interp.real "x" rule62_nondegenerate.conditions rule62_nondegenerate.body rule62_nondegenerate.result rule62_nondegenerate.integrals := by
  intro env guards t source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i3 : intValue? (3:ℝ)=some (3:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i4 : intValue? (4:ℝ)=some (4:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have rel : env "c"*env "d"^2 + -(env "a"*env "e"^2) = 0 := by
    have tmp := guards (rule62_nondegenerate.conditions[2]) (by exact List.getElem_mem ..)
    projectGuard [rule62_nondegenerate,rule62,Cond.Holds,Defined,eval,im,i2,i3,i4,Interp.real] from tmp
  have delta : env "c"*env "d"^2 + -(env "b"*env "d"*env "e") + env "a"*env "e"^2≠0 := by
    have tmp := guards (rule62_nondegenerate.conditions[1]) (by exact List.getElem_mem ..)
    projectGuard [rule62_nondegenerate,rule62,Cond.Holds,Defined,eval,im,i2,i3,i4,Interp.real] from tmp
  have disc : env "b"^2 + -4*env "a"*env "c" ≠0 := by
    have tmp := guards (rule62_nondegenerate.conditions[0]) (by exact List.getElem_mem ..)
    projectGuard [rule62_nondegenerate,rule62,Cond.Holds,Defined,eval,im,i2,i3,i4,Interp.real] from tmp
  have protect : env "a"≠0 ∨ env "b"<0 := by
    have tmp := guards (rule62_nondegenerate.conditions[3]) (by exact List.getElem_mem ..)
    projectGuard [rule62_nondegenerate,rule62,Cond.Holds,Defined,eval,im,i2,i3,i4,Interp.real] from tmp
  have srcNonneg : ∀ᶠ z in 𝓝 t, 0 ≤ env "a"+env "b"*z^2+env "c"*z^4 := by
    filter_upwards [source] with z h
    esimp [rule62_nondegenerate,rule62,Defined,eval,im,i2,i3,i4,Interp.real] at h
    tauto
  have strict : ∀ᶠ z in 𝓝 t, env "e"≠0 ∧ 0 < env "a"+env "b"*z^2+env "c"*z^4 := by
    filter_upwards [eventually_eventually_nhds.2 srcNonneg] with z hz
    exact Lp46AlgebraKernels.quartic62_domain rel delta disc protect hz
  have nz := strict.self_of_nhds.1
  constructor
  · intro j mem
    esimp [rule62_nondegenerate,rule62,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source,strict] with z h hp <;> esimp [rule62_nondegenerate,rule62,Defined,eval,im,i2,i3,i4,Interp.real] at h ⊢
    all_goals
      have rootNZ := (Real.sqrt_pos.mpr hp.2).ne'
      grind
  · intro Φ slopes
    have h1 := slopes (rule62_nondegenerate.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rule62_nondegenerate.integrals[1]) (by exact List.getElem_mem ..)
    esimp [rule62_nondegenerate,rule62,Defined,eval,im,i2,i3,i4,Interp.real] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [rule62_nondegenerate,rule62,Defined,eval,im,i2,i3,i4,Interp.real,recEnv,nz]
    · have h := (h1.const_mul (((-1:ℝ)*(env "c")*(((env "e")^2)⁻¹)))).add (h2.const_mul ((1:ℝ)))
      have hs := source.self_of_nhds
      esimp [rule62_nondegenerate,rule62,Defined,eval,im,i2,i3,i4,Interp.real] at hs
      convert h using 1
      · funext z
        esimp [rule62_nondegenerate,rule62,Defined,eval,im,i2,i3,i4,Interp.real,recEnv]
      · esimp [rule62_nondegenerate,rule62,Defined,eval,im,i2,i3,i4,Interp.real]
        have hR := Real.sq_sqrt strict.self_of_nhds.2.le
        have rn := (Real.sqrt_pos.mpr strict.self_of_nhds.2).ne'
        have bn : env "d"+env "e"*t^2≠0 := by grind
        generalize eR : Real.sqrt (env "a"+env "b"*t^2+env "c"*t^4) = R at hR rn ⊢
        generalize eB : env "d"+env "e"*t^2 = B at bn ⊢
        field_simp [nz,rn,bn]
        subst B
        linear_combination (env "e")^2*hR + rel

theorem rule62_nondegenerate_real : rule62_nondegenerate.Holds .real := r1223c62Nondeg_proof

theorem r1223c63_proof  : AntiderivRecHolds Interp.real "x" rule63.conditions rule63.body rule63.result rule63.integrals := by
  intro env guards t source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i3 : intValue? (3:ℝ)=some (3:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i4 : intValue? (4:ℝ)=some (4:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have rel : env "c"*env "d"^2 + -(env "a"*env "e"^2) = 0 := by
    have tmp := guards (rule63.conditions[1]) (by exact List.getElem_mem ..)
    projectGuard [rule63,Cond.Holds,Defined,eval,im,i2,i3,i4,Interp.real] from tmp
  have delta : env "c"*env "d"^2 + env "a"*env "e"^2≠0 := by
    have tmp := guards (rule63.conditions[0]) (by exact List.getElem_mem ..)
    projectGuard [rule63,Cond.Holds,Defined,eval,im,i2,i3,i4,Interp.real] from tmp
  have srcNonneg : ∀ᶠ z in 𝓝 t, 0 ≤ env "a"+env "c"*z^4 := by
    filter_upwards [source] with z h
    esimp [rule63,Defined,eval,im,i2,i3,i4,Interp.real] at h
    tauto
  have strict : ∀ᶠ z in 𝓝 t, env "e"≠0 ∧ 0 < env "a"+env "c"*z^4 := by
    filter_upwards [srcNonneg] with z hz
    exact Lp46AlgebraKernels.quartic63_domain rel delta hz
  have nz := strict.self_of_nhds.1
  constructor
  · intro j mem
    esimp [rule63,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source,strict] with z h hp <;> esimp [rule63,Defined,eval,im,i2,i3,i4,Interp.real] at h ⊢
    all_goals
      have rootNZ := (Real.sqrt_pos.mpr hp.2).ne'
      grind
  · intro Φ slopes
    have h1 := slopes (rule63.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rule63.integrals[1]) (by exact List.getElem_mem ..)
    esimp [rule63,Defined,eval,im,i2,i3,i4,Interp.real] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [rule63,Defined,eval,im,i2,i3,i4,Interp.real,recEnv,nz]
    · have h := (h1.const_mul (((-1:ℝ)*(env "c")*(((env "e")^2)⁻¹)))).add (h2.const_mul (((2:ℝ)*(env "a"))))
      have hs := source.self_of_nhds
      esimp [rule63,Defined,eval,im,i2,i3,i4,Interp.real] at hs
      convert h using 1
      · funext z
        esimp [rule63,Defined,eval,im,i2,i3,i4,Interp.real,recEnv]
      · esimp [rule63,Defined,eval,im,i2,i3,i4,Interp.real]
        have hR := Real.sq_sqrt strict.self_of_nhds.2.le
        have rn := (Real.sqrt_pos.mpr strict.self_of_nhds.2).ne'
        have bn : env "d"+env "e"*t^2≠0 := by grind
        generalize eR : Real.sqrt (env "a"+env "c"*t^4) = R at hR rn ⊢
        generalize eB : env "d"+env "e"*t^2 = B at bn ⊢
        field_simp [nz,rn,bn]
        subst B
        linear_combination (env "e")^2*hR + rel

theorem rule63_real : rule63.Holds .real := r1223c63_proof

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 350000
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "solve_linear" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | positivity | (solve_by_elim (maxDepth := 5) [And.left, And.right]) | (grind (splits := 3)) | ((repeat' rcases ‹_ ∧ _› with ⟨_, _⟩); field_simp [*] <;> first | ring | grobner | grind))

theorem rule77_source_real : rule77_source.Holds .real := by
  apply Toolkit.pointwise rule77_source.body (rule77_source.integrals[0]!).2 (rule77_source.integrals[1]!).2 (Toolkit.firstCoeff rule77_source.result) (Toolkit.secondCoeff rule77_source.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rule77_source.conditions[0]! ∈ rule77_source.conditions by simp [rule77_source])
  have g1 := guards _ (show rule77_source.conditions[1]! ∈ rule77_source.conditions by simp [rule77_source])
  have g2 := guards _ (show rule77_source.conditions[2]! ∈ rule77_source.conditions by simp [rule77_source])
  normalise [rule77_source, Toolkit.firstCoeff, Toolkit.secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at g0 g1 g2 hw ⊢
  have hd : env "d" ≠ 0 := by
    intro hz
    apply g1
    rw [hz] at g2 ⊢
    linear_combination -g2
  obtain ⟨hpos,hq,hr⟩ := hw
  refine ⟨?_, ⟨hpos,hr⟩, ⟨hpos,hq,hr⟩, ?_⟩
  · exact hd
  · generalize root_eq : √(env "a" + env "b" * w ^ 2 + env "c" * w ^ 4) = R at hr ⊢
    generalize sum_eq : env "d" + env "e" * w^2 = Q at hq ⊢
    field_simp [hd,hq,hr]
    rw [← sum_eq]
    ring

theorem rule78_source_real : rule78_source.Holds .real := by
  apply Toolkit.pointwise rule78_source.body (rule78_source.integrals[0]!).2 (rule78_source.integrals[1]!).2 (Toolkit.firstCoeff rule78_source.result) (Toolkit.secondCoeff rule78_source.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rule78_source.conditions[0]! ∈ rule78_source.conditions by simp [rule78_source])
  have g1 := guards _ (show rule78_source.conditions[1]! ∈ rule78_source.conditions by simp [rule78_source])
  normalise [rule78_source, Toolkit.firstCoeff, Toolkit.secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at g0 g1 hw ⊢
  have hd : env "d" ≠ 0 := by
    intro hz
    apply g0
    rw [hz] at g1 ⊢
    linear_combination -g1
  obtain ⟨hpos,hq,hr⟩ := hw
  refine ⟨?_, ⟨hpos,hr⟩, ⟨hpos,hq,hr⟩, ?_⟩
  · exact hd
  · generalize root_eq : √(env "a" + env "c" * w ^ 4) = R at hr ⊢
    generalize sum_eq : env "d" + env "e" * w^2 = Q at hq ⊢
    field_simp [hd,hq,hr]
    rw [← sum_eq]
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.3 #28: rewriting as the same integral. -/
theorem rubi1223r28_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule53.conditions
      rule53.body rule53.result
      rule53.integrals := by
  intro env hcs t hF
  simp [rule53, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rule53_fractional_real : rule53.HoldsF .real :=
  rubi1223r28_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule53_fractional_complex : rule53.HoldsF .complex :=
  rubi1223r28_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.2.3 #29: rewriting as the same integral. -/
theorem rubi1223r29_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule54.conditions
      rule54.body rule54.result
      rule54.integrals := by
  intro env hcs t hF
  simp [rule54, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rule54_fractional_real : rule54.HoldsF .real :=
  rubi1223r29_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule54_fractional_complex : rule54.HoldsF .complex :=
  rubi1223r29_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.2.2.3 #70: splitting into two integrals. -/
theorem r1223c70_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule70.conditions
      rule70.body rule70.result
      rule70.integrals := by
  intro env hcs t hF
  simp [rule70, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hi1, ho1, he1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬e = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = P.pow (a + b * t ^ 2 + c * t ^ 4) p /
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 := by
    rw [K.pow_shift hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize hz1 : a + b * t ^ 2 + c * t ^ 4 = z1 at *
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rule70_fractional_real : rule70.HoldsF .real :=
  r1223c70_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule70_fractional_complex : rule70.HoldsF .complex :=
  r1223c70_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

/-- 1.2.2.3 #71: splitting into two integrals. -/
theorem r1223c71_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule71.conditions
      rule71.body rule71.result
      rule71.integrals := by
  intro env hcs t hF
  simp [rule71, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hi1, ho1, he1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 4) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬e = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 4) (p + (-1)) = P.pow (a + c * t ^ 4) p / (a + c * t ^ 4) ^ 1 := by
    rw [K.pow_shift hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + c * t ^ 4) p = W2 at *
  generalize hz1 : a + c * t ^ 4 = z1 at *
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rule71_fractional_real : rule71.HoldsF .real :=
  r1223c71_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule71_fractional_complex : rule71.HoldsF .complex :=
  r1223c71_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 1.2.2.3 #r1223c79: the square root of the quartic is a product of two square roots. -/
theorem rule79_fractional_real : rule79.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule79.conditions
    rule79.body rule79.result
      rule79.integrals
  intro env hcs t hF
  simp [rule79, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_four, Toolkit.real_powDefined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hd, -, hc⟩ := hcs
  have hp : ∀ᶠ x in 𝓝 t, 0 < a + b * x ^ 2 + c * x ^ 4 :=
    h2.mono fun x h => Toolkit.pos_of_sqrt_ne_zero (right_ne_zero_of_mul (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h))
  have hs := hp.mono fun x h => Toolkit.quartic_factor_signs hc hd h
  have hr : (0 : ℝ) ≤ b ^ 2 + -(4 * a * c) := hd.le
  have hc' : 0 < √(-c) := Real.sqrt_pos.2 (by linarith)
  refine ⟨⟨⟨⟨hr, hs.mono fun x h => h.1.le⟩, hr, hs.mono fun x h => h.2.1.le⟩, ?_⟩,
    fun Φ i => ⟨by linarith, ?_⟩⟩
  · filter_upwards [hs, h2] with x h h'
    exact Or.inl ⟨⟨left_ne_zero_of_mul (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h'),
      (Real.sqrt_pos.2 h.1).ne'⟩, (Real.sqrt_pos.2 h.2.1).ne'⟩
  refine (i.const_mul _).congr_deriv ?_
  have he := hs.self_of_nhds.2.2
  have s0 := (Real.sqrt_pos.2 hp.self_of_nhds).ne'
  have d0 := left_ne_zero_of_mul (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h2.self_of_nhds)
  rw [mul_assoc (d + e * t ^ 2), he]
  field_simp

/-- 1.2.2.3 #r1223c80: the square root of the quartic is a product of two square roots. -/
theorem rule80_fractional_real : rule80.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule80.conditions
    rule80.body rule80.result
      rule80.integrals
  intro env hcs t hF
  simp [rule80, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_four, Toolkit.real_powDefined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨-, ha, hc⟩ := hcs
  have hp : ∀ᶠ x in 𝓝 t, 0 < a + c * x ^ 4 :=
    h2.mono fun x h => Toolkit.pos_of_sqrt_ne_zero (right_ne_zero_of_mul (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h))
  have hs := hp.mono fun x h => split_r hc ha h
  have hr : (0 : ℝ) ≤ -(a * c) := by nlinarith
  have hc' : 0 < √(-c) := Real.sqrt_pos.2 (by linarith)
  refine ⟨⟨⟨⟨hr, hs.mono fun x h => h.1.le⟩, hr, hs.mono fun x h => h.2.1.le⟩, ?_⟩,
    fun Φ i => ⟨by linarith, ?_⟩⟩
  · filter_upwards [hs, h2] with x h h'
    exact Or.inl ⟨⟨left_ne_zero_of_mul (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h'),
      (Real.sqrt_pos.2 h.1).ne'⟩, (Real.sqrt_pos.2 h.2.1).ne'⟩
  refine (i.const_mul _).congr_deriv ?_
  have he := hs.self_of_nhds.2.2
  have s0 := (Real.sqrt_pos.2 hp.self_of_nhds).ne'
  have d0 := left_ne_zero_of_mul (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h2.self_of_nhds)
  rw [mul_assoc (d + e * t ^ 2), he]
  field_simp

theorem rule51_linear {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule51.conditions rule51.body rule51.result rule51.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule51, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨⟨ha, h1⟩, hr⟩ := hc
  obtain ⟨hW, hW0⟩ := hF
  refine ⟨⟨⟨hW, hW0⟩, ⟨ha, h1⟩, hW, hW0⟩,
    ⟨⟨⟨ha, h1⟩, ⟨ha, h1⟩, hr⟩, ⟨ha, h1⟩, hr⟩, ?_⟩
  generalize I.root (-1 * c * a⁻¹) 2 = r at *
  generalize I.root (a + c * x ^ 4) 2 = W at *
  field_simp
  ring

theorem rule51_fractional_real : rule51.HoldsF .real := rule51_linear Laws.real

theorem rule51_fractional_complex : rule51.HoldsF .complex := rule51_linear Laws.complex

end

end OSR.Rubi.S1_2_2_3

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_2_2_3.rule62_real : OSR.Rubi.S1_2_2_3.rule62.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_2_3.rule62_nondegenerate) rfl [(.or (.ne (.var "a") (.int 0)) (.gt (.int 0) (.var "b")))]
    (by simp [OSR.Rubi.S1_2_2_3.rule62, OSR.Rubi.S1_2_2_3.rule62_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_2_3.rule62])
      have h1 := h (.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S1_2_2_3.rule62])
      have h2 := h (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S1_2_2_3.rule62])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_2_3.rule62])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_2_2_3.rule62])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_2_3.rule62_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_2_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule75_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule75.conditions rule75.body rule75.result rule75.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule75, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨H1, H2, ⟨k1, hi1⟩, -, H3, -, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : p = (k1 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain ⟨H10, H11⟩ := hF
  have hr1 := L.root_of_half _ _ (k1 + 1) H10 (by push_cast; ring)
  have hb1 : (a + b * x ^ 2 + c * x ^ 4) ^ k1 = (a + b * x ^ 2 + c * x ^ 4) ^ k1 := rfl
  have hp1 := L.half_pow (v := a + b * x ^ 2 + c
      * x ^ 4) (e := (k1 : 𝕜) + 1 / 2) (r := I.root (a + b * x ^ 2 + c * x ^ 4) 2 * (a + b
      * x ^ 2 + c * x ^ 4) ^ k1) k1 H10
      (by ring) (by rw [hb1])
  have hn1 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H2 (by linear_combination h)
  have hz1 : (a * e ^ 2 - b * d * e + c * d ^ 2) ^ (k1 + 1) = (a * e ^ 2 - b * d * e + c
      * d ^ 2) ^ k1 * (a * e ^ 2 - b * d * e + c
      * d ^ 2) := zpow_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.int_pow (v := c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (e := (k1 : 𝕜) + 1 / 2 + 1
      * 2⁻¹) (r := (a * e ^ 2 - b * d * e + c * d ^ 2) ^ k1 * (a * e ^ 2 - b * d * e + c
      * d ^ 2)) (k1 + 1) (H2)
      (by push_cast; ring) (by
      rw [show c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = (a * e ^ 2 - b * d * e + c
          * d ^ 2) by ring, hz1])
  have hz2 : e ^ (2 * k1 + 2) = (e ^ k1) ^ 2
      * e ^ 2 := zpow_shift (n := k1) H9 2 2 (by ring) (by simp only [zpow_ofNat])
  have hp3 := L.int_pow (v := e) (e := 2 * ((k1 : 𝕜) + 1 / 2) + 1) (r := (e ^ k1) ^ 2 * e ^ 2) (2
      * k1 + 2) (H9)
      (by push_cast; ring) (hz2)
  have hz3 : (a + b * x ^ 2 + c * x ^ 4) ^ (k1 + 1) = (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b
      * x ^ 2 + c * x ^ 4) := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := a + b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜) + 1 / 2 + 1
      * 2⁻¹) (r := (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b * x ^ 2 + c
      * x ^ 4)) (k1 + 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 = I.root (a + b * x ^ 2 + c
        * x ^ 4) 2 * (d + e * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne hr1 (L.pow.ne_zero _ _ H10))) (H11)
  refine ⟨⟨⟨hr1, hn2⟩, ⟨hr1, (L.root_ne hr1 (L.pow.ne_zero _ _ H10))⟩, ⟨⟨hp3.1, hp4.1⟩, hp2.1⟩,
      H11⟩, ⟨⟨hp2.1, hp3.1, mul_ne_zero (pow_ne_zero _ ((zpow_ne_zero k1 H9))) (pow_ne_zero _ (H9))⟩, hp3.1, mul_ne_zero (pow_ne_zero _ ((zpow_ne_zero k1 H9))) (pow_ne_zero _ (H9))⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H9)
  have hx2 : I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H10))
  have hs1 := L.root_sq _ hr1
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X1 at *
  generalize (a + b * x ^ 2 + c * x ^ 4) ^ k1 = X2 at *
  generalize (a * e ^ 2 - b * d * e + c * d ^ 2) ^ k1 = X3 at *
  generalize e ^ k1 = X4 at *
  obtain rfl : a = -(b * x ^ 2) - c * x ^ 4 + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule75_fractional_real : rule75.HoldsF .real := rule75_linear Laws.real

theorem rule75_fractional_complex : rule75.HoldsF .complex := rule75_linear Laws.complex

theorem rule76_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule76.conditions rule76.body rule76.result rule76.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule76, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨H1, ⟨k1, hi1⟩, -, H2, -, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : p = (k1 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain ⟨H8, H9⟩ := hF
  have hr1 := L.root_of_half _ _ (k1 + 1) H8 (by push_cast; ring)
  have hb1 : (a + c * x ^ 4) ^ k1 = (a + c * x ^ 4) ^ k1 := rfl
  have hp1 := L.half_pow (v := a + c * x ^ 4) (e := (k1 : 𝕜) + 1 / 2) (r := I.root (a + c
      * x ^ 4) 2 * (a + c * x ^ 4) ^ k1) k1 H8
      (by ring) (by rw [hb1])
  have hn1 : a * e ^ 2 + c * d ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  have hz1 : (a * e ^ 2 + c * d ^ 2) ^ (k1 + 1) = (a * e ^ 2 + c * d ^ 2) ^ k1 * (a * e ^ 2 + c
      * d ^ 2) := zpow_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.int_pow (v := c * d ^ 2 + a * e ^ 2) (e := (k1 : 𝕜) + 1 / 2 + 1 * 2⁻¹) (r := (a
      * e ^ 2 + c * d ^ 2) ^ k1 * (a * e ^ 2 + c * d ^ 2)) (k1 + 1) (H1)
      (by push_cast; ring) (by
      rw [show c * d ^ 2 + a * e ^ 2 = (a * e ^ 2 + c * d ^ 2) by ring, hz1])
  have hz2 : e ^ (2 * k1 + 2) = (e ^ k1) ^ 2
      * e ^ 2 := zpow_shift (n := k1) H7 2 2 (by ring) (by simp only [zpow_ofNat])
  have hp3 := L.int_pow (v := e) (e := 2 * ((k1 : 𝕜) + 1 / 2) + 1) (r := (e ^ k1) ^ 2 * e ^ 2) (2
      * k1 + 2) (H7)
      (by push_cast; ring) (hz2)
  have hz3 : (a + c * x ^ 4) ^ (k1 + 1) = (a + c * x ^ 4) ^ k1 * (a + c
      * x ^ 4) := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := a + c * x ^ 4) (e := (k1 : 𝕜) + 1 / 2 + 1 * 2⁻¹) (r := (a + c
      * x ^ 4) ^ k1 * (a + c * x ^ 4)) (k1 + 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : (d + e * x ^ 2) * I.root (a + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + c * x ^ 4) 2 = I.root (a + c * x ^ 4) 2 * (d + e
        * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne hr1 (L.pow.ne_zero _ _ H8))) (H9)
  refine ⟨⟨⟨hr1, hn2⟩, ⟨hr1, (L.root_ne hr1 (L.pow.ne_zero _ _ H8))⟩, ⟨⟨hp3.1, hp4.1⟩, hp2.1⟩, H9⟩,
      ⟨⟨hp2.1, hp3.1, mul_ne_zero (pow_ne_zero _ ((zpow_ne_zero k1 H7))) (pow_ne_zero _ (H7))⟩,
      hp3.1, mul_ne_zero (pow_ne_zero _ ((zpow_ne_zero k1 H7))) (pow_ne_zero _ (H7))⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H7)
  have hx2 : I.root (a + c * x ^ 4) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H8))
  have hs1 := L.root_sq _ hr1
  generalize I.root (a + c * x ^ 4) 2 = X1 at *
  generalize (a + c * x ^ 4) ^ k1 = X2 at *
  generalize (a * e ^ 2 + c * d ^ 2) ^ k1 = X3 at *
  generalize e ^ k1 = X4 at *
  obtain rfl : a = -(c * x ^ 4) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule76_fractional_real : rule76.HoldsF .real := rule76_linear Laws.real

theorem rule76_fractional_complex : rule76.HoldsF .complex := rule76_linear Laws.complex

theorem rule64_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule64.conditions rule64.body rule64.result rule64.integrals := by
  refine L.linear_near [] (by decide) fun env hc x hN => ?_
  simp only [rule64, Away, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨Hg1, H1, H2, -, H3, H4, H5, H6, H7⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨H8, H9⟩ := hF
  have hn1 : 4 * a * c - b ^ 2 ≠ 0 := fun h => (L.root_of_pos _ Hg1).2 (by linear_combination -1 * h)
  have hn2 : (b) ^ 2 - 4 * (a) * (c) ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hr1 : a + b * x ^ 2 + c
      * x ^ 4 ≠ 0 := L.radicand_quartic (a := a) (b := b) (c := c) (f := fun y => a + b
      * y ^ 2 + c * y ^ 4)
      (hN.mono fun y hy => by
      obtain ⟨H, _⟩ := hy
      exact H) (fun y => by ring) H3 hn2
  have hn4 : (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 = I.root (a + b * x ^ 2 + c
        * x ^ 4) 2 * (d + e * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne H8 hr1)) (H9)
  refine ⟨⟨⟨(L.root_of_pos _ Hg1).1, H8, (L.root_ne H8 hr1)⟩, ⟨(L.root_of_pos _ Hg1).1,
      (L.root_of_pos _ Hg1).1⟩, H8, hn4⟩, ⟨mul_ne_zero (by norm_num) (H7),
      mul_ne_zero (by norm_num) (H7)⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a
      * c) 2 ≠ 0 := (L.root_ne (L.root_of_pos _ Hg1).1 ((L.root_of_pos _ Hg1).2))
  have hx2 : I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := (L.root_ne H8 hr1)
  have hs1 := L.root_sq _ H8
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X1 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X2 at *
  obtain rfl : a = -(b * x ^ 2) - c * x ^ 4 + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule64_fractional_real : rule64.HoldsF .real := rule64_linear NearLaws.real

theorem rule64_fractional_complex : rule64.HoldsF .complex := rule64_linear NearLaws.complex

theorem rule68_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule68.conditions rule68.body rule68.result rule68.integrals := by
  refine L.linear_near [] (by decide) fun env hc x hN => ?_
  simp only [rule68, Away, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨H1, H2, H3, -, H4, H5, H6, H7, H8⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨H9, H10⟩ := hF
  have hn1 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn2 : (b) ^ 2 - 4 * (a) * (c) ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hr1 : a + b * x ^ 2 + c
      * x ^ 4 ≠ 0 := L.radicand_quartic (a := a) (b := b) (c := c) (f := fun y => a + b
      * y ^ 2 + c * y ^ 4)
      (hN.mono fun y hy => by
      obtain ⟨H, _⟩ := hy
      exact H) (fun y => by ring) H4 hn2
  have hn3 : (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 = I.root (a + b * x ^ 2 + c
        * x ^ 4) 2 * (d + e * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne H9 hr1)) (H10)
  refine ⟨⟨⟨H9, hn3⟩, H9, (L.root_ne H9 hr1)⟩, ⟨pow_ne_zero _ (H8), pow_ne_zero _ (H8)⟩, ?_⟩
  have hx1 : I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := (L.root_ne H9 hr1)
  have hs1 := L.root_sq _ H9
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X1 at *
  obtain rfl : a = -(b * x ^ 2) - c * x ^ 4 + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule68_fractional_real : rule68.HoldsF .real := rule68_linear NearLaws.real

theorem rule68_fractional_complex : rule68.HoldsF .complex := rule68_linear NearLaws.complex

theorem rule69_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule69.conditions rule69.body rule69.result rule69.integrals := by
  refine L.linear_near [] (by decide) fun env hc x hN => ?_
  simp only [rule69, Away, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨H1, H2, -, H3, H4, H5, H6⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨H7, H8⟩ := hF
  have hr1 : a + c * x ^ 4 ≠ 0 := L.radicand_pow (a := a) (b := c) 3 (f := fun y => a + c * y ^ 4)
      (hN.mono fun y hy => by
      obtain ⟨H, _⟩ := hy
      exact H) (fun y => by ring) H3 H4
  have hn1 : (d + e * x ^ 2) * I.root (a + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + c * x ^ 4) 2 = I.root (a + c * x ^ 4) 2 * (d + e
        * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne H7 hr1)) (H8)
  refine ⟨⟨⟨H7, hn1⟩, H7, (L.root_ne H7 hr1)⟩, ⟨pow_ne_zero _ (H6), pow_ne_zero _ (H6)⟩, ?_⟩
  have hx1 : I.root (a + c * x ^ 4) 2 ≠ 0 := (L.root_ne H7 hr1)
  have hs1 := L.root_sq _ H7
  generalize I.root (a + c * x ^ 4) 2 = X1 at *
  obtain rfl : a = -(c * x ^ 4) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule69_fractional_real : rule69.HoldsF .real := rule69_linear NearLaws.real

theorem rule69_fractional_complex : rule69.HoldsF .complex := rule69_linear NearLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule60` where the denominators of the result are not zero. -/
def rule60_nondegenerate : CRule := {rule60 with
  id := rule60.id ++ "_nondegenerate"
  conditions := rule60.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .mul (.int 4) (.var "p"))
      (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.int 0)]}

/-- The heads `rule60_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule60_nondegenerate.heads : List HeadSem := rule60.heads

theorem rule60_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule60_nondegenerate.conditions
        (away rule60.body rule60.excluded) rule60_nondegenerate.result
        rule60_nondegenerate.integrals := by
  refine L.reduction (derivative% rule60_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule60_nondegenerate, rule60, List.cons_append, List.nil_append, away, Conds, CondVal,
    Doms, Dom, val, withHoles, evalF, DefinedF, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, zero_div, add_zero, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨H1, H2, ⟨k1, rfl⟩, Ho1, H3, H4, H5, H6, H7, H8, H10⟩ := hc
  obtain ⟨⟨H11, H12⟩, H9⟩ := hF
  have hp1 := L.int_pow (v := d + e * x ^ 2) (e := (k1 : 𝕜)) (r := (d + e
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (H4)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1 - 3) = (x ^ k1) ^ 2
      * (x ^ 3)⁻¹ := zpow_shift (n := k1) H9 2 (-3) (by ring) (by simp only [zpow_neg, zpow_ofNat])
  have hp3 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜) + -1 * 3) (r := (x ^ k1) ^ 2 * (x ^ 3)⁻¹) (2
      * k1 - 3) (H9)
      (by push_cast; ring) (hz1)
  have hp4 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + 1) (r := P.pow (a + b
      * x ^ 2 + c * x ^ 4) p * (a + b * x ^ 2 + c * x ^ 4)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz2 : x ^ (2 * k1 - 4) = (x ^ k1) ^ 2
      * (x ^ 4)⁻¹ := zpow_shift (n := k1) H9 2 (-4) (by ring) (by simp only [zpow_neg, zpow_ofNat])
  have hp5 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜) + -1 * 3 + -1) (r := (x ^ k1) ^ 2
      * (x ^ 4)⁻¹) (2 * k1 - 4) (H9)
      (by push_cast; ring) (hz2)
  have hp6 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2 + c * x ^ 4) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜) + -1 * 4) (r := (x ^ k1) ^ 2 * (x ^ 4)⁻¹) (2
      * k1 - 4) (H9)
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (2 * k1 - 2) = (x ^ k1) ^ 2
      * (x ^ 2)⁻¹ := zpow_shift (n := k1) H9 2 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat])
  have hp8 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜) + -1 * 2) (r := (x ^ k1) ^ 2 * (x ^ 2)⁻¹) (2
      * k1 - 2) (H9)
      (by push_cast; ring) (hz3)
  have hz4 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_shift (n := k1) H9 2 0 (by ring)
      (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp9 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2 * k1) (H9)
      (by push_cast; ring) (hz4)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2]
  refine ⟨⟨H12, ⟨⟨hp1.1, hp2.1, hp7.1⟩, hp2.1, hp8.1⟩, hp2.1, hp9.1⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, hp4.1⟩,
      mul_ne_zero (H7) (H10)⟩, mul_ne_zero (H7) (H10)⟩, ?_⟩
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = X1 at *
  generalize (d + e * x ^ 2) ^ k1 = X2 at *
  generalize e ^ k1 = X3 at *
  generalize x ^ k1 = X4 at *
  generalize eD1 : 4 * p + 2 * (k1 : 𝕜) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule60_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule60_nondegenerate.heads rule60_nondegenerate .real :=
  ⟨by simp [Supported, rule60_nondegenerate.heads, rule60.heads], fun E _ =>
    ⟨excludedIsolated_x _ _, rule60_nondegenerate_reduction (Laws.realWith E)⟩⟩

theorem rule60_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule60_nondegenerate.heads rule60_nondegenerate .complex :=
  ⟨by simp [Supported, rule60_nondegenerate.heads, rule60.heads], fun E _ =>
    ⟨excludedIsolated_x _ _, rule60_nondegenerate_reduction (Laws.complexWith E)⟩⟩

/-- `rule61` where the denominators of the result are not zero. -/
def rule61_nondegenerate : CRule := {rule61 with
  id := rule61.id ++ "_nondegenerate"
  conditions := rule61.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .mul (.int 4) (.var "p"))
      (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.int 0)]}

/-- The heads `rule61_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule61_nondegenerate.heads : List HeadSem := rule61.heads

theorem rule61_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule61_nondegenerate.conditions
        (away rule61.body rule61.excluded) rule61_nondegenerate.result
        rule61_nondegenerate.integrals := by
  refine L.reduction (derivative% rule61_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule61_nondegenerate, rule61, List.cons_append, List.nil_append, away, Conds, CondVal,
    Doms, Dom, val, withHoles, evalF, DefinedF, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, zero_div, add_zero, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, ⟨k1, rfl⟩, Ho1, H2, H3, H4, H5, H6, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, H7⟩ := hF
  have hp1 := L.int_pow (v := d + e * x ^ 2) (e := (k1 : 𝕜)) (r := (d + e
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (H3)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1 - 3) = (x ^ k1) ^ 2
      * (x ^ 3)⁻¹ := zpow_shift (n := k1) H7 2 (-3) (by ring) (by simp only [zpow_neg, zpow_ofNat])
  have hp3 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜) + -1 * 3) (r := (x ^ k1) ^ 2 * (x ^ 3)⁻¹) (2
      * k1 - 3) (H7)
      (by push_cast; ring) (hz1)
  have hp4 := L.shift (v := a + c * x ^ 4) (e := p + 1) (r := P.pow (a + c * x ^ 4) p * (a + c
      * x ^ 4)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz2 : x ^ (2 * k1 - 4) = (x ^ k1) ^ 2
      * (x ^ 4)⁻¹ := zpow_shift (n := k1) H7 2 (-4) (by ring) (by simp only [zpow_neg, zpow_ofNat])
  have hp5 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜) + -1 * 3 + -1) (r := (x ^ k1) ^ 2
      * (x ^ 4)⁻¹) (2 * k1 - 4) (H7)
      (by push_cast; ring) (hz2)
  have hp6 := L.shift (v := a + c * x ^ 4) (e := p + 1 + -1) (r := P.pow (a + c
      * x ^ 4) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜) + -1 * 4) (r := (x ^ k1) ^ 2 * (x ^ 4)⁻¹) (2
      * k1 - 4) (H7)
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_shift (n := k1) H7 2 0 (by ring)
      (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp8 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2 * k1) (H7)
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  refine ⟨⟨H10, ⟨hp1.1, hp2.1, hp7.1⟩, hp2.1, hp8.1⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, hp4.1⟩,
      mul_ne_zero (H5) (H8)⟩, mul_ne_zero (H5) (H8)⟩, ?_⟩
  generalize P.pow (a + c * x ^ 4) p = X1 at *
  generalize (d + e * x ^ 2) ^ k1 = X2 at *
  generalize e ^ k1 = X3 at *
  generalize x ^ k1 = X4 at *
  generalize eD1 : 4 * p + 2 * (k1 : 𝕜) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule61_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule61_nondegenerate.heads rule61_nondegenerate .real :=
  ⟨by simp [Supported, rule61_nondegenerate.heads, rule61.heads], fun E _ =>
    ⟨excludedIsolated_x _ _, rule61_nondegenerate_reduction (Laws.realWith E)⟩⟩

theorem rule61_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule61_nondegenerate.heads rule61_nondegenerate .complex :=
  ⟨by simp [Supported, rule61_nondegenerate.heads, rule61.heads], fun E _ =>
    ⟨excludedIsolated_x _ _, rule61_nondegenerate_reduction (Laws.complexWith E)⟩⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule72_linear [CharZero 𝕜] (L : Laws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    AntiderivRecHoldsF I P "x" rule72.conditions rule72.body rule72.result rule72.integrals := by
  refine L.linear_defined (by decide) fun env hc hv x hF => ?_
  simp only [rule72, Conds, CondVal, Values, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hT : P.powDefined (a + b * x ^ 2 + c * x ^ 4) p := by tauto
  have hn : ¬∃ k : ℤ, p = k := by tauto
  have hD : d + e * x ^ 2 ≠ 0 := by tauto
  have hr0 : I.rootDefined (b ^ 2 + -1 * 4 * a * c) 2 := by tauto
  have hp0 : P.powDefined (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (p + -1 * 1 * 2⁻¹) := by tauto
  have hp1 : P.powDefined (e) (2 * p) := by tauto
  have hf0 : c ≠ 0 := by tauto
  have hz0 := L.alg.ne_zero _ _ hp0
  have hz1 := L.alg.ne_zero _ _ hp1
  obtain ⟨hTr, hs, hT1, hT2⟩ := L.next_half H hT hn
  have hTz := L.alg.ne_zero _ _ hT
  have hDs := mul_ne_zero hD hs
  have hd0 : 4 * c * P.pow (e) (2 * p) ≠ 0 := (mul_ne_zero (mul_ne_zero (by norm_num) hf0) hz1)
  refine ⟨by tauto, by tauto, ?_⟩
  rw [hT2]
  clear hc hv hF
  generalize P.pow (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (p + -1 * 1 * 2⁻¹) = y0 at *
  generalize P.pow (e) (2 * p) = y1 at *
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = W at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = s at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = q0 at *
  generalize d + e * x ^ 2 = D at *
  field_simp
  ring

theorem rule72_v2fractional_real : CRule.HoldsFX rule72.heads rule72 .real :=
  ⟨by simp [Supported, rule72.heads], fun E _ =>
    rule72_linear (Laws.realWith E) root_of_not_int_real⟩

theorem rule72_v2fractional_complex : CRule.HoldsFX rule72.heads rule72 .complex :=
  ⟨by simp [Supported, rule72.heads], fun E _ =>
    rule72_linear (Laws.complexWith E) root_of_not_int_complex⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule73_linear [CharZero 𝕜] (L : Laws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    AntiderivRecHoldsF I P "x" rule73.conditions rule73.body rule73.result rule73.integrals := by
  refine L.linear_defined (by decide) fun env hc hv x hF => ?_
  simp only [rule73, Conds, CondVal, Values, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hT : P.powDefined (a + b * x ^ 2 + c * x ^ 4) p := by tauto
  have hn : ¬∃ k : ℤ, p = k := by tauto
  have hD : d + e * x ^ 2 ≠ 0 := by tauto
  have hr0 : I.rootDefined (c * a⁻¹) 2 := by tauto
  have hp0 : P.powDefined (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (p + 1 * 2⁻¹) := by tauto
  have hp1 : P.powDefined (e) (2 * p) := by tauto
  have hf0 : c * d ^ 2 + -1 * a * e ^ 2 ≠ 0 := by tauto
  have hz0 := L.alg.ne_zero _ _ hp0
  have hz1 := L.alg.ne_zero _ _ hp1
  obtain ⟨hTr, hs, hT1, hT2⟩ := L.next_half H hT hn
  have hTz := L.alg.ne_zero _ _ hT
  have hDs := mul_ne_zero hD hs
  have hd0 : P.pow (e) (2 * p) * (c * d ^ 2 + -1 * a * e ^ 2) ≠ 0 := (mul_ne_zero hz1 hf0)
  refine ⟨by tauto, by tauto, ?_⟩
  rw [hT2]
  clear hc hv hF
  generalize P.pow (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (p + 1 * 2⁻¹) = y0 at *
  generalize P.pow (e) (2 * p) = y1 at *
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = W at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = s at *
  generalize I.root (c * a⁻¹) 2 = q0 at *
  generalize d + e * x ^ 2 = D at *
  generalize e1 : c * d ^ 2 + -1 * a * e ^ 2 = Z at *
  field_simp
  subst e1
  ring

theorem rule73_v2fractional_real : CRule.HoldsFX rule73.heads rule73 .real :=
  ⟨by simp [Supported, rule73.heads], fun E _ =>
    rule73_linear (Laws.realWith E) root_of_not_int_real⟩

theorem rule73_v2fractional_complex : CRule.HoldsFX rule73.heads rule73 .complex :=
  ⟨by simp [Supported, rule73.heads], fun E _ =>
    rule73_linear (Laws.complexWith E) root_of_not_int_complex⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule74_linear [CharZero 𝕜] (L : Laws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    AntiderivRecHoldsF I P "x" rule74.conditions rule74.body rule74.result rule74.integrals := by
  refine L.linear_defined (by decide) fun env hc hv x hF => ?_
  simp only [rule74, Conds, CondVal, Values, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hT : P.powDefined (a + c * x ^ 4) p := by tauto
  have hn : ¬∃ k : ℤ, p = k := by tauto
  have hD : d + e * x ^ 2 ≠ 0 := by tauto
  have hr0 : I.rootDefined (c * a⁻¹) 2 := by tauto
  have hp0 : P.powDefined (c * d ^ 2 + a * e ^ 2) (p + 1 * 2⁻¹) := by tauto
  have hp1 : P.powDefined (e) (2 * p) := by tauto
  have hf0 : c * d ^ 2 + -1 * a * e ^ 2 ≠ 0 := by tauto
  have hz0 := L.alg.ne_zero _ _ hp0
  have hz1 := L.alg.ne_zero _ _ hp1
  obtain ⟨hTr, hs, hT1, hT2⟩ := L.next_half H hT hn
  have hTz := L.alg.ne_zero _ _ hT
  have hDs := mul_ne_zero hD hs
  have hd0 : P.pow (e) (2 * p) * (c * d ^ 2 + -1 * a * e ^ 2) ≠ 0 := (mul_ne_zero hz1 hf0)
  refine ⟨by tauto, by tauto, ?_⟩
  rw [hT2]
  clear hc hv hF
  generalize P.pow (c * d ^ 2 + a * e ^ 2) (p + 1 * 2⁻¹) = y0 at *
  generalize P.pow (e) (2 * p) = y1 at *
  generalize P.pow (a + c * x ^ 4) p = W at *
  generalize I.root (a + c * x ^ 4) 2 = s at *
  generalize I.root (c * a⁻¹) 2 = q0 at *
  generalize d + e * x ^ 2 = D at *
  generalize e1 : c * d ^ 2 + -1 * a * e ^ 2 = Z at *
  field_simp
  subst e1
  ring

theorem rule74_v2fractional_real : CRule.HoldsFX rule74.heads rule74 .real :=
  ⟨by simp [Supported, rule74.heads], fun E _ =>
    rule74_linear (Laws.realWith E) root_of_not_int_real⟩

theorem rule74_v2fractional_complex : CRule.HoldsFX rule74.heads rule74 .complex :=
  ⟨by simp [Supported, rule74.heads], fun E _ =>
    rule74_linear (Laws.complexWith E) root_of_not_int_complex⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule67_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule67.conditions rule67.body rule67.result rule67.integrals := by
  refine L.linear_near [] (by decide) fun env hc x hN => ?_
  simp only [rule67, Away, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hN ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  have hu0 : a + c * x ^ 4 ≠ 0 := by
    refine L.radicand (fun y => a + c * y ^ 4) _ x
      (((hasStrictDerivAt_pow 4 x).const_mul c).const_add a) (hN.mono fun y hy => hy.1) fun h0 h' => ?_
    have ha : a ≠ 0 := by tauto
    rcases mul_eq_zero.1 h' with h | h
    · exact ha (by simpa [h] using h0)
    · have hx : x = 0 := by simpa using h
      exact ha (by simpa [hx] using h0)
  obtain ⟨h2, hD⟩ := hN.self_of_nhds
  obtain ⟨he, ⟨⟨ha, h1⟩, hE⟩⟩ := hc
  have hr0 := L.root_ne h2 hu0
  have hr1 := L.root_sq _ h2
  have hs1 := L.root_sq _ h1
  have hDr := mul_ne_zero hD hr0
  have hek := mul_ne_zero he hE
  have hr3 : I.root (a + c * x ^ 4) 2 = (a + c * x ^ 4) * (I.root (a + c * x ^ 4) 2)⁻¹ := by
    rw [← div_eq_mul_inv, eq_div_iff hr0, ← sq, hr1]
  clear hN hu0
  refine ⟨by tauto, by tauto, ?_⟩
  refine Eq.trans ?_ (congrArg (· * (d + e * x ^ 2)⁻¹) hr3.symm)
  clear hr3 hr1 hDr hek h2
  generalize I.root (a + c * x ^ 4) 2 = r at *
  generalize I.root (c * a⁻¹) 2 = q at *
  obtain rfl : c = a * q ^ 2 := by rw [hs1]; field_simp
  clear hs1 h1
  generalize e1 : d + e * x ^ 2 = D at *
  generalize e2 : e + -1 * d * q = N at *
  field_simp
  subst e1 e2
  ring

theorem rule67_fractional_real : rule67.HoldsF .real := rule67_linear NearLaws.real

theorem rule67_fractional_complex : rule67.HoldsF .complex := rule67_linear NearLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `b ^ 2 - 4 a c ≠ 0` or `b c ≥ 0`: over `ℝ` the radicand is not `0` near a point where its square
root is defined. -/
theorem quartic_radicand_real (a b c x : ℝ) (ha : a ≠ 0)
    (h : b ^ 2 + -1 * 4 * a * c ≠ 0 ∨ Interp.real.lt 0 (b * c) ∨ b * c = 0)
    (hd : ∀ᶠ y in 𝓝 x, Interp.real.rootDefined (a + b * y ^ 2 + c * y ^ 4) 2) :
    a + b * x ^ 2 + c * x ^ 4 ≠ 0 := by
  refine NearLaws.real.radicand (fun y => a + b * y ^ 2 + c * y ^ 4) _ x
    ((((hasStrictDerivAt_pow 2 x).const_mul b).const_add a).add
      ((hasStrictDerivAt_pow 4 x).const_mul c)) hd fun h0 h' => ?_
  have h0 : a + b * x ^ 2 + c * x ^ 4 = 0 := h0
  have hx : x ≠ 0 := by rintro rfl; exact ha (by simpa using h0)
  have h2 : b + 2 * c * x ^ 2 = 0 := by
    have h3 : x * (b + 2 * c * x ^ 2) = 0 := by norm_num at h'; linear_combination h' / 2
    exact (mul_eq_zero.1 h3).resolve_left hx
  have h4 : a = c * x ^ 4 := by linear_combination h0 - x ^ 2 * h2
  have hc : c ≠ 0 := by rintro rfl; exact ha (by simpa using h4)
  have h5 : b * c = -(2 * (c * x) ^ 2) := by linear_combination c * h2
  have h6 : 0 < (c * x) ^ 2 := by positivity
  rcases h with h | h | h
  · exact h (by rw [h4]; linear_combination (b - 2 * c * x ^ 2) * h2)
  · have h : 0 < b * c := h
    linarith
  · linarith

/-- Over `ℂ` this holds for all `b` and `c`. -/
theorem quartic_radicand_complex (a b c x : ℂ) (ha : a ≠ 0)
    (hd : ∀ᶠ y in 𝓝 x, Interp.complex.rootDefined (a + b * y ^ 2 + c * y ^ 4) 2) :
    a + b * x ^ 2 + c * x ^ 4 ≠ 0 := by
  intro h0
  have hx : x ≠ 0 := by rintro rfl; exact ha (by simpa using h0)
  by_cases h2 : b + 2 * c * x ^ 2 = 0
  · have h4 : a = c * x ^ 4 := by linear_combination h0 - x ^ 2 * h2
    have hc : c ≠ 0 := by rintro rfl; exact ha (by simpa using h4)
    have hw : HasStrictDerivAt (fun y : ℂ => y ^ 2 - x ^ 2) (((2 : ℕ) : ℂ) * x ^ (2 - 1)) x :=
      (hasStrictDerivAt_pow 2 x).sub_const (x ^ 2)
    refine complex_square_radicand hc hw (by simpa using hx) (hd.mono fun y hy => ?_)
      (sub_self _)
    have e : a + b * y ^ 2 + c * y ^ 4 = c * (y ^ 2 - x ^ 2) ^ 2 := by
      rw [h4]; linear_combination y ^ 2 * h2
    rwa [e] at hy
  · refine NearLaws.complex.radicand (fun y => a + b * y ^ 2 + c * y ^ 4) _ x
      ((((hasStrictDerivAt_pow 2 x).const_mul b).const_add a).add
        ((hasStrictDerivAt_pow 4 x).const_mul c)) hd (fun _ h' => ?_) h0
    have h3 : x * (b + 2 * c * x ^ 2) = 0 := by norm_num at h'; linear_combination h' / 2
    exact h2 ((mul_eq_zero.1 h3).resolve_left hx)

theorem rule66_linear [CharZero 𝕜] (L : NearLaws I P)
    (U : ∀ a b c x : 𝕜, a ≠ 0 →
      (b ^ 2 + -1 * 4 * a * c ≠ 0 ∨ I.lt 0 (b * c) ∨ b * c = 0) →
      (∀ᶠ y in 𝓝 x, I.rootDefined (a + b * y ^ 2 + c * y ^ 4) 2) → a + b * x ^ 2 + c * x ^ 4 ≠ 0) :
    AntiderivRecHoldsF I P "x" rule66.conditions rule66.body rule66.result rule66.integrals := by
  refine L.linear_near [] (by decide) fun env hc x hN => ?_
  simp only [rule66, Away, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  have hu0 : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := U a b c x (by tauto) (by tauto) (hN.mono fun y hy => hy.1)
  obtain ⟨h2, hD⟩ := hN.self_of_nhds
  obtain ⟨he, ⟨⟨ha, h1⟩, hE⟩, -⟩ := hc
  have hr0 := L.root_ne h2 hu0
  have hr1 := L.root_sq _ h2
  have hs1 := L.root_sq _ h1
  have hDr := mul_ne_zero hD hr0
  have hek := mul_ne_zero he hE
  have hr3 : I.root (a + b * x ^ 2 + c * x ^ 4) 2 = (a + b * x ^ 2 + c * x ^ 4) * (I.root (a + b * x ^ 2 + c * x ^ 4) 2)⁻¹ := by
    rw [← div_eq_mul_inv, eq_div_iff hr0, ← sq, hr1]
  clear hN hu0 U
  refine ⟨by tauto, by tauto, ?_⟩
  refine Eq.trans ?_ (congrArg (· * (d + e * x ^ 2)⁻¹) hr3.symm)
  clear hr3 hr1 hDr hek h2
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = r at *
  generalize I.root (c * a⁻¹) 2 = q at *
  obtain rfl : c = a * q ^ 2 := by rw [hs1]; field_simp
  clear hs1 h1
  generalize e1 : d + e * x ^ 2 = D at *
  generalize e2 : e + -1 * d * q = N at *
  field_simp
  subst e1 e2
  ring

theorem rule66_fractional_real : rule66.HoldsF .real := rule66_linear NearLaws.real quartic_radicand_real

theorem rule66_fractional_complex : rule66.HoldsF .complex := rule66_linear NearLaws.complex
    fun a b c x ha _ => quartic_radicand_complex a b c x ha

end

end OSR.Rubi.S1_2_2_3
