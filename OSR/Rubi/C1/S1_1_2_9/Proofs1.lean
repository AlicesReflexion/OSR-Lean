module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1.Lemmas
public import OSR.Rubi.C1.S1_1_2_7.Stated
public import OSR.Rubi.C1.S1_1_2_9.Lemmas
public import OSR.Rubi.C1.S1_1_2_9.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_2_9

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem r1129c5_proof (I : Interp K) : AntiderivRecHolds I "x"
    rule5.conditions rule5.body rule5.result rule5.integrals := by
  apply Toolkit.holds_of_residual_obligations
  intro env guards t source
  have E0 : env "m"=env "n" := by
    have H := (guards (.eq (.var "m") (.var "n")) (by simp [rule5])).2.2
    simpa [eval] using H
  have E1 : ((env "d"*env "e")+(env "c"*env "f"))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.var "c") (.var "f"))) (.int (0))) (by simp [rule5])).2.2
    simpa [eval] using H
  rcases hn : I.toInt? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [rule5,Defined,eval,E0,hn] at H
  have vn := (I.toInt?_eq _ _).1 hn
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [rule5,Defined,eval,E0,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some 3 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have factor (z:K) : ((env "c"*env "e")+(env "d"*env "f"*(z^2)))=(env "c"+(env "d"*z))*(env "e"+(env "f"*z)) := by
    linear_combination -z*E1
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    normalise [rule5,Defined,eval,E0,hn,hp,i2,i3,i4] at hz
    normalise [rule5,Defined,eval,E0,hn,hp,i2,i3,i4,factor,mul_eq_zero] 
    all_goals aesop
  · normalise [rule5,Defined,eval,E0,hn,hp,i2,i3,i4,factor,mul_zpow]

theorem rule5_real : rule5.Holds .real := r1129c5_proof Interp.real

theorem rule5_complex : rule5.Holds .complex := r1129c5_proof Interp.complex

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
variable [CharZero K]

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local syntax "simplifyOnly" simpArgs : tactic
macro_rules
  | `(tactic| simplifyOnly [$xs,*]) => `(tactic| simp only [$xs,*])
set_option maxHeartbeats 1000000
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

def rule6_nondegenerate : CRule := {rule6 with
  id := rule6.id++"_nondegenerate"
  conditions := [.eq (.var "m") (.var "n"), .eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.var "c") (.var "f"))) (.int (0)), .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.var "f")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (3))))) (.int (0))]++[.ne (.app2 .mul (.var "c") (.var "e")) (.int 0)]}

omit [CharZero K] in
theorem r1129c6_proof (I : Interp K) : AntiderivHoldsUnder I "x" rule6_nondegenerate.conditions rule6_nondegenerate.body rule6_nondegenerate.result := by
  intro env guards t source
  rcases hm : I.toInt? (env "m") with _|jm
  · have H := source.self_of_nhds
    simplifyExpr [rule6,rule6_nondegenerate,Defined,eval,hm] at H
  have vm := (I.toInt?_eq _ _).1 hm
  have im : I.toInt? (env "m"+1)=some (jm+1) := (I.toInt?_eq _ _).2 (by rw [vm];push_cast;ring)
  rcases hn : I.toInt? (env "n") with _|jn
  · have H := source.self_of_nhds
    simplifyExpr [rule6,rule6_nondegenerate,Defined,eval,hn] at H
  have vn := (I.toInt?_eq _ _).1 hn
  have iN : I.toInt? (env "n"+1)=some (jn+1) := (I.toInt?_eq _ _).2 (by rw [vn];push_cast;ring)
  have castNeg : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have cast2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have cast3 : I.toInt? (3:K)=some (3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  let D : K := (env "c"*env "e")
  have dn : D≠0 := by
    have H := (guards (.ne (.app2 .mul (.var "c") (.var "e")) (.int 0)) (by simp [rule6_nondegenerate])).2.2
    simpa [eval,D] using H
  have eq0 : env "m"=env "n" := by
    have H := (guards (.eq (.var "m") (.var "n")) (by simp [rule6,rule6_nondegenerate])).2.2
    simpa [eval] using H
  have eq1 : ((env "d"*env "e")+(env "c"*env "f"))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.var "c") (.var "f"))) (.int (0))) (by simp [rule6,rule6_nondegenerate])).2.2
    simpa [eval] using H
  have eq2 : ((env "b"*env "c"*env "e")+((-1)*env "a"*env "d"*env "f"*((2*env "m")+3)))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.var "f")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (3))))) (.int (0))) (by simp [rule6,rule6_nondegenerate])).2.2
    simpa [eval] using H
  let u0 (z:K) := (env "c"+(env "d"*z))
  have ok0 (z:K) (h:Defined I (Function.update env "x" z) rule6.body) : jm<0 → u0 z≠0 := by
    simplifyExpr [rule6,rule6_nondegenerate,Defined,eval,-mul_inv_rev,hm,im,hn,iN,castNeg,cast2,cast3] at h
    simplifyExpr [u0]
    tauto
  have step0 := Lp41ShiftedPower.next (u0 t) jm (ok0 t source.self_of_nhds)
  have du0 : HasDerivAt u0 (env "d") t := by
    convert (((hasDerivAt_const t (env "c":K))).add ((((hasDerivAt_const t (env "d":K))).mul ((hasDerivAt_id' t))))) using 1
    all_goals ring
  have der0 := Lp41ShiftedPower.next_deriv du0 jm (ok0 t source.self_of_nhds)
  let u1 (z:K) := (env "e"+(env "f"*z))
  have ok1 (z:K) (h:Defined I (Function.update env "x" z) rule6.body) : jn<0 → u1 z≠0 := by
    simplifyExpr [rule6,rule6_nondegenerate,Defined,eval,-mul_inv_rev,hm,im,hn,iN,castNeg,cast2,cast3] at h
    simplifyExpr [u1]
    tauto
  have step1 := Lp41ShiftedPower.next (u1 t) jn (ok1 t source.self_of_nhds)
  have du1 : HasDerivAt u1 (env "f") t := by
    convert (((hasDerivAt_const t (env "e":K))).add ((((hasDerivAt_const t (env "f":K))).mul ((hasDerivAt_id' t))))) using 1
    all_goals ring
  have der1 := Lp41ShiftedPower.next_deriv du1 jn (ok1 t source.self_of_nhds)
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    have dom0 (lt : jm+1<0) : u0 z≠0 := ok0 z hz (by omega)
    have dom1 (lt : jn+1<0) : u1 z≠0 := ok1 z hz (by omega)
    simplifyExpr [D] at dn
    simplifyExpr [rule6,rule6_nondegenerate,Defined,eval,-mul_inv_rev,hm,im,hn,iN,castNeg,cast2,cast3]
    simplifyExpr [u0,u1] at dom0 dom1
    tauto
  · have numDer := ((((hasDerivAt_const t (env "a":K))).mul ((hasDerivAt_id' t))).mul (der0)).mul (der1)
    simplifyExpr [rule6,rule6_nondegenerate,Defined,eval,-mul_inv_rev,hm,im,hn,iN,castNeg,cast2,cast3]
    apply (numDer.mul_const D⁻¹).congr_deriv
    simplifyOnly [Pi.mul_apply,Pi.pow_apply,id_eq,step0,step1]
    simp only [←vm]
    simp only [←vn]
    apply (mul_inv_eq_iff_eq_mul₀ dn).2
    dsimp only [D,u0,u1]
    linear_combination (((-1)*(t^2)))*((env "c"+(env "d"*t))^jm)*((env "e"+(env "f"*t))^jn)*eq2 + ((((-1)*env "a"*env "c"*env "f"*t)+((-1)*env "a"*env "d"*env "f"*(t^2))))*((env "c"+(env "d"*t))^jm)*((env "e"+(env "f"*t))^jn)*eq0 + (((2*env "a"*t)+(env "a"*env "m"*t)))*((env "c"+(env "d"*t))^jm)*((env "e"+(env "f"*t))^jn)*eq1

theorem rule6_nondegenerate_real : rule6_nondegenerate.Holds .real := r1129c6_proof Interp.real

theorem rule6_nondegenerate_complex : rule6_nondegenerate.Holds .complex := r1129c6_proof Interp.complex

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted OSR.Lp48AlgebraKernels OSR.Lp49AlgebraKernels
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem r1129c3_weighted  :
    WeightedStep Interp.real rule3.conditions rule3.body rule3.integrals[0].2 _root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff6 := by
  intro env gs z w source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by simp)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ)=some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have rel := gs rule3.conditions[0] (by exact List.getElem_mem ..)
  project [rule3,weightedEnv,Defined,eval,im,i2,i1,Interp.real,_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff6,Cond.Holds] at rel
  have ratioPos := gs rule3.conditions[1] (by exact List.getElem_mem ..)
  project [rule3,weightedEnv,Defined,eval,im,i2,i1,Interp.real,_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff6,Cond.Holds] at ratioPos
  rcases hm : intValue? (env "m") with _|jm
  · project [rule3,weightedEnv,Defined,eval,im,i2,i1,Interp.real,_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff6,hm] at source
  have vm := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _|jn
  · project [rule3,weightedEnv,Defined,eval,im,i2,i1,Interp.real,_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff6,hm,hn] at source
  have vn := (intValue?_eq _ _).1 hn
  rcases hp : intValue? (env "p") with _|jp
  · project [rule3,weightedEnv,Defined,eval,im,i2,i1,Interp.real,_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff6,hm,hn,hp] at source
  have vp := (intValue?_eq _ _).1 hp
  have summn : intValue? ((env "m")+(env "n"))=some (jm+jn) := (intValue?_eq _ _).2 (by rw [vm,vn];push_cast;ring)
  project [rule3,weightedEnv,Defined,eval,im,i2,i1,Interp.real,_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff6,hm,hn,hp,summn] at source ⊢
  have hg : env "g"≠0 := by grind
  have he : env "e"≠0 := left_ne_zero_of_mul (ne_of_gt ratioPos.2)
  have fac := proportional (env "f") (env "g") (env "d") (env "e") z hg (by linear_combination -rel)
  have first (neg : jm<0) : env "f"+env "g"*z≠0 := by
    have h : env "d"+env "e"*z≠0 := by grind
    rw [fac] at h
    exact right_ne_zero_of_mul h
  obtain ⟨dom,val⟩ := sumlaw (env "f"+env "g"*z) jm jn first (by grind)
  rw [fac,mul_zpow,val]
  grind

theorem rule3_real : rule3.Holds .real := scaled (C:=_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff6) (by decide) (r1129c3_weighted)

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
/-- 1.1.2.9 #96: rewriting as the same integral. -/
theorem rubi1129r96_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule14.conditions
      rule14.body rule14.result
      rule14.integrals := by
  intro env hcs t hF
  simp [rule14, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rule14_fractional_real : rule14.HoldsF .real :=
  rubi1129r96_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule14_fractional_complex : rule14.HoldsF .complex :=
  rubi1129r96_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.9 #101: rewriting as the same integral. -/
theorem rubi1129r101_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule19.conditions
      rule19.body rule19.result
      rule19.integrals := by
  intro env hcs t hF
  simp [rule19, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rule19_fractional_real : rule19.HoldsF .real :=
  rubi1129r101_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule19_fractional_complex : rule19.HoldsF .complex :=
  rubi1129r101_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.9 #106: rewriting as the same integral. -/
theorem rubi1129r106_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule24.conditions
      rule24.body rule24.result
      rule24.integrals := by
  intro env hcs t hF
  simp [rule24, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rule24_fractional_real : rule24.HoldsF .real :=
  rubi1129r106_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule24_fractional_complex : rule24.HoldsF .complex :=
  rubi1129r106_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 1.1.2.9 #105: `(d + e x)^m / (√(f + g x) (a + c x²))` with `m + 1/2` a positive integer
is `(d + e x)^(m+1/2) / (√(d + e x) √(f + g x) (a + c x²))`. -/
theorem rule23_fractional_real : rule23.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    rule23.conditions rule23.body
      rule23.result rule23.integrals
  intro env hcs t hF
  simp [rule23, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g,
    env "m" = m at *
  simp only [K.pow_neg_one, K.pow_two, Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨⟨n, hn⟩, -⟩ := hcs
  rw [Interp.real.toInt?_eq] at hn
  obtain ⟨hD, hR, hS⟩ := hF
  have hD : ∀ᶠ x in 𝓝 t, 0 < d + e * x :=
    hD.mono fun x h => h.resolve_right fun ⟨_, hk⟩ => S1_1.not_int_of_half hn hk
  have hS : ∀ᶠ x in 𝓝 t, √(f + g * x) ≠ 0 ∧ a + c * x ^ 2 ≠ 0 := hS.mono fun x h => by
    rcases h with h | h | ⟨h, -⟩
    exacts [h, mul_ne_zero_iff.1 h.ne', mul_ne_zero_iff.1 h]
  refine ⟨⟨⟨⟨hD.mono fun x h => h.le, hR⟩, (hD.and hS).mono fun x h =>
    Or.inl ⟨Real.sqrt_ne_zero'.2 h.1, h.2.1⟩⟩, hD.mono fun x h => Or.inl h,
    hS.mono fun x h => Or.inl h.2⟩, fun Φ i1 => i1.congr_deriv ?_⟩
  exact half_shift hD.self_of_nhds hS.self_of_nhds.1 hS.self_of_nhds.2

end

section
open OSR OSR.Calculus

/-- `rubi1129r97` with the condition `c ≠ 0`. -/
def rule15_nondegenerate : CRule :=
  { rule15 with
    id := rule15.id ++ "_nondegenerate"
    conditions := [.rat (.var "m"),
    .nint (.var "m"),
    .gt (.var "m") (.int 0)] ++ [.ne (.var "c") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.9 #97: lowering `m` by 1. -/
theorem rubi1129r97Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule15_nondegenerate.conditions
      rule15_nondegenerate.body
        rule15_nondegenerate.result
      rule15_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule15_nondegenerate, rule15, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, -, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬m = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d + e * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  generalize P.pow (d + e * t) (m + (-1)) = W1 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  field_simp
  subst hz1 hz2
  grind

theorem rule15_nondegenerate_fractional_real : rule15_nondegenerate.HoldsF .real
  :=
  rubi1129r97Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule15_nondegenerate_fractional_complex : rule15_nondegenerate.HoldsF
  .complex :=
  rubi1129r97Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1129r99` with the condition `c d^2 + a e^2 ≠ 0`. -/
def rule17_nondegenerate : CRule :=
  { rule17 with
    id := rule17.id ++ "_nondegenerate"
    conditions := [.rat (.var "m"),
    .nint (.var "m"),
    .gt (.int (-1)) (.var "m")] ++ [.ne (.app2 .add (.app2 .mul (.var
      "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int
      0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.9 #99: raising `m` by 1. -/
theorem rubi1129r99Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule17_nondegenerate.conditions
      rule17_nondegenerate.body
        rule17_nondegenerate.result
      rule17_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule17_nondegenerate, rule17, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, -, hl1, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  generalize P.pow (d + e * t) (m + 1) = W1 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rule17_nondegenerate_fractional_real : rule17_nondegenerate.HoldsF .real
  :=
  rubi1129r99Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule17_nondegenerate_fractional_complex : rule17_nondegenerate.HoldsF
  .complex :=
  rubi1129r99Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi1129r102` with the condition `c ≠ 0`. -/
def rule20_nondegenerate : CRule :=
  { rule20 with
    id := rule20.id ++ "_nondegenerate"
    conditions := [.nint (.var "m"),
    .nint (.var "n"),
    .gt (.var "m") (.int 0),
    .gt (.var "n") (.int 1)] ++ [.ne (.var "c") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.9 #102: splitting into two integrals. -/
theorem rubi1129r102Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule20_nondegenerate.conditions
      rule20_nondegenerate.body
        rule20_nondegenerate.result
      rule20_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule20_nondegenerate, rule20, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨-, -, ho1, hl1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f + g * x) (n + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (f + g * t) (n + (-2)) = P.pow (f + g * t) n / (f + g * t) ^ 2 := by
    rw [K.pow_shift hbb0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + e * t) (m + (-1)) = W1 at *
  generalize P.pow (f + g * t) (n + (-2)) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize P.pow (f + g * t) n = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : f + g * t = z2 at *
  generalize hz3 : a + c * t ^ 2 = z3 at *
  field_simp
  subst hz1 hz2 hz3
  grind

theorem rule20_nondegenerate_fractional_real : rule20_nondegenerate.HoldsF
  .real :=
  rubi1129r102Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule20_nondegenerate_fractional_complex : rule20_nondegenerate.HoldsF
  .complex :=
  rubi1129r102Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi1129r103` with the condition `c ≠ 0`. -/
def rule21_nondegenerate : CRule :=
  { rule21 with
    id := rule21.id ++ "_nondegenerate"
    conditions := [.nint (.var "m"),
    .nint (.var "n"),
    .gt (.var "m") (.int 0),
    .gt (.var "n") (.int 0)] ++ [.ne (.var "c") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.9 #103: splitting into two integrals. -/
theorem rubi1129r103Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule21_nondegenerate.conditions
      rule21_nondegenerate.body
        rule21_nondegenerate.result
      rule21_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule21_nondegenerate, rule21, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨-, -, ho1, ho2, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f + g * x) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (f + g * t) (n + (-1)) = P.pow (f + g * t) n / (f + g * t) ^ 1 := by
    rw [K.pow_shift hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + e * t) (m + (-1)) = W1 at *
  generalize P.pow (f + g * t) (n + (-1)) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize P.pow (f + g * t) n = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : f + g * t = z2 at *
  generalize hz3 : a + c * t ^ 2 = z3 at *
  field_simp
  subst hz1 hz2 hz3
  grind

theorem rule21_nondegenerate_fractional_real : rule21_nondegenerate.HoldsF
  .real :=
  rubi1129r103Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule21_nondegenerate_fractional_complex : rule21_nondegenerate.HoldsF
  .complex :=
  rubi1129r103Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1129r104` with the condition `c f^2 + a g^2 ≠ 0`. -/
def rule22_nondegenerate : CRule :=
  { rule22 with
    id := rule22.id ++ "_nondegenerate"
    conditions := [.nint (.var "m"),
    .nint (.var "n"),
    .gt (.var "m") (.int 0),
    .gt (.int (-1)) (.var "n")] ++ [.ne (.app2 .add (.app2 .mul
      (.var "c") (.pow (.var "f") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "g") (.int 2))))
      (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.9 #104: splitting into two integrals. -/
theorem rubi1129r104Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule22_nondegenerate.conditions
      rule22_nondegenerate.body
        rule22_nondegenerate.result
      rule22_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule22_nondegenerate, rule22, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨-, -, ho1, hl1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f + g * x) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (f + g * t) (n + 1) = P.pow (f + g * t) n * (f + g * t) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + e * t) (m + (-1)) = W1 at *
  generalize P.pow (f + g * t) (n + 1) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize P.pow (f + g * t) n = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : f + g * t = z2 at *
  generalize hz3 : a + c * t ^ 2 = z3 at *
  generalize hw1 : c * f ^ 2 + a * g ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2 hz3
  grind

theorem rule22_nondegenerate_fractional_real : rule22_nondegenerate.HoldsF
  .real :=
  rubi1129r104Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule22_nondegenerate_fractional_complex : rule22_nondegenerate.HoldsF
  .complex :=
  rubi1129r104Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S1_1_2_7.rule10 _root_.OSR.Rubi.S1_1_2_9.rule6 _root_.OSR.Rubi.S1_1_2_9.rule26
  _root_.OSR.Rubi.S1_1_2_9.rule29
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- A positive constant factor comes out of a power. -/
theorem real_posMul (r z p : ℝ) (hr : Interp.real.lt 0 r)
    (h : PowerExt.real.powDefined (r * z) p) : PowerExt.real.powDefined z p ∧
      PowerExt.real.pow (r * z) p = PowerExt.real.pow r p * PowerExt.real.pow z p ∧
      PowerExt.real.powDefined r⁻¹ (-p) ∧ PowerExt.real.pow r⁻¹ (-p) = PowerExt.real.pow r p := by
  simp only [Interp.real] at hr
  refine ⟨?_, ?_, Or.inl (inv_pos.2 hr), ?_⟩
  · rcases h with h | ⟨h0, k, hk⟩
    · exact Or.inl (pos_of_mul_pos_right h hr.le)
    · exact Or.inr ⟨right_ne_zero_of_mul h0, k, hk⟩
  · rcases h with h | ⟨h0, k, rfl⟩
    · exact Real.mul_rpow hr.le (pos_of_mul_pos_right h hr.le).le
    · simp only [PowerCalc.real.pow_int, mul_zpow]
  · change r⁻¹ ^ (-p) = r ^ p
    rw [Real.inv_rpow hr.le, Real.rpow_neg hr.le, inv_inv]

theorem complex_posMul (r z p : ℂ) (hr : Interp.complex.lt 0 r)
    (h : PowerExt.complex.powDefined (r * z) p) : PowerExt.complex.powDefined z p ∧
      PowerExt.complex.pow (r * z) p = PowerExt.complex.pow r p * PowerExt.complex.pow z p ∧
      PowerExt.complex.powDefined r⁻¹ (-p) ∧
      PowerExt.complex.pow r⁻¹ (-p) = PowerExt.complex.pow r p := by
  obtain ⟨r, hr', rfl⟩ : ∃ s : ℝ, 0 < s ∧ r = s := ⟨r.re, hr.2.2, Complex.ext rfl hr.2.1⟩
  have hz := right_ne_zero_of_mul (PowerCalc.complex.ne_zero _ _ h)
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr'.ne'
  have hs : (r : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hr')
  refine ⟨?_, ?_, Or.inl (by rw [← Complex.ofReal_inv]; exact Or.inl (by simpa using hr')), ?_⟩
  · rcases h with h | ⟨-, k, hk⟩
    · refine Or.inl ?_
      rw [Complex.mem_slitPlane_iff] at h ⊢
      simpa [hr', hr'.ne'] using h
    · exact Or.inr ⟨hz, k, hk⟩
  · change ((r : ℂ) * z) ^ p = (r : ℂ) ^ p * z ^ p
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr0 hz), Complex.cpow_def_of_ne_zero hr0,
      Complex.cpow_def_of_ne_zero hz, Complex.log_ofReal_mul hr' hz, ← Complex.exp_add,
      Complex.ofReal_log hr'.le]
    ring_nf
  · change ((r : ℂ)⁻¹) ^ (-p) = (r : ℂ) ^ p
    rw [Complex.inv_cpow _ _ (Complex.mem_slitPlane_iff_arg.1 hs).1, Complex.cpow_neg, inv_inv]

theorem real_posDefined (r p : ℝ) (h : Interp.real.lt 0 r) :
    PowerExt.real.powDefined r p := Or.inl h

theorem complex_posDefined (r p : ℂ) (h : Interp.complex.lt 0 r) :
    PowerExt.complex.powDefined r p := Or.inl (Or.inl h.2.2)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S1_1_2_7.rule10 _root_.OSR.Rubi.S1_1_2_9.rule6 _root_.OSR.Rubi.S1_1_2_9.rule26
  _root_.OSR.Rubi.S1_1_2_9.rule29
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.9 #3: `d + e x = (e / g) (f + g x)` when `e f = d g` and `e / g > 0`. -/
theorem r1129c3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (posMul : ∀ r z p : 𝕜, I.lt 0 r → P.powDefined (r * z) p → P.powDefined z p ∧
      P.pow (r * z) p = P.pow r p * P.pow z p ∧ P.powDefined r⁻¹ (-p) ∧
        P.pow r⁻¹ (-p) = P.pow r p)
    (posDefined : ∀ r p : 𝕜, I.lt 0 r → P.powDefined r p) :
    AntiderivRecHoldsF I P "x" rule3.conditions rule3.body
      rule3.result rule3.integrals := by
  intro env hcs t hF
  simp [rule3, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hrel, hg, hr⟩ := hcs
  have hg := K.ne_of_closed_neg_one hg
  obtain ⟨⟨hL, hM⟩, hA⟩ := hF
  have hs (x : 𝕜) : d + e * x = e * g⁻¹ * (f + g * x) := by
    field_simp
    linear_combination -hrel
  have hp (x : 𝕜) (h : P.powDefined (d + e * x) m) := posMul _ _ _ hr (hs x ▸ h)
  have hc (x : 𝕜) (h₁ : P.powDefined (d + e * x) m) (h₂ : P.powDefined (f + g * x) n) := by
    simpa using combine _ m n 1 (hp x h₁).1 h₂
  refine ⟨⟨(hL.and hM).mono fun x h => (hc x h.1 h.2).1, hA⟩, fun Φ h1 =>
    ⟨⟨Or.inl hg, posDefined _ _ hr⟩, ?_⟩⟩
  convert h1.const_mul (P.pow (e * g⁻¹) m) using 1
  rw [(hc t hL.self_of_nhds hM.self_of_nhds).2, hs, (hp t hL.self_of_nhds).2.1]
  ring

theorem rule3_fractional_real : rule3.HoldsF .real :=
  r1129c3_holdsF Interp.real PowerExt.real PowerCalc.real
    Toolkit.real_pow_add_mul_intCast real_posMul real_posDefined

theorem rule3_fractional_complex : rule3.HoldsF .complex :=
  r1129c3_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    Toolkit.complex_pow_add_mul_intCast complex_posMul complex_posDefined

omit [CharZero 𝕜] in
/-- 1.1.2.9 #5: `(c + d x)^m (e + f x)^m = (c e + d f x^2)^m` when `d e + c f = 0`. -/
theorem r1129c5_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r) :
    AntiderivRecHoldsF I P "x" rule5.conditions rule5.body
      rule5.result rule5.integrals := by
  intro env hcs t hF
  simp [rule5, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨rfl, hrel, h1, h2⟩ := hcs
  obtain ⟨⟨hL, hM⟩, hA⟩ := hF
  have hs (x : 𝕜) : c * e + d * f * x ^ 2 = (c + d * x) * (e + f * x) := by
    linear_combination -x * hrel
  have hp (x : 𝕜) := product c e d f x m h1 h2 (by linear_combination hrel)
  simp only [hs]
  refine ⟨⟨(hL.and hM).mono fun x h => (hp x h.1 h.2).1, hA⟩, fun Φ h3 => ?_⟩
  rwa [(hp t hL.self_of_nhds hM.self_of_nhds).2] at h3

theorem rule5_fractional_real : rule5.HoldsF .real :=
  r1129c5_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_pow_product

theorem rule5_fractional_complex : rule5.HoldsF .complex :=
  r1129c5_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_pow_product

omit [CharZero 𝕜] in
/-- 1.1.2.9 #6: the integral has one term when `d e + c f = 0` and `b c e = a d f (2 m + 3)`. -/
theorem r1129c6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" rule6_nondegenerate.conditions
      rule6_nondegenerate.body
      rule6_nondegenerate.result := by
  intro env hcs t hF
  simp [rule6_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, h1, h2, hc, he⟩ := hcs
  obtain ⟨hL, hM⟩ := hF
  have hL0 := K.ne_zero _ _ hL.self_of_nhds
  have hM0 := K.ne_zero _ _ hM.self_of_nhds
  have hLi := hL.mono fun x h => K.defined_add_one h
  have hMi := hM.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hLi, hMi⟩, Or.inl ⟨hc, he⟩⟩, ?_⟩
  refine (((((hasDerivAt_id' t).const_mul a).mul (K.hasDerivAt_affine hLi.self_of_nhds)).mul
    (K.hasDerivAt_affine hMi.self_of_nhds)).mul_const _).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one m hL0, K.pow_add_one m hM0]
  have key : a * ((c + d * t) * (e + f * t) +
      t * (m + 1) * (d * (e + f * t) + f * (c + d * t))) = c * e * (a + b * t ^ 2) := by
    linear_combination a * t * (m + 2) * h1 - t ^ 2 * h2
  generalize P.pow (c + d * t) m = X
  generalize P.pow (e + f * t) m = Y
  trans X * Y * (a * ((c + d * t) * (e + f * t) +
      t * (m + 1) * (d * (e + f * t) + f * (c + d * t)))) / (c * e)
  · generalize c + d * t = z at hL0 ⊢
    generalize e + f * t = w at hM0 ⊢
    field_simp
    ring
  · rw [key]
    field_simp

theorem rule6_nondegenerate_fractional_real : rule6_nondegenerate.HoldsF .real :=
  r1129c6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule6_nondegenerate_fractional_complex : rule6_nondegenerate.HoldsF .complex :=
  r1129c6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule7_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body rule7.result rule7.integrals := by
  refine L.reduction (derivative% rule7) rfl (by decide) fun env hc x hF => ?_
  simp only [rule7, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "e" = e, env "f" = f, env "n" = n,
      env "a" = a, env "b" = b at *
  obtain ⟨rfl, hq1, Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : c = -(d * e) / f := (eq_div_iff (H4)).2 (by linear_combination hq1)
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := -(d * e) / f + d * x) (e := m + 1) (r := P.pow (-(d * e) / f + d
      * x) m * (-(d * e) / f + d * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e + f * x) (e := m + 1) (r := P.pow (e + f * x) m * (e + f
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := -(d * e) / f + d * x) (e := m + 1 + -1) (r := P.pow (-(d * e) / f + d
      * x) m) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := e + f * x) (e := m + 1 + -1) (r := P.pow (e + f * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : 2 * (-(d * e) / f) * d * e * f * (m + 1) ≠ 0 := by
    rw [show 2 * (-(d * e) / f) * d * e * f * (m + 1) = (-2) * (m + 1) * d ^ 2
        * e ^ 2 by (field_simp)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (pow_ne_zero _ H2))
        (pow_ne_zero _ H3)
  refine ⟨⟨hp1.1, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, hn2⟩, ?_⟩
  have hn3 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (-(d * e) / f + d * x) m = X1 at *
  generalize P.pow (e + f * x) m = X2 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule7_fractional_real : rule7.HoldsF .real := rule7_reduction Laws.real .real

theorem rule7_fractional_complex : rule7.HoldsF .complex := rule7_reduction Laws.complex .complex

theorem rule13_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule13.conditions rule13.body rule13.result rule13.integrals := by
  refine L.reduction (derivative% rule13) rfl (by decide) fun env hc x hF => ?_
  simp only [rule13, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, Ho1, Ho2, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.int_pow (v := a + c * x ^ 2) (e := (k1 : 𝕜)) (r := (a + c
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H5)
      (by ring) (rfl)
  have hz1 : (d + e * x) ^ (2 * k1) = ((d + e
      * x) ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow.ne_zero _ _ H6) 2 0 (by ring)
          (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hb1 : (d + e * x) ^ (2 * k1) = ((d + e * x) ^ k1) ^ 2 := hz1
  have hp3 := L.shift (v := d + e * x) (e := m + 2 * (k1 : 𝕜)) (r := P.pow (d + e * x) m
      * ((d + e * x) ^ k1) ^ 2) 1 (2 * k1) H6 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g
      * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz2 : e ^ (2 * k1) = (e ^ k1) ^ 2 := zpow_shift (n := k1) H2 2 0 (by ring)
      (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp5 := L.int_pow (v := e) (e := 2 * (k1 : 𝕜)) (r := (e ^ k1) ^ 2) (2 * k1) (H2)
      (by push_cast; ring) (hz2)
  have hz3 : (d + e * x) ^ (2 * k1 - 1) = ((d + e * x) ^ k1) ^ 2 * (d + e
      * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H6) 2 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb2 : (d + e * x) ^ (2 * k1 - 1) = ((d + e * x) ^ k1) ^ 2 * (d + e * x)⁻¹ := hz3
  have hp6 := L.shift (v := d + e * x) (e := m + 2 * (k1 : 𝕜) + -1) (r := P.pow (d + e * x) m
      * (((d + e * x) ^ k1) ^ 2 * (d + e * x)⁻¹)) 1 (2 * k1 - 1) H6 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := f + g * x) (e := n + 1 + -1) (r := P.pow (f + g * x) n) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.int_pow (v := d + e * x) (e := 2 * (k1 : 𝕜)) (r := ((d + e * x) ^ k1) ^ 2) (2
      * k1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz1)
  have hp9 := L.int_pow (v := d + e * x) (e := 2 * (k1 : 𝕜) + -1 * 1) (r := ((d + e
      * x) ^ k1) ^ 2 * (d + e * x)⁻¹) (2 * k1 - 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2]
  refine ⟨⟨⟨H6, H7⟩, ⟨⟨hp5.1, hp1.1⟩, hp2.1, hp8.1⟩, hp2.1, hp9.1⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, hp4.1⟩,
      hp5.1, mul_ne_zero (mul_ne_zero (H3) (pow_ne_zero _ ((zpow_ne_zero k1 H2)))) (H1)⟩, hp5.1,
      mul_ne_zero (mul_ne_zero (H3) (pow_ne_zero _ ((zpow_ne_zero k1 H2)))) (H1)⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize (a + c * x ^ 2) ^ k1 = X3 at *
  generalize c ^ k1 = X4 at *
  generalize (d + e * x) ^ k1 = X5 at *
  generalize e ^ k1 = X6 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + n + 2 * (k1 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule13_fractional_real : rule13.HoldsF .real := rule13_reduction Laws.real

theorem rule13_fractional_complex : rule13.HoldsF .complex := rule13_reduction Laws.complex

end

end OSR.Rubi.S1_1_2_9

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_1_2_9.rule6_complex : OSR.Rubi.S1_1_2_9.rule6.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_1_2_9.rule6_nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.var "e")) (.int 0))]
    (by simp [OSR.Rubi.S1_1_2_9.rule6, OSR.Rubi.S1_1_2_9.rule6_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.var "c") (.var "f"))) (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule6])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3)))) (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule6])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule6])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule6])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_2_9.rule6_nondegenerate_complex

theorem OSR.Rubi.S1_1_2_9.rule6_fractional_complex : OSR.Rubi.S1_1_2_9.rule6.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_9.rule6_nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.var "e")) (.int 0))]
    (by simp [OSR.Rubi.S1_1_2_9.rule6, OSR.Rubi.S1_1_2_9.rule6_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.var "c") (.var "f"))) (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule6])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3)))) (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule6])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule6])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule6])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_2_9.rule6_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_9.rule6_fractional_real : OSR.Rubi.S1_1_2_9.rule6.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_9.rule6_nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.var "e")) (.int 0))]
    (by simp [OSR.Rubi.S1_1_2_9.rule6, OSR.Rubi.S1_1_2_9.rule6_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.var "c") (.var "f"))) (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule6])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3)))) (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule6])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule6])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule6])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_2_9.rule6_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_2_9.rule6_real : OSR.Rubi.S1_1_2_9.rule6.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_2_9.rule6_nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.var "e")) (.int 0))]
    (by simp [OSR.Rubi.S1_1_2_9.rule6, OSR.Rubi.S1_1_2_9.rule6_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.var "c") (.var "f"))) (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule6])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3)))) (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule6])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule6])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S1_1_2_9.rule6])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_2_9.rule6_nondegenerate_real

theorem OSR.Rubi.S1_1_2_9.rule20_fractional_complex : OSR.Rubi.S1_1_2_9.rule20.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_9.rule20_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_9.rule20, OSR.Rubi.S1_1_2_9.rule20_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_9.rule20_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_9.rule20_fractional_real : OSR.Rubi.S1_1_2_9.rule20.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_9.rule20_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_9.rule20, OSR.Rubi.S1_1_2_9.rule20_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_9.rule20_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_2_9.rule21_fractional_complex : OSR.Rubi.S1_1_2_9.rule21.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_9.rule21_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_9.rule21, OSR.Rubi.S1_1_2_9.rule21_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_9.rule21_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_9.rule21_fractional_real : OSR.Rubi.S1_1_2_9.rule21.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_9.rule21_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_9.rule21, OSR.Rubi.S1_1_2_9.rule21_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_9.rule21_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_2_9.rule15_fractional_complex : OSR.Rubi.S1_1_2_9.rule15.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_9.rule15_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_9.rule15, OSR.Rubi.S1_1_2_9.rule15_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_9.rule15_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_9.rule15_fractional_real : OSR.Rubi.S1_1_2_9.rule15.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_9.rule15_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_9.rule15, OSR.Rubi.S1_1_2_9.rule15_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_9.rule15_nondegenerate_fractional_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_2_9

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule1_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule1, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "e" = e, env "f" = f, env "n" = n,
      env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨hq1, Ho1, Ho2, -, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hs_1 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = (-(b * c ^ 2) / d ^ 2 * c⁻¹ + b * d⁻¹ * x)
      * (c + d * x) := by field_simp; ring
  have hc_1 : (∃ k : ℤ, p = k) ∨ (I.lt 0 (-(b * c) / d ^ 2) ∧ I.lt 0 c) := by
    rcases Ho1 with h | hHo1
    · exact Or.inl h
    rcases Ho2 with h | hHo2
    · exact Or.inl h
    refine Or.inr ⟨?_, ?_⟩
    · rw [show -(b * c) / d ^ 2 = (-(b * c ^ 2) / d ^ 2) * c⁻¹ by (field_simp)]
      exact (L.lt_mul _ _ hHo1 (L.lt_inv _ hHo2))
    · exact hHo2
  have hj1 := L.conj (-(b * c ^ 2) / d ^ 2 * c⁻¹ + b * d⁻¹ * x) (c + d * x) (-(b
      * c) / d ^ 2) c p hc_1 (by field_simp; ring)
  have hj1d := hj1.1.1 (by rw [← hs_1]; exact H12)
  have hp1 : P.powDefined (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p ∧ P.pow (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) p = P.pow (-(b * c ^ 2) / d ^ 2 * c⁻¹ + b * d⁻¹ * x) p * P.pow (c + d * x) p :=
      ⟨H12, by rw [hs_1, hj1.2 (by rw [← hs_1]; exact H12)]⟩
  have hp2 := L.shift₂ (v := c + d * x) (e := m + p) (r := P.pow (c + d * x) m * P.pow (c + d
      * x) p) 1 1 0 H10 hj1d.2
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨hp2.1, H11⟩, ⟨H1, H2⟩, hj1d.1⟩, ?_⟩
  ring

theorem rule1_fractional_real : rule1.HoldsF .real := rule1_linear NearLaws.real

theorem rule1_fractional_complex : rule1.HoldsF .complex := rule1_linear NearLaws.complex

theorem rule2_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body rule2.result rule2.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule2, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : f = d * g / e := (eq_div_iff (H1)).2 (by linear_combination hq1)
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hz1 : e ^ (-k1) = (e ^ k1)⁻¹ := zpow_shift (n := k1) H1 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp1 := L.int_pow (v := d * g / e + g * x) (e := (k1 : 𝕜)) (r := g ^ k1 * (d + e * x) ^ k1
      * (e ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show d * g / e + g * x = g * (d + e * x) * e ^ (-1 : ℤ) by (field_simp), mul_zpow,
          mul_zpow, ← zpow_mul e, show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hp2 := L.int_pow (v := g * e⁻¹) (e := (k1 : 𝕜)) (r := g ^ k1
      * (e ^ k1)⁻¹) k1 (mul_ne_zero (H3) (inv_ne_zero (H1)))
      (by ring) (by
      rw [show g * e⁻¹ = g * e ^ (-1 : ℤ) by (field_simp), mul_zpow, ← zpow_mul e,
          show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hb1 : (d + e * x) ^ k1 = (d + e * x) ^ k1 := rfl
  have hp3 := L.shift (v := d + e * x) (e := m + (k1 : 𝕜)) (r := P.pow (d + e * x) m * (d + e
      * x) ^ k1) 1 k1 H8 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨hp3.1, H10⟩, ⟨H1, hp2.1⟩, ?_⟩
  ring

theorem rule2_fractional_real : rule2.HoldsF .real := rule2_linear Laws.real

theorem rule2_fractional_complex : rule2.HoldsF .complex := rule2_linear Laws.complex

theorem rule9_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule9.conditions rule9.body rule9.result rule9.integrals := by
  refine L.linear_near [] (by decide) fun env hc x hN => ?_
  simp only [rule9, Away, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨hq1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : c = -(d * e) / f := (eq_div_iff (H4)).2 (by linear_combination hq1)
  have hF := hN.self_of_nhds
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hr1 : -(d * e) / f + d * x ≠ 0 := L.radicand_linear (a := -(d
      * e) / f) (b := d) (f := fun y => -(d * e) / f + d * y)
      (hN.mono fun y hy => by
      obtain ⟨⟨H, _⟩, _⟩ := hy
      exact H) (fun y => by ring) H2
  have hr2 : e + f * x ≠ 0 := L.radicand_linear (a := e) (b := f) (f := fun y => e + f * y)
      (hN.mono fun y hy => by
      obtain ⟨⟨_, H⟩, _⟩ := hy
      exact H) (fun y => by ring) H4
  have hn1 : I.root (-(d * e) / f + d * x) 2 * I.root (e + f * x) 2 ≠ 0 := by
    rw [show I.root (-(d * e) / f + d * x) 2 * I.root (e + f * x) 2 = I.root (-(d * e) / f + d
        * x) 2 * I.root (e + f * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne H6 hr1)) ((L.root_ne H7 hr2))
  refine ⟨⟨⟨⟨H6, H7⟩, hn1⟩, ⟨H6, H7⟩, mul_ne_zero (hn1) (H8)⟩, ⟨H5, H5⟩, ?_⟩
  have hq_1 : f * I.root (-(d * e) / f + d * x) 2 ^ 2 = -(d * e) + d * f * x := by
    rw [L.root_sq _ H6]; field_simp
  have hx1 : I.root (-(d * e) / f + d * x) 2 ≠ 0 := (L.root_ne H6 hr1)
  have hx2 : I.root (e + f * x) 2 ≠ 0 := (L.root_ne H7 hr2)
  linear_combination (norm := (field_simp; ring))
      (-I.root (-(d * e) / f + d * x) 2 / (I.root (e + f * x) 2 * (a + b * x ^ 2)))
          * L.root_sq _ H7 + ((-e - f * x) / (f * I.root (-(d * e) / f + d * x) 2 * I.root (e + f
          * x) 2 * (a + b * x ^ 2))) * hq_1

theorem rule9_fractional_real : rule9.HoldsF .real := rule9_linear NearLaws.real

theorem rule9_fractional_complex : rule9.HoldsF .complex := rule9_linear NearLaws.complex

end

end OSR.Rubi.S1_1_2_9
