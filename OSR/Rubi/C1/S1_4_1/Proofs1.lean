module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1_1_1.Proofs1
public import OSR.Rubi.C1.S1_4_1.Stated
public import OSR.Rule
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MiscellaneousAlgebraic
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction
public import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.4.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_4_1

section
open OSR OSR.Calculus

def rule2_nondegenerate : CRule := {rule2 with
  id := rule2.id ++ "_nondegenerate", conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (0)), .int (.var "p")] ++ [.ne (.var "d") (.int 0),.ne (.var "e") (.int 0)]}

def rule16_nondegenerate : CRule := {rule16 with
  id := rule16.id ++ "_nondegenerate", conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int (2))) (.var "C"))) (.int (0)), .ge (.int (-1)) (.var "m")] ++ [.ne (.var "b") (.int 0)]}

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted OSR.Lp48AlgebraKernels OSR.Lp49AlgebraKernels
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

omit [CharZero K] in
theorem r141c2Nondeg_weighted (I : Interp K) :
    WeightedStep I rule2_nondegenerate.conditions rule2_nondegenerate.body rule2_nondegenerate.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i1 : I.toInt? (1:K)=some (1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have rel := gs rule2_nondegenerate.conditions[0] (by exact List.getElem_mem ..)
  project [rule2_nondegenerate,rule2,weightedEnv,Defined,eval,im,i2,i1,Cond.Holds] at rel
  have hd := gs rule2_nondegenerate.conditions[2] (by exact List.getElem_mem ..)
  project [rule2_nondegenerate,rule2,weightedEnv,Defined,eval,im,i2,i1,Cond.Holds] at hd
  have he := gs rule2_nondegenerate.conditions[3] (by exact List.getElem_mem ..)
  project [rule2_nondegenerate,rule2,weightedEnv,Defined,eval,im,i2,i1,Cond.Holds] at he
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rule2_nondegenerate,rule2,weightedEnv,Defined,eval,im,i2,i1,hp] at source
  have vp := (I.toInt?_eq _ _).1 hp
  rcases hq : I.toInt? (env "q") with _|jq
  · project [rule2_nondegenerate,rule2,weightedEnv,Defined,eval,im,i2,i1,hp,hq] at source
  have vq := (I.toInt?_eq _ _).1 hq
  have sumpq : I.toInt? ((env "p")+(env "q"))=some (jp+jq) := (I.toInt?_eq _ _).2 (by rw [vp,vq];push_cast;ring)
  project [rule2_nondegenerate,rule2,weightedEnv,Defined,eval,im,i2,i1,hp,hq,sumpq] at source ⊢
  have fac := split_quadratic (env "a") (env "b") (env "c") (env "d") (env "e") z hd he rel
  have parts (h : jp<0) : env "d"+env "e"*z≠0 ∧ env "a"*(env "d")⁻¹+env "c"*(env "e")⁻¹*z≠0 := by
    have hh : env "a"+env "b"*z+env "c"*z^2≠0 := by grind
    rw [fac] at hh
    exact ⟨left_ne_zero_of_mul hh,right_ne_zero_of_mul hh⟩
  obtain ⟨dom,val⟩ := sumlaw (env "d"+env "e"*z) jp jq (fun h => (parts h).1) (by grind)
  rw [fac,mul_zpow,val]
  grind

theorem rule2_nondegenerate_real : rule2_nondegenerate.Holds .real := single (r141c2Nondeg_weighted _)

theorem rule2_nondegenerate_complex : rule2_nondegenerate.Holds .complex := single (r141c2Nondeg_weighted _)

omit [CharZero K] in
theorem r141c16Nondeg_weighted (I : Interp K) :
    WeightedStep I rule16_nondegenerate.conditions rule16_nondegenerate.body rule16_nondegenerate.integrals[0].2 _root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff3 := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i1 : I.toInt? (1:K)=some (1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have rel := gs rule16_nondegenerate.conditions[0] (by exact List.getElem_mem ..)
  project [rule16_nondegenerate,rule16,weightedEnv,Defined,eval,im,i2,i1,_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff3,Cond.Holds] at rel
  have hb := gs rule16_nondegenerate.conditions[2] (by exact List.getElem_mem ..)
  project [rule16_nondegenerate,rule16,weightedEnv,Defined,eval,im,i2,i1,_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff3,Cond.Holds] at hb
  rcases hm : I.toInt? (env "m") with _|jm
  · project [rule16_nondegenerate,rule16,weightedEnv,Defined,eval,im,i2,i1,_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff3,hm] at source
  have vm := (I.toInt?_eq _ _).1 hm
  have summ1 : I.toInt? ((env "m")+1)=some (jm+(1:ℤ)) := (I.toInt?_eq _ _).2 (by rw [vm];push_cast;ring)
  project [rule16_nondegenerate,rule16,weightedEnv,Defined,eval,im,i2,i1,_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff3,hm,summ1] at source ⊢
  have fac := reduce_quadratic (env "a") (env "b") (env "A") (env "B") (env "C") (env "v") rel
  obtain ⟨dom,val⟩ := sumlaw (env "a"+env "b"*env "v") jm 1 (by grind) (by omega)
  rw [val,zpow_one]
  refine ⟨hb,?_,?_⟩
  · grind
  · field_simp [hb]
    linear_combination w*(env "a"+env "b"*env "v")^jm*fac

theorem rule16_nondegenerate_real : rule16_nondegenerate.Holds .real := scaled (C:=_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff3) (by decide) (r141c16Nondeg_weighted _)

theorem rule16_nondegenerate_complex : rule16_nondegenerate.Holds .complex := scaled (C:=_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff3) (by decide) (r141c16Nondeg_weighted _)

theorem r141c18_weighted  :
    WeightedStep Interp.real rule18.conditions rule18.body rule18.integrals[0].2 _root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff4 := by
  intro env gs z w source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by simp)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ)=some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)
  have doubled := gs rule18.conditions[0] (by exact List.getElem_mem ..)
  project [rule18,weightedEnv,Defined,eval,im,i2,i1,Interp.real,_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff4,Cond.Holds] at doubled
  have negated := gs rule18.conditions[1] (by exact List.getElem_mem ..)
  project [rule18,weightedEnv,Defined,eval,im,i2,i1,Interp.real,_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff4,Cond.Holds] at negated
  have rel := gs rule18.conditions[2] (by exact List.getElem_mem ..)
  project [rule18,weightedEnv,Defined,eval,im,i2,i1,Interp.real,_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff4,Cond.Holds] at rel
  have lt := gs rule18.conditions[4] (by exact List.getElem_mem ..)
  project [rule18,weightedEnv,Defined,eval,im,i2,i1,Interp.real,_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff4,Cond.Holds] at lt
  have nonzero := gs rule18.conditions[5] (by exact List.getElem_mem ..)
  project [rule18,weightedEnv,Defined,eval,im,i2,i1,Interp.real,_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff4,Cond.Holds] at nonzero
  rcases hn : intValue? (env "n") with _|jn
  · project [rule18,weightedEnv,Defined,eval,im,i2,i1,Interp.real,_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff4,hn] at source
  have vn := (intValue?_eq _ _).1 hn
  rcases hm : intValue? (env "m") with _|jm
  · project [rule18,weightedEnv,Defined,eval,im,i2,i1,Interp.real,_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff4,hn,hm] at source
  have vm := (intValue?_eq _ _).1 hm
  have dbl : intValue? (env "j")=some (2*jn) := (intValue?_eq _ _).2 (by rw [doubled,vn];push_cast;ring)
  have vn2 : intValue? (env "p")=some (-jm) := (intValue?_eq _ _).2 (by push_cast; rw [negated,vm])
  have vmneg : intValue? (-env "m")=some (-jm) := (intValue?_eq _ _).2 (by rw [vm];push_cast;rfl)
  project [rule18,weightedEnv,Defined,eval,im,i2,i1,Interp.real,_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff4,hn,hm,dbl,vn2,vmneg] at source ⊢
  rw [twice z jn] at source ⊢
  have hd : env "d"≠0 := by linarith
  have hb : env "b"≠0 := by intro h; rw [h] at nonzero; norm_num at nonzero
  have fac := conjugate_factor (env "a") (env "b") (env "c") (env "d") (z^jn) hb (by linear_combination rel)
  have hL : -(env "b"^2)*(env "d")⁻¹≠0 := mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hb)) (inv_ne_zero hd)
  obtain ⟨dom,val⟩ := conjugate_power (env "a"+env "b"*z^jn) (env "a"+ -(env "b"*z^jn)) (env "c"+env "d"*(z^jn)^2) (-(env "b"^2)*(env "d")⁻¹) jm fac (by grind) (by grind)
  simp only [neg_mul,zpow_neg] at val
  have weighted := congrArg (fun x : ℝ => w*x) val
  grind

theorem rule18_real : rule18.Holds .real := scaled (C:=_root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff4) (by decide) (r141c18_weighted)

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

/-- RUBI 1.1.1.7 #6 when 2 b1 b2 n (p + 1) ≠ 0 -/
def rule26_nondegenerate : CRule where
  id := "integration.rubi_1_1_1_7_r6_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:6"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b1")) (.var "b2")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1))))
  independent := ["a1", "b1", "a2", "b2", "m", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b1")) (.var "b2")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 7230
  description := "RUBI 1.1.1.7 #6 when 2 b1 b2 n (p + 1) ≠ 0"
  provenance := S1.Helpers.integrationRec44_migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:6" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#6"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.1.7 #6** with `2 b1 b2 n (p + 1) ≠ 0`. -/
theorem rubi1117r6Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" rule26_nondegenerate.conditions rule26_nondegenerate.body rule26_nondegenerate.result := by
  intro env hc t hF
  have hW : (2 * env "b1" * env "b2" * env "n" * (env "p" + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b1")) (.var "b2")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rule26_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have h1 : env "a2" * env "b1" + env "a1" * env "b2" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rule26_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have h2 : env "m" + -1 * 2 * env "n" + 1 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rule26_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkn : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule26_nondegenerate, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule26_nondegenerate, Defined, eval, hkp] at h
  have hn : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkm : I.toInt? (env "m") = some (2 * j - 1) :=
    (I.toInt?_eq _ _).2 (by rw [show env "m" = 2 * env "n" - 1 by linear_combination h2, hn]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule26_nondegenerate.body →
      (2 * j - 1 < 0 → w ≠ 0) ∧ (q < 0 → (env "a1" + env "b1" * w ^ j) ≠ 0) ∧ (q < 0 → (env "a2" + env "b2" * w ^ j) ≠ 0) := by
    intro w h
    simp [rule26_nondegenerate, Defined, eval, hkm, hkn, hkp] at h
    exact ⟨fun hj => h.1.1 (by omega), h.1.2.2, h.2.2⟩
  have hDG : ∀ w, (2 * j - 1 < 0 → w ≠ 0) → (q < 0 → (env "a1" + env "b1" * w ^ j) ≠ 0) → (q < 0 → (env "a2" + env "b2" * w ^ j) ≠ 0) →
      Defined I (Function.update env "x" w) rule26_nondegenerate.result := by
    intro w h1 h2 h3
    simp [rule26_nondegenerate, Defined, eval, hkn, hkp1, Toolkit.toInt_neg_one, hW]
    exact ⟨⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩, fun h => h1 (by omega),
      fun h => h3 (by omega)⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2.1 (hD w hw).2.2
  · have hE : ∀ w, eval I (Function.update env "x" w) rule26_nondegenerate.result =
        (env "a1" + env "b1" * w ^ j) ^ (q + 1) * (env "a2" + env "b2" * w ^ j) ^ (q + 1) * (2 * env "b1" * env "b2" * env "n" * (env "p" + 1))⁻¹ := by
      intro w
      simp [rule26_nondegenerate, eval, hkn, hkp1, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rule26_nondegenerate.body =
        t ^ (2 * j - 1) * (env "a1" + env "b1" * t ^ j) ^ q * (env "a2" + env "b2" * t ^ j) ^ q := by
      simp [rule26_nondegenerate, eval, hkm, hkn, hkp]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rule26_nondegenerate.result) =
        fun w => (env "a1" + env "b1" * w ^ j) ^ (q + 1) * (env "a2" + env "b2" * w ^ j) ^ (q + 1) * (2 * env "b1" * env "b2" * env "n" * (env "p" + 1))⁻¹ from funext hE]
    have hx : t ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (ht.1 (by omega))
      · exact Or.inr (by omega)
    have hu1 : (env "a1" + env "b1" * t ^ j) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2.1 (by omega))
      · exact Or.inr (by omega)
    have hu10 : (env "a1" + env "b1" * t ^ j) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2.1 h)
      · exact Or.inr (by omega)
    have hu2 : (env "a2" + env "b2" * t ^ j) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2.2 (by omega))
      · exact Or.inr (by omega)
    have hu20 : (env "a2" + env "b2" * t ^ j) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2.2 h)
      · exact Or.inr (by omega)
    have key : t ^ (j - 1) * t ^ j = t ^ (2 * j - 1) := by
      rw [← zpow_add' (Or.inr (Or.inl (by omega)))]
      congr 1
      ring
    have hin1 : HasDerivAt (fun w => env "a1" + env "b1" * w ^ j)
        (env "b1" * ((j : 𝕜) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t hx).const_mul (env "b1")).const_add (env "a1")
    have hin2 : HasDerivAt (fun w => env "a2" + env "b2" * w ^ j)
        (env "b2" * ((j : 𝕜) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t hx).const_mul (env "b2")).const_add (env "a2")
    refine (((HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hu1) hin1).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hu2) hin2)).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hu10, Toolkit.zpow_add_one_of _ _ hu20]
    generalize (env "a1" + env "b1" * t ^ j) ^ q = X1
    generalize (env "a2" + env "b2" * t ^ j) ^ q = X2
    generalize t ^ (j - 1) = R at key ⊢
    generalize t ^ (2 * j - 1) = M at key ⊢
    generalize t ^ j = T at key ⊢
    simp only [hn, hp] at hW ⊢
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ hW]
    linear_combination (((q : 𝕜) + 1) * j * X1 * X2 * R) * h1 +
      (((q : 𝕜) + 1) * j * X1 * X2 * 2 * env "b1" * env "b2") * key

theorem rule26_nondegenerate_real : rule26_nondegenerate.Holds .real :=
  rubi1117r6Nondeg_holds Interp.real

theorem rule26_nondegenerate_complex : rule26_nondegenerate.Holds .complex :=
  rubi1117r6Nondeg_holds Interp.complex

end

section
open Calculus

/-- RUBI 1.4.1, Toolkit.Statements.Helpers.integrationRecovered_source rule 26 (OSR legacy ID). -/
def rule26_source : CRule := { rule26 with
  id := "integration.source_1_4_1_r26"
  legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:26"
  priority := 102050
  description := "RUBI 1.4.1, source rule 26 (OSR legacy ID)"
  provenance := Toolkit.Statements.Helpers.integrationRecovered_source "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification:26"
    "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#26" "61e9c18ea248061cd83c67882f7c91a73cef912d",
  conditions := OSR.Rubi.S1_4_1.rule26.conditions ++
    [.ne (.var "m") (.int 0), .ne (.var "a1") (.int 0), .ne (.var "b1") (.int 0), .ne (.var "n") (.int 0), .ne (.var "p") (.int 0), .ne (.var "a2") (.int 0), .ne (.var "b2") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S1_4_1.rule56 _root_.OSR.Rubi.S1_4_1.rule52 _root_.OSR.Rubi.S1_4_1.rule53
  _root_.OSR.Rubi.S1_4_1.rule2 _root_.OSR.Rubi.S1_4_1.rule16 _root_.OSR.Rubi.S1_4_1.rule34
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- If `a z (2 c - z) / c^2` has a power, so have the factors `z` and `a (2 c - z) / c^2`. -/
theorem real_factors (a c z p : ℝ) (ha : Interp.real.lt 0 a) (hc : Interp.real.lt 0 c)
    (h : PowerExt.real.powDefined (z * (a * (c ^ 2)⁻¹ * (2 * c - z))) p) :
    Interp.real.lt 0 (a * c⁻¹) ∧ PowerExt.real.powDefined z p ∧
      PowerExt.real.powDefined (a * (c ^ 2)⁻¹ * (2 * c - z)) p := by
  simp only [Interp.real] at ha hc ⊢
  refine ⟨by positivity, ?_⟩
  have hr : 0 < a * (c ^ 2)⁻¹ := by positivity
  rcases h with h | ⟨h0, k, hk⟩
  · have hz : 0 < z := by
      by_contra hz
      push Not at hz
      have : 0 ≤ a * (c ^ 2)⁻¹ * (2 * c - z) := mul_nonneg hr.le (by linarith)
      linarith [mul_nonpos_of_nonpos_of_nonneg hz this]
    exact ⟨Or.inl hz, Or.inl (pos_of_mul_pos_right h hz.le)⟩
  · exact ⟨Or.inr ⟨left_ne_zero_of_mul h0, k, hk⟩, Or.inr ⟨right_ne_zero_of_mul h0, k, hk⟩⟩

theorem complex_factors (a c z p : ℂ) (ha : Interp.complex.lt 0 a)
    (hc : Interp.complex.lt 0 c)
    (h : PowerExt.complex.powDefined (z * (a * (c ^ 2)⁻¹ * (2 * c - z))) p) :
    Interp.complex.lt 0 (a * c⁻¹) ∧ PowerExt.complex.powDefined z p ∧
      PowerExt.complex.powDefined (a * (c ^ 2)⁻¹ * (2 * c - z)) p := by
  obtain ⟨a, ha', rfl⟩ : ∃ r : ℝ, 0 < r ∧ a = r := ⟨a.re, ha.2.2, Complex.ext rfl ha.2.1⟩
  obtain ⟨c, hc', rfl⟩ : ∃ r : ℝ, 0 < r ∧ c = r := ⟨c.re, hc.2.2, Complex.ext rfl hc.2.1⟩
  have hr : 0 < a * (c ^ 2)⁻¹ := by positivity
  have e1 : (a : ℂ) * ((c : ℂ) ^ 2)⁻¹ = ((a * (c ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; ring
  have e2 : (a : ℂ) * (c : ℂ)⁻¹ = ((a * c⁻¹ : ℝ) : ℂ) := by push_cast; ring
  rw [e1] at h ⊢
  rw [e2]
  generalize a * (c ^ 2)⁻¹ = r at *
  refine ⟨⟨rfl, rfl, Complex.zero_re ▸ mul_pos ha' (inv_pos.2 hc')⟩, ?_⟩
  rcases h with h | ⟨h0, k, hk⟩
  · have hw {w z : ℂ} (hs : z + w = 2 * c) (h : z * (r * w) ∈ Complex.slitPlane) :
        z ∈ Complex.slitPlane := by
      by_contra hz
      simp only [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hz
      have h1 := congrArg Complex.re hs
      have h2 := congrArg Complex.im hs
      simp [hz.2] at h1 h2
      rw [Complex.mem_slitPlane_iff] at h
      simp [hz.2, h2] at h
      have : 0 ≤ r * w.re := mul_nonneg hr.le (by linarith [hz.1])
      nlinarith [mul_nonneg (neg_nonneg.2 hz.1) this]
    have h1 := hw (w := 2 * c - z) (z := z) (by ring) h
    have h2 := hw (w := z) (z := 2 * c - z) (by ring) (by convert h using 1; ring)
    refine ⟨Or.inl h1, Or.inl ?_⟩
    rw [Complex.mem_slitPlane_iff] at h2 ⊢
    simpa [hr, hr.ne'] using h2
  · exact ⟨Or.inr ⟨left_ne_zero_of_mul h0, k, hk⟩, Or.inr ⟨right_ne_zero_of_mul h0, k, hk⟩⟩

theorem complex_signs (a d s : ℂ) (ha : Interp.complex.lt 0 a)
    (hd : Interp.complex.lt d 0) (hs : Interp.complex.lt 0 s) :
    Interp.complex.lt 0 (a ^ 2) ∧ Interp.complex.lt 0 (-(d * s⁻¹)) ∧
      a ≠ 0 ∧ d ≠ 0 ∧ s ≠ 0 := by
  obtain ⟨a, ha', rfl⟩ : ∃ r : ℝ, 0 < r ∧ a = r := ⟨a.re, ha.2.2, Complex.ext rfl ha.2.1⟩
  obtain ⟨d, hd', rfl⟩ : ∃ r : ℝ, r < 0 ∧ d = r := ⟨d.re, hd.2.2, Complex.ext rfl hd.1⟩
  obtain ⟨s, hs', rfl⟩ : ∃ r : ℝ, 0 < r ∧ s = r := ⟨s.re, hs.2.2, Complex.ext rfl hs.2.1⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := Toolkit.real_sign_products a d s ha' hd' hs'
  rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_neg]
  exact ⟨⟨rfl, Complex.ofReal_im _, h1⟩, ⟨rfl, Complex.ofReal_im _, h2⟩,
    by exact_mod_cast h3, by exact_mod_cast h4, by exact_mod_cast h5⟩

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

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S1_4_1.rule56 _root_.OSR.Rubi.S1_4_1.rule52 _root_.OSR.Rubi.S1_4_1.rule53
  _root_.OSR.Rubi.S1_4_1.rule2 _root_.OSR.Rubi.S1_4_1.rule16 _root_.OSR.Rubi.S1_4_1.rule34
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #2: `a + b x + c x^2 = (d + e x) (a / d + c x / e)` when `c d^2 - b d e + a e^2 = 0`. -/
theorem r141c2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule2_nondegenerate.conditions rule2_nondegenerate.body
      rule2_nondegenerate.result rule2_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule2_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q, env "u" = u at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hrel, ⟨k, hk⟩, hd, he⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨hL, hA⟩ := hF
  have hs (x : 𝕜) : a + b * x + c * x ^ 2 = (d + e * x) * (a * d⁻¹ + c * e⁻¹ * x) := by
    field_simp
    linear_combination -x * hrel
  simp only [hs] at *
  refine ⟨⟨hL.mono fun x h => K.defined_of_eq k h (add_comm _ _), ⟨Or.inl hd, Or.inl he⟩,
    hA.mono fun x h => K.int_defined _ _ (right_ne_zero_of_mul (K.ne_zero _ _ h))⟩,
    fun Φ h1 => ?_⟩
  convert h1 using 1
  rw [K.pow_eq k (K.ne_zero _ _ hL.self_of_nhds) (add_comm _ _), K.pow_int, K.pow_int, mul_zpow]
  ring

theorem rule2_nondegenerate_fractional_real : rule2_nondegenerate.HoldsF .real :=
  r141c2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule2_nondegenerate_fractional_complex : rule2_nondegenerate.HoldsF .complex :=
  r141c2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #16: `A + B v + C v^2` has the factor `a + b v` when `A b^2 - a b B + a^2 C = 0`. -/
theorem r141c16Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule16_nondegenerate.conditions rule16_nondegenerate.body
      rule16_nondegenerate.result rule16_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule16_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "u" = u, env "v" = v, env "A" = A, env
    "B" = B, env "C" = C at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hrel, -, hb⟩ := hcs
  have hA0 := K.ne_zero _ _ hF
  refine ⟨K.defined_add_one hF, fun Φ h1 => ⟨Or.inl (pow_ne_zero 2 hb), ?_⟩⟩
  have key : A + B * v + C * v ^ 2 =
      (b ^ 2)⁻¹ * ((a + b * v) * (b * B + -(a * C) + b * C * v)) := by
    rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero 2 hb)]
    linear_combination hrel
  convert h1.const_mul (b ^ 2)⁻¹ using 1
  rw [K.pow_add_one m hA0, key]
  ring

theorem rule16_nondegenerate_fractional_real : rule16_nondegenerate.HoldsF .real :=
  r141c16Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule16_nondegenerate_fractional_complex : rule16_nondegenerate.HoldsF .complex :=
  r141c16Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #18: `(a + b x^n)^m (c + d x^(2 n))^(-m)` when `b^2 c + a^2 d = 0`, `a > 0` and `d < 0`. -/
theorem r141c18_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r)
    (factors : ∀ a c z p : 𝕜, I.lt 0 a → I.lt 0 c →
      P.powDefined (z * (a * (c ^ 2)⁻¹ * (2 * c - z))) p → I.lt 0 (a * c⁻¹) ∧
        P.powDefined z p ∧ P.powDefined (a * (c ^ 2)⁻¹ * (2 * c - z)) p)
    (posMul : ∀ r z p : 𝕜, I.lt 0 r → P.powDefined (r * z) p → P.powDefined z p ∧
      P.pow (r * z) p = P.pow r p * P.pow z p ∧ P.powDefined r⁻¹ (-p) ∧
        P.pow r⁻¹ (-p) = P.pow r p)
    (signs : ∀ a d s : 𝕜, I.lt 0 a → I.lt d 0 → I.lt 0 s → I.lt 0 (a ^ 2) ∧ I.lt 0 (-(d * s⁻¹)) ∧
      a ≠ 0 ∧ d ≠ 0 ∧ s ≠ 0) :
    AntiderivRecHoldsF I P "x" rule18.conditions rule18.body
      rule18.result rule18.integrals := by
  intro env hcs t hF
  simp [rule18, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "j" = j, env "m" = m, env
    "n" = n, env "p" = p, env "u" = u at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, rfl, hrel, ha, hd, hb⟩ := hcs
  obtain ⟨⟨hN, hA⟩, -, hC⟩ := hF
  obtain ⟨ha2, hr, ha0, hd0, hb2⟩ := signs a d (b ^ 2) ha hd hb
  have hs (x : 𝕜) (hx : P.powDefined x n) : c + d * P.pow x (2 * n) =
      -(d * (b ^ 2)⁻¹) * ((a + b * P.pow x n) * (a ^ 2 * (a ^ 2)⁻¹ * (2 * a -
        (a + b * P.pow x n)))) := by
    have key : c = -(a ^ 2 * d) * (b ^ 2)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hb2]
      linear_combination hrel
    have h1 := mul_inv_cancel₀ hb2
    rw [(Toolkit.pow_two_mul_eq_sq combine hx).2, mul_inv_cancel₀ (pow_ne_zero 2 ha0), key]
    linear_combination -d * P.pow x n ^ 2 * h1
  have he (y : 𝕜) : a ^ 2 * (a ^ 2)⁻¹ * (2 * a - (a + b * y)) = a + -b * y := by
    rw [mul_inv_cancel₀ (pow_ne_zero 2 ha0)]
    ring
  have hm (x : 𝕜) (hx : P.powDefined x n) (hc : P.powDefined (c + d * P.pow x (2 * n)) (-m)) :
      P.powDefined (a + -b * P.pow x n) (-m) ∧ P.pow (c + d * P.pow x (2 * n)) (-m) =
        P.pow (-(d * (b ^ 2)⁻¹)) (-m) *
          (P.pow (a + b * P.pow x n) (-m) * P.pow (a + -b * P.pow x n) (-m)) := by
    rw [hs x hx] at hc ⊢
    obtain ⟨h1, h2, -⟩ := posMul _ _ _ hr hc
    obtain ⟨-, h3, h4⟩ := factors _ _ _ _ ha2 ha h1
    rw [he] at h4
    rw [h2, he, (product a a b (-b) _ (-m) (Or.inr ha) (Or.inr ha) (by ring) h3 h4).2]
    exact ⟨h4, rfl⟩
  have hB (y : 𝕜) : a + -(b * y) = a + -b * y := by ring
  simp only [hB]
  have hN0 := hN.self_of_nhds
  have hA0 := hA.self_of_nhds
  have hC0 := hC.self_of_nhds
  have hz := K.ne_zero _ _ hA0
  have hr1 : -(b ^ 2 * d⁻¹) = (-(d * (b ^ 2)⁻¹))⁻¹ := by
    rw [inv_neg, mul_inv, inv_inv]
    ring
  obtain ⟨-, -, h5, h6⟩ := posMul _ _ _ hr (hs t hN0 ▸ hC0)
  rw [neg_neg] at h5 h6
  have hc1 := (combine (a + b * P.pow t n) ((0 : ℤ) : 𝕜) m (-1) (K.int_defined _ 0 hz) hA0).2
  rw [K.pow_int, zpow_zero, one_mul, zpow_neg_one, Int.cast_zero, zero_add, Int.cast_neg,
    Int.cast_one, mul_neg_one] at hc1
  refine ⟨⟨hN, (hN.and hC).mono fun x h => (hm x h.1 h.2).1⟩, fun Φ h1 =>
    ⟨⟨Or.inl hd0, hr1 ▸ h5⟩, ?_⟩⟩
  convert h1.const_mul (P.pow (-(b ^ 2 * d⁻¹)) m) using 1
  rw [(hm t hN0 hC0).2, hr1, h6, hc1]
  have hU : P.pow (a + b * P.pow t n) m ≠ 0 := by
    intro h0
    have h1 := (combine (a + b * P.pow t n) m m (-1) hA0 hA0).2
    rw [show m + m * ((-1 : ℤ) : 𝕜) = ((0 : ℤ) : 𝕜) by push_cast; ring, K.pow_int, h0] at h1
    simp at h1
  field_simp

theorem rule18_fractional_real : rule18.HoldsF .real :=
  r141c18_holdsF Interp.real PowerExt.real PowerCalc.real
    Toolkit.real_pow_add_mul_intCast Toolkit.real_pow_product real_factors real_posMul Toolkit.real_sign_products

theorem rule18_fractional_complex : rule18.HoldsF .complex :=
  r141c18_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    Toolkit.complex_pow_add_mul_intCast Toolkit.complex_pow_product complex_factors complex_posMul complex_signs

end

end OSR.Rubi.S1_4_1

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_4_1.rule16_complex : OSR.Rubi.S1_4_1.rule16.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_4_1.rule16_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_4_1.rule16, OSR.Rubi.S1_4_1.rule16_nondegenerate]) (by simp)
    OSR.Rubi.S1_4_1.rule16_nondegenerate_complex

theorem OSR.Rubi.S1_4_1.rule16_fractional_complex : OSR.Rubi.S1_4_1.rule16.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_4_1.rule16_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_4_1.rule16, OSR.Rubi.S1_4_1.rule16_nondegenerate]) (by simp)
    OSR.Rubi.S1_4_1.rule16_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_4_1.rule16_fractional_real : OSR.Rubi.S1_4_1.rule16.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_4_1.rule16_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_4_1.rule16, OSR.Rubi.S1_4_1.rule16_nondegenerate]) (by simp)
    OSR.Rubi.S1_4_1.rule16_nondegenerate_fractional_real

theorem OSR.Rubi.S1_4_1.rule16_real : OSR.Rubi.S1_4_1.rule16.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_4_1.rule16_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_4_1.rule16, OSR.Rubi.S1_4_1.rule16_nondegenerate]) (by simp)
    OSR.Rubi.S1_4_1.rule16_nondegenerate_real

theorem OSR.Rubi.S1_4_1.rule2_complex : OSR.Rubi.S1_4_1.rule2.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_4_1.rule2_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_4_1.rule2, OSR.Rubi.S1_4_1.rule2_nondegenerate]) (by simp)
    OSR.Rubi.S1_4_1.rule2_nondegenerate_complex

theorem OSR.Rubi.S1_4_1.rule2_fractional_complex : OSR.Rubi.S1_4_1.rule2.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_4_1.rule2_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_4_1.rule2, OSR.Rubi.S1_4_1.rule2_nondegenerate]) (by simp)
    OSR.Rubi.S1_4_1.rule2_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_4_1.rule2_fractional_real : OSR.Rubi.S1_4_1.rule2.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_4_1.rule2_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_4_1.rule2, OSR.Rubi.S1_4_1.rule2_nondegenerate]) (by simp)
    OSR.Rubi.S1_4_1.rule2_nondegenerate_fractional_real

theorem OSR.Rubi.S1_4_1.rule2_real : OSR.Rubi.S1_4_1.rule2.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_4_1.rule2_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_4_1.rule2, OSR.Rubi.S1_4_1.rule2_nondegenerate]) (by simp)
    OSR.Rubi.S1_4_1.rule2_nondegenerate_real

theorem OSR.Rubi.S1_4_1.rule26_complex : OSR.Rubi.S1_4_1.rule26.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_4_1.rule26_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b1")) (.var "b2")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_4_1.rule26, OSR.Rubi.S1_4_1.rule26_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [OSR.Rubi.S1_4_1.rule26])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_4_1.rule26])
      have h2 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S1_4_1.rule26])
      have h3 := h (.ne (.var "b1") (.int 0)) (by simp [OSR.Rubi.S1_4_1.rule26])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_4_1.rule26])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_4_1.rule26])
      have h6 := h (.ne (.var "b2") (.int 0)) (by simp [OSR.Rubi.S1_4_1.rule26])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_4_1.rule26_nondegenerate_complex

theorem OSR.Rubi.S1_4_1.rule26_real : OSR.Rubi.S1_4_1.rule26.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_4_1.rule26_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b1")) (.var "b2")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_4_1.rule26, OSR.Rubi.S1_4_1.rule26_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [OSR.Rubi.S1_4_1.rule26])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_4_1.rule26])
      have h2 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S1_4_1.rule26])
      have h3 := h (.ne (.var "b1") (.int 0)) (by simp [OSR.Rubi.S1_4_1.rule26])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_4_1.rule26])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_4_1.rule26])
      have h6 := h (.ne (.var "b2") (.int 0)) (by simp [OSR.Rubi.S1_4_1.rule26])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_4_1.rule26_nondegenerate_real

theorem OSR.Rubi.S1_4_1.rule26_source_complex : OSR.Rubi.S1_4_1.rule26_source.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_4_1.rule26_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b1")) (.var "b2")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_4_1.rule26_source, OSR.Rubi.S1_4_1.rule26_nondegenerate, OSR.Rubi.S1_4_1.rule26]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [OSR.Rubi.S1_4_1.rule26_source, OSR.Rubi.S1_4_1.rule26])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_4_1.rule26_source, OSR.Rubi.S1_4_1.rule26])
      have h2 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S1_4_1.rule26_source, OSR.Rubi.S1_4_1.rule26])
      have h3 := h (.ne (.var "b1") (.int 0)) (by simp [OSR.Rubi.S1_4_1.rule26_source, OSR.Rubi.S1_4_1.rule26])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_4_1.rule26_source, OSR.Rubi.S1_4_1.rule26])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_4_1.rule26_source, OSR.Rubi.S1_4_1.rule26])
      have h6 := h (.ne (.var "b2") (.int 0)) (by simp [OSR.Rubi.S1_4_1.rule26_source, OSR.Rubi.S1_4_1.rule26])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_4_1.rule26_nondegenerate_complex

theorem OSR.Rubi.S1_4_1.rule26_source_real : OSR.Rubi.S1_4_1.rule26_source.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_4_1.rule26_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b1")) (.var "b2")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_4_1.rule26_source, OSR.Rubi.S1_4_1.rule26_nondegenerate, OSR.Rubi.S1_4_1.rule26]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [OSR.Rubi.S1_4_1.rule26_source, OSR.Rubi.S1_4_1.rule26])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_4_1.rule26_source, OSR.Rubi.S1_4_1.rule26])
      have h2 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S1_4_1.rule26_source, OSR.Rubi.S1_4_1.rule26])
      have h3 := h (.ne (.var "b1") (.int 0)) (by simp [OSR.Rubi.S1_4_1.rule26_source, OSR.Rubi.S1_4_1.rule26])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_4_1.rule26_source, OSR.Rubi.S1_4_1.rule26])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_4_1.rule26_source, OSR.Rubi.S1_4_1.rule26])
      have h6 := h (.ne (.var "b2") (.int 0)) (by simp [OSR.Rubi.S1_4_1.rule26_source, OSR.Rubi.S1_4_1.rule26])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_4_1.rule26_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_4_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule5_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule5.conditions rule5.body rule5.result rule5.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule5, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "Fx" = Fx at *
  obtain ⟨⟨k1, rfl⟩, -, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7, H8⟩ := hF
  have hp1 := L.shift₂ (v := x) (e := m + n * (k1 : 𝕜)) (r := P.pow x m
      * P.pow x n ^ k1) 1 k1 0 H6 H7
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.shift (v := x) (e := -1 * n) (r := (P.pow x n)⁻¹) (-1) 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : P.pow x n * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination h)
  have hp3 := L.int_pow (v := a + b * P.pow x n) (e := (k1 : 𝕜)) (r := (P.pow x n
      * b + a) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show a + b * P.pow x n = (P.pow x n * b + a) by ring, ])
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H7)
  have hn2 : b + a * (P.pow x n)⁻¹ ≠ 0 := by
    rw [show b + a * (P.pow x n)⁻¹ = ((P.pow x n
        * b + a)) / (P.pow x n) by (generalize P.pow x n = X2 at *; field_simp)]
    exact div_ne_zero (hn1) ((L.pow_ne H7))
  have hz1 : P.pow x n ^ (-k1) = (P.pow x n ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow_ne H7) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.int_pow (v := b + a * (P.pow x n)⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x n
      * b + a) ^ k1 * (P.pow x n ^ k1)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show b + a * (P.pow x n)⁻¹ = (P.pow x n * b + a)
          * P.pow x n ^ (-1 : ℤ) by (generalize P.pow x n = X2 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x n), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp3.2, hp4.2]
  refine ⟨⟨hp1.1, hp2.1, hp4.1⟩, ?_⟩
  have hx2 : P.pow x n ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H7))
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  generalize X2 ^ k1 = X3 at *
  generalize (X2 * b + a) ^ k1 = X4 at *
  field_simp

theorem rule5_fractional_real : rule5.HoldsF .real := rule5_linear Laws.real

theorem rule5_fractional_complex : rule5.HoldsF .complex := rule5_linear Laws.complex

theorem rule12_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule12.conditions rule12.body rule12.result rule12.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule12, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "b" = b, env "v" = v, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨hq1, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : b = a * d / c := (eq_div_iff (H6)).2 (by linear_combination hq1)
  obtain ⟨H9, H10⟩ := hF
  have hz1 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_shift (n := k1) H6 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp1 := L.int_pow (v := a + a * d / c * v) (e := (k1 : 𝕜)) (r := a ^ k1 * (c + d * v) ^ k1
      * (c ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show a + a * d / c * v = a * (c + d * v) * c ^ (-1 : ℤ) by (field_simp), mul_zpow,
          mul_zpow, ← zpow_mul c, show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hn1 : a * d / c * d⁻¹ ≠ 0 := by
    rw [show a * d / c * d⁻¹ = (a) / (c) by (field_simp)]
    exact div_ne_zero (H2) (H6)
  have hp2 := L.int_pow (v := a * d / c * d⁻¹) (e := (k1 : 𝕜)) (r := a ^ k1 * (c ^ k1)⁻¹) k1 (hn1)
      (by ring) (by
      rw [show a * d / c * d⁻¹ = a * c ^ (-1 : ℤ) by (field_simp), mul_zpow, ← zpow_mul c,
          show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hb1 : (c + d * v) ^ k1 = (c + d * v) ^ k1 := rfl
  have hp3 := L.shift (v := c + d * v) (e := (k1 : 𝕜) + n) (r := P.pow (c + d * v) n * (c + d
      * v) ^ k1) 1 k1 H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨hp3.1, ⟨H7, hp2.1⟩, ?_⟩
  ring

theorem rule12_fractional_real : rule12.HoldsF .real := rule12_linear Laws.real

theorem rule12_fractional_complex : rule12.HoldsF .complex := rule12_linear Laws.complex

theorem rule17_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule17.conditions rule17.body rule17.result rule17.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule17, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "b" = b, env "n" = n, env "m" = m, env "c" = c,
      env "d" = d, env "q" = q, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, hq1, -, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : a = b * d / c := (eq_div_iff (H6)).2 (by linear_combination hq1)
  obtain ⟨⟨H9, H10⟩, H11, H12⟩ := hF
  have hp1 := L.shift (v := x) (e := -1 * n) (r := (P.pow x n)⁻¹) (-1) 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hn1 : d * (b * d / c)⁻¹ ≠ 0 := by
    rw [show d * (b * d / c)⁻¹ = (c) / (b) by (field_simp)]
    exact div_ne_zero (H6) (H3)
  have hz1 : b ^ (-k1) = (b ^ k1)⁻¹ := zpow_shift (n := k1) H3 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.int_pow (v := d * (b * d / c)⁻¹) (e := (k1 : 𝕜)) (r := c ^ k1 * (b ^ k1)⁻¹) k1 (hn1)
      (by ring) (by
      rw [show d * (b * d / c)⁻¹ = c * b ^ (-1 : ℤ) by (field_simp), mul_zpow, ← zpow_mul b,
          show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hp3 := L.shift (v := x) (e := n * (k1 : 𝕜)) (r := P.pow x n ^ k1) k1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2] at H12 ⊢
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H9)
  have hn2 : P.pow x n * c + d ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by
    rw [show c + d * (P.pow x n)⁻¹ = (P.pow x n * c + d)
        * (1 / P.pow x n) by (generalize P.pow x n = X1 at *; field_simp), h, zero_mul])
  have hz2 : P.pow x n ^ (-k1) = (P.pow x n ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow_ne H9) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.int_pow (v := c + d * (P.pow x n)⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x n
      * c + d) ^ k1 * (P.pow x n ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (by
      rw [show c + d * (P.pow x n)⁻¹ = (P.pow x n * c + d)
          * P.pow x n ^ (-1 : ℤ) by (generalize P.pow x n = X1 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x n), show (-1 : ℤ) * k1 = -k1 by ring, hz2])
  have hz3 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_shift (n := k1) H6 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (b * d / c + b * P.pow x n) ^ k1 = b ^ k1 * (P.pow x n * c + d) ^ k1 * (c ^ k1)⁻¹ := by
    rw [show b * d / c + b * P.pow x n = b * (P.pow x n * c + d)
        * c ^ (-1 : ℤ) by (generalize P.pow x n = X1 at *; field_simp; ring), mul_zpow, mul_zpow,
        ← zpow_mul c, show (-1 : ℤ) * k1 = -k1 by ring, hz3]
  have hp5 := L.shift (v := b * d / c + b * P.pow x n) (e := m + (k1 : 𝕜)) (r := P.pow (b
      * d / c + b * P.pow x n) m * (b ^ k1 * (P.pow x n * c + d) ^ k1 * (c ^ k1)⁻¹)) 1 k1 H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp4.2, hp5.2]
  have hn3 : b * d / c ≠ 0 := by
    rw [show b * d / c = (b * d) / (c) by (field_simp)]
    exact div_ne_zero (mul_ne_zero (H3) (H7)) (H6)
  refine ⟨⟨⟨H9, hp5.1⟩, hp3.1, (zpow_ne_zero k1 (L.pow_ne H9))⟩, ⟨hn3, hp2.1⟩, ?_⟩
  have hx2 : P.pow x n ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H9))
  have hx3 : b ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx4 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H6)
  generalize P.pow x n = X1 at *
  generalize c ^ k1 = X2 at *
  generalize b ^ k1 = X3 at *
  generalize X1 ^ k1 = X4 at *
  generalize P.pow (b * d / c + b * X1) m = X5 at *
  generalize (X1 * c + d) ^ k1 = X6 at *
  field_simp

theorem rule17_fractional_real : rule17.HoldsF .real := rule17_linear Laws.real

theorem rule17_fractional_complex : rule17.HoldsF .complex := rule17_linear Laws.complex

theorem rule1_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule1, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "u" = u, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨hq1, Ho1, Ho2, -, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H8, H9⟩ := hF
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
  have hj1d := hj1.1.1 (by rw [← hs_1]; exact H9)
  have hp1 : P.powDefined (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p ∧ P.pow (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) p = P.pow (-(b * c ^ 2) / d ^ 2 * c⁻¹ + b * d⁻¹ * x) p * P.pow (c + d * x) p :=
      ⟨H9, by rw [hs_1, hj1.2 (by rw [← hs_1]; exact H9)]⟩
  have hp2 := L.shift₂ (v := c + d * x) (e := n + p) (r := P.pow (c + d * x) n * P.pow (c + d
      * x) p) 1 1 0 H8 hj1d.2
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨hp2.1, ⟨H2, H3⟩, hj1d.1⟩, ?_⟩
  ring

theorem rule1_fractional_real : rule1.HoldsF .real := rule1_linear NearLaws.real

theorem rule1_fractional_complex : rule1.HoldsF .complex := rule1_linear NearLaws.complex

theorem rule13_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule13.conditions rule13.body rule13.result rule13.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule13, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "b" = b, env "v" = v, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨hq, ⟨hd, hb⟩, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h3 : a + b * v = b * d⁻¹ * (c + d * v) := by
    field_simp
    linear_combination -hq
  rw [h3] at h1 ⊢
  obtain ⟨h4, h5, h6⟩ := L.scale _ _ m (.inr hb) h1
  have p1 := L.shift₂ (e := m + n) 1 1 0 h5 h2 rfl (by push_cast; ring) rfl
  rw [h6, p1.2, zpow_one, zpow_one, zpow_zero]
  exact ⟨p1.1, ⟨hd, h4⟩, by ring⟩

theorem rule13_fractional_real : rule13.HoldsF .real := rule13_linear NearLaws.real

theorem rule13_fractional_complex : rule13.HoldsF .complex := rule13_linear NearLaws.complex

theorem rule14_linear [CharZero 𝕜] (L : PolyLaws I P) :
    AntiderivRecHoldsF I P "x" rule14.conditions rule14.body rule14.result rule14.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule14, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "b" = b, env "v" = v, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨-, hm, hn, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h3 := L.pow_of_nonint _ _ m hn h2
  have p1 := L.alg.add (c + d * v) m n h3 h2
  have h4 := L.pow_ne h3
  refine ⟨p1.1, ⟨h1, h3, h4⟩, ?_⟩
  rw [p1.2]
  generalize P.pow (a + b * v) m = X
  generalize P.pow (c + d * v) m = Y at *
  generalize P.pow (c + d * v) n = Z
  field_simp

theorem rule14_fractional_complex : rule14.HoldsF .complex := rule14_linear PolyLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule26_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule26.conditions rule26.body rule26.result rule26.integrals := by
  refine L.reduction (derivative% rule26) rfl (by decide) fun env hc x hF => ?_
  simp only [rule26, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
      Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p, env "a2" = a2,
      env "b2" = b2 at *
  obtain ⟨hq1, hq2, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : a1 = -(a2 * b1) / b2 := (eq_div_iff (H8)).2 (by linear_combination hq1)
  obtain rfl : m = 2 * n - 1 := by linear_combination hq2
  obtain ⟨⟨H9, H10, H11⟩, H12, H13⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n - 1) (r := P.pow x n ^ 2 * x⁻¹) 2 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hp3 := L.shift (v := -(a2 * b1) / b2 + b1 * P.pow x n) (e := p + 1) (r := P.pow
      (-(a2 * b1) / b2 + b1 * P.pow x n) p * (-(a2 * b1) / b2 + b1 * P.pow x n)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a2 + b2 * P.pow x n) (e := p + 1) (r := P.pow (a2 + b2 * P.pow x n) p *
      (a2 + b2 * P.pow x n)) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := -(a2 * b1) / b2 + b1 * P.pow x n) (e := p + 1 + -1) (r := P.pow
      (-(a2 * b1) / b2 + b1 * P.pow x n) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := a2 + b2 * P.pow x n) (e := p + 1 + -1) (r := P.pow
      (a2 + b2 * P.pow x n) p) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : p + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : 2 * b1 * b2 * n * (p + 1) ≠ 0 := by
    rw [show 2 * b1 * b2 * n * (p + 1) = 2 * b1 * b2 * n * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H8)) (H5)) (hn1)
  refine ⟨⟨⟨⟨H10, hp3.1⟩, H10, hp4.1⟩, hn2⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn3 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow x n = X1 at *
  generalize P.pow (-(a2 * b1) / b2 + b1 * X1) p = X2 at *
  generalize P.pow (a2 + b2 * X1) p = X3 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule26_fractional_real : rule26.HoldsF .real := (rule26_reduction Laws.real).noIntegrals

theorem rule26_fractional_complex : rule26.HoldsF .complex :=
    (rule26_reduction Laws.complex).noIntegrals

theorem rule26_source_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule26_source.conditions rule26_source.body rule26_source.result
        rule26_source.integrals := by
  refine L.reduction (derivative% rule26_source) rfl (by decide) fun env hc x hF => ?_
  simp only [rule26_source, OSR.Rubi.S1_4_1.rule26, Conds, CondVal, Doms, Dom, val, withHoles,
      Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and,
      false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, Smooth, List.cons_append,
      List.nil_append] at hc hF ⊢
  generalize env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p, env "a2" = a2,
      env "b2" = b2 at *
  obtain ⟨hq1, hq2, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14, H15⟩ := hc
  obtain rfl : a1 = -(a2 * b1) / b2 := (eq_div_iff (H8)).2 (by linear_combination hq1)
  obtain rfl : m = 2 * n - 1 := by linear_combination hq2
  obtain ⟨⟨H16, H17, H18⟩, H19, H20⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n - 1) (r := P.pow x n ^ 2 * x⁻¹) 2 (-1) H17 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H17 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hp3 := L.shift (v := -(a2 * b1) / b2 + b1 * P.pow x n) (e := p + 1) (r := P.pow
      (-(a2 * b1) / b2 + b1 * P.pow x n) p * (-(a2 * b1) / b2 + b1 * P.pow x n)) 1 1 H18 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a2 + b2 * P.pow x n) (e := p + 1) (r := P.pow (a2 + b2 * P.pow x n) p *
      (a2 + b2 * P.pow x n)) 1 1 H20 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := -(a2 * b1) / b2 + b1 * P.pow x n) (e := p + 1 + -1) (r := P.pow
      (-(a2 * b1) / b2 + b1 * P.pow x n) p) 1 0 H18 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := a2 + b2 * P.pow x n) (e := p + 1 + -1) (r := P.pow
      (a2 + b2 * P.pow x n) p) 1 0 H20 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : p + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : 2 * b1 * b2 * n * (p + 1) ≠ 0 := by
    rw [show 2 * b1 * b2 * n * (p + 1) = 2 * b1 * b2 * n * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H8)) (H5)) (hn1)
  refine ⟨⟨⟨⟨H17, hp3.1⟩, H17, hp4.1⟩, hn2⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H17)
  have hn3 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow x n = X1 at *
  generalize P.pow (-(a2 * b1) / b2 + b1 * X1) p = X2 at *
  generalize P.pow (a2 + b2 * X1) p = X3 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule26_source_fractional_real : rule26_source.HoldsF .real :=
    (rule26_source_reduction Laws.real).noIntegrals

theorem rule26_source_fractional_complex : rule26_source.HoldsF .complex :=
    (rule26_source_reduction Laws.complex).noIntegrals

end

end OSR.Rubi.S1_4_1
