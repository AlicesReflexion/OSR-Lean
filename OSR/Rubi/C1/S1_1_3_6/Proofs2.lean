module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1_3_6.Lemmas
public import OSR.Rubi.C1.S1_1_3_6.Stated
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
public import OSR.Toolkit.PowerSuccSubstitution
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_6

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_1_3_6_r25 with non-degeneracy conditions (numerically checked) -/
def rule29_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_6_r25_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "g")) (.var "n")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.var "n")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "p") (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 2)))) (.int 1))) (.pow (.var "x") (.var "n"))))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n", "q", "p"]
  conditions := [.gt (.int (-1)) (.var "p"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "g")) (.var "n")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 12141
  description := "RUBI 1.1.3.6 #25"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:25" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#25"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_add_neg_one_eq _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Rubi.S1_1_3_6.intSum _root_.OSR.Rubi.S1_1_3_6.intDiff _root_.OSR.Rubi.S1_1_3_6.intDiffSucc
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology
open Lean.Parser.Tactic
local syntax "binSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| binSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "binConstant" : tactic =>
  `(tactic| first | assumption | omega | tauto | grind (ematch := 0))
local macro "binDomain" h:ident : tactic =>
  `(tactic| first | assumption | omega | (intro hx; exfalso; omega) |
    (intro hx; exact $h (by omega)) | (intro hx; exact ($h (by omega)).1) |
    (intro hx; exact ($h (by omega)).2) | grind (ematch := 0) -ring)

theorem integerParameters (env : String → ℝ) (t : ℝ)
    (h : Defined Interp.real (Function.update env "x" t) rule29_nondegenerate.body) :
    ∃ m n p q : ℤ, env "m" = (m : ℝ) ∧ env "n" = (n : ℝ) ∧
      env "p" = (p : ℝ) ∧ env "q" = (q : ℝ) := by
  rcases hm : intValue? (env "m") with _ | km
  · simp [rule29_nondegenerate, Defined, eval, Interp.real, hm] at h
  rcases hn : intValue? (env "n") with _ | kn
  · simp [rule29_nondegenerate, Defined, eval, Interp.real, hn] at h
  rcases hp : intValue? (env "p") with _ | kp
  · simp [rule29_nondegenerate, Defined, eval, Interp.real, hp] at h
  rcases hq : intValue? (env "q") with _ | kq
  · simp [rule29_nondegenerate, Defined, eval, Interp.real, hq] at h
  exact ⟨km, kn, kp, kq, (intValue?_eq _ _).1 hm, (intValue?_eq _ _).1 hn,
    (intValue?_eq _ _).1 hp, (intValue?_eq _ _).1 hq⟩

set_option maxHeartbeats 1500000 in
theorem rule29_nondegenerate_real : rule29_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule29_nondegenerate.conditions rule29_nondegenerate.body rule29_nondegenerate.result rule29_nondegenerate.integrals
  refine BinomialProducts.openDerivative _ (BinomialProducts.explicitPart rule29_nondegenerate.result) (rule29_nondegenerate.integrals.head!.2)
    (BinomialProducts.coefficient rule29_nondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  obtain ⟨km, kn, kp, kq, hmcast, hncast, hpcast, hqcast⟩ :=
    integerParameters env t hF.self_of_nhds
  have hc0 := hcs _ (List.mem_cons_self)
  simp [Cond.Holds, Defined, eval, Interp.real, hpcast] at hc0
  have hc1 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_self))
  simp [Cond.Holds, Defined, eval, hncast, hpcast] at hc1
  have ht := hF.self_of_nhds
  simp [rule29_nondegenerate, Defined, eval, Interp.real, hncast, hmcast, hpcast, hqcast, intValue?_eq] at ht
  repeat' casesm* _ ∧ _
  clear hcs
  have hS : km < 0 → env "g" * t ≠ 0 := by
    intro h
    apply mul_ne_zero <;> tauto
  have hU : kp < 0 → (env "a" + env "b" * t ^ kn) ≠ 0 := by assumption
  have hV : kq < 0 → (env "c" + env "d" * t ^ kn) ≠ 0 := by assumption
  have hN : t ≠ 0 ∨ 0 ≤ kn := by
    by_cases h : kn < 0
    · left; tauto
    · right; omega
  have hP := BinomialProducts.primitiveDerivative (r := km) hN hS hU hV
  refine ⟨?_, ?_, ?_⟩
  · binSimp [rule29_nondegenerate, BinomialProducts.explicitPart, BinomialProducts.coefficient, Defined, eval, Interp.real, hncast, hmcast, hpcast, hqcast, intValue?_eq]
    all_goals (repeat' apply And.intro) <;> binConstant
  · filter_upwards [hF] with v hv
    binSimp [rule29_nondegenerate, BinomialProducts.explicitPart, BinomialProducts.coefficient, Defined, eval, Interp.real, hncast, hmcast, hpcast, hqcast, intValue?_eq] at hv ⊢
    repeat' casesm* _ ∧ _
    have hGU : kp < 0 → env "a" + env "b" * v^kn ≠ 0 := by assumption
    have hGV : kq < 0 → env "c" + env "d" * v^kn ≠ 0 := by assumption
    have hGM : km < 0 → env "g" ≠ 0 ∧ v ≠ 0 := by assumption
    have hGU1 : kp+1 < 0 → env "a" + env "b" * v^kn ≠ 0 := fun hx => hGU (by omega)
    have hGV1 : kq+1 < 0 → env "c" + env "d" * v^kn ≠ 0 := fun hx => hGV (by omega)
    have hGM1 : km+1 < 0 → env "g" ≠ 0 ∧ v ≠ 0 := fun hx => hGM (by omega)
    repeat' apply And.intro
    all_goals binDomain hGM
  · let C : ℝ := (-((env "b")*(env "e") + -((env "a")*(env "f")))) * ((env "a")*(env "g")*(kn:ℝ)*((env "b")*(env "c") + -((env "a")*(env "d")))*((kp:ℝ)+1))⁻¹
    have hfun : (fun z => eval Interp.real (Function.update env "x" z) (BinomialProducts.explicitPart rule29_nondegenerate.result)) =
        fun z => C * ((env "g" * z)^((km)+1) * (env "a"+env "b"*z^kn)^(kp+1) * (env "c"+env "d"*z^kn)^(kq+1)) := by
      funext z
      binSimp [rule29_nondegenerate, BinomialProducts.explicitPart, BinomialProducts.coefficient, Defined, eval, Interp.real, hncast, hmcast, hpcast, hqcast, intValue?_eq, C]
      ring
    rw [hfun]
    apply (hP.const_mul C).congr_deriv
    binSimp [rule29_nondegenerate, BinomialProducts.explicitPart, BinomialProducts.coefficient, Defined, eval, Interp.real, hncast, hmcast, hpcast, hqcast, intValue?_eq, C]
    rw [Toolkit.real_zpow_add_one_of (x := (env "a" + env "b" * t ^ kn)) hU]
    generalize (env "g"*t)^(km) = M
    generalize (env "a" + env "b" * t ^ kn)^kp = P
    generalize (env "c" + env "d" * t ^ kn)^kq = Q
    generalize t^kn = y
    field_simp (disch := first | assumption | positivity | exact_mod_cast (by assumption : kn ≠ 0))
    ring

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted OSR.Lp48AlgebraKernels OSR.Lp49AlgebraKernels
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem r1136c39_weighted [CharZero K] (I : Interp K) :
    WeightedStep I rule39.conditions rule39.body rule39.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have half := gs rule39.conditions[0] (by exact List.getElem_mem ..)
  project [rule39,weightedEnv,Defined,eval,im,i2,Cond.Holds] at half
  have rel := gs rule39.conditions[1] (by exact List.getElem_mem ..)
  project [rule39,weightedEnv,Defined,eval,im,i2,Cond.Holds] at rel
  rcases hr : I.toInt? (env "r") with _|jr
  · project [rule39,weightedEnv,Defined,eval,im,i2,hr] at source
  rcases hm : I.toInt? (env "m") with _|jm
  · project [rule39,weightedEnv,Defined,eval,im,i2,hr,hm] at source
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rule39,weightedEnv,Defined,eval,im,i2,hr,hm,hp] at source
  rcases hq : I.toInt? (env "q") with _|jq
  · project [rule39,weightedEnv,Defined,eval,im,i2,hr,hm,hp,hq] at source
  rcases hn : I.toInt? (env "n") with _|jn
  · project [rule39,weightedEnv,Defined,eval,im,i2,hr,hm,hp,hq,hn] at source
  rcases hn2 : I.toInt? (env "n2") with _|jn2
  · project [rule39,weightedEnv,Defined,eval,im,i2,hr,hm,hp,hq,hn,hn2] at source
  have vn := (I.toInt?_eq _ _).1 hn
  have vh := (I.toInt?_eq _ _).1 hn2
  have de : jn=2*jn2 := by
    exact_mod_cast (show (jn:K)=2*(jn2:K) by rw [←vn,←vh,half];ring)
  project [rule39,weightedEnv,Defined,eval,im,i2,hr,hm,hp,hq,hn,hn2] at source ⊢
  have factor : (env "e1"+env "f1"*z^jn2)*(env "e2"+env "f2"*z^jn2)=env "e1"*env "e2"+env "f1"*env "f2"*z^jn := by
    rw [de,twice]
    exact conjugates _ _ _ _ _ rel
  have power := mul_zpow (env "e1"+env "f1"*z^jn2) (env "e2"+env "f2"*z^jn2) jr
  rw [factor] at power
  have nonzero : jr<0 → env "e1"*env "e2"+env "f1"*env "f2"*z^jn≠0 := by
    intro neg
    rw [←factor]
    exact mul_ne_zero (by grind) (by grind)
  grind

theorem rule39_real : rule39.Holds .real := single (r1136c39_weighted _)

theorem rule39_complex : rule39.Holds .complex := single (r1136c39_weighted _)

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
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem monoBinomTripleNegFlip_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule33.conditions rule33.body
      rule33.result rule33.integrals := by
  intro env hc t hF
  have heq := hc (.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")))
    (by simp [rule33])
  have hmn : env "mn" = -env "n" := by simpa [Cond.Holds, Defined, eval] using heq.2.2
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rule33, Defined, eval, hkn] at h
  have T : ∀ (v : 𝕜) (z : ℤ), v = (z : 𝕜) → I.toInt? v = some z :=
    fun v z h => (I.toInt?_eq _ _).2 h
  have hn := Toolkit.eq_intCast_of_toInt hkn
  have kmn : I.toInt? (env "mn") = some (-n) := T _ _ (by rw [hmn, hn]; push_cast; ring)
  have kmn' : I.toInt? (-env "n") = some (-n) := T _ _ (by rw [hn]; push_cast; ring)
  rcases hkm : I.toInt? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule33, Defined, eval, hkn, kmn, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rule33, Defined, eval, hkn, kmn, hkp] at h
  rcases hkq : I.toInt? (env "q") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule33, Defined, eval, hkn, kmn, hkq] at h
  rcases hkr : I.toInt? (env "r") with _ | r
  · exfalso
    have h := hF.self_of_nhds
    simp [rule33, Defined, eval, hkn, kmn, hkr] at h
  have hq := Toolkit.eq_intCast_of_toInt hkq
  have hm := Toolkit.eq_intCast_of_toInt hkm
  have knq : I.toInt? (env "m" + -(env "n" * env "q")) = some (m - n * q) :=
    T _ _ (by rw [hm, hn, hq]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule33.body →
      (m < 0 → w ≠ 0) ∧ (w ≠ 0 ∨ n = 0) ∧ (p < 0 → env "a" + env "b" * w ^ n ≠ 0) ∧
        (q < 0 → env "c" + env "d" * (w ^ n)⁻¹ ≠ 0) ∧ (r < 0 → env "e" + env "f" * w ^ n ≠ 0) := by
    intro w h
    simp [rule33, Defined, eval, hkn, kmn, hkm, hkp, hkq, hkr] at h
    obtain ⟨⟨⟨h1, h1', h2⟩, h3, h4⟩, -, h5⟩ := h
    refine ⟨h1, ?_, h2, h4, h5⟩
    rcases lt_trichotomy n 0 with hn0 | hn0 | hn0
    · exact Or.inl (h1' hn0)
    · exact Or.inr hn0
    · exact Or.inl (h3 hn0)
  have hflip : ∀ w : 𝕜, (w ≠ 0 ∨ n = 0) → env "c" + env "d" * (w ^ n)⁻¹ ≠ 0 →
      env "d" + env "c" * w ^ n ≠ 0 := by
    intro w hw h0 h1
    apply h0
    rcases hw with hw | rfl
    · have hn' : w ^ n ≠ 0 := zpow_ne_zero n hw
      field_simp
      linear_combination h1
    · simp at h1 ⊢; linear_combination h1
  have hpow : ∀ w : 𝕜, (w ≠ 0 ∨ n = 0) → w ^ (n * q) ≠ 0 := by
    intro w hw
    rcases hw with hw | rfl
    · exact zpow_ne_zero _ hw
    · simp
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule33, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hm0, h0, h2, h4, h5⟩ := hD w hw
    simp [Defined, eval, hkn, hkp, hkq, hkr, knq, Toolkit.toInt_neg_one]
    have hw' : n < 0 → w ≠ 0 := fun hn0 => h0.resolve_right (by omega)
    have hwm : m < n * q → w ≠ 0 := fun hmq => by
      rcases h0 with hw | hn0
      · exact hw
      · subst hn0; exact hm0 (by simpa using hmq)
    exact ⟨⟨⟨hwm, hw', h2⟩, hw', fun hq0 => hflip w h0 (h4 hq0)⟩, hw', h5⟩
  · exact Eventually.of_forall fun _ => by simp [rule33, Defined]
  · simp only [rule33, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule33.integrals.map (·.1)) Φ "x" w)
        rule33.result) = Φ "I1" := by
      funext w
      simp [rule33, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    obtain ⟨hm0, h0, -, -, -⟩ := hD t hF.self_of_nhds
    simp [rule33, eval, hkn, hkm, hkp, hkq, hkr, kmn, knq, Toolkit.toInt_neg_one]
    left
    rw [show env "c" + env "d" * (t ^ n)⁻¹ = env "c" + env "d" * t ^ (-n) by rw [zpow_neg],
      Toolkit.neg_flip t (env "c") (env "d") n q h0]
    rcases h0 with ht | rfl
    · rw [zpow_sub₀ ht]; ring
    · simp

theorem rule33_real : rule33.Holds .real :=
  monoBinomTripleNegFlip_holds Interp.real

theorem rule33_complex : rule33.Holds .complex :=
  monoBinomTripleNegFlip_holds Interp.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem monoBinomTriplePosFlip_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule34.conditions rule34.body
      rule34.result rule34.integrals := by
  intro env hc t hF
  have heq := hc (.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")))
    (by simp [rule34])
  have hmn : env "mn" = -env "n" := by simpa [Cond.Holds, Defined, eval] using heq.2.2
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rule34, Defined, eval, hkn] at h
  have T : ∀ (v : 𝕜) (z : ℤ), v = (z : 𝕜) → I.toInt? v = some z :=
    fun v z h => (I.toInt?_eq _ _).2 h
  have hn := Toolkit.eq_intCast_of_toInt hkn
  have kmn : I.toInt? (env "mn") = some (-n) := T _ _ (by rw [hmn, hn]; push_cast; ring)
  have kmn' : I.toInt? (-env "n") = some (-n) := T _ _ (by rw [hn]; push_cast; ring)
  rcases hkm : I.toInt? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule34, Defined, eval, hkn, kmn, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rule34, Defined, eval, hkn, kmn, hkp] at h
  rcases hkq : I.toInt? (env "q") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule34, Defined, eval, hkn, kmn, hkq] at h
  rcases hkr : I.toInt? (env "r") with _ | r
  · exfalso
    have h := hF.self_of_nhds
    simp [rule34, Defined, eval, hkn, kmn, hkr] at h
  have hp := Toolkit.eq_intCast_of_toInt hkp
  have hr := Toolkit.eq_intCast_of_toInt hkr
  have hm := Toolkit.eq_intCast_of_toInt hkm
  have knpr : I.toInt? (env "m" + env "n" * (env "p" + env "r")) = some (m + n * (p + r)) :=
    T _ _ (by rw [hm, hn, hp, hr]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule34.body →
      (m < 0 → w ≠ 0) ∧ (w ≠ 0 ∨ n = 0) ∧ (p < 0 → env "a" + env "b" * w ^ n ≠ 0) ∧
        (q < 0 → env "c" + env "d" * (w ^ n)⁻¹ ≠ 0) ∧ (r < 0 → env "e" + env "f" * w ^ n ≠ 0) := by
    intro w h
    simp [rule34, Defined, eval, hkn, kmn, hkm, hkp, hkq, hkr] at h
    obtain ⟨⟨⟨h1, h1', h2⟩, h3, h4⟩, -, h5⟩ := h
    refine ⟨h1, ?_, h2, h4, h5⟩
    rcases lt_trichotomy n 0 with hn0 | hn0 | hn0
    · exact Or.inl (h1' hn0)
    · exact Or.inr hn0
    · exact Or.inl (h3 hn0)
  have bflip : ∀ w a b : 𝕜, (w ≠ 0 ∨ n = 0) → a + b * w ^ n ≠ 0 → b + a * (w ^ n)⁻¹ ≠ 0 := by
    intro w a b hw h0 h1
    apply h0
    rcases hw with hw | rfl
    · have hn' : w ^ n ≠ 0 := zpow_ne_zero n hw
      field_simp at h1
      linear_combination h1
    · simp at h1 ⊢; linear_combination h1
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule34, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hm0, h0, h2, h4, h5⟩ := hD w hw
    simp [Defined, eval, hkn, hkp, hkq, hkr, knpr, kmn', Toolkit.toInt_neg_one]
    have hw'' : 0 < n → w ≠ 0 := fun hn0 => h0.resolve_right (by omega)
    have hwp : m + n * (p + r) < 0 → w ≠ 0 := fun h => by
      rcases h0 with hw | hn
      · exact hw
      · subst hn; exact hm0 (by simpa using h)
    exact ⟨⟨⟨hwp, hw'', fun hp0 => bflip w _ _ h0 (h2 hp0)⟩, hw'', h4⟩, hw'',
      fun hr0 => bflip w _ _ h0 (h5 hr0)⟩
  · exact Eventually.of_forall fun _ => by simp [rule34, Defined]
  · simp only [rule34, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule34.integrals.map (·.1)) Φ "x" w)
        rule34.result) = Φ "I1" := by
      funext w
      simp [rule34, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [rule34, eval, hkn, hkm, hkp, hkq, hkr, kmn, kmn', knpr, Toolkit.toInt_neg_one]
    obtain ⟨-, h0, -, -, -⟩ := hD t hF.self_of_nhds
    rw [Toolkit.pos_flip t (env "a") (env "b") n p h0, Toolkit.pos_flip t (env "e") (env "f") n r h0]
    simp only [zpow_neg]
    rcases h0 with ht | rfl
    · rw [zpow_add₀ ht, mul_add, zpow_add₀ ht]; ring
    · simp

theorem rule34_real : rule34.Holds .real :=
  monoBinomTriplePosFlip_holds Interp.real

theorem rule34_complex : rule34.Holds .complex :=
  monoBinomTriplePosFlip_holds Interp.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.3.6 #27: rewriting as the same integral. -/
theorem rubi1136r27_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule31.conditions
      rule31.body rule31.result
      rule31.integrals := by
  intro env _ t hF
  simp [rule31, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "g" = g, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule31_fractional_real : rule31.HoldsF .real :=
  rubi1136r27_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule31_fractional_complex : rule31.HoldsF .complex :=
  rubi1136r27_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.3.6 #33: rewriting as the same integral. -/
theorem rubi1136r33_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule37.conditions
      rule37.body rule37.result
      rule37.integrals := by
  intro env _ t hF
  simp [rule37, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule37_fractional_real : rule37.HoldsF .real :=
  rubi1136r33_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule37_fractional_complex : rule37.HoldsF .complex :=
  rubi1136r33_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #25: raising the exponent of `a + b x^n`. -/
theorem rubi1136r25Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule29_nondegenerate.conditions
      rule29_nondegenerate.body
      rule29_nondegenerate.result rule29_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule29_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨⟨⟨ha, -⟩, hn⟩, hr⟩, hp⟩ := hcs
  obtain ⟨⟨⟨hX, hN, hA⟩, -, hC⟩, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hg := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXi
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := ((((K.hasDerivAt_scale hXi.self_of_nhds).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hCi.self_of_nhds)).const_mul
    (-((b * e + -(a * f)) * (a * g * n * (b * c + -(a * d)) * (p + 1))⁻¹))).add
    (h1.const_mul ((a * n * (b * c + -(a * d)) * (p + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one m hX0, K.pow_add_one p hA0, K.pow_add_one q hC0]
  generalize P.pow (g * t) m = X
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) q = V
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  generalize hs : b * c + -(a * d) = s at hr ⊢
  field_simp
  rw [← hzA, ← hzC, ← hs]
  ring

theorem rule29_nondegenerate_fractional_real : rule29_nondegenerate.HoldsF .real :=
  rubi1136r25Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule29_nondegenerate_fractional_complex : rule29_nondegenerate.HoldsF .complex :=
  rubi1136r25Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- Release #39: `(e1 + f1 x^(n / 2))^r (e2 + f2 x^(n / 2))^r = (e1 e2 + f1 f2 x^n)^r` when
`e2 f1 + e1 f2 = 0`. -/
theorem r1136c39_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r) :
    AntiderivRecHoldsF I P "x" rule39.conditions rule39.body
      rule39.result rule39.integrals := by
  intro env hcs t hF
  simp [rule39, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e1" = e1, env "e2" = e2, env
    "f1" = f1, env "f2" = f2, env "g" = g, env "m" = m, env "n" = n, env "n2" = n2, env "p" = p,
    env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, h, o1, o2⟩ := hcs
  obtain ⟨N, rfl⟩ : ∃ N, n = 2 * N := ⟨n * 2⁻¹, by field_simp⟩
  have hN2 : 2 * N * 2⁻¹ = N := by field_simp
  simp only [hN2] at *
  obtain ⟨⟨hXAC, hN, hD⟩, -, hE⟩ := hF
  have factor (x : 𝕜) (hx : P.powDefined x N) : e1 * e2 + f1 * f2 * P.pow x (2 * N) =
      (e1 + f1 * P.pow x N) * (e2 + f2 * P.pow x N) := by
    have h' := (combine x N N 1 hx hx).2
    rw [show N + N * ((1 : ℤ) : 𝕜) = 2 * N by push_cast; ring] at h'
    rw [h', zpow_one]
    linear_combination -P.pow x N * h
  have hQ : ∀ᶠ x in 𝓝 t, P.powDefined (e1 * e2 + f1 * f2 * P.pow x (2 * N)) r := by
    filter_upwards [hN, hD, hE] with x h₁ h₂ h₃
    exact factor x h₁ ▸ (product _ _ _ _ _ _ o1 o2 h h₂ h₃).1
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  rw [factor t hN.self_of_nhds,
    (product _ _ _ _ _ _ o1 o2 h hD.self_of_nhds hE.self_of_nhds).2]
  ring

theorem rule39_fractional_real : rule39.HoldsF .real :=
  r1136c39_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_pow_add_mul_intCast Toolkit.real_pow_product

theorem rule39_fractional_complex : rule39.HoldsF .complex :=
  r1136c39_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_pow_add_mul_intCast Toolkit.complex_pow_product

end

/-! Rules whose substitution is `y = x ^ (m + 1)`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule26_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule26.x rule26.conditions rule26.body rule26.result
      rule26.integrals rule26.substs :=
  antiderivSubstHoldsF_power_succ K A "m" (by decide) (fun _ hc => (K.int_over_succ (hc _
  (List.mem_of_getElem? (i := 0) rfl))).1)
    fun env hc v hv => .mul_right (.mul_right (.factor_mul (fun _ => eval_power_self) (.pow (.app2
    _ (.var rfl) (.app2 _ (.var rfl) (.power_over K A hv (K.int_over_succ (hc _
    (List.mem_of_getElem? (i := 0) rfl))) trivial rfl))) (.var rfl) (by decide))) (.pow (.app2 _
    (.var rfl) (.app2 _ (.var rfl) (.power_over K A hv (K.int_over_succ (hc _ (List.mem_of_getElem?
    (i := 0) rfl))) trivial rfl))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _
    (.var rfl) (.power_over K A hv (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 0) rfl)))
    trivial rfl))) (.var rfl) (by decide))

theorem rule26_fractional_real : CRule.HoldsF rule26 .real :=
  rule26_substF PowerCalc.real PowerAlg.real

theorem rule26_fractional_complex : CRule.HoldsF rule26 .complex :=
  rule26_substF PowerCalc.complex PowerAlg.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule28_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule28.conditions rule28.body rule28.result rule28.integrals := by
  refine L.reduction (derivative% rule28) rfl (by decide) fun env hc x hF => ?_
  simp only [rule28, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Smooth] at hc hF ⊢
  generalize env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q, env "e" = e, env "f" = f at *
  obtain ⟨Ho1, Hg1, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨⟨H10, H11, H12⟩, H13, H14⟩, H15⟩ := hF
  have hp1 := L.shift (v := g * x) (e := m + 1) (r := P.pow (g * x) m * (g * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := g * x) (e := m + 1 + -1) (r := P.pow (g * x) m) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hp4 := L.shift (v := a + b * P.pow x n) (e := p + 1) (r := P.pow (a + b * P.pow x n) p
      * (a + b * P.pow x n)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a + b
      * P.pow x n) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := c + d * P.pow x n) (e := q + -1) (r := P.pow (c + d * P.pow x n) q
      * (c + d * P.pow x n)⁻¹) 1 (-1) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := c + d * P.pow x n) (e := q + -1 * 1) (r := P.pow (c + d
      * P.pow x n) q * (c + d * P.pow x n)⁻¹) 1 (-1) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp4.2, hp5.2, hp6.2, hp7.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * b * g * n * (p + 1) ≠ 0 := by
    rw [show a * b * g * n * (p + 1) = a * b * g * n * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) (H1)) (H5)) (hn1)
  have hn3 : a * b * n * (p + 1) ≠ 0 := by
    rw [show a * b * n * (p + 1) = a * b * n * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) (H5)) (hn1)
  refine ⟨⟨⟨⟨H10, H11, hp4.1⟩, H11, hp7.1⟩, H11⟩, ⟨⟨⟨⟨hp1.1, H11, hp4.1⟩, H11, H14⟩, hn2⟩, hn3⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx2 : c + d * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H14)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (g * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (a + b * X2) p = X3 at *
  generalize P.pow (c + d * X2) q = X4 at *
  generalize eD1 : c + d * X2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule28_fractional_real : rule28.HoldsF .real := rule28_reduction Laws.real .real

theorem rule28_fractional_complex : rule28.HoldsF .complex := rule28_reduction Laws.complex .complex

/-- `rule30` where the denominators of the result are not zero. -/
def rule30_nondegenerate : CRule := {rule30 with
  id := rule30.id ++ "_nondegenerate"
  conditions := rule30.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .add (.app2 .add
      (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.app2 .mul (.var "n") (.var "q")))
      (.var "n")) (.int 1)) (.int 0)]}

theorem rule30_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule30_nondegenerate.conditions rule30_nondegenerate.body
        rule30_nondegenerate.result rule30_nondegenerate.integrals := by
  refine L.reduction (derivative% rule30_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule30_nondegenerate, rule30, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Smooth] at hc hF ⊢
  generalize env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q, env "e" = e, env "f" = f at *
  obtain ⟨Hg1, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11⟩ := hc
  obtain ⟨⟨⟨H12, H13, H14⟩, H15, H16⟩, H17⟩ := hF
  have hp1 := L.shift (v := g * x) (e := m + 1) (r := P.pow (g * x) m * (g * x)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := g * x) (e := m + 1 + -1) (r := P.pow (g * x) m) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hp4 := L.shift (v := a + b * P.pow x n) (e := p + 1) (r := P.pow (a + b * P.pow x n) p
      * (a + b * P.pow x n)) 1 1 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a + b
      * P.pow x n) p) 1 0 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := c + d * P.pow x n) (e := q + -1) (r := P.pow (c + d * P.pow x n) q
      * (c + d * P.pow x n)⁻¹) 1 (-1) H16 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := c + d * P.pow x n) (e := q + -1 * 1) (r := P.pow (c + d
      * P.pow x n) q * (c + d * P.pow x n)⁻¹) 1 (-1) H16 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp4.2, hp5.2, hp6.2, hp7.2]
  have hn1 : b * g * (m + n * (p + q + 1) + 1) ≠ 0 := by
    rw [show b * g * (m + n * (p + q + 1) + 1) = b * g * (m + n * p + n * q + n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H4) (H1)) (H11)
  have hn2 : b * (m + n * (p + q + 1) + 1) ≠ 0 := by
    rw [show b * (m + n * (p + q + 1) + 1) = b * (m + n * p + n * q + n + 1) by ring]
    exact mul_ne_zero (H4) (H11)
  refine ⟨⟨⟨⟨H12, H13, H14⟩, H13, hp7.1⟩, H13⟩, ⟨⟨⟨⟨hp1.1, H13, hp4.1⟩, H13, H16⟩, hn1⟩, hn2⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hx2 : c + d * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H16)
  have hn3 : m + n * (p + q + 1) + 1 ≠ 0 := fun h => H11 (by linear_combination h)
  generalize P.pow (g * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (a + b * X2) p = X3 at *
  generalize P.pow (c + d * X2) q = X4 at *
  generalize eD1 : c + d * X2 = D1 at *
  generalize eD2 : m + n * (p + q + 1) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule30_nondegenerate_fractional_real : rule30_nondegenerate.HoldsF .real :=
    rule30_nondegenerate_reduction Laws.real

theorem rule30_nondegenerate_fractional_complex : rule30_nondegenerate.HoldsF .complex :=
    rule30_nondegenerate_reduction Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule33_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule33.conditions rule33.body rule33.result rule33.integrals := by
  refine L.reduction (derivative% rule33) rfl (by decide) fun env hc x hF => ?_
  simp only [rule33, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
      Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
      Int.cast_one, Smooth] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c,
      env "d" = d, env "mn" = mn, env "q" = q, env "e" = e, env "f" = f, env "r" = r at *
  obtain ⟨rfl, k1, rfl⟩ := hc
  obtain ⟨⟨⟨H1, H2, H3⟩, H4, H5⟩, H6, H7⟩ := hF
  have hp1 := L.shift (v := x) (e := -1 * n) (r := (P.pow x n)⁻¹) (-1) 0 H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : P.pow x n ^ (-k1) = (P.pow x n ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow_ne H2) (-1) 0
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.shift₂ (v := x) (e := m + -1 * n * (k1 : 𝕜)) (r := P.pow x m *
      (P.pow x n ^ k1)⁻¹) 1 (-k1) 0 H1 H2
      rfl (by push_cast; ring) (by rw [hz1] <;> simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2] at H5 ⊢
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H2)
  have hn1 : P.pow x n * c + d ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by
    rw [show c + d * (P.pow x n)⁻¹ = (P.pow x n * c + d) * (1 / P.pow x n) by
        (generalize P.pow x n = X2 at *; field_simp), h, zero_mul])
  have hp3 := L.int_pow (v := c + d * (P.pow x n)⁻¹) (e := (k1 : 𝕜)) (r :=
      (P.pow x n * c + d) ^ k1 * (P.pow x n ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H5)
      (by ring) (by
      rw [show c + d * (P.pow x n)⁻¹ = (P.pow x n * c + d) * P.pow x n ^ (-1 : ℤ) by
          (generalize P.pow x n = X2 at *; field_simp), mul_zpow, ← zpow_mul (P.pow x n), show
            (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hn2 : d + c * P.pow x n ≠ 0 := fun h => hn1 (by linear_combination h)
  have hp4 := L.int_pow (v := d + c * P.pow x n) (e := (k1 : 𝕜)) (r := (P.pow x n * c + d) ^ k1) k1
      (hn2)
      (by ring) (by
      rw [show d + c * P.pow x n = (P.pow x n * c + d) by ring, ])
  simp only [hp3.2, hp4.2]
  refine ⟨⟨⟨⟨hp2.1, H2, H3⟩, H2, hp4.1⟩, H2, H7⟩, ?_⟩
  ring

theorem rule33_fractional_real : rule33.HoldsF .real := rule33_reduction Laws.real

theorem rule33_fractional_complex : rule33.HoldsF .complex := rule33_reduction Laws.complex

theorem rule34_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule34.conditions rule34.body rule34.result rule34.integrals := by
  refine L.reduction (derivative% rule34) rfl (by decide) fun env hc x hF => ?_
  simp only [rule34, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
      Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
      Int.cast_one, Smooth] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c,
      env "d" = d, env "mn" = mn, env "q" = q, env "e" = e, env "f" = f, env "r" = r at *
  obtain ⟨rfl, ⟨k1, rfl⟩, k2, rfl⟩ := hc
  obtain ⟨⟨⟨H1, H2, H3⟩, H4, H5⟩, H6, H7⟩ := hF
  have hp1 := L.shift (v := x) (e := -1 * n) (r := (P.pow x n)⁻¹) (-1) 0 H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : P.pow x n ^ (k1 + k2) = P.pow x n ^ k1 * P.pow x n ^ k2 := zpow_shift₂ (m := k1) (n :=
      k2) (L.pow_ne H2) 1 1 0 (by ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.shift₂ (v := x) (e := m + n * ((k1 : 𝕜) + (k2 : 𝕜))) (r := P.pow x m *
      (P.pow x n ^ k1 * P.pow x n ^ k2)) 1 (k1 + k2) 0 H1 H2
      rfl (by push_cast; ring) (by rw [hz1] <;> simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2] at H5 ⊢
  have hn1 : P.pow x n * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination h)
  have hp3 := L.int_pow (v := a + b * P.pow x n) (e := (k1 : 𝕜)) (r := (P.pow x n * b + a) ^ k1) k1
      (L.pow.ne_zero _ _ H3)
      (by ring) (by
      rw [show a + b * P.pow x n = (P.pow x n * b + a) by ring, ])
  have hn2 : P.pow x n * f + e ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination h)
  have hp4 := L.int_pow (v := e + f * P.pow x n) (e := (k2 : 𝕜)) (r := (P.pow x n * f + e) ^ k2) k2
      (L.pow.ne_zero _ _ H7)
      (by ring) (by
      rw [show e + f * P.pow x n = (P.pow x n * f + e) by ring, ])
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H2)
  have hn3 : b + a * (P.pow x n)⁻¹ ≠ 0 := by
    rw [show b + a * (P.pow x n)⁻¹ = ((P.pow x n * b + a)) / (P.pow x n) by
        (generalize P.pow x n = X2 at *; field_simp)]
    exact div_ne_zero (hn1) ((L.pow_ne H2))
  have hz2 : P.pow x n ^ (-k1) = (P.pow x n ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow_ne H2) (-1) 0
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.int_pow (v := b + a * (P.pow x n)⁻¹) (e := (k1 : 𝕜)) (r :=
      (P.pow x n * b + a) ^ k1 * (P.pow x n ^ k1)⁻¹) k1 (hn3)
      (by ring) (by
      rw [show b + a * (P.pow x n)⁻¹ = (P.pow x n * b + a) * P.pow x n ^ (-1 : ℤ) by
          (generalize P.pow x n = X2 at *; field_simp), mul_zpow, ← zpow_mul (P.pow x n), show
            (-1 : ℤ) * k1 = -k1 by ring, hz2])
  have hn4 : f + e * (P.pow x n)⁻¹ ≠ 0 := by
    rw [show f + e * (P.pow x n)⁻¹ = ((P.pow x n * f + e)) / (P.pow x n) by
        (generalize P.pow x n = X2 at *; field_simp)]
    exact div_ne_zero (hn2) ((L.pow_ne H2))
  have hz3 : P.pow x n ^ (-k2) = (P.pow x n ^ k2)⁻¹ := zpow_shift (n := k2) (L.pow_ne H2) (-1) 0
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.int_pow (v := f + e * (P.pow x n)⁻¹) (e := (k2 : 𝕜)) (r :=
      (P.pow x n * f + e) ^ k2 * (P.pow x n ^ k2)⁻¹) k2 (hn4)
      (by ring) (by
      rw [show f + e * (P.pow x n)⁻¹ = (P.pow x n * f + e) * P.pow x n ^ (-1 : ℤ) by
          (generalize P.pow x n = X2 at *; field_simp), mul_zpow, ← zpow_mul (P.pow x n), show
            (-1 : ℤ) * k2 = -k2 by ring, hz3])
  simp only [hp3.2, hp4.2, hp5.2, hp6.2]
  refine ⟨⟨⟨⟨hp2.1, hp1.1, hp5.1⟩, hp1.1, H5⟩, hp1.1, hp6.1⟩, ?_⟩
  have hx2 : P.pow x n ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H2))
  have hx3 : P.pow x n ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow_ne H2))
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  generalize X2 ^ k1 = X3 at *
  generalize X2 ^ k2 = X4 at *
  generalize P.pow (c + d * X2⁻¹) q = X5 at *
  generalize (X2 * b + a) ^ k1 = X6 at *
  generalize (X2 * f + e) ^ k2 = X7 at *
  field_simp

theorem rule34_fractional_real : rule34.HoldsF .real := rule34_reduction Laws.real

theorem rule34_fractional_complex : rule34.HoldsF .complex := rule34_reduction Laws.complex

end

end OSR.Rubi.S1_1_3_6
