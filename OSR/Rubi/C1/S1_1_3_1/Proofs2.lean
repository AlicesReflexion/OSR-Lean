module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Decide
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1_3_1.Stated
public import OSR.Rubi.C1.S1_1_3_7.Stated
public import OSR.Rubi.C1.S1_1_3_8.Stated
public import OSR.Rubi.C1.S1_2_2_3.Stated
public import OSR.Rubi.C1.S1_2_3_1.Stated
public import OSR.Rubi.C1.S1_2_3_6.Stated
public import OSR.Rubi.C1.S1_3_1.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReciprocalSubstitution
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.SubstitutionRange
public import OSR.Toolkit.WeakerConditions
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_1

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem r1131c47_proof (I : Interp K) : AntiderivRecHolds I "x"
    rule47.conditions rule47.body rule47.result rule47.integrals := by
  apply Toolkit.holds_of_residual_obligations
  intro env guards t source
  have E0 : ((env "a2"*env "b1")+(env "a1"*env "b2"))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int (0))) (by simp [rule47])).2.2
    simpa [eval] using H
  rcases hn : I.toInt? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [rule47,Defined,eval,hn] at H
  have vn := (I.toInt?_eq _ _).1 hn
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [rule47,Defined,eval,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some 3 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have h2n : I.toInt? (2*env "n")=some (2*jn) := (I.toInt?_eq _ _).2 (by rw [vn];push_cast;ring)
  have sgn : 2*jn<0 ↔ jn<0 := by omega
  have square (z:K) : z^(2*jn) = (z^jn)^2 := by rw [mul_comm,zpow_mul];norm_num
  have factor (z:K) : ((env "a1"*env "a2")+(env "b1"*env "b2"*(z^(2*jn))))=(env "a1"+(env "b1"*(z^jn)))*(env "a2"+(env "b2"*(z^jn))) := by
    rw [square]
    linear_combination -(z^jn)*E0
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    normalise [rule47,Defined,eval,hn,hp,i2,i3,i4,h2n,square] at hz
    normalise [rule47,Defined,eval,hn,hp,i2,i3,i4,h2n,sgn,factor,mul_eq_zero] 
    all_goals aesop
  · normalise [rule47,Defined,eval,hn,hp,i2,i3,i4,h2n,sgn,factor,mul_zpow]

theorem rule47_real : rule47.Holds .real := r1131c47_proof Interp.real

theorem rule47_complex : rule47.Holds .complex := r1131c47_proof Interp.complex

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rule56_real : rule56.Holds .real := by
  apply S1.invert
  intro env guards t source
  rcases hn : intValue? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [rule56,Defined,eval,Interp.real,hn] at H
  rcases hp : intValue? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [rule56,Defined,eval,Interp.real,hp] at H
  rcases hq : intValue? (env "q") with _|jq
  · have H := source.self_of_nhds
    normalise [rule56,Defined,eval,Interp.real,hq] at H
  have val := (intValue?_eq _ _).1 hq
  have neg : jq<0 := by
    have H := (guards (.gt (.int 0) (.var "q")) (by simp [rule56])).2.2
    have H : env "q" < 0 := by simpa [eval,Interp.real] using H
    rw [val] at H
    exact_mod_cast H
  have en : intValue? (-env "q")=some (-jq) := (intValue?_eq _ _).2 (by rw [val];push_cast;rfl)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have it : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro z hz
    normalise [rule56,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hp,hq] at hz
    tauto
  · intro w w0 sourceW
    normalise [rule56,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hp,hq,w0] at sourceW
    normalise [rule56,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hp,hq,w0]
    all_goals aesop

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem binomNegPow_holds [CharZero 𝕜] (I : Interp 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" listRule5.conditions listRule5.body listRule5.result
      listRule5.integrals := by
  intro env hc t hF
  have hgt := hc (.gt (.int 0) (.var "n")) (by simp [listRule5])
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule5, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule5, Defined, eval, hkp] at h
  have hn := Toolkit.eq_intCast_of_toInt hkn
  have hp := Toolkit.eq_intCast_of_toInt hkp
  have hneg : n < 0 := by
    simp only [Cond.Holds, Defined, eval, true_and] at hgt
    rw [hn] at hgt
    have h' : I.lt ((n : ℚ) : 𝕜) ((0 : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgt
    exact_mod_cast (hlt _ _).1 h'
  have hnp : I.toInt? (env "n" * env "p") = some (n * p) :=
    (I.toInt?_eq _ _).2 (by rw [hn, hp]; push_cast; ring)
  have hmn : I.toInt? (-env "n") = some (-n) :=
    (I.toInt?_eq _ _).2 (by rw [hn]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) listRule5.body →
      w ≠ 0 ∧ (p < 0 → env "a" + env "b" * w ^ n ≠ 0) := by
    intro w h
    simp [listRule5, Defined, eval, hkn, hkp] at h
    exact ⟨h.1 hneg, h.2⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule5, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hw0, hpz⟩ := hD w hw
    simp [Defined, eval, hnp, hmn, hkp, hw0]
    intro hp0 h0
    apply hpz hp0
    have hwn : w ^ n ≠ 0 := zpow_ne_zero n hw0
    have := congrArg (· * w ^ n) h0
    simp only [zero_mul, add_mul, mul_assoc, inv_mul_cancel₀ hwn, mul_one] at this
    linear_combination this
  · exact Eventually.of_forall fun _ => by simp [listRule5, Defined]
  · simp only [listRule5, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (listRule5.integrals.map (·.1)) Φ "x" w)
        listRule5.result) = Φ "I1" := by
      funext w
      simp [listRule5, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    obtain ⟨ht0, -⟩ := hD t hF.self_of_nhds
    simp [listRule5, eval, hnp, hmn, hkn, hkp]
    simpa using Toolkit.binom_core t (env "a") (env "b") n p ht0

theorem listRule5_real : listRule5.Holds .real :=
  binomNegPow_holds Interp.real Interp.real_lt_rat

theorem listRule5_complex : listRule5.Holds .complex :=
  binomNegPow_holds Interp.complex Interp.complex_lt_rat

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.3.1 #41: rewriting as the same integral. -/
theorem rubi1131r41_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule38.conditions
      rule38.body rule38.result
      rule38.integrals := by
  intro env hcs t hF
  simp [rule38, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule38_fractional_real : rule38.HoldsF .real :=
  rubi1131r41_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule38_fractional_complex : rule38.HoldsF .complex :=
  rubi1131r41_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.1.3.1 #2: rewriting as another integral. -/
theorem rubi1131r2_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) :
    AntiderivSubstHoldsF I P "x" listRule2.conditions
      listRule2.body listRule2.result
      listRule2.integrals listRule2.substs := by
  intro env hcs t hF
  simp [listRule2, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, -, hn1, hri1⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hrt := PowerAlg.root K al hba.self_of_nhds (by tauto : ¬n = 0) hri1
    (show n⁻¹ + (-1) = n⁻¹ + -1 by ring)
  have hrt0 := al.ne_zero _ _ hba.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined x (n⁻¹ + (-1)) :=
    K.defined_nhds _ _ hrt.1
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined (a + b * x) p :=
    (((hasDerivAt_id' (P.pow t n)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbb.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp' (f := fun v => v)
    hba.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  simp only [hrt.2]
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  clear hu1 hu2 hba hbb h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  generalize P.pow t n = W2 at *
  generalize hz2 : a + b * W2 = z2 at *
  field_simp

theorem listRule2_fractional_real : listRule2.HoldsF .real :=
  rubi1131r2_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real

theorem listRule2_fractional_complex : listRule2.HoldsF .complex :=
  rubi1131r2_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 1.1.3.1 c35: `(a + b x^n)^p = x^(n p) (b + a x^(-n))^p` for integers `n < 0` and `p`. -/
theorem rule35_fractional_real : rule35.HoldsF .real := by
  show Toolkit.r1131c35.HoldsF .real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" Toolkit.r1131c35.conditions
    Toolkit.r1131c35.body Toolkit.r1131c35.result
      Toolkit.r1131c35.integrals
  intro env hcs t hF
  simp [Toolkit.r1131c35, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff] at *
  obtain ⟨⟨n1, hn⟩, -, ⟨k, hk⟩⟩ := hcs
  rw [Interp.real.toInt?_eq] at hn hk
  subst hn hk
  simp only [← Int.cast_neg, ← Int.cast_mul, Real.rpow_intCast] at *
  have key : ∀ x : ℝ, x ≠ 0 → b + a * x ^ (-n1) = x ^ (-n1) * (a + b * x ^ n1) := fun x hx => by
    rw [zpow_neg]
    field_simp
    ring
  have hU : ∀ᶠ x in 𝓝 t, x ≠ 0 ∧ b + a * x ^ (-n1) ≠ 0 := (hF.1.and hF.2).mono fun x h => by
    have hx : x ≠ 0 := by rcases h.1 with h | h; exacts [h.ne', h.1]
    have hq : a + b * x ^ n1 ≠ 0 := by rcases h.2 with h | h; exacts [h.ne', h.1]
    exact ⟨hx, by rw [key x hx]; exact mul_ne_zero (zpow_ne_zero _ hx) hq⟩
  refine ⟨⟨hU.mono fun x h => Or.inr ⟨h.1, n1 * k, rfl⟩, hU.mono fun x h => Or.inr ⟨h.1, -n1, rfl⟩,
    hU.mono fun x h => Or.inr ⟨h.2, k, rfl⟩⟩, fun Φ i1 => i1.congr_deriv ?_⟩
  have ht := hU.self_of_nhds.1
  rw [key t ht, mul_zpow, zpow_mul, ← mul_assoc, ← mul_zpow, ← zpow_add₀ ht]
  simp

end

section
open OSR OSR.Calculus

/-- `rubi1131r4` with the condition `a ≠ 0`. -/
def rule41_nondegenerate : CRule :=
  { rule41 with
    id := rule41.id ++ "_nondegenerate"
    conditions := [.int (.app2 .add (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "p")) (.int 1)),
    .gt (.int 0) (.app2 .add (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "p")) (.int 1)),
    .ne (.var "p") (.int (-1))] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.3.1 #4: raising `p` by 1. -/
theorem rubi1131r4Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule41_nondegenerate.conditions
      rule41_nondegenerate.body
        rule41_nondegenerate.result
      rule41_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule41_nondegenerate, rule41, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨⟨hn1, -⟩, ⟨hn2, ho1⟩, hn3, hn4⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have hn2 := K.ne_of_closed_neg_one hn2
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow x n) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * P.pow v n)
    hd1.self_of_nhds (((K.hasDerivAt_comp' (f := fun v => v) hba.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * P.pow t n) (p + 1) = P.pow (a + b * P.pow t n) p * (a + b * P.pow t n)
    ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  generalize P.pow (a + b * P.pow t n) (p + 1) = W1 at *
  generalize P.pow (a + b * P.pow t n) p = W2 at *
  generalize P.pow t n = W3 at *
  generalize hz2 : a + b * W3 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule41_nondegenerate_fractional_real : rule41_nondegenerate.HoldsF .real :=
  rubi1131r4Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule41_nondegenerate_fractional_complex : rule41_nondegenerate.HoldsF
  .complex :=
  rubi1131r4Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S1_1_3_1.rule1 _root_.OSR.Rubi.S1_2_2_3.listRule7
  _root_.OSR.Rubi.S1_2_2_3.listRule8
  _root_.OSR.Rubi.S1_2_3_1.rule5 _root_.OSR.Rubi.S1_1_3_7.rule50 _root_.OSR.Rubi.S1_1_3_7.rule51
  _root_.OSR.Rubi.S1_3_1.rule12 _root_.OSR.Rubi.S1_1_3_8.rule32 _root_.OSR.Rubi.S1_1_3_8.rule33
  _root_.OSR.Rubi.S1_2_3_6.rule3 _root_.OSR.Rubi.S1_2_3_6.rule4
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- The cube of `x^n`. -/
theorem triple {I : Interp 𝕜} {P : PowerExt I}
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    {x n : 𝕜} (h : P.powDefined x n) : P.pow x (3 * n) = P.pow x n ^ 3 := by
  have := (combine x n n 2 h h).2
  rw [show n + n * ((2 : ℤ) : 𝕜) = 3 * n by push_cast; ring] at this
  rw [this]
  norm_cast
  ring

omit [CharZero 𝕜] in
/-- 1.1.3.1 #47: `(a1 + b1 x^n)^p (a2 + b2 x^n)^p = (a1 a2 + b1 b2 x^(2 n))^p` when
`a2 b1 + a1 b2 = 0`. -/
theorem r1131c47_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r) :
    AntiderivRecHoldsF I P "x" rule47.conditions rule47.body
      rule47.result rule47.integrals := by
  intro env hcs t hF
  simp [rule47, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a1" = a1, env "a2" = a2, env "b1" = b1, env "b2" = b2, env "n" = n, env "p" = p
    at *
  obtain ⟨hr, h1, h2⟩ := hcs
  obtain ⟨⟨hN, hA⟩, -, hC⟩ := hF
  have hd (x : 𝕜) (h : P.powDefined x n) := Toolkit.pow_two_mul_eq_sq combine h
  have e1 (y : 𝕜) : (a1 + b1 * y) * (a2 + b2 * y) = a1 * a2 + b1 * b2 * y ^ 2 := by
    linear_combination y * hr
  have hp (x : 𝕜) (h3 : P.powDefined (a1 + b1 * P.pow x n) p)
      (h4 : P.powDefined (a2 + b2 * P.pow x n) p) := product a1 a2 b1 b2 (P.pow x n) p h1 h2 hr h3
        h4
  simp only [e1] at hp
  refine ⟨⟨hN.mono fun x h => (hd x h).1, ((hN.and hA).and hC).mono fun x h => ?_⟩, fun Φ h3 => ?_⟩
  · rw [(hd x h.1.1).2]
    exact (hp x h.1.2 h.2).1
  · convert h3 using 1
    rw [(hd t hN.self_of_nhds).2]
    exact (hp t hA.self_of_nhds hC.self_of_nhds).2.symm

theorem rule47_fractional_real : rule47.HoldsF .real :=
  r1131c47_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_pow_add_mul_intCast Toolkit.real_pow_product

theorem rule47_fractional_complex : rule47.HoldsF .complex :=
  r1131c47_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_pow_add_mul_intCast Toolkit.complex_pow_product

omit [CharZero 𝕜] in
/-- 1.1.3.1 #56: the substitution `u = 1 / x`. -/
theorem r1131c56_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" rule56.conditions rule56.body
      rule56.result rule56.integrals rule56.substs := by
  intro env hcs t hF
  simp [rule56, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨k, hk⟩, -⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hX, hD⟩, hA⟩ := hF
  have ht := K.ne_zero _ _ hX.self_of_nhds
  have e1 (x : 𝕜) : P.pow x (-(k : 𝕜)) = P.pow x⁻¹ k := by
    rw [← Int.cast_neg, K.pow_int, K.pow_int, zpow_neg, inv_zpow]
  have hi {q : 𝕜 → Prop} (h : ∀ᶠ x in 𝓝 t, q x) : ∀ᶠ x in 𝓝 t⁻¹, q x⁻¹ :=
    (continuousAt_inv₀ (inv_ne_zero ht)).eventually (by rwa [inv_inv])
  have h0 : ∀ᶠ x in 𝓝 t⁻¹, x ≠ 0 := eventually_ne_nhds (inv_ne_zero ht)
  refine ⟨⟨(eventually_ne_nhds ht).mono fun v h => Or.inl h, ⟨⟨h0.mono fun x h => ?_,
    (hi hD).mono fun x h => ?_⟩, (hi hA).mono fun x h => ?_⟩,
      h0.mono fun x h => Or.inl (pow_ne_zero 2 h)⟩, fun Φ h1 => ?_⟩
  · exact_mod_cast K.int_defined x (-k) h
  · rwa [e1]
  · rwa [e1]
  · refine (h1.comp t (hasDerivAt_inv ht)).neg.congr_deriv ?_
    rw [e1, inv_inv]
    field_simp

theorem rule56_fractional_real : rule56.HoldsF .real :=
  r1131c56_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule56_fractional_complex : rule56.HoldsF .complex :=
  r1131c56_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

/-! Rules whose substitution is `y = 1/x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule36_substF {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (K : PowerCalc I P) (A : PowerAlg I P) (R : PowerReciprocal P) :
    AntiderivSubstHoldsF I P rule36.x rule36.conditions rule36.body rule36.result
      rule36.integrals rule36.substs :=
  antiderivSubstHoldsF_reciprocal K (.inr rfl)
    fun env hc v hd => have hv := K.ne_zero_of_occurs "n" (by decide) hd; ⟨hv, .inv_two K hv (.pow
    (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.inv_pow R))) (.var rfl) (by decide))⟩

theorem rule36_fractional_real : CRule.HoldsF rule36 .real :=
  rule36_substF PowerCalc.real PowerAlg.real PowerReciprocal.real

theorem rule36_fractional_complex : CRule.HoldsF rule36 .complex :=
  rule36_substF PowerCalc.complex PowerAlg.complex PowerReciprocal.complex

theorem rule50_substF {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (K : PowerCalc I P) (A : PowerAlg I P) (R : PowerReciprocal P) :
    AntiderivSubstHoldsF I P rule50.x rule50.conditions rule50.body rule50.result
      rule50.integrals rule50.substs :=
  antiderivSubstHoldsF_reciprocal K (.inr rfl)
    fun env hc v hd => have hv := K.ne_zero_of_occurs "n" (by decide) hd; ⟨hv, .inv_two K hv (.app2
    _ (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.inv_pow R))) (.var rfl) (by decide)) (.pow
    (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.inv_pow R))) (.var rfl) (by decide)))⟩

theorem rule50_fractional_real : CRule.HoldsF rule50 .real :=
  rule50_substF PowerCalc.real PowerAlg.real PowerReciprocal.real

theorem rule50_fractional_complex : CRule.HoldsF rule50 .complex :=
  rule50_substF PowerCalc.complex PowerAlg.complex PowerReciprocal.complex

end

/-! Rules of 1.1.3 and 4.1.3 with one more condition over ℝ -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule39_nondegenerate_fractional_real : CRule.HoldsF rule39_nondegenerate .real :=
  antiderivSubstHoldsF_deriv (by decide) fun env H₀ => by
    have ha₀ : env "a" ≠ 0 := value_ne_zero (e := .var "a") (H₀ _ (List.mem_of_getElem? (i := 1)
      rfl))
    have hb₀ : env "b" ≠ 0 := value_ne_zero (e := .var "b") (H₀ _ (List.mem_of_getElem? (i := 2)
      rfl))
    have hn₀ : env "n" ≠ 0 := value_ne_zero (e := .var "n") (H₀ _ (List.mem_of_getElem? (i := 3)
      rfl))
    have he : ((∃ k : ℤ, env "n" * 2⁻¹ = k) ∨ ¬ ∃ k : ℤ, env "n" = k) ∨ (∃ k : ℤ, env "p" = k) ∨
        env "a" < 0 ∧ 0 < env "b" := by
      have h := (RealRule.cond_pair (a := "a") (b := "b")).1
        ⟨H₀ _ (List.mem_of_getElem? (i := 5) rfl), H₀ _ (List.mem_of_getElem? (i := 6) rfl)⟩
      rw [RealRule.cond_even_or (n := "n") (p := "p")] at h
      tauto
    have hp : (env "n")⁻¹ + env "p" = 0 := by
      have := (H₀ _ (List.mem_of_getElem? (i := 0) rfl))
      simp only [CondF, evalF, RealRule.pow_eq, RealRule.casts, Real.rpow_neg_one, one_mul] at this
      simpa using this.2.2
    refine ⟨fun w => (env "n")⁻¹ * (w ^ (1 : ℝ) * (w ^ env "n") ^ env "p" * (w ^ (0 : ℝ))⁻¹), fun v
      => v ^ env "n" * (env "a" + env "b" * v ^ env "n")⁻¹, fun v hF => ?_⟩
    dsimp only [rule39_nondegenerate] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_nat, RealRule.def_quarter, RealRule.def_root,
      RealRule.def_funs, RealRule.def_ratios, RealRule.def_pow, evalF, RealRule.casts,
      RealRule.pow_eq, RealRule.evals, RealRule.eval_ratios, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    obtain ⟨k₁, k₂⟩ := hF
    have hv : v ≠ 0 := k₁.elim (fun h => h.ne') fun h => h.1
    have hP' : v ^ env "n" ≠ 0 := RealRule.rpow_ne (k₁.symm.imp_left And.right) hv
    have hP := RealRule.quotient_base (he.imp_left fun h => RealRule.even_pow_pos h k₁) hP' k₂
    have hQ : env "a" + env "b" * v ^ env "n" ≠ 0 := k₂.elim (fun h => h.ne') fun h => h.1
    obtain ⟨q₁, q₂⟩ := RealRule.quotient_power hP k₂
    have hy : v ^ env "n" * (env "a" + env "b" * v ^ env "n")⁻¹ ≠ 0 := mul_ne_zero hP'
      (inv_ne_zero hQ)
    have q₃ : (v ^ env "n" * (env "a" + env "b" * v ^ env "n")⁻¹) ^ env "p" ≠ 0 := fun h =>
      RealRule.rpow_ne (hP.symm.imp_left And.right) hP' (by rw [← q₁, h, zero_mul])
    have hD := RealRule.hasStrictDerivAt_quotient (a := env "a") (b := env "b") (n := env "n") hv hQ
    have hD₀ : env "n" * v ^ env "n" * v⁻¹ * env "a" * ((env "a" + env "b" * v ^ env "n") ^ 2)⁻¹ ≠ 0
      := mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero hn₀ hP') (inv_ne_zero hv)) ha₀) (inv_ne_zero (pow_ne_zero 2 hQ))
    have e₁ : 1 + -1 * env "b" * (v ^ env "n" * (env "a" + env "b" * v ^ env "n")⁻¹) = env "a" *
      (env "a" + env "b" * v ^ env "n")⁻¹ := by
      field_simp
      ring
    have h₁ : env "a" * (env "a" + env "b" * v ^ env "n")⁻¹ ≠ 0 := mul_ne_zero ha₀ (inv_ne_zero hQ)
    have k₃ : 0 < v ^ env "n" * (env "a" + env "b" * v ^ env "n")⁻¹ ∨ v ^ env "n" * (env "a" + env
      "b" * v ^ env "n")⁻¹ ≠ 0 ∧
        ∃ k : ℤ, env "p" + 1 = k := q₂.imp_right fun h => ⟨h.1, h.2.imp' (· + 1) fun k h => by
      rw [h]
      push_cast
      rfl⟩
    have h₂ : (0 : ℝ) = 1 + env "n" * env "p" := by
      field_simp at hp
      linarith
    rw [e₁, Real.rpow_add_one hy]
    refine ⟨RealRule.hasDerivAt_weight hv hP' (by simp) h₂, ⟨k₁, k₁, hQ⟩, fun E hE hx => ?_,
      ⟨k₃, mul_ne_zero (mul_ne_zero q₃ hy) h₁⟩, _, hD, hD₀, ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hE "n" (by decide) (by
      decide), hE "p" (by decide) (by decide)]
      refine ⟨⟨⟨⟨k₁, k₂⟩, ⟨k₁, k₁, hQ⟩, q₂⟩, hn₀⟩, ?_⟩
      rw [← q₁, Real.rpow_one, Real.rpow_zero]
      ring
    · rw [← q₁, Real.rpow_one, Real.rpow_zero]
      generalize (v ^ env "n" * (env "a" + env "b" * v ^ env "n")⁻¹) ^ env "p" = Z at *
      generalize (env "a" + env "b" * v ^ env "n") ^ env "p" = R at *
      generalize env "a" + env "b" * v ^ env "n" = Q at *
      have := hP'
      generalize v ^ env "n" = P at *
      field_simp

/-- The range of the rule is exact: with RUBI's conditions, it holds for these parameters only. -/
theorem rule39_nondegenerate_range (env : String → ℝ)
    (H₀ : ∀ c ∈ rule39.conditions, CondF Interp.real PowerExt.real env c) :
    AntiderivSubstAt Interp.real PowerExt.real "x" env rule39.body rule39.result
        rule39.integrals rule39.substs ↔
      ((∃ k : ℤ, env "n" * 2⁻¹ = k) ∨ ¬ ∃ k : ℤ, env "n" = k) ∨ (∃ k : ℤ, env "p" = k) ∨
        env "a" < 0 ∧ 0 < env "b" := by
  constructor
  · intro h
    by_contra hr
    simp only [not_or] at hr
    have ha₀ : env "a" ≠ 0 := value_ne_zero (e := .var "a") (H₀ _ (List.mem_of_getElem? (i := 1)
      rfl))
    have hb₀ : env "b" ≠ 0 := value_ne_zero (e := .var "b") (H₀ _ (List.mem_of_getElem? (i := 2)
      rfl))
    obtain ⟨v, hv, h₁, h₂⟩ := RealRule.exists_neg_quotient (not_or.2 hr.1) ha₀ hb₀ hr.2.2
    have hd := AntiderivSubstAt.defined h (t := v) (by
      filter_upwards [RealRule.eventually_quotient (not_or.2 hr.1) hv h₂] with w hw
      dsimp only [rule39]
      simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_bin,
        RealRule.def_pow, evalF, RealRule.pow_eq, Function.update_self, Function.update_of_ne,
        true_and, ne_eq]
      exact ⟨hw.2.1, .inl hw.2.2⟩)
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int,
      RealRule.def_bin, RealRule.def_inv, RealRule.def_pow, evalF, RealRule.casts,
      RealRule.pow_eq, RealRule.evals, Function.update_self, Function.update_of_ne, true_and,
      and_true, ne_eq] at hd
    have hy := RealRule.quotient_neg h₁ h₂
    obtain ⟨i, hi⟩ := (hd.1.resolve_left hy.not_gt).2
    exact hr.2.1 ⟨i - 1, by push_cast; linarith⟩
  · intro h
    refine antiderivSubstHoldsF_iff.1 rule39_nondegenerate_fractional_real env fun c hc => ?_
    obtain ⟨h₁, h₂⟩ := (RealRule.cond_pair (a := "a") (b := "b")).2 (Or.imp_left
      (RealRule.cond_even_or (n := "n") (p := "p")).2 (by tauto))
    simp only [rule39_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact H₀ _ (List.mem_of_getElem? (i := 0) rfl)
    · exact H₀ _ (List.mem_of_getElem? (i := 1) rfl)
    · exact H₀ _ (List.mem_of_getElem? (i := 2) rfl)
    · exact H₀ _ (List.mem_of_getElem? (i := 3) rfl)
    · exact H₀ _ (List.mem_of_getElem? (i := 4) rfl)
    · exact h₁
    · exact h₂

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule5_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule5.conditions listRule5.body listRule5.result
        listRule5.integrals := by
  refine L.reduction (derivative% listRule5) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule5, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
      ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
      and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.cast_neg, Int.cast_one, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨Ho1, k1, rfl⟩ := hc
  obtain ⟨H1, H2⟩ := hF
  have hp1 := L.shift (v := x) (e := n * (k1 : 𝕜)) (r := P.pow x n ^ k1) k1 0 H1 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.shift (v := x) (e := -1 * n) (r := (P.pow x n)⁻¹) (-1) 0 H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : P.pow x n * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by linear_combination h)
  have hp3 := L.int_pow (v := a + b * P.pow x n) (e := (k1 : 𝕜)) (r := (P.pow x n * b + a) ^ k1) k1
      (L.pow.ne_zero _ _ H2)
      (by ring) (by
      rw [show a + b * P.pow x n = (P.pow x n * b + a) by ring, ])
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H1)
  have hn2 : b + a * (P.pow x n)⁻¹ ≠ 0 := by
    rw [show b + a * (P.pow x n)⁻¹ = ((P.pow x n * b + a)) / (P.pow x n) by
        (generalize P.pow x n = X1 at *; field_simp)]
    exact div_ne_zero (hn1) ((L.pow_ne H1))
  have hz1 : P.pow x n ^ (-k1) = (P.pow x n ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow_ne H1) (-1) 0
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.int_pow (v := b + a * (P.pow x n)⁻¹) (e := (k1 : 𝕜)) (r :=
      (P.pow x n * b + a) ^ k1 * (P.pow x n ^ k1)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show b + a * (P.pow x n)⁻¹ = (P.pow x n * b + a) * P.pow x n ^ (-1 : ℤ) by
          (generalize P.pow x n = X1 at *; field_simp), mul_zpow, ← zpow_mul (P.pow x n), show
            (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp3.2, hp4.2]
  refine ⟨⟨hp1.1, hp2.1, hp4.1⟩, ?_⟩
  have hx2 : P.pow x n ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H1))
  generalize P.pow x n = X1 at *
  generalize X1 ^ k1 = X2 at *
  generalize (X1 * b + a) ^ k1 = X3 at *
  field_simp

theorem listRule5_fractional_real : listRule5.HoldsF .real := listRule5_reduction Laws.real

theorem listRule5_fractional_complex : listRule5.HoldsF .complex := listRule5_reduction Laws.complex

end

end OSR.Rubi.S1_1_3_1

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_1_3_1.rule41_fractional_complex : OSR.Rubi.S1_1_3_1.rule41.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_3_1.rule41_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_3_1.rule41, OSR.Rubi.S1_1_3_1.rule41_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_3_1.rule41_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_3_1.rule41_fractional_real : OSR.Rubi.S1_1_3_1.rule41.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_3_1.rule41_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_3_1.rule41, OSR.Rubi.S1_1_3_1.rule41_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_3_1.rule41_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_3_1.listRule52_fractional_complex : OSR.Rubi.S1_1_3_1.listRule52.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_3_1.rule56) rfl []
    (by simp [OSR.Rubi.S1_1_3_1.listRule52, OSR.Rubi.S1_1_3_1.rule56]) (by simp)
    OSR.Rubi.S1_1_3_1.rule56_fractional_complex

theorem OSR.Rubi.S1_1_3_1.listRule52_fractional_real : OSR.Rubi.S1_1_3_1.listRule52.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_3_1.rule56) rfl []
    (by simp [OSR.Rubi.S1_1_3_1.listRule52, OSR.Rubi.S1_1_3_1.rule56]) (by simp)
    OSR.Rubi.S1_1_3_1.rule56_fractional_real

theorem OSR.Rubi.S1_1_3_1.listRule52_real : OSR.Rubi.S1_1_3_1.listRule52.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_3_1.rule56) rfl []
    (by simp [OSR.Rubi.S1_1_3_1.listRule52, OSR.Rubi.S1_1_3_1.rule56]) (by simp)
    OSR.Rubi.S1_1_3_1.rule56_real
