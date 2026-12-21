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
public import OSR.Toolkit.IntegrationRec4
public import OSR.Toolkit.Lp40AlgebraFolds
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Section1_1_3_1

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
  apply Toolkit.lp40AlgebraFolds_residual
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
  have hn := Toolkit.integrationRec4_toInt?_val hkn
  have hp := Toolkit.integrationRec4_toInt?_val hkp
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

/-- 1.1.3.1 #4 fails over `ℝ` at `a = 0`, `p = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule41_fractional_counterexample_real : ¬rule41.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule41 h (by simp [rule41, List.lookup])
    (fun s => if s = "a" then 0 else if s = "p" then -3 else 1)
    (by real_defined [rule41])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule41, h0, h0.ne', pow_pos h0 2])
  real_defined [rule41] at hΦ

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
  simp only [S1.section1StatedRewrites_pow_r, S1.section1StatedRewrites_def_r] at *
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
    conditions := rule41.conditions ++ [.ne (.var "a") (.int 0)] }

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

theorem real_product (e1 e2 f1 f2 y r : ℝ)
    (h1 : (∃ k, Interp.real.toInt? r = some k) ∨ Interp.real.lt 0 e1)
    (h2 : (∃ k, Interp.real.toInt? r = some k) ∨ Interp.real.lt 0 e2) (_ : e2 * f1 + e1 * f2 = 0)
    (d1 : PowerExt.real.powDefined (e1 + f1 * y) r) (d2 : PowerExt.real.powDefined (e2 + f2 * y) r)
      :
    PowerExt.real.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
      PowerExt.real.pow ((e1 + f1 * y) * (e2 + f2 * y)) r =
        PowerExt.real.pow (e1 + f1 * y) r * PowerExt.real.pow (e2 + f2 * y) r := by
  have n1 := PowerCalc.real.ne_zero _ _ d1
  have n2 := PowerCalc.real.ne_zero _ _ d2
  by_cases hr : ∃ k : ℤ, r = k
  · obtain ⟨k, rfl⟩ := hr
    simp only [PowerCalc.real.pow_int, mul_zpow, and_true]
    exact PowerCalc.real.int_defined _ k (mul_ne_zero n1 n2)
  · have p1 := d1.resolve_right fun h => hr h.2
    have p2 := d2.resolve_right fun h => hr h.2
    exact ⟨Or.inl (mul_pos p1 p2), Real.mul_rpow p1.le p2.le⟩

theorem complex_product (e1 e2 f1 f2 y r : ℂ)
    (h1 : (∃ k, Interp.complex.toInt? r = some k) ∨ Interp.complex.lt 0 e1)
    (h2 : (∃ k, Interp.complex.toInt? r = some k) ∨ Interp.complex.lt 0 e2)
    (h : e2 * f1 + e1 * f2 = 0)
    (d1 : PowerExt.complex.powDefined (e1 + f1 * y) r)
    (d2 : PowerExt.complex.powDefined (e2 + f2 * y) r) :
    PowerExt.complex.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
      PowerExt.complex.pow ((e1 + f1 * y) * (e2 + f2 * y)) r =
        PowerExt.complex.pow (e1 + f1 * y) r * PowerExt.complex.pow (e2 + f2 * y) r := by
  have n1 := PowerCalc.complex.ne_zero _ _ d1
  have n2 := PowerCalc.complex.ne_zero _ _ d2
  by_cases hr : ∃ k : ℤ, r = k
  · obtain ⟨k, rfl⟩ := hr
    simp only [PowerCalc.complex.pow_int, mul_zpow, and_true]
    exact PowerCalc.complex.int_defined _ k (mul_ne_zero n1 n2)
  have nr : ¬∃ k, Interp.complex.toInt? r = some k := fun ⟨k, hk⟩ =>
    hr ⟨k, (Interp.complex.toInt?_eq _ _).1 hk⟩
  have p1 := d1.resolve_right fun h => hr h.2
  have p2 := d2.resolve_right fun h => hr h.2
  obtain ⟨-, i1, q1⟩ := h1.resolve_left nr
  obtain ⟨-, i2, q2⟩ := h2.resolve_left nr
  simp only [Complex.zero_re] at q1 q2
  generalize hz : e1 + f1 * y = z at *
  generalize hw : e2 + f2 * y = w at *
  -- A positive combination of the two factors is a positive real, so their arguments have
  -- opposite signs and add up without wrapping around.
  have hs : e2 * z + e1 * w = 2 * e1 * e2 := by rw [← hz, ← hw]; linear_combination y * h
  have him : e2.re * z.im + e1.re * w.im = 0 := by
    simpa [i1, i2] using congrArg Complex.im hs
  have a1 := Complex.mem_slitPlane_iff_arg.1 p1
  have a2 := Complex.mem_slitPlane_iff_arg.1 p2
  have hsum : z.arg + w.arg ∈ Set.Ioo (-Real.pi) Real.pi := by
    have b1 := Complex.neg_pi_lt_arg z
    have b2 := Complex.neg_pi_lt_arg w
    have c1 := lt_of_le_of_ne (Complex.arg_le_pi z) a1.1
    have c2 := lt_of_le_of_ne (Complex.arg_le_pi w) a2.1
    rcases le_or_gt 0 z.im with hzi | hzi
    · have hwi : w.im ≤ 0 := by nlinarith [mul_nonneg q2.le hzi]
      have := Complex.arg_nonneg_iff.2 hzi
      rcases hwi.lt_or_eq with hwi | hwi
      · have := Complex.arg_neg_iff.2 hwi
        constructor <;> linarith
      · have hw0 : w.arg = 0 := by
          rw [Complex.arg_eq_zero_iff]
          exact ⟨((Complex.mem_slitPlane_iff.1 p2).resolve_right (by simp [hwi])).le, hwi⟩
        constructor <;> linarith
    · have hwi : 0 ≤ w.im := by nlinarith [mul_neg_of_pos_of_neg q2 hzi]
      have := Complex.arg_neg_iff.2 hzi
      have := Complex.arg_nonneg_iff.2 hwi
      constructor <;> linarith
  have hmem : z.arg + w.arg ∈ Set.Ioc (-Real.pi) Real.pi := ⟨hsum.1, hsum.2.le⟩
  refine ⟨Or.inl (Complex.mem_slitPlane_iff_arg.2 ⟨?_, mul_ne_zero n1 n2⟩), ?_⟩
  · rw [Complex.arg_mul n1 n2 hmem]
    exact hsum.2.ne
  · simp only [PowerExt.complex]
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero n1 n2), Complex.cpow_def_of_ne_zero n1,
      Complex.cpow_def_of_ne_zero n2, Complex.log_mul n1 n2 hmem, ← Complex.exp_add]
    ring_nf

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
  have hd (x : 𝕜) (h : P.powDefined x n) := Toolkit.section1_1_3_1_double combine h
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
  r1131c47_holdsF Interp.real PowerExt.real PowerCalc.real S1.real_combine real_product

theorem rule47_fractional_complex : rule47.HoldsF .complex :=
  r1131c47_holdsF Interp.complex PowerExt.complex PowerCalc.complex S1.complex_combine complex_product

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

end OSR.Rubi.S1_1_3_1
