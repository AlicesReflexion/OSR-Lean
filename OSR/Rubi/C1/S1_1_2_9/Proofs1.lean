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

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

attribute [local simp] _root_.OSR.Rubi.S1_1_2_9.rule6 _root_.OSR.Rubi.S1_1_2_9.rule26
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

attribute [local simp] _root_.OSR.Rubi.S1_1_2_9.rule6 _root_.OSR.Rubi.S1_1_2_9.rule26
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

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

end

end OSR.Rubi.S1_1_2_9

/-! ## Rules proved by a record with the same or weaker conditions -/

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

end

end OSR.Rubi.S1_1_2_9
