module

public import OSR.Toolkit.WeakerConditions
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1_1.Lemmas
public import OSR.Rubi.C1.S1_1_2.Lemmas
public import OSR.Rubi.C1.S1_1_2_2.Stated
public import OSR.Rubi.C1.S1_1_2_5.Stated
public import OSR.Rubi.C1.S1_1_2_6.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_2_2

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "reduceSlope" simpArgs : tactic
macro_rules
  | `(tactic| reduceSlope [$xs,*]) => `(tactic| simp only [Pi.mul_apply, Pi.inv_apply, Function.comp_apply, $xs,*])

theorem resonantSlope (a b t : ℝ) (j k : ℤ) (pos : 0<j) (ht : t≠0) (hk : k+1≠0)
    (F : ℝ → ℝ) (s : HasDerivAt F (t^(k+2)*(a+b*t^2)^(j-1)) t) :
    HasDerivAt (fun z => z^(k+1)*(a+b*z^2)^j*((k:ℝ)+1)⁻¹ +
      (-1)*(2*b*(j:ℝ)*((k:ℝ)+1)⁻¹*F z)) (t^k*(a+b*t^2)^j) t := by
  have P := (hasDerivAt_zpow j _ (Or.inr (by omega))).comp t (Toolkit.lp55QuadraticKernels_quadratic a b t)
  have X := hasDerivAt_zpow (k+1) t (Or.inl ht)
  apply (((X.mul P).mul_const ((k:ℝ)+1)⁻¹).add
    ((s.const_mul (2*b*(j:ℝ)*((k:ℝ)+1)⁻¹)).const_mul (-1))).congr_deriv
  have den : (k:ℝ)+1≠0 := by exact_mod_cast hk
  reduceSlope [Int.cast_add,Int.cast_one,Int.add_sub_cancel]
  rw [show t^(k+2)=t^(k+1)*t by rw [← zpow_add_one₀ ht]; congr 1; omega]
  field_simp [den]
  ring

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rule30_real : rule30.Holds .real := by
  intro env gs t source
  have two : intValue? (2:ℝ)=some 2 := by simpa using Toolkit.intValue_real_intCast 2
  have neg : intValue? (-1:ℝ)=some (-1) := by simpa using Toolkit.intValue_real_intCast (-1)
  have st := source.self_of_nhds
  rcases hp : intValue? (env "p") with _ | j
  · project [rule30,Defined,eval,Interp.real,recEnv,two,neg,hp] at st
  have pj := (intValue?_eq _ _).1 hp
  rcases hm : intValue? (env "m") with _ | k
  · project [rule30,Defined,eval,Interp.real,two,hp,hm] at st
  have mk := (intValue?_eq _ _).1 hm
  have k1 : intValue? (env "m"+1)=some (k+1) := (intValue?_eq ..).2 (by rw [mk];push_cast;ring)
  have k2 : intValue? (env "m"+2)=some (k+2) := (intValue?_eq ..).2 (by rw [mk];push_cast;ring)
  have pos := gs rule30.conditions[1] (by exact List.getElem_mem ..)
  project [rule30,Cond.Holds,Defined,eval,Interp.real,neg] at pos
  have jp : 0<j := by rw [pj] at pos;exact_mod_cast pos
  have step : intValue? (env "p"+ -1)=some (j-1) := (intValue?_eq ..).2 (by rw [pj];push_cast;ring)
  have j0 : ¬j<0 := by omega
  have j1 : ¬j-1<0 := by omega
  have res := gs rule30.conditions[0] (by exact List.getElem_mem ..)
  project [rule30,Cond.Holds,Defined,eval,Interp.real,neg] at res
  have less : env "m"+1<0 := by linarith
  have denom := less.ne
  have kn : k<0 := by exact_mod_cast (show (k:ℝ)<0 by linarith)
  have kn1 : k+1≠0 := by exact_mod_cast (show (k:ℝ)+1≠0 by linarith)
  constructor
  · intro i hi
    have eq : i = ("I1",rule30.integrals[0].2) := List.mem_singleton.mp hi
    subst i
    filter_upwards [source] with v hv
    project [rule30,Defined,eval,Interp.real,recEnv,two,neg,hp,hm,k1,k2,step,j0,j1,denom,kn] at hv ⊢
    grind
  · intro Φ slopes
    have sl := slopes rule30.integrals[0] (by exact List.getElem_mem ..)
    project [rule30,Defined,eval,Interp.real,recEnv,two,neg,hp,hm,k1,k2,step,j0,j1,denom,kn] at sl
    constructor
    · filter_upwards [source] with v hv
      project [rule30,Defined,eval,Interp.real,recEnv,two,neg,hp,hm,k1,k2,step,j0,j1,denom,kn] at hv ⊢
      grind
    · project [rule30,Defined,eval,Interp.real,recEnv,two,neg,hp,hm,k1,k2,step,j0,j1,denom,kn] at st ⊢
      have der := resonantSlope (env "a") (env "b") t j k jp st kn1 (Φ "I1") sl
      simpa [pj,mk] using der

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.2 #33: lowering `p` by 1. -/
theorem rubi1122r33_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule32.conditions
      rule32.body rule32.result
      rule32.integrals := by
  intro env hcs t hF
  simp [rule32, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => c * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2)
    hbb.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const
    _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + (-1)) = P.pow (a + b * t ^ 2) p / (a + b * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (c * t) (m + 1) = P.pow (c * t) m * (c * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow (c * t) (m + 1) = W3 at *
  generalize P.pow (c * t) m = W4 at *
  have hba_c : c ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : m + 2 * p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule32_fractional_real : rule32.HoldsF .real :=
  rubi1122r33_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule32_fractional_complex : rule32.HoldsF .complex :=
  rubi1122r33_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1122r36` with the condition `a ≠ 0`. -/
def rule35_nondegenerate : CRule :=
  { rule35 with
    id := rule35.id ++ "_nondegenerate"
    conditions := [.int (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))),
    .gt (.int (-1)) (.var "p")] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.2 #36: raising `p` by 1. -/
theorem rubi1122r36Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule35_nondegenerate.conditions
      rule35_nondegenerate.body
        rule35_nondegenerate.result
      rule35_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule35_nondegenerate, rule35, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, hl1, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => c * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2)
    hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const
    _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c * t) (m + 1) = P.pow (c * t) m * (c * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow (c * t) (m + 1) = W3 at *
  generalize P.pow (c * t) m = W4 at *
  have hba_c : c ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule35_nondegenerate_fractional_real : rule35_nondegenerate.HoldsF .real
  :=
  rubi1122r36Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule35_nondegenerate_fractional_complex : rule35_nondegenerate.HoldsF
  .complex :=
  rubi1122r36Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.raiseRule _root_.OSR.Rubi.S1_1_2_2.rule2 _root_.OSR.Rubi.S1_1_2_2.rule3
  _root_.OSR.Toolkit.lp55QuadraticRules_affine _root_.OSR.Rubi.S1_1_2_5.rule10 _root_.OSR.Rubi.S1_1_2_5.rule31 _root_.OSR.Rubi.S1_1_2_5.rule32
  _root_.OSR.Rubi.S1_1_2_6.rule7 _root_.OSR.Rubi.S1_1_2_6.rule13 _root_.OSR.Rubi.S1_1_2_6.rule14
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.2 #30: lowering the exponent of `a + b x^2` when `m + 1 = -2 p`. -/
theorem resonant_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (signs : ∀ p : 𝕜, (I.lt 0 p → p ≠ 0 ∧ 2 * p + 1 ≠ 0 ∧ 4 * p + 1 ≠ 0) ∧
      (I.lt p (-1) → p + 1 ≠ 0)) :
    AntiderivRecHoldsF I P "x" rule30.conditions rule30.body
      rule30.result rule30.integrals := by
  intro env hcs t hF
  simp [rule30, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hmp, hp⟩ := hcs
  obtain ⟨hp0, -⟩ := (signs p).1 hp
  obtain rfl : m = -2 * p - 1 := by linear_combination 2 * hmp
  obtain ⟨hX, hA⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have hm : -2 * p - 1 + 1 ≠ 0 := by
    rw [sub_add_cancel]
    exact mul_ne_zero (neg_ne_zero.2 two_ne_zero) hp0
  refine ⟨⟨hX.mono fun x h => K.defined_add_two h, hA.mono fun x h => K.defined_add_neg_one h⟩,
    fun Φ h1 => ⟨⟨⟨hXi, hA⟩, Or.inl hm⟩, ?_⟩⟩
  refine ((((K.hasDerivAt_var hXi.self_of_nhds).mul
    (Toolkit.hasDerivAt_pow_even_quadratic K hA.self_of_nhds)).mul_const _).add (h1.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one _ hX0, K.pow_add_two _ hX0, K.pow_add_neg_one p hA0]
  field_simp
  ring

theorem rule30_fractional_real : rule30.HoldsF .real :=
  resonant_holdsF Interp.real PowerExt.real PowerCalc.real S1_1_2.real_signs

theorem rule30_fractional_complex : rule30.HoldsF .complex :=
  resonant_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_sign_exclusions

end

end OSR.Rubi.S1_1_2_2

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_1_2_2.rule35_fractional_complex : OSR.Rubi.S1_1_2_2.rule35.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_2.rule35_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_2.rule35, OSR.Rubi.S1_1_2_2.rule35_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_2.rule35_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_2.rule35_fractional_real : OSR.Rubi.S1_1_2_2.rule35.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_2.rule35_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_2.rule35, OSR.Rubi.S1_1_2_2.rule35_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_2.rule35_nondegenerate_fractional_real
