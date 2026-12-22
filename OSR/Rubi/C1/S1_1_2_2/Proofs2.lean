module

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
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.WeakerConditions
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

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule36_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule36.conditions rule36.body rule36.result rule36.integrals := by
  refine L.reduction (derivative% rule36) rfl (by decide) fun env hc x hF => ?_
  simp only [rule36, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b at *
  obtain ⟨-, Ho1, H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := x) (e := m + -1 * 1) (r := P.pow x m * x⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := m + -1 * 1 + -1) (r := P.pow x m * (x ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := m + -1 * 2) (r := P.pow x m * (x ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2]
  have hn1 : m - 1 ≠ 0 := fun h => Ho1 ⟨1, by push_cast; linear_combination (1 / 2) * h⟩
  have hn2 : b * (m + -1 * 1) ≠ 0 := by
    rw [show b * (m + -1 * 1) = (m - 1) * b by ring]
    exact mul_ne_zero (hn1) (H3)
  refine ⟨⟨hp3.1, H5⟩, ⟨⟨hp1.1, hn2⟩, H3⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn3 : m + -1 * 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow x m = X1 at *
  generalize eD1 : m + -1 * 1 = D1 at *
  generalize eD2 : a + b * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule36_fractional_real : rule36.HoldsF .real := rule36_reduction Laws.real

theorem rule36_fractional_complex : rule36.HoldsF .complex := rule36_reduction Laws.complex

theorem rule37_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule37.conditions rule37.body rule37.result rule37.integrals := by
  refine L.reduction (derivative% rule37) rfl (by decide) fun env hc x hF => ?_
  simp only [rule37, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b at *
  obtain ⟨-, Ho1, H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := x) (e := m + 1) (r := P.pow x m * x) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := m + 1 + -1) (r := P.pow x m) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := m + 2) (r := P.pow x m * x ^ 2) 1 2 H4 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2]
  have hn1 : m + 1 ≠ 0 := fun h => Ho1 ⟨0, by push_cast; linear_combination (1 / 2) * h⟩
  have hn2 : a * (m + 1) ≠ 0 := by
    rw [show a * (m + 1) = a * (m + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  refine ⟨⟨hp3.1, H5⟩, ⟨⟨hp1.1, hn2⟩, H2⟩, ?_⟩
  have hn3 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow x m = X1 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : a + b * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule37_fractional_real : rule37.HoldsF .real := rule37_reduction Laws.real

theorem rule37_fractional_complex : rule37.HoldsF .complex := rule37_reduction Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule26` where the denominators of the result are not zero. -/
def rule26_nondegenerate : CRule := {rule26 with
  id := rule26.id ++ "_nondegenerate"
  conditions := rule26.conditions ++ [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)]}

theorem rule26_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule26_nondegenerate.conditions rule26_nondegenerate.body
        rule26_nondegenerate.result rule26_nondegenerate.integrals := by
  refine L.reduction (derivative% rule26_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule26_nondegenerate, rule26, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨k1, hi1⟩, Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = (-1) * 2 * p + 2 * (k1 : 𝕜) - 1 := by linear_combination 2 * hi1
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := c * x) (e := (-1) * 2 * p + 2 * (k1 : 𝕜) - 1 + 1) (r := P.pow (c
      * x) ((-1) * 2 * p + 2 * (k1 : 𝕜) - 1) * (c * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c * x) (e := (-1) * 2 * p + 2 * (k1 : 𝕜) - 1 + 1 + -1) (r := P.pow (c
      * x) ((-1) * 2 * p + 2 * (k1 : 𝕜) - 1)) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c * x) (e := (-1) * 2 * p + 2 * (k1 : 𝕜) - 1 + 2) (r := P.pow (c
      * x) ((-1) * 2 * p + 2 * (k1 : 𝕜) - 1) * (c * x) ^ 2) 1 2 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  refine ⟨⟨hp5.1, H8⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (mul_ne_zero (H3) (H1)) (H6)⟩,
      mul_ne_zero (mul_ne_zero (H3) (pow_ne_zero _ (H1))) (H6)⟩, ?_⟩
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize P.pow (c * x) ((-1) * 2 * p + 2 * (k1 : 𝕜) - 1) = X2 at *
  generalize eD1 : (-1) * 2 * p + 2 * (k1 : 𝕜) - 1 + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule26_nondegenerate_fractional_real : rule26_nondegenerate.HoldsF .real :=
    rule26_nondegenerate_reduction Laws.real

theorem rule26_nondegenerate_fractional_complex : rule26_nondegenerate.HoldsF .complex :=
    rule26_nondegenerate_reduction Laws.complex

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
