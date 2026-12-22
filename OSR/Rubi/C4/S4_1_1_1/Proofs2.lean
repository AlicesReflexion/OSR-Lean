module

public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C4.S4_1.Lemmas
public import OSR.Rubi.C4.S4_1_0_1.Stated
public import OSR.Rubi.C4.S4_1_0_2.Stated
public import OSR.Rubi.C4.S4_1_0_3.Stated
public import OSR.Rubi.C4.S4_1_1_1.Stated
public import OSR.Rubi.C4.S4_1_1_2.Stated
public import OSR.Rubi.C4.S4_1_1_3.Stated
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.Secant
public import OSR.Toolkit.Sine
public import OSR.Toolkit.Statements
public import OSR.Toolkit.Trigonometric
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.RealTrigRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_1_1

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule36_real : rule36.Holds .real := by
  apply Toolkit.replace_one_residual
  intro env h
  have dbl : 2 * env "c" + 2 * env "d" * env "x" = 2 * (env "c" + env "d" * env "x") := by ring
  have base : env "a" + env "b" * Real.sin (2 * env "c" + 2 * env "d" * env "x") * (1/2:ℝ) =
      env "a" + env "b" * Real.sin (env "c" + env "d"*env "x") * Real.cos (env "c" + env "d"*env "x") := by
    rw [dbl, Real.sin_two_mul]
    ring
  norm_num [rule36, Defined, eval, Interp.real] at h ⊢
  rw [base]
  exact ⟨h,rfl⟩

theorem rule36_complex : rule36.Holds .complex := by
  apply Toolkit.replace_one_residual
  intro env h
  have dbl : 2 * env "c" + 2 * env "d" * env "x" = 2 * (env "c" + env "d" * env "x") := by ring
  have base : env "a" + env "b" * Complex.sin (2 * env "c" + 2 * env "d" * env "x") * (1/2:ℂ) =
      env "a" + env "b" * Complex.sin (env "c" + env "d"*env "x") * Complex.cos (env "c" + env "d"*env "x") := by
    rw [dbl, Complex.sin_two_mul]
    ring
  norm_num [rule36, Defined, eval, Interp.complex] at h ⊢
  rw [base]
  exact ⟨h,rfl⟩

end

section
open OSR OSR.Calculus

def rule34_nondegenerate : CRule := { rule34 with
  id := rule34.id ++ "_nondegenerate"
  conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.gt (.int (-1)) (.var "n")), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.ne (.var "d") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule34_nondegenerate_real : rule34_nondegenerate.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | k
  · have hs := source.self_of_nhds
    simp [rule34,rule34_nondegenerate,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound := gs _ (show rule34.conditions[1]! ∈ rule34_nondegenerate.conditions by simp [rule34,rule34_nondegenerate])
  norm_num [rule34,Cond.Holds,Defined,eval,Interp.real,en] at bound
  have hk : k < -1 := by exact_mod_cast bound
  have hd := gs _ (show (.ne (.var "d") (.int 0)) ∈ rule34_nondegenerate.conditions by simp [rule34,rule34_nondegenerate])
  norm_num [Cond.Holds, Defined, eval, Interp.real] at hd
  have hk1 : intValue? (env "n"+(1:ℝ)) = some (k+(1)) :=
    (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have hk2 : intValue? (env "n"+(2:ℝ)) = some (k+(2)) :=
    (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have rel := gs _ (show rule34.conditions[0]! ∈ rule34_nondegenerate.conditions by simp [rule34,rule34_nondegenerate])
  norm_num [rule34,Cond.Holds,Defined,eval,Interp.real] at rel
  have point (v : ℝ) (src : Defined Interp.real (Function.update env "x" v) rule34.body) :
      k<0 → (env "a" + env "b" * Real.sin (env "c" + env "d"*v)) ≠ 0 := by
    norm_num [rule34,rule34_nondegenerate,Defined,eval,Interp.real,recEnv,hn] at src
    exact fun h => src h
  have kn : env "n"+1 ≠ 0 := by rw [en]; exact_mod_cast (show k+1 ≠ 0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule34,rule34_nondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rule34,rule34_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hk1,hk2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rule34,rule34_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hk1,hk2] at hv ⊢
    grind
  · have slope := slopes _ (show rule34.integrals[0]! ∈ rule34_nondegenerate.integrals by simp [rule34,rule34_nondegenerate])
    norm_num [rule34,rule34_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hk1,hk2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "c" + env "d"*z) (env "d") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c"))
    have co := phase.cos
    have si := phase.sin
    have u := si.const_mul (env "b")
    have u := u.const_add (env "a")
    have powU := (hasDerivAt_zpow (k+1) (env "a" + env "b" * Real.sin (env "c" + env "d"*t)) (Or.inl (point t source.self_of_nhds (by omega)))).comp t u
    have explicit := (((co.const_mul (-(env "b"))).mul powU).mul_const ((env "d"*(env "n"+1)*(env "a"^2+ -(env "b"^2)))⁻¹))
    have ans := explicit.add (slope.const_mul (((env "n"+1)*(env "a"^2+ -(env "b"^2)))⁻¹))
    convert ans using 1
    · funext v
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      have circle := Real.sin_sq_add_cos_sq (env "c"+env "d"*t)
      have nz := point t source.self_of_nhds (by omega)
      have step1 := OSR.Lp41ShiftedPower.next (env "a" + env "b" * Real.sin (env "c" + env "d"*t)) k (fun _ => nz)
      simp only [add_sub_cancel_right,step1]
      push_cast
      rw [←en]
      field_simp
      ring_nf at *
      grind

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

end

section
attribute [local simp] _root_.OSR.Toolkit.real_sin_one_pos _root_.OSR.Toolkit.sqrt_sin_one_ne _root_.OSR.Toolkit.intValue_real_nine _root_.OSR.Toolkit.intValue_real_eight _root_.OSR.Toolkit.intValue_real_seven _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_five _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_eight _root_.OSR.Toolkit.intValue_real_neg_seven _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_five _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.real_cos_one_pos _root_.OSR.Toolkit.sqrt_cot_ne
open OSR OSR.Calculus Filter Topology
set_option maxErrors 400
local macro "finish_source" : tactic =>
  `(tactic| first
    | assumption
    | positivity
    | (apply (Real.sqrt_pos.mpr _).ne'; first | positivity | linarith)
    | linarith [_root_.OSR.Toolkit.real_sin_one_pos,_root_.OSR.Toolkit.real_cos_one_pos,Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3)]
    | nlinarith)
local macro "source_norm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident, $e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.real, recEnv, substEnv,
    substAt, List.lookup, _root_.OSR.Fn.sec, _root_.OSR.Fn.csc, _root_.OSR.Fn.coth, _root_.OSR.Fn.csch, _root_.OSR.Fn.sech, Real.sin_pi_div_six,
    Real.cos_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.sin_two_mul,
    Real.sqrt_pos, Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, neg_div, neg_neg, div_neg] )
local macro "on_source" r:ident e:ident : tactic =>
  `(tactic| (source_norm $r:ident $e:ident <;> (repeat' constructor) <;> finish_source))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S4_1_0_1.rule2
  _root_.OSR.Rubi.S4_1_1_3.rule1_listRule1
  _root_.OSR.Rubi.S4_1_1_2.rule33
  _root_.OSR.Rubi.S4_1_0_2.rule17
  _root_.OSR.Rubi.S4_1_1_2.rule3_x
  _root_.OSR.Rubi.S4_1_1_2.rule25
  _root_.OSR.Rubi.S4_1_1_2.rule26
  _root_.OSR.Rubi.S4_1_1_3.rule24
  _root_.OSR.Rubi.S4_1_0_1.rule10
  _root_.OSR.Rubi.S4_1_0_1.rule7
  _root_.OSR.Rubi.S4_1_0_1.rule8
  _root_.OSR.Rubi.S4_1_0_1.rule9
  _root_.OSR.Rubi.S4_1_1_1.rule19
  _root_.OSR.Rubi.S4_1_1_1.rule26
  _root_.OSR.Rubi.S4_1_1_1.rule3
  _root_.OSR.Rubi.S4_1_1_1.rule4
  _root_.OSR.Rubi.S4_1_0_2.rule11
  _root_.OSR.Rubi.S4_1_0_2.rule20
  _root_.OSR.Rubi.S4_1_0_2.rule21
  _root_.OSR.Rubi.S4_1_0_2.rule22
  _root_.OSR.Rubi.S4_1_0_2.rule23
  _root_.OSR.Rubi.S4_1_0_2.rule24
  _root_.OSR.Rubi.S4_1_0_2.rule25
  _root_.OSR.Rubi.S4_1_1_1.rule34
  _root_.OSR.Rubi.S4_1_0_3.rule10
  _root_.OSR.Rubi.S4_1_0_3.rule7
  _root_.OSR.Rubi.S4_1_0_3.rule8
  _root_.OSR.Rubi.S4_1_0_3.rule9
  _root_.OSR.Rubi.S4_1_0_1.rule5
  _root_.OSR.Rubi.S4_1_0_1.rule6
  _root_.OSR.Rubi.S4_1_0_3.rule14
  _root_.OSR.Rubi.S4_1_1_3.rule23
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem real_double (z : ℝ) : Interp.real.sin (2 * z) =
    2 * Interp.real.sin z * Interp.real.cos z := Real.sin_two_mul z

theorem complex_double (z : ℂ) : Interp.complex.sin (2 * z) =
    2 * Interp.complex.sin z * Interp.complex.cos z := Complex.sin_two_mul z

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S4_1_0_1.rule2
  _root_.OSR.Rubi.S4_1_1_3.rule1_listRule1
  _root_.OSR.Rubi.S4_1_1_2.rule33
  _root_.OSR.Rubi.S4_1_0_2.rule17
  _root_.OSR.Rubi.S4_1_1_2.rule3_x
  _root_.OSR.Rubi.S4_1_1_2.rule25
  _root_.OSR.Rubi.S4_1_1_2.rule26
  _root_.OSR.Rubi.S4_1_1_3.rule24
  _root_.OSR.Rubi.S4_1_0_1.rule10
  _root_.OSR.Rubi.S4_1_0_1.rule7
  _root_.OSR.Rubi.S4_1_0_1.rule8
  _root_.OSR.Rubi.S4_1_0_1.rule9
  _root_.OSR.Rubi.S4_1_1_1.rule19
  _root_.OSR.Rubi.S4_1_1_1.rule26
  _root_.OSR.Rubi.S4_1_1_1.rule3
  _root_.OSR.Rubi.S4_1_1_1.rule4
  _root_.OSR.Rubi.S4_1_0_2.rule11
  _root_.OSR.Rubi.S4_1_0_2.rule20
  _root_.OSR.Rubi.S4_1_0_2.rule21
  _root_.OSR.Rubi.S4_1_0_2.rule22
  _root_.OSR.Rubi.S4_1_0_2.rule23
  _root_.OSR.Rubi.S4_1_0_2.rule24
  _root_.OSR.Rubi.S4_1_0_2.rule25
  _root_.OSR.Rubi.S4_1_1_1.rule34
  _root_.OSR.Rubi.S4_1_0_3.rule10
  _root_.OSR.Rubi.S4_1_0_3.rule7
  _root_.OSR.Rubi.S4_1_0_3.rule8
  _root_.OSR.Rubi.S4_1_0_3.rule9
  _root_.OSR.Rubi.S4_1_0_1.rule5
  _root_.OSR.Rubi.S4_1_0_1.rule6
  _root_.OSR.Rubi.S4_1_0_3.rule14
  _root_.OSR.Rubi.S4_1_1_3.rule23
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.1.1 #34: raising `n` by 1. -/
theorem r4111c34Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule34_nondegenerate.conditions
      rule34_nondegenerate.body
      rule34_nondegenerate.result rule34_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule34_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hl1, -, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬n + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig c d t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig c d t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (c + d * v))
    hb1p.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (c + d * t)) n = U
  have hsc := trig.2.2 (c + d * t)
  generalize I.sin (c + d * t) = sn at *
  generalize I.cos (c + d * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  clear hn1 hn2 hg1 hb10 hl1
  grind

theorem rule34_nondegenerate_fractional_real : rule34_nondegenerate.HoldsF .real :=
  r4111c34Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule34_nondegenerate_fractional_complex : rule34_nondegenerate.HoldsF .complex :=
  r4111c34Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 4.1.1.1 #36: rewriting as another integral. -/
theorem r4111c36_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (double : ∀ z, I.sin (2 * z) = 2 * I.sin z * I.cos z) :
    AntiderivRecHoldsF I P "x" rule36.conditions rule36.body
      rule36.result rule36.integrals := by
  intro env _ t hF
  simp [rule36, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one] at *
  have e1 (v : 𝕜) : a + b * I.sin (2 * c + 2 * d * v) * 2⁻¹ =
      a + b * I.sin (c + d * v) * I.cos (c + d * v) := by
    rw [show 2 * c + 2 * d * v = 2 * (c + d * v) by ring, double]
    field_simp
  simp only [e1]
  exact ⟨hF, fun Φ h1 => h1⟩

theorem rule36_fractional_real : rule36.HoldsF .real :=
  r4111c36_holdsF Interp.real PowerExt.real PowerCalc.real real_double

theorem rule36_fractional_complex : rule36.HoldsF .complex :=
  r4111c36_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_double

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule35_v2fractional_real : CRule.HoldsFX rule35.heads rule35 .real :=
  ⟨by simp [Supported, rule35.heads], fun E _ => trig_away_withExt (a := "c") (b := "d") E .cos (by decide) (by decide) (by decide) (by decide)
    fun env H₀ => by
    have hd₀ : env "d" ≠ 0 := value_ne_zero (e := .var "d") (H₀ _ (List.mem_of_getElem? (i := 4)
      rfl))
    refine ⟨hd₀, fun σ => (env "d")⁻¹ * σ, fun v => Real.sin (env "c" + env "d" * v), fun v hc hF =>
      ?_⟩
    dsimp only [rule35, TrigPoint] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_nat, RealRule.def_quarter, RealRule.def_root,
      RealRule.def_funs, RealRule.def_ratios, RealRule.def_pow, evalF, RealRule.casts,
      RealRule.pow_eq, RealRule.evals, RealRule.eval_ratios, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have hsc := Real.sin_sq_add_cos_sq (env "c" + env "d" * v)
    have hD := RealRule.hasStrictDerivAt_sin_line (env "c") (env "d") v
    obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign hc
    have hc' := abs_pos.2 hc
    have hf₁ : Real.cos (env "c" + env "d" * v) * env "d" ≠ 0 := mul_ne_zero hc hd₀
    obtain ⟨u₁, u₂, u₃⟩ := RealRule.unit_pos hc hsc
    have r := RealRule.sqrt_pair u₁ u₃
    have r₀ : √(1 + Real.sin (env "c" + env "d" * v)) * √(1 + -1 * Real.sin (env "c" + env "d" * v))
      ≠ 0 := r ▸ hc'.ne'
    rw [s₀, r]
    refine ⟨fun E hE hx => ?_, ⟨hF, by
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity⟩, _, hD, hf₁, ?_⟩
    · rw [hx, hE "c" (by decide) (by decide), hE "d" (by decide) (by decide)]
      refine ⟨by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), ?_⟩
      rw [mul_assoc (env "d"), r]
      generalize |Real.cos (env "c" + env "d" * v)| = A at *
      rw [s₁]
      field_simp
    · skip
      generalize (env "a" + env "b" * Real.sin (env "c" + env "d" * v)) ^ env "n" = T at *
      generalize |Real.cos (env "c" + env "d" * v)| = A at *
      rw [s₁]
      field_simp
      linear_combination -T * s₂⟩

end

end OSR.Rubi.S4_1_1_1

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S4_1_1_1.rule34_fractional_complex : OSR.Rubi.S4_1_1_1.rule34.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_1_1.rule34_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_1_1.rule34, OSR.Rubi.S4_1_1_1.rule34_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_1_1.rule34_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_1_1.rule34_fractional_real : OSR.Rubi.S4_1_1_1.rule34.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_1_1.rule34_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_1_1.rule34, OSR.Rubi.S4_1_1_1.rule34_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_1_1.rule34_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_1_1.rule34_real : OSR.Rubi.S4_1_1_1.rule34.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_1_1.rule34_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_1_1.rule34, OSR.Rubi.S4_1_1_1.rule34_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_1_1.rule34_nondegenerate_real
