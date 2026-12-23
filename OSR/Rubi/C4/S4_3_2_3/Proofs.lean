module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C4.S4.Lemmas
public import OSR.Rubi.C4.S4_3_10.Stated
public import OSR.Rubi.C4.S4_3_11.Stated
public import OSR.Rubi.C4.S4_3_1_1.Stated
public import OSR.Rubi.C4.S4_3_1_2.Stated
public import OSR.Rubi.C4.S4_3_2_1.Stated
public import OSR.Rubi.C4.S4_3_2_3.Stated
public import OSR.Rubi.C4.S4_3_3_1.Stated
public import OSR.Rubi.C4.S4_3_4_1.Stated
public import OSR.Rubi.C4.S4_3_4_2.Stated
public import OSR.Rubi.C4.S4_3_9.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.FactorReduction
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.Tangent
public import OSR.Toolkit.TrigReduction
public import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_3_2_3

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

def rule5_nondegenerate : CRule := { rule5 with
  id := rule5.id ++ "_nondegenerate"
  conditions := [(.int (.var "n"))] ++ [(.eq (.pow (.var "g") (.var "n")) (.pow (.var "g") (.var "n"))), (.eq (.pow (.var "g") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.var "g") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "n")))))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

set_option maxHeartbeats 600000 in
theorem rule5_nondegenerate_real : rule5_nondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rule5,rule5_nondegenerate,Defined,eval,Interp.real,recEnv,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rule5,rule5_nondegenerate,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  rcases hp : intValue? (env "p") with _ | p
  · have hs := source.self_of_nhds
    simp [rule5,rule5_nondegenerate,Defined,eval,Interp.real,recEnv,hp] at hs
  have ep := (intValue?_eq _ _).1 hp
  have guard0 := gs _ (show ((.eq (.pow (.var "g") (.var "n")) (.pow (.var "g") (.var "n")))) ∈ rule5_nondegenerate.conditions by simp [rule5,rule5_nondegenerate])
  have guard1 := gs _ (show ((.eq (.pow (.var "g") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.var "g") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "n")))))) ∈ rule5_nondegenerate.conditions by simp [rule5,rule5_nondegenerate])
  have q0 : intValue? (env "p"+(-env "n")) = some (p+(-n)) := (intValue?_eq _ _).2 (by rw [en,ep]; push_cast; ring)
  norm_num [Cond.Holds,Defined,eval,Interp.real,hm,hn,hp,q0] at guard0
  norm_num [Cond.Holds,Defined,eval,Interp.real,hm,hn,hp,q0] at guard1
  have point (v:ℝ) (hv : Defined .real (Function.update env "x" v) rule5.body) :
      Real.tan (env "e"+env "f"*v) ≠ 0 ∧ (p<0 → env "g"≠0) ∧ (m<0 → env "a"+env "b"*Real.tan (env "e"+env "f"*v) ≠ 0) ∧ (n<0 → env "c"+env "d"*Real.cot (env "e"+env "f"*v) ≠ 0) := by
    norm_num [rule5,rule5_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn,hp,q0,Fn.sec,Fn.csc] at hv
    exact ⟨by rw [Real.tan_eq_sin_div_cos]; exact div_ne_zero (by tauto) (by tauto),by tauto,by tauto,by tauto⟩
  have bin (v:ℝ) (hU:Real.tan (env "e"+env "f"*v) ≠ 0) : env "d"+env "c"*Real.tan (env "e"+env "f"*v)=(env "c"+env "d"*Real.cot (env "e"+env "f"*v))*Real.tan (env "e"+env "f"*v) := by
    rw [Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos] at *
    obtain ⟨ss,cc⟩ := div_ne_zero_iff.mp hU
    field_simp
    ring
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule5,rule5_nondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have pp := point v hv
    have B := bin v pp.1
    norm_num [rule5,rule5_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn,hp,q0,Fn.sec,Fn.csc] at hv ⊢
    rw [B]
    simp only [ne_eq,mul_eq_zero,not_or] at *
    tauto
  · filter_upwards [source] with v hv
    norm_num [rule5,rule5_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn,hp,q0,Fn.sec,Fn.csc] at hv ⊢
    exact guard0
  · have slope := slopes _ (show rule5.integrals[0]! ∈ rule5_nondegenerate.integrals by simp [rule5,rule5_nondegenerate])
    norm_num [rule5,rule5_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn,hp,q0,Fn.sec,Fn.csc] at slope ⊢
    have H := (point t source.self_of_nhds).1
    apply (slope.const_mul ((env "g")^n)).congr_deriv
    rw [bin t H]
    exact S4.distribute _ _ _ _ _ _ _ H guard0 guard1

set_option maxHeartbeats 600000 in
theorem rule5_nondegenerate_complex : rule5_nondegenerate.Holds .complex := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rule5,rule5_nondegenerate,Defined,eval,Interp.complex,recEnv,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rule5,rule5_nondegenerate,Defined,eval,Interp.complex,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  rcases hp : intValue? (env "p") with _ | p
  · have hs := source.self_of_nhds
    simp [rule5,rule5_nondegenerate,Defined,eval,Interp.complex,recEnv,hp] at hs
  have ep := (intValue?_eq _ _).1 hp
  have guard0 := gs _ (show ((.eq (.pow (.var "g") (.var "n")) (.pow (.var "g") (.var "n")))) ∈ rule5_nondegenerate.conditions by simp [rule5,rule5_nondegenerate])
  have guard1 := gs _ (show ((.eq (.pow (.var "g") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.var "g") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "n")))))) ∈ rule5_nondegenerate.conditions by simp [rule5,rule5_nondegenerate])
  have q0 : intValue? (env "p"+(-env "n")) = some (p+(-n)) := (intValue?_eq _ _).2 (by rw [en,ep]; push_cast; ring)
  norm_num [Cond.Holds,Defined,eval,Interp.complex,hm,hn,hp,q0] at guard0
  norm_num [Cond.Holds,Defined,eval,Interp.complex,hm,hn,hp,q0] at guard1
  have point (v:ℂ) (hv : Defined .complex (Function.update env "x" v) rule5.body) :
      Complex.tan (env "e"+env "f"*v) ≠ 0 ∧ (p<0 → env "g"≠0) ∧ (m<0 → env "a"+env "b"*Complex.tan (env "e"+env "f"*v) ≠ 0) ∧ (n<0 → env "c"+env "d"*Complex.cot (env "e"+env "f"*v) ≠ 0) := by
    norm_num [rule5,rule5_nondegenerate,Defined,eval,Interp.complex,recEnv,hm,hn,hp,q0,Fn.sec,Fn.csc] at hv
    exact ⟨by rw [Complex.tan_eq_sin_div_cos]; exact div_ne_zero (by tauto) (by tauto),by tauto,by tauto,by tauto⟩
  have bin (v:ℂ) (hU:Complex.tan (env "e"+env "f"*v) ≠ 0) : env "d"+env "c"*Complex.tan (env "e"+env "f"*v)=(env "c"+env "d"*Complex.cot (env "e"+env "f"*v))*Complex.tan (env "e"+env "f"*v) := by
    rw [Complex.cot_eq_cos_div_sin,Complex.tan_eq_sin_div_cos] at *
    obtain ⟨ss,cc⟩ := div_ne_zero_iff.mp hU
    field_simp
    ring
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule5,rule5_nondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have pp := point v hv
    have B := bin v pp.1
    norm_num [rule5,rule5_nondegenerate,Defined,eval,Interp.complex,recEnv,hm,hn,hp,q0,Fn.sec,Fn.csc] at hv ⊢
    rw [B]
    simp only [ne_eq,mul_eq_zero,not_or] at *
    tauto
  · filter_upwards [source] with v hv
    norm_num [rule5,rule5_nondegenerate,Defined,eval,Interp.complex,recEnv,hm,hn,hp,q0,Fn.sec,Fn.csc] at hv ⊢
    exact guard0
  · have slope := slopes _ (show rule5.integrals[0]! ∈ rule5_nondegenerate.integrals by simp [rule5,rule5_nondegenerate])
    norm_num [rule5,rule5_nondegenerate,Defined,eval,Interp.complex,recEnv,hm,hn,hp,q0,Fn.sec,Fn.csc] at slope ⊢
    have H := (point t source.self_of_nhds).1
    apply (slope.const_mul ((env "g")^n)).congr_deriv
    rw [bin t H]
    exact S4.distribute _ _ _ _ _ _ _ H guard0 guard1

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.3.2.3 #1: rewriting as the same integral. -/
theorem rubi4323r1_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule1.conditions
      rule1.body rule1.result
      rule1.integrals := by
  intro env _ t hF
  simp [rule1, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule1_fractional_real : rule1.HoldsF .real :=
  rubi4323r1_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule1_fractional_complex : rule1.HoldsF .complex :=
  rubi4323r1_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- 4.3.2.3 #2: pulling the integer powers through. -/
theorem rubi4323r2_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule2.conditions
      rule2.body rule2.result
      rule2.integrals := by
  intro env hcs t hF
  simp [rule2, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨-, ⟨M0, hi_m⟩, ⟨N0, hi_n⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  have hi_n := (I.toInt?_eq _ _).1 hi_n
  subst hi_n
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h1] with x h
    exact fc.cot_ne _ h
  have hc : ∀ᶠ x in 𝓝 t, I.cos (e + f * x) ≠ 0 := by
    filter_upwards [h3] with x h
    exact fc.tan_ne _ h
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → I.fn .cot (e + f * x) ≠ 0 := by
    intro x s0 c0
    simp [fc.cot_eq, *]
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → 
      b + a * I.fn .cot (e + f * x) = (a + b * I.tan (e + f * x)) * I.fn .cot (e + f * x) := by
    intro x s0 c0
    simp only [fc.tan_eq, fc.cot_eq]
    field_simp
    ring
  have e2 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → 
      d + c * I.fn .cot (e + f * x) = (c + d * I.tan (e + f * x)) * I.fn .cot (e + f * x) := by
    intro x s0 c0
    simp only [fc.tan_eq, fc.cot_eq]
    field_simp
    ring
  have i1 : (↑M0 : 𝕜) + (↑N0 : 𝕜) = ((M0 + N0 : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [i1]
  simp only [K.pow_int]
  have n_g : g ≠ 0 := by
    intro h0
    exact K.ne_zero _ _ h2.self_of_nhds (by rw [h0, zero_mul])
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, hc, h2, h4, h6] with x s0 c0 h2x h4x h6x
      first
        | exact fc.cot_of _ s0
        | (exact K.defined_of_eq ((-M0) + (-N0)) h2x (by push_cast; ring))
        | (rw [e1 x s0 c0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h4x) (z1 x s0 c0)))
        | (rw [e2 x s0 c0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h6x) (z1 x s0 c0)))
  refine ⟨K.int_defined _ _ n_g, ?_⟩
  have s0 := hs.self_of_nhds
  have c0 := hc.self_of_nhds
  have h2t := K.ne_zero _ _ h2.self_of_nhds
  have h4t := K.ne_zero _ _ h4.self_of_nhds
  have h6t := K.ne_zero _ _ h6.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [e1 t s0 c0]
  rw [e2 t s0 c0]
  rw [K.pow_eq ((-M0) + (-N0)) h2t (show p + (-(↑M0 : 𝕜)) + (-(↑N0 : 𝕜)) = p +
    (((-M0) + (-N0) : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (g * I.fn .cot (e + f * t)) p = W at *
  generalize a + b * I.tan (e + f * t) = B1 at *
  generalize c + d * I.tan (e + f * t) = B2 at *
  clear h
  simp only [fc.tan_eq, fc.cot_eq] at *
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  simp only [mul_zpow, inv_zpow, zpow_neg, zpow_add₀ s0, zpow_add₀ c0, zpow_add₀ n_g]
  field_simp

theorem rule2_fractional_real : rule2.HoldsF .real :=
  rubi4323r2_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule2_fractional_complex : rule2.HoldsF .complex :=
  rubi4323r2_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.3.2.3 #3: pulling the integer powers through. -/
theorem rubi4323r3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule3.conditions
      rule3.body rule3.result
      rule3.integrals := by
  intro env hcs t hF
  simp [rule3, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨-, ⟨M0, hi_m⟩, ⟨N0, hi_n⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  have hi_n := (I.toInt?_eq _ _).1 hi_n
  subst hi_n
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := hF
  have hc : ∀ᶠ x in 𝓝 t, I.cos (e + f * x) ≠ 0 := by
    filter_upwards [h1] with x h
    exact fc.tan_ne _ h
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h3] with x h
    exact fc.cot_ne _ h
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → I.tan (e + f * x) ≠ 0 := by
    intro x s0 c0
    simp [fc.tan_eq, *]
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → 
      b + a * I.tan (e + f * x) = (a + b * I.fn .cot (e + f * x)) * I.tan (e + f * x) := by
    intro x s0 c0
    simp only [fc.tan_eq, fc.cot_eq]
    field_simp
    ring
  have e2 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → 
      d + c * I.tan (e + f * x) = (c + d * I.fn .cot (e + f * x)) * I.tan (e + f * x) := by
    intro x s0 c0
    simp only [fc.tan_eq, fc.cot_eq]
    field_simp
    ring
  have i1 : (↑M0 : 𝕜) + (↑N0 : 𝕜) = ((M0 + N0 : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [i1]
  simp only [K.pow_int]
  have n_g : g ≠ 0 := by
    intro h0
    exact K.ne_zero _ _ h2.self_of_nhds (by rw [h0, zero_mul])
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, hc, h2, h4, h6] with x s0 c0 h2x h4x h6x
      first
        | exact fc.tan_of _ c0
        | (exact K.defined_of_eq ((-M0) + (-N0)) h2x (by push_cast; ring))
        | (rw [e1 x s0 c0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h4x) (z1 x s0 c0)))
        | (rw [e2 x s0 c0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h6x) (z1 x s0 c0)))
  refine ⟨K.int_defined _ _ n_g, ?_⟩
  have s0 := hs.self_of_nhds
  have c0 := hc.self_of_nhds
  have h2t := K.ne_zero _ _ h2.self_of_nhds
  have h4t := K.ne_zero _ _ h4.self_of_nhds
  have h6t := K.ne_zero _ _ h6.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [e1 t s0 c0]
  rw [e2 t s0 c0]
  rw [K.pow_eq ((-M0) + (-N0)) h2t (show p + (-(↑M0 : 𝕜)) + (-(↑N0 : 𝕜)) = p +
    (((-M0) + (-N0) : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (g * I.tan (e + f * t)) p = W at *
  generalize a + b * I.fn .cot (e + f * t) = B1 at *
  generalize c + d * I.fn .cot (e + f * t) = B2 at *
  clear h
  simp only [fc.tan_eq, fc.cot_eq] at *
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  simp only [mul_zpow, inv_zpow, zpow_neg, zpow_add₀ s0, zpow_add₀ c0, zpow_add₀ n_g]
  field_simp

theorem rule3_fractional_real : rule3.HoldsF .real :=
  rubi4323r3_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule3_fractional_complex : rule3.HoldsF .complex :=
  rubi4323r3_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.3.2.3 #6: pulling the integer powers through. -/
theorem rubi4323r6_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule6.conditions
      rule6.body rule6.result
      rule6.integrals := by
  intro env hcs t hF
  simp [rule6, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨M0, hi_m⟩, ⟨P0, hi_p⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  have hi_p := (I.toInt?_eq _ _).1 hi_p
  subst hi_p
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := hF
  have hc : ∀ᶠ x in 𝓝 t, I.cos (e + f * x) ≠ 0 := by
    filter_upwards [h1] with x h
    exact fc.tan_ne _ h
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h5] with x h
    exact fc.cot_ne _ h
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → I.fn .cot (e + f * x) ≠ 0 := by
    intro x s0 c0
    simp [fc.cot_eq, *]
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → 
      b + a * I.fn .cot (e + f * x) = (a + b * I.tan (e + f * x)) * I.fn .cot (e + f * x) := by
    intro x s0 c0
    simp only [fc.tan_eq, fc.cot_eq]
    field_simp
    ring
  have i1 : (↑M0 : 𝕜) + (↑P0 : 𝕜) = ((M0 + P0 : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [i1]
  simp only [K.pow_int]
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, hc, h2, h4, h6] with x s0 c0 h2x h4x h6x
      first
        | exact fc.cot_of _ s0
        | exact h6x
        | (rw [e1 x s0 c0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h4x) (z1 x s0 c0)))
        | exact K.int_defined _ _ (by simp [fc.cot_eq, *])
        | exact Or.inl (zpow_ne_zero _ (by simp [fc.cot_eq, *]))
  have s0 := hs.self_of_nhds
  have c0 := hc.self_of_nhds
  have h2t := K.ne_zero _ _ h2.self_of_nhds
  have h4t := K.ne_zero _ _ h4.self_of_nhds
  have h6t := K.ne_zero _ _ h6.self_of_nhds
  refine h.congr_deriv ?_
  rw [e1 t s0 c0]
  generalize P.pow (c + d * I.fn .cot (e + f * t)) n = W at *
  generalize a + b * I.tan (e + f * t) = B1 at *
  clear h
  simp only [fc.tan_eq, fc.cot_eq] at *
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  simp only [mul_zpow, inv_zpow, zpow_add₀ s0, zpow_add₀ c0]
  field_simp

theorem rule6_fractional_real : rule6.HoldsF .real :=
  rubi4323r6_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule6_fractional_complex : rule6.HoldsF .complex :=
  rubi4323r6_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S4_3_1_2.listRule23
  _root_.OSR.Rubi.S4_3_10.rule5_listRule5
  _root_.OSR.Rubi.S4_3_1_1.rule1_listRule1
  _root_.OSR.Rubi.S4_3_1_1.rule12
  _root_.OSR.Rubi.S4_3_1_1.rule8
  _root_.OSR.Rubi.S4_3_2_1.rule8
  _root_.OSR.Rubi.S4_3_4_1.rule13
  _root_.OSR.Rubi.S4_3_4_1.rule3
  _root_.OSR.Rubi.S4_3_4_2.rule1
  _root_.OSR.Rubi.S4_3_4_2.rule15_listRule15
  _root_.OSR.Rubi.S4_3_4_2.rule4
  _root_.OSR.Rubi.S4_3_1_1.rule13
  _root_.OSR.Rubi.S4_3_2_1.rule23
  _root_.OSR.Rubi.S4_3_2_1.rule7
  _root_.OSR.Rubi.S4_3_4_1.rule12
  _root_.OSR.Rubi.S4_3_4_1.rule4
  _root_.OSR.Rubi.S4_3_4_2.rule14
  _root_.OSR.Rubi.S4_3_9.rule1
  _root_.OSR.Rubi.S4_3_4_2.rule2
  _root_.OSR.Rubi.S4_3_9.rule16
  _root_.OSR.Rubi.S4_3_9.rule2
  _root_.OSR.Rubi.S4_3_9.rule15
  _root_.OSR.Rubi.S4_3_3_1.rule4
  _root_.OSR.Rubi.S4_3_9.rule21
  _root_.OSR.Rubi.S4_3_9.rule22
  _root_.OSR.Rubi.S4_3_4_2.rule7_listRule7
  _root_.OSR.Rubi.S4_3_11.rule23_listRule19
  _root_.OSR.Rubi.S4_3_11.rule24
  _root_.OSR.Rubi.S4_3_4_2.rule6_listRule6
  _root_.OSR.Rubi.S4_3_1_2.rule1
  _root_.OSR.Rubi.S4_3_2_1.rule24
  _root_.OSR.Rubi.S4_3_3_1.rule19_listRule18
  _root_.OSR.Rubi.S4_3_3_1.rule5
  _root_.OSR.Rubi.S4_3_4_1.rule14
  _root_.OSR.Rubi.S4_3_4_1.rule15
  _root_.OSR.Rubi.S4_3_4_2.rule3
  _root_.OSR.Rubi.S4_3_9.rule19
  _root_.OSR.Rubi.S4_3_1_2.rule23
  _root_.OSR.Rubi.S4_3_4_1.rule2
  _root_.OSR.Rubi.S4_3_4_1.rule1
  _root_.OSR.Rubi.S4_3_9.rule20
  _root_.OSR.Rubi.S4_3_2_3.rule5
  _root_.OSR.Toolkit.crossSum
  _root_.OSR.Rubi.S4_3_3_1.rule13
  _root_.OSR.Rubi.S4_3_2_1.rule46
  _root_.OSR.Rubi.S4_3_2_1.rule49
  _root_.OSR.Rubi.S4_3_2_1.rule51
  _root_.OSR.Rubi.S4_3_3_1.rule18
  _root_.OSR.Rubi.S4_3_4_2.rule5
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.3.2.3 #5: rewriting as another integral. -/
theorem r4323c5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (cot : ∀ z, I.fn .cot z = I.cos z * (I.sin z)⁻¹) :
    AntiderivRecHoldsF I P "x" rule5_nondegenerate.conditions
      rule5_nondegenerate.body
      rule5_nondegenerate.result rule5_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule5_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨k, hk⟩, hg1, -⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.tan (e + f * x)) p := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * I.fn .cot (e + f * x)) k := by tauto
  have e1 (z : 𝕜) (h : I.tan z ≠ 0) :
      c + d * I.fn .cot z = (d + c * I.tan z) * (I.tan z)⁻¹ := by
    have e2 : I.fn .cot z = (I.tan z)⁻¹ := by
      rw [cot, tri.1, mul_inv, inv_inv, mul_comm]
    rw [e2]
    field_simp
    ring
  have hb3 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c * I.tan (e + f * x)) k :=
    (hb1.and hb2).mono fun x h => K.int_defined _ k (left_ne_zero_of_mul
      (e1 _ (right_ne_zero_of_mul (K.ne_zero _ _ h.1)) ▸ K.ne_zero _ _ h.2))
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.tan (e + f * x)) (p + -k) :=
    hb1.mono fun x h => by simpa using K.defined_add_int (-k) h
  refine ⟨by tauto, fun Φ h1 => ⟨hg1, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hb0 := K.ne_zero _ _ hb1.self_of_nhds
  have hg0 := left_ne_zero_of_mul hb0
  have hT0 := right_ne_zero_of_mul hb0
  rw [e1 _ hT0, K.pow_eq (p := p) (-k) hb0 (by push_cast; ring)]
  simp only [K.pow_int, mul_zpow, inv_zpow, zpow_neg]
  have h3 := zpow_ne_zero k hg0
  have h4 := zpow_ne_zero k hT0
  field_simp

theorem rule5_nondegenerate_fractional_real : rule5_nondegenerate.HoldsF .real :=
  r4323c5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_quotients Toolkit.real_cot_eq

theorem rule5_nondegenerate_fractional_complex : rule5_nondegenerate.HoldsF .complex :=
  r4323c5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_quotients Toolkit.complex_cot_eq

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

def rule4_nondegenerate : CRule := { rule4 with
  id := rule4.id ++ "_nondegenerate"
  conditions := [.or (.int (.app2 .mul (.var "p") (.var "q"))) (.or (.int (.app2 .mul (.app2 .add
      (.var "q") (.int (-1))) (.pow (.int 2) (.int (-1))))) (.nint (.var "q"))), .or (.int
      (.app2 .mul (.var "p") (.var "q"))) (.or (.int (.app2 .mul (.app2 .add (.var "q") (.int
      (-1))) (.pow (.int 2) (.int (-1))))) (.gt (.var "g") (.int 0)))] }

theorem rule4_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) :
    AntiderivRecHoldsF I P "x" rule4_nondegenerate.conditions rule4_nondegenerate.body
        rule4_nondegenerate.result rule4_nondegenerate.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule4_nondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule4_nondegenerate, rule4, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
      DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "q" = q, env "p" = p, env "a" = a,
      env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨Ho1, Ho2⟩ := hc
  obtain ⟨⟨⟨⟨H1, H2⟩, H3⟩, H4, H5⟩, H6, H7⟩ := hF
  have hp1 := L.shift (v := I.tan (e + f * x)) (e := q + -1) (r := P.pow (I.tan (e + f * x)) q *
      (I.tan (e + f * x))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hd1 : P.powDefined (g * P.pow (I.tan (e + f * x)) q) p := (show g * P.pow (I.tan
      (e + f * x)) q = g * P.pow (I.tan (e + f * x)) q by ring) ▸ H3
  have hn1 : g ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by
      linear_combination P.pow (I.tan (e + f * x)) q * h)
  have hl1 : P.powDefined (g * I.tan (e + f * x)) (p * q) := Mo.nested_same H2 hd1 hn1 (fun ⟨u,
      hu⟩ ⟨w, hw⟩ => ⟨1 * u * w + (0) * w + 0, by
      push_cast; linear_combination (1 * q) * hu + ((1 : 𝕜) * u + (0)) * hw⟩) (Ho1.imp (fun ⟨z,
        hz⟩ => ⟨1 * z + 0, by push_cast; linear_combination 1 * hz⟩) fun h => by
        simpa only [sub_eq_add_neg] using h) (Ho2.imp (fun ⟨z, hz⟩ => ⟨1 * z + 0,
          by push_cast; linear_combination 1 * hz⟩) fun h => by simpa only [sub_eq_add_neg] using h)
  have hp2 := L.shift (v := g * P.pow (I.tan (e + f * x)) q) (e := p + -1) (r := P.pow (g * P.pow
      (I.tan (e + f * x)) q) p * (g * P.pow (I.tan (e + f * x)) q)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := g * I.tan (e + f * x)) (e := p * q + -1) (r := P.pow (g * I.tan
      (e + f * x)) (p * q) * (g * I.tan (e + f * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨⟨H6, hl1⟩, H6, H5⟩, H6, H7⟩, ⟨⟨⟨⟨H6, H2⟩, H3⟩, ⟨H6, hl1⟩, (L.pow_ne hl1)⟩,
      fun _ => FnDeriv.tan L.fn H6 rfl, fun _ => FnDeriv.tan L.fn H6 rfl⟩, fun ψ => ?_⟩
  have hx1 : P.pow (g * I.tan (e + f * x)) (p * q) ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (I.tan (e + f * x)) q ≠ 0 := (L.pow_ne H2)
  have hx3 : I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow X1 q = X2 at *
  generalize P.pow (a + b * X1) m = X3 at *
  generalize P.pow (c + d * X1) n = X4 at *
  generalize P.pow (g * X2) p = X5 at *
  generalize P.pow (g * X1) (p * q) = X6 at *
  field_simp
  ring

theorem rule4_nondegenerate_fractional_real : rule4_nondegenerate.HoldsF .real :=
    rule4_nondegenerate_reduction Laws.real .real

def rule8_nondegenerate : CRule := { rule8 with
  id := rule8.id ++ "_nondegenerate"
  conditions := [.or (.int (.var "n")) (.nint (.var "p")), .or (.int (.var "n")) (.gt (.var "g")
      (.int 0))] }

theorem rule8_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) :
    AntiderivRecHoldsF I P "x" rule8_nondegenerate.conditions rule8_nondegenerate.body
        rule8_nondegenerate.result rule8_nondegenerate.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule8_nondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule8_nondegenerate, rule8, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
      DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨Ho1, Ho2⟩ := hc
  obtain ⟨⟨⟨H1, H2⟩, H3, H4⟩, H5, H6⟩ := hF
  have hl1 : P.powDefined (g * (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹)) n :=
      Mo.lift L.pow H2 Ho1
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H1)
  have hn1 : g ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show g * (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹) = g * (I.sin (e + f * x) / I.cos
        (e + f * x)) by
        (generalize I.sin (e + f * x) = X2 at *; generalize I.cos
          (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hm1 : PowerIs P (g * (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹)) n (P.pow (g * (I.sin
      (e + f * x) * (I.cos (e + f * x))⁻¹)) n) := (PowerIs.of hl1).congr (by
      have hz0 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H1); have hz1 : I.sin (e + f * x) ≠ 0 :=
        (L.fn.cot_ne _ H5); have hz2 : g ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hn3 : 1 / g ≠ 0 := by
    rw [show 1 / g = (1) / (g) by (field_simp <;> ring)]
    exact div_ne_zero (one_ne_zero) (hn1)
  have hc1 : PowerIs P (1 / g) n _ := Mo.const Ho2 (1 / g) hn3 (by
      first | ring1 | (field_simp <;> ring)) L.pow hn1
  have hx2 : I.sin (e + f * x) ≠ 0 := (L.fn.cot_ne _ H5)
  have hn6 : c * I.sin (e + f * x) + I.cos (e + f * x) * d ≠ 0 := fun h => (L.pow.ne_zero _ _ H6)
      (by
    rw [show c + d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹) = (c * I.sin (e + f * x) + I.cos
        (e + f * x) * d) * (1 / I.sin (e + f * x)) by
        (generalize I.sin (e + f * x) = X2 at *; generalize I.cos
          (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn7 : c * I.sin (e + f * x) + I.cos (e + f * x) * d ≠ 0 := fun h => hn6
      (by linear_combination h)
  have hm2 : PowerIs P (d + c * (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹)) n (P.pow (g * (I.sin
      (e + f * x) * (I.cos (e + f * x))⁻¹)) n * (P.pow (c + d * (I.cos (e + f * x) * (I.sin
      (e + f * x))⁻¹)) n * P.pow (1 / g) n)) := (Mo.mul (PowerIs.of hm1.1) (Mo.mul
      (PowerIs.of H6) hc1)).congr (by
      have hz0 : g ≠ 0 := hn1; have hz1 : I.sin (e + f * x) ≠ 0 :=
        (L.fn.cot_ne _ H5); have hz2 : c * I.sin (e + f * x) + I.cos (e + f * x) * d ≠ 0 :=
        hn7; have hz3 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H1); first | ring1 |
        (field_simp <;> ring))
  have hp1 := L.shift (v := d + c * (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹)) (e := n) (r :=
      P.pow (g * (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹)) n * (P.pow (c + d * (I.cos
      (e + f * x) * (I.sin (e + f * x))⁻¹)) n * P.pow (1 / g) n)) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := g * (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹)) (e := n + -1) (r :=
      P.pow (g * (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹)) n * (g * (I.sin (e + f * x) * (I.cos
      (e + f * x))⁻¹))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := c + d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹)) (e := n + -1)
      (r := P.pow (c + d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹)) n * (c + d * (I.cos
      (e + f * x) * (I.sin (e + f * x))⁻¹))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := d + c * (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹)) (e := n + -1)
      (r := P.pow (g * (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹)) n * (P.pow (c + d * (I.cos
      (e + f * x) * (I.sin (e + f * x))⁻¹)) n * P.pow (1 / g) n) * (d + c * (I.sin (e + f * x) *
      (I.cos (e + f * x))⁻¹))⁻¹) 1 (-1) hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift₂ (v := g * (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹)) (e := p + -1 * n)
      (r := P.pow (g * (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹)) p * (P.pow (g * (I.sin
      (e + f * x) * (I.cos (e + f * x))⁻¹)) n)⁻¹) 1 (-1) 0 H2 hm1.1
      rfl (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨⟨H3, hp5.1⟩, H3, H4⟩, H3, hp1.1⟩, ⟨⟨⟨⟨H3, hm1.1⟩, H5, H6⟩, ⟨H3, hp1.1⟩, mul_ne_zero
      ((L.pow_ne hl1)) (mul_ne_zero ((L.pow_ne H6)) ((L.pow_ne hc1.1)))⟩,
      ⟨fun _ => FnDeriv.tan L.fn H3 rfl, fun _ => FnDeriv.cot L.fn H5 rfl⟩,
      fun _ => FnDeriv.tan L.fn H3 rfl⟩, fun ψ => ?_⟩
  have hc2 : PowerIs P (1 / g) n _ := Mo.const Ho2 (1 / g) hn3 (by
      first | ring1 | (field_simp <;> ring)) L.pow hn1
  have hm3 : PowerIs P (1 / g) n (P.pow (1 / g) n) := hc2.congr (by
      have hz0 : g ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hp6 := L.shift (v := 1 / g) (e := n) (r := P.pow (1 / g) n) 1 0 hm3.1 rfl
      (by push_cast; ring) (by
          rw [hm3.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx3 : P.pow (1 / g) n ≠ 0 := (L.pow_ne hc1.1)
  have hx4 : P.pow (c + d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹)) n ≠ 0 := (L.pow_ne H6)
  have hx5 : P.pow (g * (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹)) n ≠ 0 := (L.pow_ne hl1)
  have hx6 : c + d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹) ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn10 : d + c * (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹) ≠ 0 := by
    rw [show d + c * (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹) = ((c * I.sin (e + f * x) + I.cos
        (e + f * x) * d)) / (I.cos (e + f * x)) by
        (generalize I.sin (e + f * x) = X2 at *; generalize I.cos
          (e + f * x) = X1 at *; field_simp <;> ring)]
    exact div_ne_zero (hn6) ((L.fn.tan_ne _ H1))
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (g * (X2 * X1⁻¹)) p = X3 at *
  generalize P.pow (a + b * (X2 * X1⁻¹)) m = X4 at *
  generalize P.pow (c + d * (X1 * X2⁻¹)) n = X5 at *
  generalize P.pow (g * (X2 * X1⁻¹)) n = X6 at *
  generalize P.pow (1 / g) n = X7 at *
  generalize eD1 : c + d * (X1 * X2⁻¹) = D1 at *
  generalize eD2 : d + c * (X2 * X1⁻¹) = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule8_nondegenerate_fractional_real : rule8_nondegenerate.HoldsF .real :=
    rule8_nondegenerate_reduction Laws.real .real

end

end OSR.Rubi.S4_3_2_3
