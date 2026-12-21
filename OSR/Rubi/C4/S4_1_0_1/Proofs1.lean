module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.Lp41ShiftedPower
public import OSR.Handoff.SourceComplexWitness
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C4.S4.Lemmas
public import OSR.Rubi.C4.S4_1.Lemmas
public import OSR.Rubi.C4.S4_1_0_1.Stated
public import OSR.Rubi.C4.S4_1_0_2.Stated
public import OSR.Rubi.C4.S4_1_0_3.Stated
public import OSR.Rubi.C4.S4_1_1_1.Stated
public import OSR.Rubi.C4.S4_1_1_2.Stated
public import OSR.Rubi.C4.S4_1_1_3.Stated
public import OSR.Rubi.C4.S4_1_6.Proofs2
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.LocalSimp.ComplexSourcesB
public import OSR.Toolkit.LocalSimp.Lp44ElementaryProducts
public import OSR.Toolkit.LocalSimp.Lp44ElementaryWitnesses
public import OSR.Toolkit.LocalSimp.Lp47ElementaryProducts
public import OSR.Toolkit.LocalSimp.Lp47ElementaryRepairs
public import OSR.Toolkit.LocalSimp.Lp47ElementaryWitnesses
public import OSR.Toolkit.LocalSimp.RealSourcesB
public import OSR.Toolkit.Lp44ElementaryWitnesses
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Section4StatedVariantProofs
public import OSR.Toolkit.Section4_1_1
public import OSR.Toolkit.SourceWitness

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.0.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_0_1

section
attribute [local simp] _root_.OSR.Toolkit.complexSourcesB_intAtP9 _root_.OSR.Toolkit.complexSourcesB_intAtP8 _root_.OSR.Toolkit.complexSourcesB_intAtP7 _root_.OSR.Toolkit.complexSourcesB_intAtP6 _root_.OSR.Toolkit.complexSourcesB_intAtP5 _root_.OSR.Toolkit.complexSourcesB_intAtP4 _root_.OSR.Toolkit.complexSourcesB_intAtP3 _root_.OSR.Toolkit.complexSourcesB_intAtP2 _root_.OSR.Toolkit.complexSourcesB_intAtP14 _root_.OSR.Toolkit.complexSourcesB_intAtP13 _root_.OSR.Toolkit.complexSourcesB_intAtP12 _root_.OSR.Toolkit.complexSourcesB_intAtP11 _root_.OSR.Toolkit.complexSourcesB_intAtP10 _root_.OSR.Toolkit.complexSourcesB_intAtP1 _root_.OSR.Toolkit.complexSourcesB_intAtP0 _root_.OSR.Toolkit.complexSourcesB_intAtN9 _root_.OSR.Toolkit.complexSourcesB_intAtN8 _root_.OSR.Toolkit.complexSourcesB_intAtN7 _root_.OSR.Toolkit.complexSourcesB_intAtN6 _root_.OSR.Toolkit.complexSourcesB_intAtN5 _root_.OSR.Toolkit.complexSourcesB_intAtN4 _root_.OSR.Toolkit.complexSourcesB_intAtN3 _root_.OSR.Toolkit.complexSourcesB_intAtN2 _root_.OSR.Toolkit.complexSourcesB_intAtN14 _root_.OSR.Toolkit.complexSourcesB_intAtN13 _root_.OSR.Toolkit.complexSourcesB_intAtN12 _root_.OSR.Toolkit.complexSourcesB_intAtN11 _root_.OSR.Toolkit.complexSourcesB_intAtN10 _root_.OSR.Toolkit.complexSourcesB_intAtN1 _root_.OSR.Toolkit.complexSourcesB_add_sinh_one_ne _root_.OSR.Toolkit.complexSourcesB_add_sin_one_ne _root_.OSR.Toolkit.complexSourcesB_add_cosh_one_ne _root_.OSR.Toolkit.complexSourcesB_add_cos_one_ne
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.complex,
    substEnv, substAt, recEnv, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply Filter.Eventually.and
       all_goals first | (apply _root_.OSR.Rubi.S4_1_6.nearNonzero; fun_prop; norm_num) | filter_upwards with w; simp))

noncomputable def env_rubi_4_1_0_1_r1 : String → ℂ := (fun s => if s = "b" then ((-1 : ℂ) / 2) else if s = "n" then (-2 : ℂ) else 0)

/-- complex: counterexample at x=1 with b=((-1 : ℂ) / 2), n=-2, other parameters 0. The source conditions hold and the integrand is defined near x=1. The proposed primitive is undefined (Lean theorem OSR.SourceComplex.rubi_4_1_0_1_r1_refuted_complex). -/
theorem rule2_counterexample_complex : ¬ rule2.Holds .complex := by
  apply not_antiderivHoldsUnder env_rubi_4_1_0_1_r1 (1)
  · cnorm rule2 env_rubi_4_1_0_1_r1
  · source_complex_near rule2 env_rubi_4_1_0_1_r1
  · cnorm rule2 env_rubi_4_1_0_1_r1

end

section
open OSR OSR.Calculus

def rule7_nondegenerate : CRule := { rule7 with
  id := rule7.id ++ "_nondegenerate"
  conditions := rule7.conditions ++ [.ne (.var "b") (.int 0), .ne (.var "f") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.lp44ElementaryProducts_intZ _root_.OSR.Toolkit.lp44ElementaryProducts_intTh _root_.OSR.Toolkit.lp44ElementaryProducts_intT _root_.OSR.Toolkit.lp44ElementaryProducts_intS _root_.OSR.Toolkit.lp44ElementaryProducts_intO _root_.OSR.Toolkit.lp44ElementaryProducts_intM6 _root_.OSR.Toolkit.lp44ElementaryProducts_intM4 _root_.OSR.Toolkit.lp44ElementaryProducts_intM3 _root_.OSR.Toolkit.lp44ElementaryProducts_intM2 _root_.OSR.Toolkit.lp44ElementaryProducts_intM1 _root_.OSR.Toolkit.lp44ElementaryProducts_intF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule7_nondegenerate_real : rule7_nondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rule7,rule7_nondegenerate,Defined,eval,Interp.real,recEnv,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rule7,rule7_nondegenerate,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound := gs _ (show rule7.conditions[0]! ∈ rule7_nondegenerate.conditions by simp [rule7,rule7_nondegenerate])
  norm_num [rule7,Cond.Holds,Defined,eval,Interp.real,em] at bound
  have hbnd : 1 < m := by exact_mod_cast bound
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rule7_nondegenerate.conditions by simp [rule7,rule7_nondegenerate])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have hb := gs _ (show (.ne (.var "b") (.int 0)) ∈ rule7_nondegenerate.conditions by simp [rule7,rule7_nondegenerate])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hb
  have hden := gs _ (show rule7.conditions[1]! ∈ rule7_nondegenerate.conditions by simp [rule7,rule7_nondegenerate])
  norm_num [rule7, Cond.Holds,Defined,eval,Interp.real] at hden
  have hm1 : intValue? (env "m"+(-1:ℝ)) = some (m+(-1)) :=
    (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hm2 : intValue? (env "m"+(-2:ℝ)) = some (m+(-2)) :=
    (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hn1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) :=
    (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined Interp.real (Function.update env "x" v) rule7.body) :
      (m<0 → (env "a"*Real.sin (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Real.cos (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [rule7,rule7_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn] at src
    exact ⟨fun h => mul_ne_zero (src.1 h).1 (src.1 h).2,
      fun h => mul_ne_zero (src.2 h).1 (src.2 h).2⟩
  have pair := point t source.self_of_nhds
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule7,rule7_nondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rule7,rule7_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hm,hm1,hm2,hn1] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rule7,rule7_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hm,hm1,hm2,hn1] at hv ⊢
    grind
  · have slope := slopes _ (show rule7.integrals[0]! ∈ rule7_nondegenerate.integrals by simp [rule7,rule7_nondegenerate])
    norm_num [rule7,rule7_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hm,hm1,hm2,hn1,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := phase.sin.const_mul (env "a")
    have v := phase.cos.const_mul (env "b")
    have gn : (env "b"*Real.cos (env "e"+env "f"*t)) ≠ 0 ∨ 0≤n+1 := by by_cases h : n<0; exact Or.inl (pair.2 h); exact Or.inr (by omega)
    have vp := (hasDerivAt_zpow (n+1) (env "b"*Real.cos (env "e"+env "f"*t)) gn).comp t v
    have up := (hasDerivAt_zpow (m+(-1)) (env "a"*Real.sin (env "e"+env "f"*t)) (Or.inr (by omega))).comp t u
    have explicit := (((vp.const_mul (-env "a")).mul up).mul_const ((env "b"*env "f"*(env "m"+env "n"))⁻¹))
    have ans := explicit.add (slope.const_mul (env "a"^2*(env "m"+(-1))*(env "m"+env "n")⁻¹))
    convert ans using 1
    · funext v
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      push_cast
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      have sn1 := OSR.Lp41ShiftedPower.next (env "b"*Real.cos (env "e"+env "f"*t)) n pair.2
      simp only [add_sub_cancel_right]
      have sm1 := OSR.Lp41ShiftedPower.next (env "a"*Real.sin (env "e"+env "f"*t)) (m+(-2)) (by intro h; omega)
      have sm2 := OSR.Lp41ShiftedPower.next (env "a"*Real.sin (env "e"+env "f"*t)) (m+(-1)) (by intro h; omega)
      rw [show m+(-2)+1 = m+(-1) by omega] at sm1
      rw [show m+(-1)+1 = m by omega] at sm2
      rw [show m+(-1)-1=m+(-2) by omega]
      simp only [sn1,sm2,sm1]
      rw [←em,←en]
      field_simp
      ring_nf at *
      grind

end

section
open OSR OSR.Calculus

def rule8_nondegenerate : CRule := { rule8 with
  id := rule8.id ++ "_nondegenerate"
  conditions := rule8.conditions ++ [.ne (.var "b") (.int 0), .ne (.var "f") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.lp44ElementaryProducts_intZ _root_.OSR.Toolkit.lp44ElementaryProducts_intTh _root_.OSR.Toolkit.lp44ElementaryProducts_intT _root_.OSR.Toolkit.lp44ElementaryProducts_intS _root_.OSR.Toolkit.lp44ElementaryProducts_intO _root_.OSR.Toolkit.lp44ElementaryProducts_intM6 _root_.OSR.Toolkit.lp44ElementaryProducts_intM4 _root_.OSR.Toolkit.lp44ElementaryProducts_intM3 _root_.OSR.Toolkit.lp44ElementaryProducts_intM2 _root_.OSR.Toolkit.lp44ElementaryProducts_intM1 _root_.OSR.Toolkit.lp44ElementaryProducts_intF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule8_nondegenerate_real : rule8_nondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rule8,rule8_nondegenerate,Defined,eval,Interp.real,recEnv,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rule8,rule8_nondegenerate,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound := gs _ (show rule8.conditions[0]! ∈ rule8_nondegenerate.conditions by simp [rule8,rule8_nondegenerate])
  norm_num [rule8,Cond.Holds,Defined,eval,Interp.real,em] at bound
  have hbnd : 1 < m := by exact_mod_cast bound
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rule8_nondegenerate.conditions by simp [rule8,rule8_nondegenerate])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have hb := gs _ (show (.ne (.var "b") (.int 0)) ∈ rule8_nondegenerate.conditions by simp [rule8,rule8_nondegenerate])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hb
  have hden := gs _ (show rule8.conditions[1]! ∈ rule8_nondegenerate.conditions by simp [rule8,rule8_nondegenerate])
  norm_num [rule8, Cond.Holds,Defined,eval,Interp.real] at hden
  have hm1 : intValue? (env "m"+(-1:ℝ)) = some (m+(-1)) :=
    (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hm2 : intValue? (env "m"+(-2:ℝ)) = some (m+(-2)) :=
    (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hn1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) :=
    (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined Interp.real (Function.update env "x" v) rule8.body) :
      (m<0 → (env "a"*Real.cos (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [rule8,rule8_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn] at src
    exact ⟨fun h => mul_ne_zero (src.1 h).1 (src.1 h).2,
      fun h => mul_ne_zero (src.2 h).1 (src.2 h).2⟩
  have pair := point t source.self_of_nhds
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule8,rule8_nondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rule8,rule8_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hm,hm1,hm2,hn1] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rule8,rule8_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hm,hm1,hm2,hn1] at hv ⊢
    grind
  · have slope := slopes _ (show rule8.integrals[0]! ∈ rule8_nondegenerate.integrals by simp [rule8,rule8_nondegenerate])
    norm_num [rule8,rule8_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hm,hm1,hm2,hn1,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := phase.cos.const_mul (env "a")
    have v := phase.sin.const_mul (env "b")
    have gn : (env "b"*Real.sin (env "e"+env "f"*t)) ≠ 0 ∨ 0≤n+1 := by by_cases h : n<0; exact Or.inl (pair.2 h); exact Or.inr (by omega)
    have vp := (hasDerivAt_zpow (n+1) (env "b"*Real.sin (env "e"+env "f"*t)) gn).comp t v
    have up := (hasDerivAt_zpow (m+(-1)) (env "a"*Real.cos (env "e"+env "f"*t)) (Or.inr (by omega))).comp t u
    have explicit := (((vp.const_mul (env "a")).mul up).mul_const ((env "b"*env "f"*(env "m"+env "n"))⁻¹))
    have ans := explicit.add (slope.const_mul (env "a"^2*(env "m"+(-1))*(env "m"+env "n")⁻¹))
    convert ans using 1
    · funext v
      dsimp [Function.comp]
    · simp only [Function.comp_apply] at *
      push_cast
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      have sn1 := OSR.Lp41ShiftedPower.next (env "b"*Real.sin (env "e"+env "f"*t)) n pair.2
      simp only [add_sub_cancel_right]
      have sm1 := OSR.Lp41ShiftedPower.next (env "a"*Real.cos (env "e"+env "f"*t)) (m+(-2)) (by intro h; omega)
      have sm2 := OSR.Lp41ShiftedPower.next (env "a"*Real.cos (env "e"+env "f"*t)) (m+(-1)) (by intro h; omega)
      rw [show m+(-2)+1 = m+(-1) by omega] at sm1
      rw [show m+(-1)+1 = m by omega] at sm2
      rw [show m+(-1)-1=m+(-2) by omega]
      simp only [sn1,sm2,sm1]
      rw [←em,←en]
      field_simp
      ring_nf at *
      grind

end

section
open OSR OSR.Calculus

def rule9_nondegenerate : CRule := { rule9 with
  id := rule9.id ++ "_nondegenerate"
  conditions := rule9.conditions ++ [.ne (.var "b") (.int 0), .ne (.var "f") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.lp44ElementaryProducts_intZ _root_.OSR.Toolkit.lp44ElementaryProducts_intTh _root_.OSR.Toolkit.lp44ElementaryProducts_intT _root_.OSR.Toolkit.lp44ElementaryProducts_intS _root_.OSR.Toolkit.lp44ElementaryProducts_intO _root_.OSR.Toolkit.lp44ElementaryProducts_intM6 _root_.OSR.Toolkit.lp44ElementaryProducts_intM4 _root_.OSR.Toolkit.lp44ElementaryProducts_intM3 _root_.OSR.Toolkit.lp44ElementaryProducts_intM2 _root_.OSR.Toolkit.lp44ElementaryProducts_intM1 _root_.OSR.Toolkit.lp44ElementaryProducts_intF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule9_nondegenerate_real : rule9_nondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rule9,rule9_nondegenerate,Defined,eval,Interp.real,recEnv,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rule9,rule9_nondegenerate,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound := gs _ (show rule9.conditions[0]! ∈ rule9_nondegenerate.conditions by simp [rule9,rule9_nondegenerate])
  norm_num [rule9,Cond.Holds,Defined,eval,Interp.real,em] at bound
  have hbnd : m < -1 := by exact_mod_cast bound
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rule9_nondegenerate.conditions by simp [rule9,rule9_nondegenerate])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have hb := gs _ (show (.ne (.var "b") (.int 0)) ∈ rule9_nondegenerate.conditions by simp [rule9,rule9_nondegenerate])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hb
  have hden : env "m"+1 ≠ 0 := by rw [em]; exact_mod_cast (show m+1 ≠ 0 by omega)
  have hm1 : intValue? (env "m"+(1:ℝ)) = some (m+(1)) :=
    (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hm2 : intValue? (env "m"+(2:ℝ)) = some (m+(2)) :=
    (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hn1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) :=
    (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined Interp.real (Function.update env "x" v) rule9.body) :
      (m<0 → (env "a"*Real.sin (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Real.cos (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [rule9,rule9_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn] at src
    exact ⟨fun h => mul_ne_zero (src.1 h).1 (src.1 h).2,
      fun h => mul_ne_zero (src.2 h).1 (src.2 h).2⟩
  have pair := point t source.self_of_nhds
  have ha := left_ne_zero_of_mul (pair.1 (by omega))
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule9,rule9_nondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rule9,rule9_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hm,hm1,hm2,hn1] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rule9,rule9_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hm,hm1,hm2,hn1] at hv ⊢
    grind
  · have slope := slopes _ (show rule9.integrals[0]! ∈ rule9_nondegenerate.integrals by simp [rule9,rule9_nondegenerate])
    norm_num [rule9,rule9_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hm,hm1,hm2,hn1,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := phase.sin.const_mul (env "a")
    have v := phase.cos.const_mul (env "b")
    have gn : (env "b"*Real.cos (env "e"+env "f"*t)) ≠ 0 ∨ 0≤n+1 := by by_cases h : n<0; exact Or.inl (pair.2 h); exact Or.inr (by omega)
    have vp := (hasDerivAt_zpow (n+1) (env "b"*Real.cos (env "e"+env "f"*t)) gn).comp t v
    have up := (hasDerivAt_zpow (m+(1)) (env "a"*Real.sin (env "e"+env "f"*t)) (Or.inl (pair.1 (by omega)))).comp t u
    have explicit := ((vp.mul up).mul_const ((env "a"*env "b"*env "f"*(env "m"+1))⁻¹))
    have ans := explicit.add (slope.const_mul ((env "m"+env "n"+2)*(env "a"^2*(env "m"+1))⁻¹))
    convert ans using 1
    · funext v
      dsimp [Function.comp]
    · simp only [Function.comp_apply] at *
      push_cast
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      have sn1 := OSR.Lp41ShiftedPower.next (env "b"*Real.cos (env "e"+env "f"*t)) n pair.2
      simp only [add_sub_cancel_right]
      have sm1 := OSR.Lp41ShiftedPower.next (env "a"*Real.sin (env "e"+env "f"*t)) m pair.1
      have sm2 := OSR.Lp41ShiftedPower.next (env "a"*Real.sin (env "e"+env "f"*t)) (m+1) (fun _ => pair.1 (by omega))
      rw [show m+1+1=m+2 by omega] at sm2
      simp only [sn1,sm2,sm1]
      rw [←em,←en]
      field_simp
      ring_nf at *
      grind

end

section
open OSR OSR.Calculus

def rule10_nondegenerate : CRule := { rule10 with
  id := rule10.id ++ "_nondegenerate"
  conditions := rule10.conditions ++ [.ne (.var "b") (.int 0), .ne (.var "f") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.lp44ElementaryProducts_intZ _root_.OSR.Toolkit.lp44ElementaryProducts_intTh _root_.OSR.Toolkit.lp44ElementaryProducts_intT _root_.OSR.Toolkit.lp44ElementaryProducts_intS _root_.OSR.Toolkit.lp44ElementaryProducts_intO _root_.OSR.Toolkit.lp44ElementaryProducts_intM6 _root_.OSR.Toolkit.lp44ElementaryProducts_intM4 _root_.OSR.Toolkit.lp44ElementaryProducts_intM3 _root_.OSR.Toolkit.lp44ElementaryProducts_intM2 _root_.OSR.Toolkit.lp44ElementaryProducts_intM1 _root_.OSR.Toolkit.lp44ElementaryProducts_intF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule10_nondegenerate_real : rule10_nondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rule10,rule10_nondegenerate,Defined,eval,Interp.real,recEnv,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rule10,rule10_nondegenerate,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bound := gs _ (show rule10.conditions[0]! ∈ rule10_nondegenerate.conditions by simp [rule10,rule10_nondegenerate])
  norm_num [rule10,Cond.Holds,Defined,eval,Interp.real,em] at bound
  have hbnd : m < -1 := by exact_mod_cast bound
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rule10_nondegenerate.conditions by simp [rule10,rule10_nondegenerate])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have hb := gs _ (show (.ne (.var "b") (.int 0)) ∈ rule10_nondegenerate.conditions by simp [rule10,rule10_nondegenerate])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hb
  have hden : env "m"+1 ≠ 0 := by rw [em]; exact_mod_cast (show m+1 ≠ 0 by omega)
  have hm1 : intValue? (env "m"+(1:ℝ)) = some (m+(1)) :=
    (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hm2 : intValue? (env "m"+(2:ℝ)) = some (m+(2)) :=
    (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have hn1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) :=
    (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined Interp.real (Function.update env "x" v) rule10.body) :
      (m<0 → (env "a"*Real.cos (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [rule10,rule10_nondegenerate,Defined,eval,Interp.real,recEnv,hm,hn] at src
    exact ⟨fun h => mul_ne_zero (src.1 h).1 (src.1 h).2,
      fun h => mul_ne_zero (src.2 h).1 (src.2 h).2⟩
  have pair := point t source.self_of_nhds
  have ha := left_ne_zero_of_mul (pair.1 (by omega))
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule10,rule10_nondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rule10,rule10_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hm,hm1,hm2,hn1] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rule10,rule10_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hm,hm1,hm2,hn1] at hv ⊢
    grind
  · have slope := slopes _ (show rule10.integrals[0]! ∈ rule10_nondegenerate.integrals by simp [rule10,rule10_nondegenerate])
    norm_num [rule10,rule10_nondegenerate,Defined,eval,Interp.real,recEnv,hn,hm,hm1,hm2,hn1,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := phase.cos.const_mul (env "a")
    have v := phase.sin.const_mul (env "b")
    have gn : (env "b"*Real.sin (env "e"+env "f"*t)) ≠ 0 ∨ 0≤n+1 := by by_cases h : n<0; exact Or.inl (pair.2 h); exact Or.inr (by omega)
    have vp := (hasDerivAt_zpow (n+1) (env "b"*Real.sin (env "e"+env "f"*t)) gn).comp t v
    have up := (hasDerivAt_zpow (m+(1)) (env "a"*Real.cos (env "e"+env "f"*t)) (Or.inl (pair.1 (by omega)))).comp t u
    have explicit := (((vp.const_mul (-1:ℝ)).mul up).mul_const ((env "a"*env "b"*env "f"*(env "m"+1))⁻¹))
    have ans := explicit.add (slope.const_mul ((env "m"+env "n"+2)*(env "a"^2*(env "m"+1))⁻¹))
    convert ans using 1
    · funext v
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      push_cast
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      have sn1 := OSR.Lp41ShiftedPower.next (env "b"*Real.sin (env "e"+env "f"*t)) n pair.2
      simp only [add_sub_cancel_right]
      have sm1 := OSR.Lp41ShiftedPower.next (env "a"*Real.cos (env "e"+env "f"*t)) m pair.1
      have sm2 := OSR.Lp41ShiftedPower.next (env "a"*Real.cos (env "e"+env "f"*t)) (m+1) (fun _ => pair.1 (by omega))
      rw [show m+1+1=m+2 by omega] at sm2
      simp only [sn1,sm2,sm1]
      rw [←em,←en]
      field_simp
      ring_nf at *
      grind

end

section
attribute [local simp] _root_.OSR.Toolkit.lp44ElementaryWitnesses_intZ _root_.OSR.Toolkit.lp44ElementaryWitnesses_intTh _root_.OSR.Toolkit.lp44ElementaryWitnesses_intT _root_.OSR.Toolkit.lp44ElementaryWitnesses_intS _root_.OSR.Toolkit.lp44ElementaryWitnesses_intO _root_.OSR.Toolkit.lp44ElementaryWitnesses_intM6 _root_.OSR.Toolkit.lp44ElementaryWitnesses_intM4 _root_.OSR.Toolkit.lp44ElementaryWitnesses_intM3 _root_.OSR.Toolkit.lp44ElementaryWitnesses_intM2 _root_.OSR.Toolkit.lp44ElementaryWitnesses_intM1 _root_.OSR.Toolkit.lp44ElementaryWitnesses_intF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

/-- Evaluated Rubi integer test binding parameter m. -/
theorem r4101c7_m_binder (env : String → ℝ) (guards : ∀ g ∈ rule7.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show rule7.conditions[2]! ∈ rule7.conditions by simp [rule7])
  norm_num [rule7, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩

/-- Every condition-only repair must exclude a zero frequency at an admissible input. -/
theorem r4101c7_frequency_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (rule7.conditions ++ extra) rule7.body rule7.result rule7.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ rule7.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) rule7.body) :
    env "f" ≠ 0 := by
  obtain ⟨Φ,h⟩ := Toolkit.lp44ElementaryWitnesses_one_defined rule7.body rule7.result rule7.integrals[0]!.2 _ valid env gs t source
  norm_num [rule7, Defined, eval, Interp.real,recEnv] at h
  tauto

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule7_counterexample_real : ¬ rule7.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "m" then 2 else if s = "n" then 1 else 1
  intro valid
  have gs : ∀ c ∈ rule7.conditions ++ [],c.Holds .real env := by norm_num [rule7,env,Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (1:ℝ),Defined .real (Function.update env "x" v) rule7.body := by
    filter_upwards with v
    norm_num [rule7,env,Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have bad := r4101c7_frequency_necessary [] valid env gs 1 src
  simp [env] at bad

/-- Evaluated Rubi integer test binding parameter m. -/
theorem r4101c8_m_binder (env : String → ℝ) (guards : ∀ g ∈ rule8.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show rule8.conditions[2]! ∈ rule8.conditions by simp [rule8])
  norm_num [rule8, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩

/-- Every condition-only repair must exclude a zero frequency at an admissible input. -/
theorem r4101c8_frequency_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (rule8.conditions ++ extra) rule8.body rule8.result rule8.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ rule8.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) rule8.body) :
    env "f" ≠ 0 := by
  obtain ⟨Φ,h⟩ := Toolkit.lp44ElementaryWitnesses_one_defined rule8.body rule8.result rule8.integrals[0]!.2 _ valid env gs t source
  norm_num [rule8, Defined, eval, Interp.real,recEnv] at h
  tauto

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule8_counterexample_real : ¬ rule8.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "m" then 2 else if s = "n" then 1 else 1
  intro valid
  have gs : ∀ c ∈ rule8.conditions ++ [],c.Holds .real env := by norm_num [rule8,env,Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (1:ℝ),Defined .real (Function.update env "x" v) rule8.body := by
    filter_upwards with v
    norm_num [rule8,env,Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have bad := r4101c8_frequency_necessary [] valid env gs 1 src
  simp [env] at bad

/-- Evaluated Rubi integer test binding parameter m. -/
theorem r4101c9_m_binder (env : String → ℝ) (guards : ∀ g ∈ rule9.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show rule9.conditions[1]! ∈ rule9.conditions by simp [rule9])
  norm_num [rule9, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩

/-- Every condition-only repair must exclude a zero frequency at an admissible input. -/
theorem r4101c9_frequency_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (rule9.conditions ++ extra) rule9.body rule9.result rule9.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ rule9.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) rule9.body) :
    env "f" ≠ 0 := by
  obtain ⟨Φ,h⟩ := Toolkit.lp44ElementaryWitnesses_one_defined rule9.body rule9.result rule9.integrals[0]!.2 _ valid env gs t source
  norm_num [rule9, Defined, eval, Interp.real,recEnv] at h
  tauto

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule9_counterexample_real : ¬ rule9.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "m" then -2 else if s = "n" then 1 else 1
  intro valid
  have gs : ∀ c ∈ rule9.conditions ++ [],c.Holds .real env := by norm_num [rule9,env,Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (1:ℝ),Defined .real (Function.update env "x" v) rule9.body := by
    filter_upwards with v
    norm_num [rule9,env,Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have bad := r4101c9_frequency_necessary [] valid env gs 1 src
  simp [env] at bad

/-- Evaluated Rubi integer test binding parameter m. -/
theorem r4101c10_m_binder (env : String → ℝ) (guards : ∀ g ∈ rule10.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show rule10.conditions[1]! ∈ rule10.conditions by simp [rule10])
  norm_num [rule10, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩

/-- Every condition-only repair must exclude a zero frequency at an admissible input. -/
theorem r4101c10_frequency_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (rule10.conditions ++ extra) rule10.body rule10.result rule10.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ rule10.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) rule10.body) :
    env "f" ≠ 0 := by
  obtain ⟨Φ,h⟩ := Toolkit.lp44ElementaryWitnesses_one_defined rule10.body rule10.result rule10.integrals[0]!.2 _ valid env gs t source
  norm_num [rule10, Defined, eval, Interp.real,recEnv] at h
  tauto

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule10_counterexample_real : ¬ rule10.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "m" then -2 else if s = "n" then 1 else 1
  intro valid
  have gs : ∀ c ∈ rule10.conditions ++ [],c.Holds .real env := by norm_num [rule10,env,Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (1:ℝ),Defined .real (Function.update env "x" v) rule10.body := by
    filter_upwards with v
    norm_num [rule10,env,Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have bad := r4101c10_frequency_necessary [] valid env gs 1 src
  simp [env] at bad

/-- Evaluated Rubi integer test binding parameter n. -/
theorem r4111c3_n_binder (env : String → ℝ) (guards : ∀ g ∈ S4_1_1_1.rule3.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show S4_1_1_1.rule3.conditions[1]! ∈ S4_1_1_1.rule3.conditions by simp [S4_1_1_1.rule3])
  norm_num [S4_1_1_1.rule3, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩

/-- Evaluated Rubi integer test binding parameter n. -/
theorem r4111c4_n_binder (env : String → ℝ) (guards : ∀ g ∈ S4_1_1_1.rule4.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show S4_1_1_1.rule4.conditions[1]! ∈ S4_1_1_1.rule4.conditions by simp [S4_1_1_1.rule4])
  norm_num [S4_1_1_1.rule4, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩

/-- Evaluated Rubi integer test binding parameter n. -/
theorem r4111c10_n_binder (env : String → ℝ) (guards : ∀ g ∈ S4_1_1_1.rule10.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show S4_1_1_1.rule10.conditions[2]! ∈ S4_1_1_1.rule10.conditions by simp [S4_1_1_1.rule10])
  norm_num [S4_1_1_1.rule10, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩

/-- Evaluated Rubi integer test binding parameter n. -/
theorem r4111c19_n_binder (env : String → ℝ) (guards : ∀ g ∈ S4_1_1_1.rule19.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show S4_1_1_1.rule19.conditions[2]! ∈ S4_1_1_1.rule19.conditions by simp [S4_1_1_1.rule19])
  norm_num [S4_1_1_1.rule19, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩

/-- Evaluated Rubi integer test binding parameter n. -/
theorem r4111c26_n_binder (env : String → ℝ) (guards : ∀ g ∈ S4_1_1_1.rule26.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show S4_1_1_1.rule26.conditions[2]! ∈ S4_1_1_1.rule26.conditions by simp [S4_1_1_1.rule26])
  norm_num [S4_1_1_1.rule26, Cond.Holds, Defined, eval, Interp.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq _ _).1 hk
  exact ⟨k,by linarith⟩

/-- Deleting the scale guard leaves an admitted input even with nonzero frequency. -/
theorem r4101c7_drop_scale : ¬ AntiderivRecHolds .real "x"
    (rule7.conditions ++ [.ne (.var "f") (.int 0)]) rule7.body rule7.result rule7.integrals := by
  let env : String → ℝ := fun s => if s="e" then Real.pi/4 else if s="f" then 1 else if s="m" then 2 else if s="b" ∨ s="n" then 0 else 1
  intro valid
  have gs : ∀ c ∈ rule7.conditions ++ [.ne (.var "f") (.int 0)], c.Holds .real env := by norm_num [rule7,env,Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) rule7.body := by
    filter_upwards with v
    norm_num [rule7,env,Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have bad := Toolkit.r4101c7_scale_necessary _ valid env gs 0 src
  simp [env] at bad

/-- Deleting the scale guard leaves an admitted input even with nonzero frequency. -/
theorem r4101c8_drop_scale : ¬ AntiderivRecHolds .real "x"
    (rule8.conditions ++ [.ne (.var "f") (.int 0)]) rule8.body rule8.result rule8.integrals := by
  let env : String → ℝ := fun s => if s="e" then Real.pi/4 else if s="f" then 1 else if s="m" then 2 else if s="b" ∨ s="n" then 0 else 1
  intro valid
  have gs : ∀ c ∈ rule8.conditions ++ [.ne (.var "f") (.int 0)], c.Holds .real env := by norm_num [rule8,env,Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) rule8.body := by
    filter_upwards with v
    norm_num [rule8,env,Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have bad := Toolkit.r4101c8_scale_necessary _ valid env gs 0 src
  simp [env] at bad

/-- Deleting the scale guard leaves an admitted input even with nonzero frequency. -/
theorem r4101c9_drop_scale : ¬ AntiderivRecHolds .real "x"
    (rule9.conditions ++ [.ne (.var "f") (.int 0)]) rule9.body rule9.result rule9.integrals := by
  let env : String → ℝ := fun s => if s="e" then Real.pi/4 else if s="f" then 1 else if s="m" then -2 else if s="b" ∨ s="n" then 0 else 1
  intro valid
  have gs : ∀ c ∈ rule9.conditions ++ [.ne (.var "f") (.int 0)], c.Holds .real env := by norm_num [rule9,env,Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) rule9.body := by
    have h : ContinuousAt (fun v:ℝ => Real.sin (Real.pi/4+v)) 0 := by fun_prop
    have ne : Real.sin (Real.pi/4+0) ≠ 0 := by norm_num [Real.sin_pi_div_four]
    filter_upwards [h.eventually_ne ne] with v hv
    simpa [rule9,env,Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_four, Real.cos_pi_div_four] using hv
  have bad := Toolkit.r4101c9_scale_necessary _ valid env gs 0 src
  simp [env] at bad

/-- Deleting the scale guard leaves an admitted input even with nonzero frequency. -/
theorem r4101c10_drop_scale : ¬ AntiderivRecHolds .real "x"
    (rule10.conditions ++ [.ne (.var "f") (.int 0)]) rule10.body rule10.result rule10.integrals := by
  let env : String → ℝ := fun s => if s="e" then Real.pi/4 else if s="f" then 1 else if s="m" then -2 else if s="b" ∨ s="n" then 0 else 1
  intro valid
  have gs : ∀ c ∈ rule10.conditions ++ [.ne (.var "f") (.int 0)], c.Holds .real env := by norm_num [rule10,env,Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) rule10.body := by
    have h : ContinuousAt (fun v:ℝ => Real.cos (Real.pi/4+v)) 0 := by fun_prop
    have ne : Real.cos (Real.pi/4+0) ≠ 0 := by norm_num [Real.cos_pi_div_four]
    filter_upwards [h.eventually_ne ne] with v hv
    simpa [rule10,env,Cond.Holds, Defined, eval, Interp.real, Real.sin_pi_div_four, Real.cos_pi_div_four] using hv
  have bad := Toolkit.r4101c10_scale_necessary _ valid env gs 0 src
  simp [env] at bad

end

section
attribute [local simp] _root_.OSR.Toolkit.lp47ElementaryRepairs_intZ _root_.OSR.Toolkit.lp47ElementaryRepairs_intTh _root_.OSR.Toolkit.lp47ElementaryRepairs_intT _root_.OSR.Toolkit.lp47ElementaryRepairs_intS _root_.OSR.Toolkit.lp47ElementaryRepairs_intO _root_.OSR.Toolkit.lp47ElementaryRepairs_intM6 _root_.OSR.Toolkit.lp47ElementaryRepairs_intM4 _root_.OSR.Toolkit.lp47ElementaryRepairs_intM3 _root_.OSR.Toolkit.lp47ElementaryRepairs_intM2 _root_.OSR.Toolkit.lp47ElementaryRepairs_intM1 _root_.OSR.Toolkit.lp47ElementaryRepairs_intF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

def rule5_nondegenerate : CRule := { rule5 with
  id := rule5.id ++ "_nondegenerate"
  conditions := rule5.conditions ++ [(.ne (.var "f") (.int 0))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.lp47ElementaryProducts_intZ _root_.OSR.Toolkit.lp47ElementaryProducts_intTh _root_.OSR.Toolkit.lp47ElementaryProducts_intT _root_.OSR.Toolkit.lp47ElementaryProducts_intS _root_.OSR.Toolkit.lp47ElementaryProducts_intO _root_.OSR.Toolkit.lp47ElementaryProducts_intM6 _root_.OSR.Toolkit.lp47ElementaryProducts_intM4 _root_.OSR.Toolkit.lp47ElementaryProducts_intM3 _root_.OSR.Toolkit.lp47ElementaryProducts_intM2 _root_.OSR.Toolkit.lp47ElementaryProducts_intM1 _root_.OSR.Toolkit.lp47ElementaryProducts_intF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule5_nondegenerate_real : rule5_nondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rule5_nondegenerate,rule5,Defined,eval,Interp.real,recEnv,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rule5_nondegenerate,rule5,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bm := gs _ (show rule5.conditions[0]! ∈ rule5_nondegenerate.conditions by simp [rule5,rule5_nondegenerate])
  norm_num [rule5,Cond.Holds,Defined,eval,Interp.real,em] at bm
  have hm2 : 1 < m := by exact_mod_cast bm
  have bn := gs _ (show rule5.conditions[1]! ∈ rule5_nondegenerate.conditions by simp [rule5,rule5_nondegenerate])
  norm_num [rule5,Cond.Holds,Defined,eval,Interp.real,en] at bn
  have hn2 : n < -1 := by exact_mod_cast bn
  have hf := gs _ (show .ne (.var "f") (.int 0) ∈ rule5_nondegenerate.conditions by simp [rule5,rule5_nondegenerate])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have q0 : intValue? (env "m"+(-2:ℝ))=some (m+(-2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have q1 : intValue? (env "m"+(-1:ℝ))=some (m+(-1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have q2 : intValue? (env "n"+(1:ℝ))=some (n+(1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have q3 : intValue? (env "n"+(2:ℝ))=some (n+(2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have point (v:ℝ) (hv : Defined .real (Function.update env "x" v) rule5.body) : (env "b"*Real.cos (env "e"+env "f"*v)) ≠ 0 := by
    norm_num [rule5_nondegenerate,rule5,Defined,eval,Interp.real,recEnv,hm,hn,q0,q1,q2,q3] at hv
    exact mul_ne_zero (by grind) (by grind)
  have pair := point t source.self_of_nhds
  have hb := left_ne_zero_of_mul pair
  have nexp : env "n"+1 ≠ 0 := by rw [en]; exact_mod_cast (show n+1≠0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule5,rule5_nondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have av := point v hv
    norm_num [rule5_nondegenerate,rule5,Defined,eval,Interp.real,recEnv,hm,hn,q0,q1,q2,q3] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have av := point v hv
    norm_num [rule5_nondegenerate,rule5,Defined,eval,Interp.real,recEnv,hm,hn,q0,q1,q2,q3] at hv ⊢
    grind
  · have slope := slopes _ (show rule5.integrals[0]! ∈ rule5_nondegenerate.integrals by simp [rule5,rule5_nondegenerate])
    norm_num [rule5_nondegenerate,rule5,Defined,eval,Interp.real,recEnv,hm,hn,q0,q1,q2,q3,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have up0 := OSR.Lp41ShiftedPower.next_deriv (phase.sin.const_mul (env "a")) (m+(-2)) (fun h => False.elim (by omega))
    rw [show m+(-2)+1=m+(-1) by omega] at up0
    have vp := OSR.Lp41ShiftedPower.next_deriv (phase.cos.const_mul (env "b")) n (fun _ => pair)
    have ans := (((up0.const_mul (-(env "a"))).mul vp).mul_const ((env "b"*env "f"*(env "n"+1))⁻¹))
    have D := ans.add (slope.const_mul ((env "a")^2*(env "m"+(-1))*((env "b")^2*(env "n"+1))⁻¹))
    convert D using 1
    · funext y
      dsimp [Function.comp]
      ring
    · have m1 := OSR.Lp41ShiftedPower.next (env "a"*Real.sin (env "e"+env "f"*t)) (m+(-2)) (fun h => False.elim (by omega))
      have m2 := OSR.Lp41ShiftedPower.next (env "a"*Real.sin (env "e"+env "f"*t)) (m+(-1)) (fun h => False.elim (by omega))
      have n1 := OSR.Lp41ShiftedPower.next (env "b"*Real.cos (env "e"+env "f"*t)) n (fun _ => pair)
      have n2 := OSR.Lp41ShiftedPower.next (env "b"*Real.cos (env "e"+env "f"*t)) (n+1) (fun _ => pair)
      rw [show m+(-2)+1=m+(-1) by omega] at m1
      rw [show m+(-1)+1=m by omega] at m2
      rw [show n+1+1=n+2 by omega] at n2
      simp only [m2,m1,n2,n1]
      push_cast
      rw [←em,←en]
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      field_simp
      ring_nf at *

end

section
attribute [local simp] _root_.OSR.Toolkit.lp47ElementaryRepairs_intZ _root_.OSR.Toolkit.lp47ElementaryRepairs_intTh _root_.OSR.Toolkit.lp47ElementaryRepairs_intT _root_.OSR.Toolkit.lp47ElementaryRepairs_intS _root_.OSR.Toolkit.lp47ElementaryRepairs_intO _root_.OSR.Toolkit.lp47ElementaryRepairs_intM6 _root_.OSR.Toolkit.lp47ElementaryRepairs_intM4 _root_.OSR.Toolkit.lp47ElementaryRepairs_intM3 _root_.OSR.Toolkit.lp47ElementaryRepairs_intM2 _root_.OSR.Toolkit.lp47ElementaryRepairs_intM1 _root_.OSR.Toolkit.lp47ElementaryRepairs_intF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

def rule6_nondegenerate : CRule := { rule6 with
  id := rule6.id ++ "_nondegenerate"
  conditions := rule6.conditions ++ [(.ne (.var "f") (.int 0))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.lp47ElementaryProducts_intZ _root_.OSR.Toolkit.lp47ElementaryProducts_intTh _root_.OSR.Toolkit.lp47ElementaryProducts_intT _root_.OSR.Toolkit.lp47ElementaryProducts_intS _root_.OSR.Toolkit.lp47ElementaryProducts_intO _root_.OSR.Toolkit.lp47ElementaryProducts_intM6 _root_.OSR.Toolkit.lp47ElementaryProducts_intM4 _root_.OSR.Toolkit.lp47ElementaryProducts_intM3 _root_.OSR.Toolkit.lp47ElementaryProducts_intM2 _root_.OSR.Toolkit.lp47ElementaryProducts_intM1 _root_.OSR.Toolkit.lp47ElementaryProducts_intF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule6_nondegenerate_real : rule6_nondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rule6_nondegenerate,rule6,Defined,eval,Interp.real,recEnv,hm] at hs
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rule6_nondegenerate,rule6,Defined,eval,Interp.real,recEnv,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have bm := gs _ (show rule6.conditions[0]! ∈ rule6_nondegenerate.conditions by simp [rule6,rule6_nondegenerate])
  norm_num [rule6,Cond.Holds,Defined,eval,Interp.real,em] at bm
  have hm2 : 1 < m := by exact_mod_cast bm
  have bn := gs _ (show rule6.conditions[1]! ∈ rule6_nondegenerate.conditions by simp [rule6,rule6_nondegenerate])
  norm_num [rule6,Cond.Holds,Defined,eval,Interp.real,en] at bn
  have hn2 : n < -1 := by exact_mod_cast bn
  have hf := gs _ (show .ne (.var "f") (.int 0) ∈ rule6_nondegenerate.conditions by simp [rule6,rule6_nondegenerate])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have q0 : intValue? (env "m"+(-2:ℝ))=some (m+(-2)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have q1 : intValue? (env "m"+(-1:ℝ))=some (m+(-1)) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
  have q2 : intValue? (env "n"+(1:ℝ))=some (n+(1)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have q3 : intValue? (env "n"+(2:ℝ))=some (n+(2)) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have point (v:ℝ) (hv : Defined .real (Function.update env "x" v) rule6.body) : (env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by
    norm_num [rule6_nondegenerate,rule6,Defined,eval,Interp.real,recEnv,hm,hn,q0,q1,q2,q3] at hv
    exact mul_ne_zero (by grind) (by grind)
  have pair := point t source.self_of_nhds
  have hb := left_ne_zero_of_mul pair
  have nexp : env "n"+1 ≠ 0 := by rw [en]; exact_mod_cast (show n+1≠0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule6,rule6_nondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have av := point v hv
    norm_num [rule6_nondegenerate,rule6,Defined,eval,Interp.real,recEnv,hm,hn,q0,q1,q2,q3] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have av := point v hv
    norm_num [rule6_nondegenerate,rule6,Defined,eval,Interp.real,recEnv,hm,hn,q0,q1,q2,q3] at hv ⊢
    grind
  · have slope := slopes _ (show rule6.integrals[0]! ∈ rule6_nondegenerate.integrals by simp [rule6,rule6_nondegenerate])
    norm_num [rule6_nondegenerate,rule6,Defined,eval,Interp.real,recEnv,hm,hn,q0,q1,q2,q3,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have up0 := OSR.Lp41ShiftedPower.next_deriv (phase.cos.const_mul (env "a")) (m+(-2)) (fun h => False.elim (by omega))
    rw [show m+(-2)+1=m+(-1) by omega] at up0
    have vp := OSR.Lp41ShiftedPower.next_deriv (phase.sin.const_mul (env "b")) n (fun _ => pair)
    have ans := (((up0.const_mul ((env "a"))).mul vp).mul_const ((env "b"*env "f"*(env "n"+1))⁻¹))
    have D := ans.add (slope.const_mul ((env "a")^2*(env "m"+(-1))*((env "b")^2*(env "n"+1))⁻¹))
    convert D using 1
    · have m1 := OSR.Lp41ShiftedPower.next (env "a"*Real.cos (env "e"+env "f"*t)) (m+(-2)) (fun h => False.elim (by omega))
      have m2 := OSR.Lp41ShiftedPower.next (env "a"*Real.cos (env "e"+env "f"*t)) (m+(-1)) (fun h => False.elim (by omega))
      have n1 := OSR.Lp41ShiftedPower.next (env "b"*Real.sin (env "e"+env "f"*t)) n (fun _ => pair)
      have n2 := OSR.Lp41ShiftedPower.next (env "b"*Real.sin (env "e"+env "f"*t)) (n+1) (fun _ => pair)
      rw [show m+(-2)+1=m+(-1) by omega] at m1
      rw [show m+(-1)+1=m by omega] at m2
      rw [show n+1+1=n+2 by omega] at n2
      simp only [m2,m1,n2,n1]
      push_cast
      rw [←em,←en]
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      field_simp
      ring_nf at *

end

section
attribute [local simp] _root_.OSR.Toolkit.lp47ElementaryWitnesses_intZ _root_.OSR.Toolkit.lp47ElementaryWitnesses_intTh _root_.OSR.Toolkit.lp47ElementaryWitnesses_intT _root_.OSR.Toolkit.lp47ElementaryWitnesses_intS _root_.OSR.Toolkit.lp47ElementaryWitnesses_intO _root_.OSR.Toolkit.lp47ElementaryWitnesses_intM6 _root_.OSR.Toolkit.lp47ElementaryWitnesses_intM4 _root_.OSR.Toolkit.lp47ElementaryWitnesses_intM3 _root_.OSR.Toolkit.lp47ElementaryWitnesses_intM2 _root_.OSR.Toolkit.lp47ElementaryWitnesses_intM1 _root_.OSR.Toolkit.lp47ElementaryWitnesses_intF _root_.OSR.Toolkit.lp47ElementaryWitnesses_cintZ _root_.OSR.Toolkit.lp47ElementaryWitnesses_cintTh _root_.OSR.Toolkit.lp47ElementaryWitnesses_cintT _root_.OSR.Toolkit.lp47ElementaryWitnesses_cintS _root_.OSR.Toolkit.lp47ElementaryWitnesses_cintO _root_.OSR.Toolkit.lp47ElementaryWitnesses_cintM6 _root_.OSR.Toolkit.lp47ElementaryWitnesses_cintM4 _root_.OSR.Toolkit.lp47ElementaryWitnesses_cintM3 _root_.OSR.Toolkit.lp47ElementaryWitnesses_cintM2 _root_.OSR.Toolkit.lp47ElementaryWitnesses_cintM1 _root_.OSR.Toolkit.lp47ElementaryWitnesses_cintF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem one_defined (F G H : Expr) (cs : List Cond)
    (valid : AntiderivRecHolds Interp.real "x" cs F G [("I1",H)])
    (env : String → ℝ) (gs : ∀ c ∈ cs, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) F) :
    ∃ Φ, Defined .real (recEnv env ["I1"] Φ "x" t) G := by
  let k := eval .real (Function.update env "x" t) H
  refine ⟨fun _ v => k*v, ((valid env gs t source).2 _ ?_).1.self_of_nhds⟩
  intro i hi
  simp only [List.mem_singleton] at hi
  subst i
  simpa [k] using (hasDerivAt_id' t).const_mul k

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule5_counterexample_real : ¬ rule5.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "m" then 2 else if s = "n" then -2 else 1
  intro valid
  have gs : ∀ c ∈ rule5.conditions,c.Holds .real env := by norm_num [rule5,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) rule5.body := by
    filter_upwards with y
    norm_num [rule5,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  let H := rule5.integrals[0]!.2
  let k := eval .real (Function.update env "x" 0) H
  have slope : ∀ i ∈ rule5.integrals,HasDerivAt (fun v:ℝ => k*v) (eval .real (Function.update env "x" 0) i.2) 0 := by
    intro i hi
    simp only [rule5,List.mem_singleton] at hi
    subst i
    simpa [k,H,rule5] using (hasDerivAt_id' 0).const_mul k
  have bad := ((valid env gs 0 src).2 (fun _ x => k*x) slope).1.self_of_nhds
  norm_num [rule5,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,Real.sin_pi_div_four,Real.cos_pi_div_four,recEnv] at bad

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule6_counterexample_real : ¬ rule6.Holds .real := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "m" then 2 else if s = "n" then -2 else 1
  intro valid
  have gs : ∀ c ∈ rule6.conditions,c.Holds .real env := by norm_num [rule6,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) rule6.body := by
    filter_upwards with y
    norm_num [rule6,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  let H := rule6.integrals[0]!.2
  let k := eval .real (Function.update env "x" 0) H
  have slope : ∀ i ∈ rule6.integrals,HasDerivAt (fun v:ℝ => k*v) (eval .real (Function.update env "x" 0) i.2) 0 := by
    intro i hi
    simp only [rule6,List.mem_singleton] at hi
    subst i
    simpa [k,H,rule6] using (hasDerivAt_id' 0).const_mul k
  have bad := ((valid env gs 0 src).2 (fun _ x => k*x) slope).1.self_of_nhds
  norm_num [rule6,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Fn.csc,Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,Real.sin_pi_div_four,Real.cos_pi_div_four,recEnv] at bad

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the antiderivative is undefined there (Lean theorem OSR.Lp60Cx20.rubi4101r14_counterexample_complex). -/
theorem rule20_counterexample_complex : ¬ rule20.Holds .complex := by
  show ¬ AntiderivHoldsUnder Interp.complex "x" rule20.conditions rule20.body rule20.result
  have ivm12 : intValue? (-12 : ℂ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℂ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℂ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℂ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℂ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℂ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℂ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℂ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℂ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℂ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℂ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℂ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℂ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℂ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℂ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℂ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℂ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℂ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℂ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℂ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℂ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℂ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivHoldsUnder (fun s => if s = "n" then (2 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "n" then (2 : ℂ) else 0) (1 : ℂ) rule20.body (by simp [rule20, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S4.lp60Cx20_cx_sqrt_eq_zero, S4.lp60Cx20_cx_sqrt_one, S4.lp60Cx20_cx_sqrt_2, S4.lp60Cx20_cx_sqrt_inv_2, S4.lp60Cx20_cx_sqrt_3, S4.lp60Cx20_cx_sqrt_inv_3, S4.lp60Cx20_cx_sqrt_4, S4.lp60Cx20_cx_sqrt_inv_4, S4.lp60Cx20_cx_sqrt_5, S4.lp60Cx20_cx_sqrt_inv_5, S4.lp60Cx20_cx_sqrt_6, S4.lp60Cx20_cx_sqrt_inv_6, S4.lp60Cx20_cx_sqrt_7, S4.lp60Cx20_cx_sqrt_inv_7, S4.lp60Cx20_cx_sqrt_8, S4.lp60Cx20_cx_sqrt_inv_8, S4.lp60Cx20_cx_sqrt_9, S4.lp60Cx20_cx_sqrt_inv_9, S4.lp60Cx20_cx_sqrt_10, S4.lp60Cx20_cx_sqrt_inv_10, S4.lp60Cx20_cx_sqrt_11, S4.lp60Cx20_cx_sqrt_inv_11, S4.lp60Cx20_cx_sqrt_12, S4.lp60Cx20_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S4.lp60Cx20_cx_sqrt_eq_zero, S4.lp60Cx20_cx_sqrt_one, cx_sin_one, cx_cos_one, S4.lp60Cx20_cx_sqrt_2, S4.lp60Cx20_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S4.lp60Cx20_cx_sqrt_3, S4.lp60Cx20_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S4.lp60Cx20_cx_sqrt_4, S4.lp60Cx20_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S4.lp60Cx20_cx_sqrt_5, S4.lp60Cx20_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S4.lp60Cx20_cx_sqrt_6, S4.lp60Cx20_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S4.lp60Cx20_cx_sqrt_7, S4.lp60Cx20_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S4.lp60Cx20_cx_sqrt_8, S4.lp60Cx20_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S4.lp60Cx20_cx_sqrt_9, S4.lp60Cx20_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S4.lp60Cx20_cx_sqrt_10, S4.lp60Cx20_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S4.lp60Cx20_cx_sqrt_11, S4.lp60Cx20_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S4.lp60Cx20_cx_sqrt_12, S4.lp60Cx20_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [rule20, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S4.lp60Cx20_cx_sqrt_eq_zero, S4.lp60Cx20_cx_sqrt_one, S4.lp60Cx20_cx_sqrt_2, S4.lp60Cx20_cx_sqrt_inv_2, S4.lp60Cx20_cx_sqrt_3, S4.lp60Cx20_cx_sqrt_inv_3, S4.lp60Cx20_cx_sqrt_4, S4.lp60Cx20_cx_sqrt_inv_4, S4.lp60Cx20_cx_sqrt_5, S4.lp60Cx20_cx_sqrt_inv_5, S4.lp60Cx20_cx_sqrt_6, S4.lp60Cx20_cx_sqrt_inv_6, S4.lp60Cx20_cx_sqrt_7, S4.lp60Cx20_cx_sqrt_inv_7, S4.lp60Cx20_cx_sqrt_8, S4.lp60Cx20_cx_sqrt_inv_8, S4.lp60Cx20_cx_sqrt_9, S4.lp60Cx20_cx_sqrt_inv_9, S4.lp60Cx20_cx_sqrt_10, S4.lp60Cx20_cx_sqrt_inv_10, S4.lp60Cx20_cx_sqrt_11, S4.lp60Cx20_cx_sqrt_inv_11, S4.lp60Cx20_cx_sqrt_12, S4.lp60Cx20_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S4.lp60Cx20_cx_sqrt_eq_zero, S4.lp60Cx20_cx_sqrt_one, cx_sin_one, cx_cos_one, S4.lp60Cx20_cx_sqrt_2, S4.lp60Cx20_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S4.lp60Cx20_cx_sqrt_3, S4.lp60Cx20_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S4.lp60Cx20_cx_sqrt_4, S4.lp60Cx20_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S4.lp60Cx20_cx_sqrt_5, S4.lp60Cx20_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S4.lp60Cx20_cx_sqrt_6, S4.lp60Cx20_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S4.lp60Cx20_cx_sqrt_7, S4.lp60Cx20_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S4.lp60Cx20_cx_sqrt_8, S4.lp60Cx20_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S4.lp60Cx20_cx_sqrt_9, S4.lp60Cx20_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S4.lp60Cx20_cx_sqrt_10, S4.lp60Cx20_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S4.lp60Cx20_cx_sqrt_11, S4.lp60Cx20_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S4.lp60Cx20_cx_sqrt_12, S4.lp60Cx20_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done)))) ?_
  · simp [rule20, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S4.lp60Cx20_cx_sqrt_eq_zero, S4.lp60Cx20_cx_sqrt_one, S4.lp60Cx20_cx_sqrt_2, S4.lp60Cx20_cx_sqrt_inv_2, S4.lp60Cx20_cx_sqrt_3, S4.lp60Cx20_cx_sqrt_inv_3, S4.lp60Cx20_cx_sqrt_4, S4.lp60Cx20_cx_sqrt_inv_4, S4.lp60Cx20_cx_sqrt_5, S4.lp60Cx20_cx_sqrt_inv_5, S4.lp60Cx20_cx_sqrt_6, S4.lp60Cx20_cx_sqrt_inv_6, S4.lp60Cx20_cx_sqrt_7, S4.lp60Cx20_cx_sqrt_inv_7, S4.lp60Cx20_cx_sqrt_8, S4.lp60Cx20_cx_sqrt_inv_8, S4.lp60Cx20_cx_sqrt_9, S4.lp60Cx20_cx_sqrt_inv_9, S4.lp60Cx20_cx_sqrt_10, S4.lp60Cx20_cx_sqrt_inv_10, S4.lp60Cx20_cx_sqrt_11, S4.lp60Cx20_cx_sqrt_inv_11, S4.lp60Cx20_cx_sqrt_12, S4.lp60Cx20_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S4.lp60Cx20_cx_sqrt_eq_zero, S4.lp60Cx20_cx_sqrt_one, cx_sin_one, cx_cos_one, S4.lp60Cx20_cx_sqrt_2, S4.lp60Cx20_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S4.lp60Cx20_cx_sqrt_3, S4.lp60Cx20_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S4.lp60Cx20_cx_sqrt_4, S4.lp60Cx20_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S4.lp60Cx20_cx_sqrt_5, S4.lp60Cx20_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S4.lp60Cx20_cx_sqrt_6, S4.lp60Cx20_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S4.lp60Cx20_cx_sqrt_7, S4.lp60Cx20_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S4.lp60Cx20_cx_sqrt_8, S4.lp60Cx20_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S4.lp60Cx20_cx_sqrt_9, S4.lp60Cx20_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S4.lp60Cx20_cx_sqrt_10, S4.lp60Cx20_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S4.lp60Cx20_cx_sqrt_11, S4.lp60Cx20_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S4.lp60Cx20_cx_sqrt_12, S4.lp60Cx20_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · intro h
    simp [rule20, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S4.lp60Cx20_cx_sqrt_eq_zero, S4.lp60Cx20_cx_sqrt_one, S4.lp60Cx20_cx_sqrt_2, S4.lp60Cx20_cx_sqrt_inv_2, S4.lp60Cx20_cx_sqrt_3, S4.lp60Cx20_cx_sqrt_inv_3, S4.lp60Cx20_cx_sqrt_4, S4.lp60Cx20_cx_sqrt_inv_4, S4.lp60Cx20_cx_sqrt_5, S4.lp60Cx20_cx_sqrt_inv_5, S4.lp60Cx20_cx_sqrt_6, S4.lp60Cx20_cx_sqrt_inv_6, S4.lp60Cx20_cx_sqrt_7, S4.lp60Cx20_cx_sqrt_inv_7, S4.lp60Cx20_cx_sqrt_8, S4.lp60Cx20_cx_sqrt_inv_8, S4.lp60Cx20_cx_sqrt_9, S4.lp60Cx20_cx_sqrt_inv_9, S4.lp60Cx20_cx_sqrt_10, S4.lp60Cx20_cx_sqrt_inv_10, S4.lp60Cx20_cx_sqrt_11, S4.lp60Cx20_cx_sqrt_inv_11, S4.lp60Cx20_cx_sqrt_12, S4.lp60Cx20_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S4.lp60Cx20_cx_sqrt_eq_zero, S4.lp60Cx20_cx_sqrt_one, cx_sin_one, cx_cos_one, S4.lp60Cx20_cx_sqrt_2, S4.lp60Cx20_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S4.lp60Cx20_cx_sqrt_3, S4.lp60Cx20_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S4.lp60Cx20_cx_sqrt_4, S4.lp60Cx20_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S4.lp60Cx20_cx_sqrt_5, S4.lp60Cx20_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S4.lp60Cx20_cx_sqrt_6, S4.lp60Cx20_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S4.lp60Cx20_cx_sqrt_7, S4.lp60Cx20_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S4.lp60Cx20_cx_sqrt_8, S4.lp60Cx20_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S4.lp60Cx20_cx_sqrt_9, S4.lp60Cx20_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S4.lp60Cx20_cx_sqrt_10, S4.lp60Cx20_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S4.lp60Cx20_cx_sqrt_11, S4.lp60Cx20_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S4.lp60Cx20_cx_sqrt_12, S4.lp60Cx20_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
attribute [local simp] _root_.OSR.Toolkit.realSourcesB_intAtP9 _root_.OSR.Toolkit.realSourcesB_intAtP8 _root_.OSR.Toolkit.realSourcesB_intAtP7 _root_.OSR.Toolkit.realSourcesB_intAtP6 _root_.OSR.Toolkit.realSourcesB_intAtP5 _root_.OSR.Toolkit.realSourcesB_intAtP4 _root_.OSR.Toolkit.realSourcesB_intAtP3 _root_.OSR.Toolkit.realSourcesB_intAtP2 _root_.OSR.Toolkit.realSourcesB_intAtP1 _root_.OSR.Toolkit.realSourcesB_intAtP0 _root_.OSR.Toolkit.realSourcesB_intAtN8 _root_.OSR.Toolkit.realSourcesB_intAtN7 _root_.OSR.Toolkit.realSourcesB_intAtN6 _root_.OSR.Toolkit.realSourcesB_intAtN5 _root_.OSR.Toolkit.realSourcesB_intAtN4 _root_.OSR.Toolkit.realSourcesB_intAtN3 _root_.OSR.Toolkit.realSourcesB_intAtN2 _root_.OSR.Toolkit.realSourcesB_intAtN1
open OSR OSR.Calculus Filter Topology
local macro "source_norm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident, $e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.real, recEnv, substEnv,
    substAt, List.lookup, _root_.OSR.Fn.sec, _root_.OSR.Fn.csc, _root_.OSR.Fn.coth, _root_.OSR.Fn.csch, _root_.OSR.Fn.sech, Real.sin_pi_div_six,
    Real.cos_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.sin_two_mul,
    Real.sqrt_pos, Real.tan_eq_sin_div_cos] )
local macro "on_source" r:ident e:ident : tactic =>
  `(tactic| (source_norm $r:ident $e:ident <;> (repeat' constructor) <;> first | positivity | linarith | nlinarith))

noncomputable def env_rubi_4_1_0_1_r11 (s : String) : ℝ := if s = "a" then -1 else if s = "b" then 1 else if s = "e" then -(Real.pi / 6) else 0

/-- counterexample: over ℝ, at x=1 with a=-1, b=1, e=-pi/6, f=0, other parameters 0. The source conditions hold and the integrand is defined near x=1. The result is undefined (Lean theorem OSR.SourceChecks.rubi_4_1_0_1_r11_refuted_real). -/
theorem rule12_source_counterexample_real : ¬ rule12_source.Holds .real := by
  apply Toolkit.badRec rule12_source rfl env_rubi_4_1_0_1_r11 1
  · intro i hi
    simp only [rule12_source, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · source_norm rule12_source env_rubi_4_1_0_1_r11
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source rule12_source env_rubi_4_1_0_1_r11
  · intro Φ
    source_norm rule12_source env_rubi_4_1_0_1_r11

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_0_1_r1 with non-degeneracy conditions (numerically checked) -/
def rule2_nondegenerate : CRule where
  id := "integration.rubi_4_1_0_1_r1_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:1"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a", "b", "e", "f", "m", "n"]
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 12862
  description := "RUBI 4.1.0.1 #1"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:1" "4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m#1"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at n = 2 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi4101r14_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule20_counterexample_real : ¬ rule20.Holds .real := by
  show ¬ AntiderivHoldsUnder Interp.real "x" rule20.conditions rule20.body rule20.result
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivHoldsUnder (fun s => if s = "n" then (2 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule20, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule20, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num)) ?_
  · simp [rule20, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · intro h
    simp [rule20, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at b = -1/2, n = -2 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi4101r1_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule2_counterexample_real : ¬ rule2.Holds .real := by
  show ¬ AntiderivHoldsUnder Interp.real "x" rule2.conditions rule2.body rule2.result
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivHoldsUnder (fun s => if s = "b" then ((-1 : ℝ) / 2) else if s = "n" then (-2 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule2, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule2, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num)) ?_
  · simp [rule2, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · intro h
    simp [rule2, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] at h

/-- counterexample: with every metavariable 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi4101r10_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule11_counterexample_real : ¬ rule11.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" rule11.conditions rule11.body rule11.result rule11.integrals
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_result (fun s => 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [rule11, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [rule11, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num))
    (fun h w => w * (((rule11.integrals.lookup h).map (eval Interp.real (Function.update (fun s => 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [rule11, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [rule11, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [rule11, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1000000 in
theorem rule2_nondegenerate_real : rule2_nondegenerate.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule2_nondegenerate.conditions rule2_nondegenerate.body
    rule2_nondegenerate.result
  intro env hc t hF
  have hr0 : (env "m" + env "n") + 2 - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0)) (by simp [rule2_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hc2 :=
      hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule2_nondegenerate])
  have hn2_0 : env "a" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc2
  have hn2_1 : env "b" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc2
  have hn2_2 : env "f" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc2
  have hn2_3 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule2_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule2_nondegenerate, Defined, eval, Interp.real, hkm, hkk] at h
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "n" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule2_nondegenerate.body →
      (m < 0 → (env "a" * Real.sin ((env "e" + (env "f" * w)))) ≠ 0) ∧
          (k < 0 → (env "b" * Real.cos ((env "e" + (env "f" * w)))) ≠ 0) := by
    intro w h
    simp [rule2_nondegenerate, Defined, eval, Interp.real, hkm, hkk] at h ⊢
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule2_nondegenerate, Defined, eval, Interp.real, emm1, emk1,
        S4.integrationRec293_ivm1R] at h hn2_0 hn2_1 hn2_2 hn2_3 ⊢
    tauto
  · have hfun : (fun w => eval Interp.real (Function.update env "x" w)
        rule2_nondegenerate.result) =
            fun w => ((((env "a" * Real.sin ((env "e" + (env "f" * w))))) ^ (m + 1) *
            ((env "b" * Real.cos ((env "e" + (env "f" * w))))) ^ (k + 1)) *
            ((((env "a" * env "b") * env "f") * (env "m" + 1)))⁻¹) := by
      funext w
      simp [rule2_nondegenerate, eval, Interp.real, emm1, emk1, S4.integrationRec293_ivm1R, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule2_nondegenerate.body =
        ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ (m) *
        ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ (k) := by
      simp [rule2_nondegenerate, eval, Interp.real, hkm, hkk]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" * Real.sin ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        (env "b" * Real.cos ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "a")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))))).mul (hasDerivAt_const t (((((env "a" * env "b") * env "f") * (env "m" + 1)))⁻¹))).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, add_sub_cancel_right]
    have hr0c : (((m : ℤ) : ℝ) + ((k : ℤ) : ℝ)) + 2 - (0) = 0 :=
        by rw [← (intValue?_eq _ _).1 hkm, ← (intValue?_eq _ _).1 hkk]; exact hr0
    have hn2_3c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn2_3
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (1) * hP + (-S^2) * hr0c
      · subst hm0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : (env "b" * Real.cos ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ k =
            ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ 1 := by
          have := S4.integrationRec293_zsplit ((env "b" * Real.cos ((env "e" + (env "f" * t))))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ (k + 1) =
            ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ 2 := by
          have := S4.integrationRec293_zsplit ((env "b" * Real.cos ((env "e" + (env "f" * t))))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ (k + 2) =
            ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ 3 := by
          have := S4.integrationRec293_zsplit ((env "b" * Real.cos ((env "e" + (env "f" * t))))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ (k - 1) = Pk
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (C*Pk) * hP + (-C*Pk*S^2) * hr0c
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "a" * Real.sin ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ m =
            ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ (m - 1) *
            ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ 1 := by
          have := S4.integrationRec293_zsplit ((env "a" * Real.sin ((env "e" + (env "f" * t))))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ (m + 1) =
            ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ (m - 1) *
            ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ 2 := by
          have := S4.integrationRec293_zsplit ((env "a" * Real.sin ((env "e" + (env "f" * t))))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ (m + 2) =
            ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ (m - 1) *
            ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ 3 := by
          have := S4.integrationRec293_zsplit ((env "a" * Real.sin ((env "e" + (env "f" * t))))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        generalize ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ (m - 1) = Pm
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (Pm*S*((m : ℤ) : ℝ) + Pm*S) * hP + (-Pm*S^3) * hr0c
      · have hdmm : (env "a" * Real.sin ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ m =
            ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ (m - 1) *
            ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ 1 := by
          have := S4.integrationRec293_zsplit ((env "a" * Real.sin ((env "e" + (env "f" * t))))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ (m + 1) =
            ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ (m - 1) *
            ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ 2 := by
          have := S4.integrationRec293_zsplit ((env "a" * Real.sin ((env "e" + (env "f" * t))))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ (m + 2) =
            ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ (m - 1) *
            ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ 3 := by
          have := S4.integrationRec293_zsplit ((env "a" * Real.sin ((env "e" + (env "f" * t))))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        have hdmk : (env "b" * Real.cos ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ k =
            ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ 1 := by
          have := S4.integrationRec293_zsplit ((env "b" * Real.cos ((env "e" + (env "f" * t))))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ (k + 1) =
            ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ 2 := by
          have := S4.integrationRec293_zsplit ((env "b" * Real.cos ((env "e" + (env "f" * t))))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ (k + 2) =
            ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ 3 := by
          have := S4.integrationRec293_zsplit ((env "b" * Real.cos ((env "e" + (env "f" * t))))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ (m - 1) = Pm
        generalize ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ (k - 1) = Pk
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (C*env "a"*env "b"*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) +
            C*env "a"*env "b"*env "f"*Pk*Pm*S) * hP + (-C*env "a"*env "b"*env "f"*Pk*Pm*S^3) * hr0c

set_option maxHeartbeats 1000000 in
theorem rule2_nondegenerate_complex : rule2_nondegenerate.Holds .complex := by
  show AntiderivHoldsUnder Interp.complex "x" rule2_nondegenerate.conditions rule2_nondegenerate.body
    rule2_nondegenerate.result
  intro env hc t hF
  have hr0 : (env "m" + env "n") + 2 - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0)) (by simp [rule2_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hc2 :=
      hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule2_nondegenerate])
  have hn2_0 : env "a" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc2
  have hn2_1 : env "b" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc2
  have hn2_2 : env "f" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc2
  have hn2_3 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule2_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule2_nondegenerate, Defined, eval, Interp.complex, hkm, hkk] at h
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "n" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule2_nondegenerate.body →
      (m < 0 → (env "a" * Complex.sin ((env "e" + (env "f" * w)))) ≠ 0) ∧
          (k < 0 → (env "b" * Complex.cos ((env "e" + (env "f" * w)))) ≠ 0) := by
    intro w h
    simp [rule2_nondegenerate, Defined, eval, Interp.complex, hkm, hkk] at h ⊢
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule2_nondegenerate, Defined, eval, Interp.complex, emm1, emk1,
        S4_1.integrationRec293_ivm1C] at h hn2_0 hn2_1 hn2_2 hn2_3 ⊢
    tauto
  · have hfun : (fun w => eval Interp.complex (Function.update env "x" w)
        rule2_nondegenerate.result) =
            fun w => ((((env "a" * Complex.sin ((env "e" + (env "f" * w))))) ^ (m + 1) *
            ((env "b" * Complex.cos ((env "e" + (env "f" * w))))) ^ (k + 1)) *
            ((((env "a" * env "b") * env "f") * (env "m" + 1)))⁻¹) := by
      funext w
      simp [rule2_nondegenerate, eval, Interp.complex, emm1, emk1, S4_1.integrationRec293_ivm1C, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule2_nondegenerate.body =
        ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m) *
        ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k) := by
      simp [rule2_nondegenerate, eval, Interp.complex, hkm, hkk]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" * Complex.sin ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        (env "b" * Complex.cos ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "a")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))))).mul (hasDerivAt_const t (((((env "a" * env "b") * env "f") * (env "m" + 1)))⁻¹))).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, add_sub_cancel_right]
    have hr0c : (((m : ℤ) : ℂ) + ((k : ℤ) : ℂ)) + 2 - (0) = 0 :=
        by rw [← (intValue?_eq _ _).1 hkm, ← (intValue?_eq _ _).1 hkk]; exact hr0
    have hn2_3c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn2_3
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    push_cast
    have hP := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (1) * hP + (-S^2) * hr0c
      · subst hm0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : (env "b" * Complex.cos ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ k =
            ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ 1 := by
          have := S4.integrationRec293_zsplit ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k + 1) =
            ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ 2 := by
          have := S4.integrationRec293_zsplit ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k + 2) =
            ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ 3 := by
          have := S4.integrationRec293_zsplit ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k - 1) = Pk
        generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (C*Pk) * hP + (-C*Pk*S^2) * hr0c
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "a" * Complex.sin ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ m =
            ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m - 1) *
            ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ 1 := by
          have := S4.integrationRec293_zsplit ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m + 1) =
            ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m - 1) *
            ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ 2 := by
          have := S4.integrationRec293_zsplit ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m + 2) =
            ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m - 1) *
            ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ 3 := by
          have := S4.integrationRec293_zsplit ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        generalize ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m - 1) = Pm
        generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (Pm*S*((m : ℤ) : ℂ) + Pm*S) * hP + (-Pm*S^3) * hr0c
      · have hdmm : (env "a" * Complex.sin ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ m =
            ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m - 1) *
            ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ 1 := by
          have := S4.integrationRec293_zsplit ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m + 1) =
            ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m - 1) *
            ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ 2 := by
          have := S4.integrationRec293_zsplit ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m + 2) =
            ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m - 1) *
            ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ 3 := by
          have := S4.integrationRec293_zsplit ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        have hdmk : (env "b" * Complex.cos ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ k =
            ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ 1 := by
          have := S4.integrationRec293_zsplit ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k + 1) =
            ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ 2 := by
          have := S4.integrationRec293_zsplit ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k + 2) =
            ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ 3 := by
          have := S4.integrationRec293_zsplit ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m - 1) = Pm
        generalize ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k - 1) = Pk
        generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (C*env "a"*env "b"*env "f"*Pk*Pm*S*((m : ℤ) : ℂ) +
            C*env "a"*env "b"*env "f"*Pk*Pm*S) * hP + (-C*env "a"*env "b"*env "f"*Pk*Pm*S^3) * hr0c

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 4.1.0.1 #2 fails over `ℝ` at `f = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule3_fractional_counterexample_real : ¬rule3.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    rule3 h (by simp [rule3, List.lookup])
    (fun s => if s = "f" then 0 else 1)
    (by real_defined [rule3])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule3, h0, h0.ne', pow_pos h0 2])
  real_defined [rule3] at hΦ

/-- 4.1.0.1 #18 fails over `ℝ` at `f = 0`, `n = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule24_fractional_counterexample_real : ¬rule24.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule24 h (by simp [rule24, List.lookup])
    (fun s => if s = "f" then 0 else if s = "n" then -2 else 1)
    (by real_defined [rule24])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule24, h0, h0.ne', pow_pos h0 2])
  real_defined [rule24] at hΦ

/-- 4.1.0.1 #3 fails over `ℝ` at `f = 0`, `m = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule4_fractional_counterexample_real : ¬rule4.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    rule4 h (by simp [rule4, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then -2 else 1)
    (by real_defined [rule4])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule4, h0, h0.ne', pow_pos h0 2])
  real_defined [rule4] at hΦ

/-- 4.1.0.1 #19 fails over `ℝ` at `f = 0`, `m = 5`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule25_fractional_counterexample_real : ¬rule25.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule25 h (by simp [rule25, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then 5 else 1)
    (by real_defined [rule25])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule25, h0, h0.ne', pow_pos h0 2])
  real_defined [rule25] at hΦ

/-- 4.1.0.1 #15 fails over `ℝ` at `f = 0`, `m = 2`, `n = 3`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule21_fractional_counterexample_real : ¬rule21.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule21 h (by simp [rule21, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then 2 else if s = "n" then 3 else 1)
    (by real_defined [rule21])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule21, h0, h0.ne', pow_pos h0 2])
  real_defined [rule21] at hΦ

/-- 4.1.0.1 #20 fails over `ℝ` at `f = 0`, `m = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule26_fractional_counterexample_real : ¬rule26.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule26 h (by simp [rule26, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then -2 else 1)
    (by real_defined [rule26])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule26, h0, h0.ne', pow_pos h0 2])
  real_defined [rule26] at hΦ

/-- 4.1.0.1 #16 fails over `ℝ` at `f = 0`, `n = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule22_fractional_counterexample_real : ¬rule22.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule22 h (by simp [rule22, List.lookup])
    (fun s => if s = "f" then 0 else if s = "n" then 4 else 1)
    (by real_defined [rule22])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule22, h0, h0.ne', pow_pos h0 2])
  real_defined [rule22] at hΦ

/-- 4.1.0.1 #17 fails over `ℝ` at `f = 0`, `m = -2`, `n = -3`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule23_fractional_counterexample_real : ¬rule23.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule23 h (by simp [rule23, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then -2 else if s = "n" then -3 else 1)
    (by real_defined [rule23])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule23, h0, h0.ne', pow_pos h0 2])
  real_defined [rule23] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- 4.1.0.1 #21: the prefactor `(b cos)ⁿ (b sec)ⁿ` is locally constant. -/
theorem rule27_fractional_real : rule27.HoldsF .real := by
  have K := PowerCalc.real
  have A := PowerAlg.real
  have fc := FunCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule27.conditions
    rule27.body rule27.result
      rule27.integrals
  intro env hcs t hF
  simp [rule27, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨h1, h2, h3⟩ := hF
  simp only [fc.sec_eq] at *
  have h4 : ∀ᶠ x in 𝓝 t, PowerExt.real.powDefined (b * Interp.real.cos (e + f * x)) n :=
    h3.mono fun x h => by simpa using S4.real_def_inv h
  refine ⟨⟨h1, h4, h4.mono fun x h => Or.inl (A.ne_zero _ _ h)⟩, fun Φ h => ⟨⟨h4, h2, h3⟩, ?_⟩⟩
  refine S4.const_mul_d (S4.real_pair (u := fun v => Interp.real.cos (e + f * v))
    (chain (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul f).const_add e))
    h4.self_of_nhds h3.self_of_nhds) h ?_
  have n1 := A.ne_zero _ _ h4.self_of_nhds
  field_simp

end

section
open OSR OSR.Calculus

/-- `rubi4101r18` with the condition `f ≠ 0`. -/
def rule24_nondegenerate : CRule :=
  { rule24 with
    id := rule24.id ++ "_nondegenerate"
    conditions := rule24.conditions ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.0.1 #18: raising `n` by 2. -/
theorem rubi4101r18Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule24_nondegenerate.conditions
      rule24_nondegenerate.body
        rule24_nondegenerate.result
      rule24_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule24_nondegenerate, rule24, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hl1, hn1, hi1, hi2, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sec_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn Op1.sec (e + f * x)) (n + 2) :=
    hbc.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn Op1.sec (e + f * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => a * I.sin (e + f * v)) hd2.self_of_nhds
    ((chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => b * I.fn Op1.sec (e + f * v))
    hd3.self_of_nhds ((chain (f := fun v => e + f * v) (Toolkit.section4StatedVariantProofs_sec_d fc hbb0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.fn Op1.sec (e + f * t)) (n + 1) = P.pow (b * I.fn Op1.sec (e + f * t)) n
    * (b * I.fn Op1.sec (e + f * t)) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (b * I.fn Op1.sec (e + f * t)) (n + 2) = P.pow (b * I.fn Op1.sec (e + f * t)) n
    * (b * I.fn Op1.sec (e + f * t)) ^ 2 :=
    K.pow_shift hbc0 _ _ 2 (by push_cast; ring)
  have hp3 : P.pow (a * I.sin (e + f * t)) (m + 1) = P.pow (a * I.sin (e + f * t)) m *
    (a * I.sin (e + f * t)) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  simp only [fc.sec_eq] at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + 2) = W2 at *
  generalize P.pow (a * I.sin (e + f * t)) (m + 1) = W3 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) n = W4 at *
  generalize P.pow (a * I.sin (e + f * t)) m = W5 at *
  have hsc5 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_a : a ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbc_b : b ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : m + -n = w1 at *
  field_simp
  subst hw1
  grind

theorem rule24_nondegenerate_fractional_real : rule24_nondegenerate.HoldsF .real
  :=
  rubi4101r18Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real S4.section4StatedVariantProofs_real_ord

theorem rule24_nondegenerate_fractional_complex : rule24_nondegenerate.HoldsF
  .complex :=
  rubi4101r18Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    S4.section4StatedVariantProofs_complex_ord

end

section
open OSR OSR.Calculus

/-- `rubi4101r19` with the condition `f ≠ 0`. -/
def rule25_nondegenerate : CRule :=
  { rule25 with
    id := rule25.id ++ "_nondegenerate"
    conditions := rule25.conditions ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.0.1 #19: lowering `m` by 2. -/
theorem rubi4101r19Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule25_nondegenerate.conditions
      rule25_nondegenerate.body
        rule25_nondegenerate.result
      rule25_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule25_nondegenerate, rule25, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hl1, hn1, hi1, hi2, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sec_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn Op1.sec (e + f * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => a * I.sin (e + f * v)) hd2.self_of_nhds
    ((chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp'
    (f := fun v => b * I.fn Op1.sec (e + f * v)) hd3.self_of_nhds
    ((chain (f := fun v => e + f * v) (Toolkit.section4StatedVariantProofs_sec_d fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.fn Op1.sec (e + f * t)) (n + (-1)) = P.pow (b * I.fn Op1.sec (e + f * t))
    n / (b * I.fn Op1.sec (e + f * t)) ^ 1 := by
    rw [K.pow_shift hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (a * I.sin (e + f * t)) (m + (-1)) = P.pow (a * I.sin (e + f * t)) m /
    (a * I.sin (e + f * t)) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (a * I.sin (e + f * t)) (m + (-2)) = P.pow (a * I.sin (e + f * t)) m /
    (a * I.sin (e + f * t)) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  simp only [fc.sec_eq] at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + (-1)) = W1 at *
  generalize P.pow (a * I.sin (e + f * t)) (m + (-1)) = W2 at *
  generalize P.pow (a * I.sin (e + f * t)) (m + (-2)) = W3 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) n = W4 at *
  generalize P.pow (a * I.sin (e + f * t)) m = W5 at *
  have hsc5 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_a : a ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbc_b : b ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : m + -n = w1 at *
  field_simp
  subst hw1
  grind

theorem rule25_nondegenerate_fractional_real : rule25_nondegenerate.HoldsF .real
  :=
  rubi4101r19Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real S4.section4StatedVariantProofs_real_ord

theorem rule25_nondegenerate_fractional_complex : rule25_nondegenerate.HoldsF
  .complex :=
  rubi4101r19Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    S4.section4StatedVariantProofs_complex_ord

end

section
open OSR OSR.Calculus

/-- `rubi4101r15` with the condition `f ≠ 0`. -/
def rule21_nondegenerate : CRule :=
  { rule21 with
    id := rule21.id ++ "_nondegenerate"
    conditions := rule21.conditions ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.0.1 #15: lowering `m` by 2 and `n` by 2. -/
theorem rubi4101r15Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule21_nondegenerate.conditions
      rule21_nondegenerate.body
        rule21_nondegenerate.result
      rule21_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule21_nondegenerate, rule21, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hl1, hl2, hi1, hi2, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hl2 := ord.1 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sec_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn Op1.sec (e + f * x)) (n + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn Op1.sec (e + f * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬n + -1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => a * I.sin (e + f * v)) hd3.self_of_nhds
    ((chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp'
    (f := fun v => b * I.fn Op1.sec (e + f * v)) hd4.self_of_nhds
    ((chain (f := fun v => e + f * v) (Toolkit.section4StatedVariantProofs_sec_d fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (b * I.fn Op1.sec (e + f * t)) (n + (-1)) = P.pow (b * I.fn Op1.sec (e + f * t))
    n / (b * I.fn Op1.sec (e + f * t)) ^ 1 := by
    rw [K.pow_shift hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (b * I.fn Op1.sec (e + f * t)) (n + (-2)) = P.pow (b * I.fn Op1.sec (e + f * t))
    n / (b * I.fn Op1.sec (e + f * t)) ^ 2 := by
    rw [K.pow_shift hbc0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp3 : P.pow (a * I.sin (e + f * t)) (m + (-1)) = P.pow (a * I.sin (e + f * t)) m /
    (a * I.sin (e + f * t)) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp4 : P.pow (a * I.sin (e + f * t)) (m + (-2)) = P.pow (a * I.sin (e + f * t)) m /
    (a * I.sin (e + f * t)) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  simp only [fc.sec_eq] at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + (-1)) = W1 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + (-2)) = W2 at *
  generalize P.pow (a * I.sin (e + f * t)) (m + (-1)) = W3 at *
  generalize P.pow (a * I.sin (e + f * t)) (m + (-2)) = W4 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) n = W5 at *
  generalize P.pow (a * I.sin (e + f * t)) m = W6 at *
  have hsc6 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_a : a ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbc_b : b ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : n + -1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rule21_nondegenerate_fractional_real : rule21_nondegenerate.HoldsF .real
  :=
  rubi4101r15Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real S4.section4StatedVariantProofs_real_ord

theorem rule21_nondegenerate_fractional_complex : rule21_nondegenerate.HoldsF
  .complex :=
  rubi4101r15Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    S4.section4StatedVariantProofs_complex_ord

end

section
open OSR OSR.Calculus

/-- `rubi4101r20` with the condition `f ≠ 0`. -/
def rule26_nondegenerate : CRule :=
  { rule26 with
    id := rule26.id ++ "_nondegenerate"
    conditions := rule26.conditions ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.0.1 #20: raising `m` by 2. -/
theorem rubi4101r20Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule26_nondegenerate.conditions
      rule26_nondegenerate.body
        rule26_nondegenerate.result
      rule26_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule26_nondegenerate, rule26, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hl1, hi1, hi2, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sec_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn Op1.sec (e + f * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬a ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => a * I.sin (e + f * v)) hd2.self_of_nhds
    ((chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp'
    (f := fun v => b * I.fn Op1.sec (e + f * v)) hd3.self_of_nhds
    ((chain (f := fun v => e + f * v) (Toolkit.section4StatedVariantProofs_sec_d fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.fn Op1.sec (e + f * t)) (n + (-1)) = P.pow (b * I.fn Op1.sec (e + f * t))
    n / (b * I.fn Op1.sec (e + f * t)) ^ 1 := by
    rw [K.pow_shift hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (a * I.sin (e + f * t)) (m + 1) = P.pow (a * I.sin (e + f * t)) m *
    (a * I.sin (e + f * t)) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (a * I.sin (e + f * t)) (m + 2) = P.pow (a * I.sin (e + f * t)) m *
    (a * I.sin (e + f * t)) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  simp only [fc.sec_eq] at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + (-1)) = W1 at *
  generalize P.pow (a * I.sin (e + f * t)) (m + 1) = W2 at *
  generalize P.pow (a * I.sin (e + f * t)) (m + 2) = W3 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) n = W4 at *
  generalize P.pow (a * I.sin (e + f * t)) m = W5 at *
  have hsc5 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_a : a ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbc_b : b ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rule26_nondegenerate_fractional_real : rule26_nondegenerate.HoldsF .real
  :=
  rubi4101r20Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real S4.section4StatedVariantProofs_real_ord

theorem rule26_nondegenerate_fractional_complex : rule26_nondegenerate.HoldsF
  .complex :=
  rubi4101r20Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    S4.section4StatedVariantProofs_complex_ord

end

section
open OSR OSR.Calculus

/-- `rubi4101r16` with the conditions `f ≠ 0` and `m - n ≠ 0`. -/
def rule22_nondegenerate : CRule :=
  { rule22 with
    id := rule22.id ++ "_nondegenerate"
    conditions := rule22.conditions ++ [.ne (.var "f") (.int 0), .ne
      (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.0.1 #16: raising `n` by 2. -/
theorem rubi4101r16Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule22_nondegenerate.conditions
      rule22_nondegenerate.body
        rule22_nondegenerate.result
      rule22_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule22_nondegenerate, rule22, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hl1, hi1, hi2, hn1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sec_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn Op1.sec (e + f * x)) (n + 2) :=
    hbc.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn Op1.sec (e + f * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => a * I.sin (e + f * v)) hd2.self_of_nhds
    ((chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => b * I.fn Op1.sec (e + f * v))
    hd3.self_of_nhds ((chain (f := fun v => e + f * v) (Toolkit.section4StatedVariantProofs_sec_d fc hbb0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.fn Op1.sec (e + f * t)) (n + 1) = P.pow (b * I.fn Op1.sec (e + f * t)) n
    * (b * I.fn Op1.sec (e + f * t)) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (b * I.fn Op1.sec (e + f * t)) (n + 2) = P.pow (b * I.fn Op1.sec (e + f * t)) n
    * (b * I.fn Op1.sec (e + f * t)) ^ 2 :=
    K.pow_shift hbc0 _ _ 2 (by push_cast; ring)
  have hp3 : P.pow (a * I.sin (e + f * t)) (m + 1) = P.pow (a * I.sin (e + f * t)) m *
    (a * I.sin (e + f * t)) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  simp only [fc.sec_eq] at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + 2) = W2 at *
  generalize P.pow (a * I.sin (e + f * t)) (m + 1) = W3 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) n = W4 at *
  generalize P.pow (a * I.sin (e + f * t)) m = W5 at *
  have hsc5 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_a : a ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbc_b : b ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : m + -n = w1 at *
  field_simp
  subst hw1
  grind

theorem rule22_nondegenerate_fractional_real : rule22_nondegenerate.HoldsF .real
  :=
  rubi4101r16Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real S4.section4StatedVariantProofs_real_ord

theorem rule22_nondegenerate_fractional_complex : rule22_nondegenerate.HoldsF
  .complex :=
  rubi4101r16Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    S4.section4StatedVariantProofs_complex_ord

end

section
open OSR OSR.Calculus

/-- `rubi4101r17` with the condition `f ≠ 0`. -/
def rule23_nondegenerate : CRule :=
  { rule23 with
    id := rule23.id ++ "_nondegenerate"
    conditions := rule23.conditions ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.0.1 #17: raising `m` by 2 and `n` by 2. -/
theorem rubi4101r17Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule23_nondegenerate.conditions
      rule23_nondegenerate.body
        rule23_nondegenerate.result
      rule23_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule23_nondegenerate, rule23, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hl1, hl2, hi1, hi2, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 := ord.2 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sec_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn Op1.sec (e + f * x)) (n + 2) :=
    hbc.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn Op1.sec (e + f * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  have hg3 : ¬m + 1 = 0 := by grind
  have hg4 : ¬a ^ 2 = 0 := by grind
  have hg5 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => a * I.sin (e + f * v)) hd3.self_of_nhds
    ((chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => b * I.fn Op1.sec (e + f * v))
    hd4.self_of_nhds ((chain (f := fun v => e + f * v) (Toolkit.section4StatedVariantProofs_sec_d fc hbb0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.fn Op1.sec (e + f * t)) (n + 1) = P.pow (b * I.fn Op1.sec (e + f * t)) n
    * (b * I.fn Op1.sec (e + f * t)) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (b * I.fn Op1.sec (e + f * t)) (n + 2) = P.pow (b * I.fn Op1.sec (e + f * t)) n
    * (b * I.fn Op1.sec (e + f * t)) ^ 2 :=
    K.pow_shift hbc0 _ _ 2 (by push_cast; ring)
  have hp3 : P.pow (a * I.sin (e + f * t)) (m + 1) = P.pow (a * I.sin (e + f * t)) m *
    (a * I.sin (e + f * t)) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (a * I.sin (e + f * t)) (m + 2) = P.pow (a * I.sin (e + f * t)) m *
    (a * I.sin (e + f * t)) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  simp only [fc.sec_eq] at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + 2) = W2 at *
  generalize P.pow (a * I.sin (e + f * t)) (m + 1) = W3 at *
  generalize P.pow (a * I.sin (e + f * t)) (m + 2) = W4 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) n = W5 at *
  generalize P.pow (a * I.sin (e + f * t)) m = W6 at *
  have hsc6 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_a : a ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbc_b : b ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rule23_nondegenerate_fractional_real : rule23_nondegenerate.HoldsF .real
  :=
  rubi4101r17Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real S4.section4StatedVariantProofs_real_ord

theorem rule23_nondegenerate_fractional_complex : rule23_nondegenerate.HoldsF
  .complex :=
  rubi4101r17Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    S4.section4StatedVariantProofs_complex_ord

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

/-- 4.1.0.1 #1: closed form. -/
theorem rubi4101r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivHoldsUnderF I P "x" rule2_nondegenerate.conditions
      rule2_nondegenerate.body
      rule2_nondegenerate.result := by
  intro env hcs t hF
  simp [rule2_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, ?_⟩
  have hs := Toolkit.section4_1_1_hasDerivAt_sin trig e f t
  have hc := Toolkit.section4_1_1_hasDerivAt_cos trig e f t
  refine (((K.hasDerivAt_comp' (f := fun v => a * I.sin (e + f * v)) hb1p.self_of_nhds
    (hs.const_mul _)).mul (K.hasDerivAt_comp' (f := fun v => b * I.cos (e + f * v))
    hb2p.self_of_nhds (hc.const_mul _))).mul_const _).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10, K.pow_add_one _ hb20]
  generalize P.pow (a * I.sin (e + f * t)) m = U
  generalize P.pow (b * I.cos (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a * sn = z1 at *
  generalize hz2 : b * cs = z2 at *
  clear trig
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hn2 hn3 hn4 hn5 hb10 hb20
  grind

theorem rule2_nondegenerate_fractional_real : rule2_nondegenerate.HoldsF .real :=
  rubi4101r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real S4_1.section4_1_1_real_trig

theorem rule2_nondegenerate_fractional_complex : rule2_nondegenerate.HoldsF .complex :=
  rubi4101r1Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex S4_1.section4_1_1_complex_trig

/-- 4.1.0.1 #5: lowering `m` by 2 and raising `n` by 2. -/
theorem r4101c5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule5_nondegenerate.conditions
      rule5_nondegenerate.body
      rule5_nondegenerate.result rule5_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule5_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, hl2, -, -, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hl2 := ord.2 _ hl2
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb2q := hb2.mono fun x h => K.defined_add_two h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬n + 1 = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.section4_1_1_hasDerivAt_sin trig e f t
  have hc := Toolkit.section4_1_1_hasDerivAt_cos trig e f t
  refine ((((((K.hasDerivAt_comp' (f := fun v => a * I.sin (e + f * v)) hb1m.self_of_nhds
    (hs.const_mul _)).const_mul _).mul (K.hasDerivAt_comp' (f := fun v => b * I.cos (e + f * v))
    hb2p.self_of_nhds (hc.const_mul _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb10, K.pow_add_one _ hb20, K.pow_add_neg_two _ hb10, K.pow_add_two _
    hb20]
  generalize P.pow (a * I.sin (e + f * t)) m = U
  generalize P.pow (b * I.cos (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a * sn = z1 at *
  generalize hz2 : b * cs = z2 at *
  clear trig
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hg1 hg2 hg3 hb10 hb20 hl1 hl2
  grind

theorem rule5_nondegenerate_fractional_real : rule5_nondegenerate.HoldsF .real :=
  r4101c5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real S4_1.section4_1_1_real_trig S4_1.section4_1_1_real_ord

theorem rule5_nondegenerate_fractional_complex : rule5_nondegenerate.HoldsF .complex :=
  r4101c5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex S4_1.section4_1_1_complex_trig S4_1.section4_1_1_complex_ord

/-- 4.1.0.1 #6: lowering `m` by 2 and raising `n` by 2. -/
theorem r4101c6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule6_nondegenerate.conditions
      rule6_nondegenerate.body
      rule6_nondegenerate.result rule6_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule6_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, hl2, -, -, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hl2 := ord.2 _ hl2
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb2q := hb2.mono fun x h => K.defined_add_two h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬n + 1 = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.section4_1_1_hasDerivAt_sin trig e f t
  have hc := Toolkit.section4_1_1_hasDerivAt_cos trig e f t
  refine (((((K.hasDerivAt_comp' (f := fun v => a * I.cos (e + f * v)) hb1m.self_of_nhds
    (hc.const_mul _)).const_mul _).mul (K.hasDerivAt_comp' (f := fun v => b * I.sin (e + f * v))
    hb2p.self_of_nhds (hs.const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb10, K.pow_add_one _ hb20, K.pow_add_neg_two _ hb10, K.pow_add_two _
    hb20]
  generalize P.pow (a * I.cos (e + f * t)) m = U
  generalize P.pow (b * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a * cs = z1 at *
  generalize hz2 : b * sn = z2 at *
  clear trig
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hg1 hg2 hg3 hb10 hb20 hl1 hl2
  grind

theorem rule6_nondegenerate_fractional_real : rule6_nondegenerate.HoldsF .real :=
  r4101c6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real S4_1.section4_1_1_real_trig S4_1.section4_1_1_real_ord

theorem rule6_nondegenerate_fractional_complex : rule6_nondegenerate.HoldsF .complex :=
  r4101c6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex S4_1.section4_1_1_complex_trig S4_1.section4_1_1_complex_ord

/-- 4.1.0.1 #7: lowering `m` by 2. -/
theorem r4101c7Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule7_nondegenerate.conditions
      rule7_nondegenerate.body
      rule7_nondegenerate.result rule7_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule7_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, hn1, -, -, hn2, hn3⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.section4_1_1_hasDerivAt_sin trig e f t
  have hc := Toolkit.section4_1_1_hasDerivAt_cos trig e f t
  refine ((((((K.hasDerivAt_comp' (f := fun v => b * I.cos (e + f * v)) hb2p.self_of_nhds
    (hc.const_mul _)).const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a * I.sin (e + f * v))
    hb1m.self_of_nhds (hs.const_mul _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_neg_one _ hb10, K.pow_add_neg_two _ hb10]
  generalize P.pow (a * I.sin (e + f * t)) m = U
  generalize P.pow (b * I.cos (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a * sn = z1 at *
  generalize hz2 : b * cs = z2 at *
  clear trig
  generalize hw1 : m + n = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hn2 hn3 hb10 hb20 hl1
  grind

theorem rule7_nondegenerate_fractional_real : rule7_nondegenerate.HoldsF .real :=
  r4101c7Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real S4_1.section4_1_1_real_trig S4_1.section4_1_1_real_ord

theorem rule7_nondegenerate_fractional_complex : rule7_nondegenerate.HoldsF .complex :=
  r4101c7Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex S4_1.section4_1_1_complex_trig S4_1.section4_1_1_complex_ord

/-- 4.1.0.1 #8: lowering `m` by 2. -/
theorem r4101c8Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule8_nondegenerate.conditions
      rule8_nondegenerate.body
      rule8_nondegenerate.result rule8_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule8_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, hn1, -, -, hn2, hn3⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.section4_1_1_hasDerivAt_sin trig e f t
  have hc := Toolkit.section4_1_1_hasDerivAt_cos trig e f t
  refine (((((K.hasDerivAt_comp' (f := fun v => b * I.sin (e + f * v)) hb2p.self_of_nhds
    (hs.const_mul _)).const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a * I.cos (e + f * v))
    hb1m.self_of_nhds (hc.const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_neg_one _ hb10, K.pow_add_neg_two _ hb10]
  generalize P.pow (a * I.cos (e + f * t)) m = U
  generalize P.pow (b * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a * cs = z1 at *
  generalize hz2 : b * sn = z2 at *
  clear trig
  generalize hw1 : m + n = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hn2 hn3 hb10 hb20 hl1
  grind

theorem rule8_nondegenerate_fractional_real : rule8_nondegenerate.HoldsF .real :=
  r4101c8Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real S4_1.section4_1_1_real_trig S4_1.section4_1_1_real_ord

theorem rule8_nondegenerate_fractional_complex : rule8_nondegenerate.HoldsF .complex :=
  r4101c8Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex S4_1.section4_1_1_complex_trig S4_1.section4_1_1_complex_ord

/-- 4.1.0.1 #9: raising `m` by 2. -/
theorem r4101c9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule9_nondegenerate.conditions
      rule9_nondegenerate.body
      rule9_nondegenerate.result rule9_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule9_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, -, -, hn1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬a ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.section4_1_1_hasDerivAt_sin trig e f t
  have hc := Toolkit.section4_1_1_hasDerivAt_cos trig e f t
  refine ((((K.hasDerivAt_comp' (f := fun v => b * I.cos (e + f * v)) hb2p.self_of_nhds
    (hc.const_mul _)).mul (K.hasDerivAt_comp' (f := fun v => a * I.sin (e + f * v))
    hb1p.self_of_nhds (hs.const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_one _ hb10, K.pow_add_two _ hb10]
  generalize P.pow (a * I.sin (e + f * t)) m = U
  generalize P.pow (b * I.cos (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a * sn = z1 at *
  generalize hz2 : b * cs = z2 at *
  clear trig
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hn2 hg1 hg2 hg3 hb10 hb20 hl1
  grind

theorem rule9_nondegenerate_fractional_real : rule9_nondegenerate.HoldsF .real :=
  r4101c9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real S4_1.section4_1_1_real_trig S4_1.section4_1_1_real_ord

theorem rule9_nondegenerate_fractional_complex : rule9_nondegenerate.HoldsF .complex :=
  r4101c9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex S4_1.section4_1_1_complex_trig S4_1.section4_1_1_complex_ord

/-- 4.1.0.1 #10: raising `m` by 2. -/
theorem r4101c10Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule10_nondegenerate.conditions
      rule10_nondegenerate.body
      rule10_nondegenerate.result rule10_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule10_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, -, -, hn1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬a ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.section4_1_1_hasDerivAt_sin trig e f t
  have hc := Toolkit.section4_1_1_hasDerivAt_cos trig e f t
  refine (((((K.hasDerivAt_comp' (f := fun v => b * I.sin (e + f * v)) hb2p.self_of_nhds
    (hs.const_mul _)).mul (K.hasDerivAt_comp' (f := fun v => a * I.cos (e + f * v))
    hb1p.self_of_nhds (hc.const_mul _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_one _ hb10, K.pow_add_two _ hb10]
  generalize P.pow (a * I.cos (e + f * t)) m = U
  generalize P.pow (b * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a * cs = z1 at *
  generalize hz2 : b * sn = z2 at *
  clear trig
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hn2 hg1 hg2 hg3 hb10 hb20 hl1
  grind

theorem rule10_nondegenerate_fractional_real : rule10_nondegenerate.HoldsF .real :=
  r4101c10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real S4_1.section4_1_1_real_trig S4_1.section4_1_1_real_ord

theorem rule10_nondegenerate_fractional_complex : rule10_nondegenerate.HoldsF .complex :=
  r4101c10Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex S4_1.section4_1_1_complex_trig S4_1.section4_1_1_complex_ord

end

end OSR.Rubi.S4_1_0_1
