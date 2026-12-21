module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.Lp41ShiftedPower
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
public import OSR.Toolkit.LocalSimp.Lp39ElementaryProofs
public import OSR.Toolkit.LocalSimp.Lp45ElementaryRec34
public import OSR.Toolkit.LocalSimp.Lp45ElementaryWitnesses
public import OSR.Toolkit.LocalSimp.RealSourcesD
public import OSR.Toolkit.Lp45ElementaryWitnesses
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Section4_1_1
public import OSR.Toolkit.SourceWitness

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_1_1

section
attribute [local simp] _root_.OSR.Toolkit.readTwoC _root_.OSR.Toolkit.lp39ElementaryProofs_readTwo _root_.OSR.Toolkit.readNegOneC _root_.OSR.Toolkit.lp39ElementaryProofs_readNegOne
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule36_real : rule36.Holds .real := by
  apply S4_1.replace_one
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
  apply S4_1.replace_one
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
  conditions := rule34.conditions ++ [.ne (.var "d") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.lp45ElementaryRec34_intZ _root_.OSR.Toolkit.lp45ElementaryRec34_intTh _root_.OSR.Toolkit.lp45ElementaryRec34_intT _root_.OSR.Toolkit.lp45ElementaryRec34_intS _root_.OSR.Toolkit.lp45ElementaryRec34_intO _root_.OSR.Toolkit.lp45ElementaryRec34_intM6 _root_.OSR.Toolkit.lp45ElementaryRec34_intM4 _root_.OSR.Toolkit.lp45ElementaryRec34_intM3 _root_.OSR.Toolkit.lp45ElementaryRec34_intM2 _root_.OSR.Toolkit.lp45ElementaryRec34_intM1 _root_.OSR.Toolkit.lp45ElementaryRec34_intF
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
attribute [local simp] _root_.OSR.Toolkit.lp45ElementaryWitnesses_intZ _root_.OSR.Toolkit.lp45ElementaryWitnesses_intTh _root_.OSR.Toolkit.lp45ElementaryWitnesses_intT _root_.OSR.Toolkit.lp45ElementaryWitnesses_intS _root_.OSR.Toolkit.lp45ElementaryWitnesses_intO _root_.OSR.Toolkit.lp45ElementaryWitnesses_intM6 _root_.OSR.Toolkit.lp45ElementaryWitnesses_intM4 _root_.OSR.Toolkit.lp45ElementaryWitnesses_intM3 _root_.OSR.Toolkit.lp45ElementaryWitnesses_intM2 _root_.OSR.Toolkit.lp45ElementaryWitnesses_intM1 _root_.OSR.Toolkit.lp45ElementaryWitnesses_intF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem r4111c34_frequency_necessary (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (rule34.conditions ++ extra) rule34.body rule34.result rule34.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ rule34.conditions ++ extra, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) rule34.body) :
    env "d" ≠ 0 := by
  obtain ⟨Φ,h⟩ := Toolkit.lp45ElementaryWitnesses_one_defined rule34.body rule34.result rule34.integrals[0]!.2 _ valid env gs t source
  norm_num [rule34, Defined, eval, Interp.real,recEnv] at h
  tauto

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule34_counterexample_real : ¬ rule34.Holds .real := by
  let env : String → ℝ := fun s => if s = "c" then Real.pi/4 else if s = "d" then 0 else if s = "a" then 2 else if s = "n" then -2 else 1
  intro valid
  have gs : ∀ c ∈ rule34.conditions ++ [],c.Holds .real env := by norm_num [rule34,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Real.sin_pi_div_four,Real.cos_pi_div_four,Real.tan_pi_div_four]
  have src : ∀ᶠ v in 𝓝 (0:ℝ),Defined .real (Function.update env "x" v) rule34.body := by
    filter_upwards with v
    norm_num [rule34,env,Cond.Holds, Defined, eval, Interp.real,Fn.sec,Real.sin_pi_div_four,Real.cos_pi_div_four,Real.tan_pi_div_four]
    positivity
  have bad := r4111c34_frequency_necessary [] valid env gs 0 src
  simp [env] at bad

end

section
attribute [local simp] _root_.OSR.Toolkit.realSourcesD_sin_one_pos _root_.OSR.Toolkit.sqrt_sin_one_ne _root_.OSR.Toolkit.realSourcesD_intAtP9 _root_.OSR.Toolkit.realSourcesD_intAtP8 _root_.OSR.Toolkit.realSourcesD_intAtP7 _root_.OSR.Toolkit.realSourcesD_intAtP6 _root_.OSR.Toolkit.realSourcesD_intAtP5 _root_.OSR.Toolkit.realSourcesD_intAtP4 _root_.OSR.Toolkit.realSourcesD_intAtP3 _root_.OSR.Toolkit.realSourcesD_intAtP2 _root_.OSR.Toolkit.realSourcesD_intAtP1 _root_.OSR.Toolkit.realSourcesD_intAtP0 _root_.OSR.Toolkit.realSourcesD_intAtN8 _root_.OSR.Toolkit.realSourcesD_intAtN7 _root_.OSR.Toolkit.realSourcesD_intAtN6 _root_.OSR.Toolkit.realSourcesD_intAtN5 _root_.OSR.Toolkit.realSourcesD_intAtN4 _root_.OSR.Toolkit.realSourcesD_intAtN3 _root_.OSR.Toolkit.realSourcesD_intAtN2 _root_.OSR.Toolkit.realSourcesD_intAtN1 _root_.OSR.Toolkit.realSourcesD_cos_one_pos _root_.OSR.Toolkit.sqrt_cot_ne
open OSR OSR.Calculus Filter Topology
set_option maxErrors 400
local macro "finish_source" : tactic =>
  `(tactic| first
    | assumption
    | positivity
    | (apply (Real.sqrt_pos.mpr _).ne'; first | positivity | linarith)
    | linarith [_root_.OSR.Toolkit.realSourcesD_sin_one_pos,_root_.OSR.Toolkit.realSourcesD_cos_one_pos,Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3)]
    | nlinarith)
local macro "source_norm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident, $e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.real, recEnv, substEnv,
    substAt, List.lookup, _root_.OSR.Fn.sec, _root_.OSR.Fn.csc, _root_.OSR.Fn.coth, _root_.OSR.Fn.csch, _root_.OSR.Fn.sech, Real.sin_pi_div_six,
    Real.cos_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.sin_two_mul,
    Real.sqrt_pos, Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, neg_div, neg_neg, div_neg] )
local macro "on_source" r:ident e:ident : tactic =>
  `(tactic| (source_norm $r:ident $e:ident <;> (repeat' constructor) <;> finish_source))

noncomputable def env_rubi_4_1_1_1_r26 (s : String) : ℝ := if s = "b" then -1 else if s = "c" then -1 else 0

/-- counterexample: over ℝ, at x=1 with a=0, b=-1, c=-1, d=0, other parameters 0. The source conditions hold and the integrand is defined near x=1. The result is undefined (Lean theorem OSR.SourceChecks.rubi_4_1_1_1_r26_refuted_real). -/
theorem rule33_source_counterexample_real : ¬ rule33_source.Holds .real := by
  apply Toolkit.badRec rule33_source rfl env_rubi_4_1_1_1_r26 1
  · intro i hi
    simp only [rule33_source, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · source_norm rule33_source env_rubi_4_1_1_1_r26
  · filter_upwards [Ioo_mem_nhds (show (1 : ℝ)-1/8 < 1 by norm_num) (show (1 : ℝ) < 1+1/8 by norm_num)] with w hw
    obtain ⟨hl, hu⟩ := hw
    on_source rule33_source env_rubi_4_1_1_1_r26
  · intro Φ
    source_norm rule33_source env_rubi_4_1_1_1_r26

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
  have hs := Toolkit.section4_1_1_hasDerivAt_sin trig c d t
  have hc := Toolkit.section4_1_1_hasDerivAt_cos trig c d t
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
  r4111c34Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real S4_1.section4_1_1_real_trig S4_1.section4_1_1_real_ord

theorem rule34_nondegenerate_fractional_complex : rule34_nondegenerate.HoldsF .complex :=
  r4111c34Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex S4_1.section4_1_1_complex_trig S4_1.section4_1_1_complex_ord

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

end OSR.Rubi.S4_1_1_1
