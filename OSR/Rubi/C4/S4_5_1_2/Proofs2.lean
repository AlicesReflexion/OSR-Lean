module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Export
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
public import OSR.Rewrite
public import OSR.Rubi.C4.S4.Lemmas
public import OSR.Rubi.C4.S4_1_2_1.Proofs2
public import OSR.Rubi.C4.S4_5.Lemmas
public import OSR.Rubi.C4.S4_5_10.Stated
public import OSR.Rubi.C4.S4_5_11.Stated
public import OSR.Rubi.C4.S4_5_1_1.Stated
public import OSR.Rubi.C4.S4_5_1_2.Stated
public import OSR.Rubi.C4.S4_5_1_3.Stated
public import OSR.Rubi.C4.S4_5_1_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Secant
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction
public import OSR.Toolkit.Trigonometric
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_5_1_2

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 500000

def rule43_sourceNondegenerate : CRule :=
  { rule43_source with
    id := rule43_source.id ++ "_nondegenerate"
    conditions := [(.ne (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_z 2)) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_v "b") (Toolkit.Statements.Helpers.integrationRecovered_z 2)))) (Toolkit.Statements.Helpers.integrationRecovered_z 0))] ++ [_root_.OSR.Handoff.Lp37TrigRepairs.Helpers.extra] }

theorem rule43_sourceNondegenerate_real : rule43_sourceNondegenerate.Holds .real := by
  apply Toolkit.holds_of_two_local_residuals rule43_source.body (rule43_source.integrals[0]!).2 (rule43_source.integrals[1]!).2 (Toolkit.firstCoeff rule43_source.result) (Toolkit.secondCoeff rule43_source.result) (by decide) (by decide)
  intro env guards t source
  have g0 := guards _ (show rule43_sourceNondegenerate.conditions[0]! ∈ rule43_sourceNondegenerate.conditions by simp [rule43_sourceNondegenerate,rule43_source])
  have g1 := guards _ (show rule43_sourceNondegenerate.conditions[1]! ∈ rule43_sourceNondegenerate.conditions by simp [rule43_sourceNondegenerate,rule43_source])
  clear guards
  have hn : ∀ᶠ w in 𝓝 t, 0 ≤ env "a" + env "b" * (Real.sin (env "e" + env "f"*w))⁻¹ := by
    filter_upwards [source] with w hw
    norm_num [rule43_source, Defined, eval, Interp.real,Fn.csc] at hw
    tauto
  have hw := source.self_of_nhds
  clear source
  norm_num [rule43_sourceNondegenerate, rule43_source, Toolkit.firstCoeff, Toolkit.secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.csc, _root_.OSR.Handoff.Lp37TrigRepairs.Helpers.extra] at g0 g1 hw ⊢
  try casesm* _ ∧ _
  have hp := S4_5.radical_pos g0 g1 (by assumption) hn
  clear hn
  generalize Real.sin (env "e" + env "f"*t) = sn at *
  generalize sn⁻¹ = s at *
  generalize env "a" = a at *
  generalize env "b" = b at *
  have hu := Real.sqrt_ne_zero'.2 hp
  have su := Real.sq_sqrt hp.le
  generalize Real.sqrt (a + b*s) = u at *
  repeat' apply And.intro
  all_goals first | assumption | (field_simp [*]; grobner)

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

def rule36_nondegenerate : CRule := { rule36 with id := rule36.id ++ "_nondegenerate",conditions := [(.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.gt (.var "n") (.int 2)), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [(.ne (.var "f") (.int 0))] }

def rule37_nondegenerate : CRule := { rule37 with id := rule37.id ++ "_nondegenerate",conditions := [(.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.gt (.int 0) (.var "n")), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [(.ne (.var "f") (.int 0))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000

theorem lp52ElementaryRoot3_invSlope {u:ℝ → ℝ} {j t:ℝ} (h:HasDerivAt u j t) (hn:u t≠0) :
    HasDerivAt (fun z=>(u z)⁻¹) (-j*((u t)⁻¹)^2) t := by
  convert h.inv hn using 1
  ring

theorem lp52ElementaryRoot3_algebra (a b d f N S C J Q W:ℝ) (hf:f≠0) (hQ:Q≠0) (hN:(2*N - 3)≠0) (hsq:Q^2=(a+b*J)) (circle:S^2+C^2=1) (iso:a^2=b^2) (hb:b≠0) (hs:S≠0) (hinv:J*S=1) :
    (((((((-2:ℝ)*(d^2))*(-f/S^2))*(W*(d*J)^1))+((((-2:ℝ)*(d^2))*(C*J))*((N+(-2))*(W*(d*J)^0)*((d*J)*(-f*(C*J))))))*((f*(((2:ℝ)*N)+((-1:ℝ)*(3:ℝ)))*Q)⁻¹))+(((((-2:ℝ)*(d^2))*(C*J))*(W*(d*J)^1))*(-((f*(((2:ℝ)*N)+((-1:ℝ)*(3:ℝ))))*((1/(2*Q))*((b*J)*(-f*(C*J)))))*((f*(((2:ℝ)*N)+((-1:ℝ)*(3:ℝ)))*Q)⁻¹)^2))) + ((d^2)*((b*(((2:ℝ)*N)+((-1:ℝ)*(3:ℝ))))⁻¹))*((W*(d*J)^1)*(((2:ℝ)*b*(N+((-1:ℝ)*(2:ℝ))))+((-1:ℝ)*a*J))*(Q⁻¹))=((W*(d*J)^3)*(Q⁻¹)) := by
  norm_num only [sub_eq_add_neg,Int.reduceNeg,one_mul,mul_one,neg_mul,pow_zero,pow_one] at *
  field_simp [*]
  grobner

theorem rule36_nondegenerate_real : rule36_nondegenerate.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | n
  · have H := source.self_of_nhds
    simp [rule36_nondegenerate,rule36,Defined,eval,Interp.real,recEnv,hn] at H
  have en := (intValue?_eq _ _).1 hn
  have i2 : intValue? (env "n"+(-2:ℝ))=some (n+(-2)) := (intValue?_eq _ _).2 (by rw [en];push_cast;ring)
  have g0 := gs _ (show rule36.conditions[0]! ∈ rule36_nondegenerate.conditions by simp [rule36,rule36_nondegenerate])
  norm_num [rule36,Cond.Holds,Defined,eval,Interp.real] at g0
  have g1 := gs _ (show rule36.conditions[1]! ∈ rule36_nondegenerate.conditions by simp [rule36,rule36_nondegenerate])
  norm_num [rule36,Cond.Holds,Defined,eval,Interp.real] at g1
  have bound : 2 < n := by rw [en] at g1;exact_mod_cast g1
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rule36_nondegenerate.conditions by simp [rule36_nondegenerate,rule36])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have point (z:ℝ) (hw:Defined .real (Function.update env "x" z) rule36.body) :
      0<((env "a")+(env "b")*(Fn.csc (env "e"+env "f"*z))) ∧ (Real.sin (env "e"+env "f"*z))≠0 ∧ (n<0 → (env "d"*Fn.csc (env "e"+env "f"*z))≠0) := by
    norm_num [rule36_nondegenerate,rule36,Defined,eval,Interp.real,recEnv,hn,i2] at hw
    have nonneg : 0≤((env "a")+(env "b")*(Fn.csc (env "e"+env "f"*z))) := by tauto
    have sq : Real.sqrt ((env "a")+(env "b")*(Fn.csc (env "e"+env "f"*z)))≠0 := by tauto
    exact ⟨(Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm sq))),(by tauto),(by grind)⟩
  have H := point t source.self_of_nhds
  have hab : env "a"^2=env "b"^2 := by linarith
  have hb : env "b"≠0 := by
    intro b
    have a : env "a"=0 := by rw [b] at hab;simpa using hab
    have h := H.1
    simp [a,b] at h
  have hN : (2*(env "n") - 3)≠0 := by linarith
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule36,rule36_nondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z hz
    have h := point z hz
    have sq := (Real.sqrt_pos.mpr h.1).ne'
    norm_num [rule36_nondegenerate,rule36,Defined,eval,Interp.real,recEnv,hn,i2] at hz ⊢
    grind
  · filter_upwards [source] with z hz
    have h := point z hz
    have sq := (Real.sqrt_pos.mpr h.1).ne'
    norm_num [rule36_nondegenerate,rule36,Defined,eval,Interp.real,recEnv,hn,i2] at hz ⊢
    grind
  · have slope := slopes _ (show rule36.integrals[0]! ∈ rule36_nondegenerate.integrals by simp [rule36,rule36_nondegenerate])
    norm_num [rule36_nondegenerate,rule36,Defined,eval,Interp.real,recEnv,hn,i2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ=>env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have cotD := OSR.Lp46Elementary.cotSlope phase H.2.1
    have varD := OSR.Lp46Elementary.cscSlope phase (env "d") H.2.1
    have binD := (OSR.Lp46Elementary.cscSlope phase (env "b") H.2.1).const_add (env "a")
    have rootD := (Real.hasDerivAt_sqrt H.1.ne').comp t binD
    have qpos := Real.sqrt_pos.mpr H.1
    have powD := OSR.Lp41ShiftedPower.next_deriv varD (n+(-3)) (fun h => by dsimp; grind)
    rw [show (n+(-3))+1=n+(-2) by omega] at powD
    have denNZ : ((env "f")*(((2:ℝ)*(env "n"))+((-1:ℝ)*(3:ℝ)))*(Real.sqrt ((env "a")+(env "b")*(Fn.csc (env "e"+env "f"*t)))))≠0 := by dsimp;norm_num at *; grind
    have D := ((((cotD.const_mul ((-2:ℝ)*((env "d")^2))).mul powD).mul (lp52ElementaryRoot3_invSlope (rootD.const_mul ((env "f")*(((2:ℝ)*(env "n"))+((-1:ℝ)*(3:ℝ))))) denNZ))).add ((slope.const_mul (((env "d")^2)*(((env "b")*(((2:ℝ)*(env "n"))+((-1:ℝ)*(3:ℝ))))⁻¹))))
    convert D using 1
    all_goals try (funext z; dsimp [Function.comp]; ring)
    all_goals
      try simp only [Function.comp_apply,Pi.mul_apply,Pi.neg_apply,Pi.add_apply] at *
      try simp only [add_zero,zero_add,Int.cast_add,Int.cast_neg,Int.cast_one,Int.cast_ofNat] at *
      have st2 := OSR.Lp41ShiftedPower.next (env "d"*Fn.csc (env "e"+env "f"*t)) (n+(-3)) (fun h => by grind)
      rw [show (n+(-3))+1=(n+(-2)) by omega] at st2
      have st3 := OSR.Lp41ShiftedPower.next (env "d"*Fn.csc (env "e"+env "f"*t)) (n+(-2)) (fun h => by grind)
      rw [show (n+(-2))+1=(n+(-1)) by omega] at st3
      have st4 := OSR.Lp41ShiftedPower.next (env "d"*Fn.csc (env "e"+env "f"*t)) (n+(-1)) (fun h => by grind)
      rw [show (n+(-1))+1=n by omega] at st4
      simp only [st4,st3,st2]
      rw [←en]
      generalize hW : (env "d"*Fn.csc (env "e"+env "f"*t))^(n+(-3)) = W
      have A := lp52ElementaryRoot3_algebra (env "a") (env "b") (env "d") (env "f") (env "n") (Real.sin (env "e"+env "f"*t)) (Real.cos (env "e"+env "f"*t)) (Fn.csc (env "e"+env "f"*t)) (Real.sqrt ((env "a")+(env "b")*(Fn.csc (env "e"+env "f"*t)))) W hf qpos.ne' hN (Real.sq_sqrt H.1.le) (Real.sin_sq_add_cos_sq _) hab hb H.2.1 (by dsimp [Fn.csc];field_simp [H.2.1])
      simp only [Real.cot_eq_cos_div_sin,Fn.csc,one_div,div_eq_mul_inv,mul_inv_rev,Function.comp_apply] at *
      convert A.symm using 1 <;> ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000

theorem lp52ElementaryRoot4_invSlope {u:ℝ → ℝ} {j t:ℝ} (h:HasDerivAt u j t) (hn:u t≠0) :
    HasDerivAt (fun z=>(u z)⁻¹) (-j*((u t)⁻¹)^2) t := by
  convert h.inv hn using 1
  ring

theorem lp52ElementaryRoot4_algebra (a b d f N S C J Q W:ℝ) (hf:f≠0) (hQ:Q≠0) (hN:N≠0) (hsq:Q^2=(a+b*J)) (circle:S^2+C^2=1) (iso:a^2=b^2) (hb:b≠0) (hd:d≠0) (hs:S≠0) (hinv:J*S=1) :
    (((((-f/S^2)*(W*(d*J)^1))+((C*J)*((N+(0))*(W*(d*J)^0)*((d*J)*(-f*(C*J))))))*((f*N*Q)⁻¹))+(((C*J)*(W*(d*J)^1))*(-((f*N)*((1/(2*Q))*((b*J)*(-f*(C*J)))))*((f*N*Q)⁻¹)^2))) + ((1:ℝ)*(((2:ℝ)*b*d*N)⁻¹))*((W*(d*J)^2)*(a+(b*(((2:ℝ)*N)+(1:ℝ))*J))*(Q⁻¹))=((W*(d*J)^1)*(Q⁻¹)) := by
  norm_num only [sub_eq_add_neg,Int.reduceNeg,one_mul,mul_one,neg_mul,pow_zero,pow_one] at *
  field_simp [*]
  grobner

theorem rule37_nondegenerate_real : rule37_nondegenerate.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | n
  · have H := source.self_of_nhds
    simp [rule37_nondegenerate,rule37,Defined,eval,Interp.real,recEnv,hn] at H
  have en := (intValue?_eq _ _).1 hn
  have i5 : intValue? (env "n"+(1:ℝ))=some (n+(1)) := (intValue?_eq _ _).2 (by rw [en];push_cast;ring)
  have g0 := gs _ (show rule37.conditions[0]! ∈ rule37_nondegenerate.conditions by simp [rule37,rule37_nondegenerate])
  norm_num [rule37,Cond.Holds,Defined,eval,Interp.real] at g0
  have g1 := gs _ (show rule37.conditions[1]! ∈ rule37_nondegenerate.conditions by simp [rule37,rule37_nondegenerate])
  norm_num [rule37,Cond.Holds,Defined,eval,Interp.real] at g1
  have bound : n < 0 := by rw [en] at g1;exact_mod_cast g1
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rule37_nondegenerate.conditions by simp [rule37_nondegenerate,rule37])
  norm_num [Cond.Holds,Defined,eval,Interp.real] at hf
  have point (z:ℝ) (hw:Defined .real (Function.update env "x" z) rule37.body) :
      0<((env "a")+(env "b")*(Fn.csc (env "e"+env "f"*z))) ∧ (Real.sin (env "e"+env "f"*z))≠0 ∧ (n<0 → (env "d"*Fn.csc (env "e"+env "f"*z))≠0) := by
    norm_num [rule37_nondegenerate,rule37,Defined,eval,Interp.real,recEnv,hn,i5] at hw
    have nonneg : 0≤((env "a")+(env "b")*(Fn.csc (env "e"+env "f"*z))) := by tauto
    have sq : Real.sqrt ((env "a")+(env "b")*(Fn.csc (env "e"+env "f"*z)))≠0 := by tauto
    exact ⟨(Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm sq))),(by tauto),(by grind)⟩
  have H := point t source.self_of_nhds
  have hab : env "a"^2=env "b"^2 := by linarith
  have hb : env "b"≠0 := by
    intro b
    have a : env "a"=0 := by rw [b] at hab;simpa using hab
    have h := H.1
    simp [a,b] at h
  have hd : env "d"≠0 := (mul_ne_zero_iff.mp (H.2.2 (by omega))).1
  have hN : (env "n")≠0 := by linarith
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule37,rule37_nondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z hz
    have h := point z hz
    have sq := (Real.sqrt_pos.mpr h.1).ne'
    norm_num [rule37_nondegenerate,rule37,Defined,eval,Interp.real,recEnv,hn,i5] at hz ⊢
    grind
  · filter_upwards [source] with z hz
    have h := point z hz
    have sq := (Real.sqrt_pos.mpr h.1).ne'
    norm_num [rule37_nondegenerate,rule37,Defined,eval,Interp.real,recEnv,hn,i5] at hz ⊢
    grind
  · have slope := slopes _ (show rule37.integrals[0]! ∈ rule37_nondegenerate.integrals by simp [rule37,rule37_nondegenerate])
    norm_num [rule37_nondegenerate,rule37,Defined,eval,Interp.real,recEnv,hn,i5,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ=>env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have cotD := OSR.Lp46Elementary.cotSlope phase H.2.1
    have varD := OSR.Lp46Elementary.cscSlope phase (env "d") H.2.1
    have binD := (OSR.Lp46Elementary.cscSlope phase (env "b") H.2.1).const_add (env "a")
    have rootD := (Real.hasDerivAt_sqrt H.1.ne').comp t binD
    have qpos := Real.sqrt_pos.mpr H.1
    have powD := OSR.Lp41ShiftedPower.next_deriv varD (n+(-1)) (fun h => by dsimp; grind)
    rw [show (n+(-1))+1=n+(0) by omega] at powD
    simp only [add_zero] at powD
    have denNZ : ((env "f")*(env "n")*(Real.sqrt ((env "a")+(env "b")*(Fn.csc (env "e"+env "f"*t)))))≠0 := by dsimp;norm_num at *; grind
    have D := (((cotD.mul powD).mul (lp52ElementaryRoot4_invSlope (rootD.const_mul ((env "f")*(env "n"))) denNZ))).add ((slope.const_mul ((1:ℝ)*(((2:ℝ)*(env "b")*(env "d")*(env "n"))⁻¹))))
    convert D using 1
    all_goals try (funext z; dsimp [Function.comp]; ring)
    all_goals
      try simp only [Function.comp_apply,Pi.mul_apply,Pi.neg_apply,Pi.add_apply] at *
      try simp only [add_zero,zero_add,Int.cast_add,Int.cast_neg,Int.cast_one,Int.cast_ofNat] at *
      have st4 := OSR.Lp41ShiftedPower.next (env "d"*Fn.csc (env "e"+env "f"*t)) (n+(-1)) (fun h => by grind)
      rw [show (n+(-1))+1=n by omega] at st4
      have st5 := OSR.Lp41ShiftedPower.next (env "d"*Fn.csc (env "e"+env "f"*t)) n (fun h => by grind)
      simp only [st5,st4]
      rw [←en]
      generalize hW : (env "d"*Fn.csc (env "e"+env "f"*t))^(n+(-1)) = W
      have A := lp52ElementaryRoot4_algebra (env "a") (env "b") (env "d") (env "f") (env "n") (Real.sin (env "e"+env "f"*t)) (Real.cos (env "e"+env "f"*t)) (Fn.csc (env "e"+env "f"*t)) (Real.sqrt ((env "a")+(env "b")*(Fn.csc (env "e"+env "f"*t)))) W hf qpos.ne' hN (Real.sq_sqrt H.1.le) (Real.sin_sq_add_cos_sq _) hab hb hd H.2.1 (by dsimp [Fn.csc];field_simp [H.2.1])
      simp only [Real.cot_eq_cos_div_sin,Fn.csc,one_div,div_eq_mul_inv,mul_inv_rev,Function.comp_apply] at *
      convert A.symm using 1 <;> ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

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
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_5_1_2_r26 with non-degeneracy conditions (numerically checked) -/
def rule26_nondegenerate : CRule where
  id := "integration.rubi_4_5_1_2_r26_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "d", "e", "f", "m", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0),
    .ge (.var "m") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 17828
  description := "RUBI 4.5.1.2 #26"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:26" "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#26"

/-- integration.rubi_4_5_1_2_r45 with non-degeneracy conditions (numerically checked) -/
def rule46_nondegenerate : CRule where
  id := "integration.rubi_4_5_1_2_r45_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:45"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "e", "f"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 13762
  description := "RUBI 4.5.1.2 #45"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:45" "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#45"

/-- integration.rubi_4_5_1_2_r49 with non-degeneracy conditions (numerically checked) -/
def rule50_nondegenerate : CRule where
  id := "integration.rubi_4_5_1_2_r49_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:49"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "m") (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 13361
  description := "RUBI 4.5.1.2 #49"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:49" "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#49"

/-- integration.rubi_4_5_1_2_r50 with non-degeneracy conditions (numerically checked) -/
def rule51_nondegenerate : CRule where
  id := "integration.rubi_4_5_1_2_r50_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:50"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.app2 .add (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.var "m") (.int 2))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)]
  priority := 13516
  description := "RUBI 4.5.1.2 #50"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:50" "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#50"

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

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule46_nondegenerate_real : rule46_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule46_nondegenerate.conditions rule46_nondegenerate.body
    rule46_nondegenerate.result rule46_nondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rule46_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule46_nondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
        1 + env "a" * (env "b")⁻¹ * Real.sin (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rule46_nondegenerate, Defined, eval, Interp.real, Toolkit.intValue_real_neg_one, Fn.csc] at h
    obtain ⟨hsw, hne⟩ := h
    refine ⟨hsw, ?_⟩
    intro h0
    apply hne
    field_simp
    field_simp at h0
    linear_combination h0
  obtain ⟨hs0, hq0⟩ := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule46_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simpa [Defined, eval, Interp.real, Toolkit.intValue_real_neg_one, hb] using (hD w hw).2
  · filter_upwards with w
    simp [rule46_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hb]
  · simp only [rule46_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((1 + env "a" * (env "b")⁻¹ * Real.sin (env "e" + env "f" * t))⁻¹) t := by
      convert hΦ using 1
      simp [eval, Interp.real, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval Interp.real (recEnv env (rule46_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule46_nondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w := by
      funext w
      simp [rule46_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one]
    have hEF : eval Interp.real (Function.update env "x" t) rule46_nondegenerate.body =
        (Real.sin (env "e" + env "f" * t))⁻¹ *
          (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹)⁻¹ := by
      simp [rule46_nondegenerate, eval, Interp.real, Toolkit.intValue_real_neg_one, Fn.csc]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    generalize Real.sin (env "e" + env "f" * t) = S at hs0 hq0 ⊢
    have hq1 : env "b" + env "a" * S ≠ 0 := by
      intro h0; apply hq0; field_simp; linear_combination h0
    rw [show 1 + env "a" * (env "b")⁻¹ * S = (env "b" + env "a" * S) / env "b" by
      field_simp]
    rw [show env "a" + env "b" * S⁻¹ = (env "b" + env "a" * S) / S by field_simp; ring]
    generalize hE : env "b" + env "a" * S = D at hq1 ⊢
    field_simp

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule51_nondegenerate_real : rule51_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule51_nondegenerate.conditions rule51_nondegenerate.body
    rule51_nondegenerate.result rule51_nondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "a") ^ 2 + ((-1) * (env "b") ^ 2) ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rule51_nondegenerate])
  have hn0v : (env "a") ^ 2 + -(env "b") ^ 2 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rule51_nondegenerate])
  have hc2 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)) (by simp [rule51_nondegenerate])
  have hn2_0 : env "f" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, h0] at hc2
  have hn2_1 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, h0] at hc2
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule51_nondegenerate, Defined, eval, Interp.real, hkm, Toolkit.intValue_real_two, Fn.csc] at h
  have hb1 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rule51_nondegenerate])
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      rw [← (intValue?_eq _ _).1 hkm]
      simp [Cond.Holds, Defined, eval, Interp.real] at h
      linarith
    exact_mod_cast h'
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule51_nondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹)) ≠ 0) := by
    intro w h
    simp [rule51_nondegenerate, Defined, eval, Interp.real, hkm, Toolkit.intValue_real_two, Fn.csc] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule51_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, em1, Fn.csc] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule51_nondegenerate, Defined, eval, recEnv, Interp.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        Fn.csc] at h hn0 hn2_0 hn2_1 ⊢
    tauto
  · simp only [rule51_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((Real.sin ((env "e" + (env "f" * t))))⁻¹ *
        ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 1)) *
        ((env "b" * (env "m" + 1)) +
        ((((-1) * env "a") * (env "m" + 2)) * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) t := by
      convert hΦ using 1
      simp [eval, Interp.real, em1, Fn.csc, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule51_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule51_nondegenerate.result) =
            fun w => (((env "a" *
            (Real.cos ((env "e" + (env "f" * w))) / Real.sin ((env "e" + (env "f" * w))))) *
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹))) ^ (m + 1)) *
            (((env "f" * (env "m" + 1)) * ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))))⁻¹) +
            ((-1) * (((env "m" + 1) * ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))))⁻¹) * Φ "I1" w := by
      funext w
      simp [rule51_nondegenerate, eval, recEnv, Interp.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, Fn.csc,
          Real.cot_eq_cos_div_sin, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule51_nondegenerate.body =
        ((Real.sin ((env "e" + (env "f" * t))))⁻¹) ^ 2 *
        ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m) := by
      simp [rule51_nondegenerate, eval, Interp.real, hkm, Toolkit.intValue_real_two, Fn.csc]
    rw [hfun, hEF]
    obtain ⟨hs0, hB0⟩ := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (env "a")).mul (((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).div ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))) hs0)).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (hdz (m + 1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).inv hs0))))).mul (hasDerivAt_const t ((((env "f" * (env "m" + 1)) * ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.inv_apply,

      add_sub_cancel_right]
    have hn2_1c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn2_1
    rw [(intValue?_eq _ _).1 hkm] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "a"^2*S - 2*env "a"*env "b") * hP
    · have hdm : (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ m -
        1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ m =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
            1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 1) =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
            1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 2) =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
            1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) = P
      generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "a"^3*env "f"*P*S^2 - env "a"^2*env "b"*env "f"*P*S*((m : ℤ) : ℝ) -
          3*env "a"^2*env "b"*env "f"*P*S - env "a"*env "b"^2*env "f"*P*((m : ℤ) : ℝ) -
          2*env "a"*env "b"^2*env "f"*P) * hP

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule26_nondegenerate_real : rule26_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule26_nondegenerate.conditions rule26_nondegenerate.body
    rule26_nondegenerate.result rule26_nondegenerate.integrals
  intro env hc t hF
  have hr0 : (env "a") ^ 2 + ((-1) * (env "b") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rule26_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] at h
    linear_combination h
  have hr1 : (env "m" + env "n") + 1 - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)) (by simp [rule26_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hc3 :=
      hc (.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule26_nondegenerate])
  have hn3_0 : env "f" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hc4 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule26_nondegenerate])
  have hn4_0 : env "b" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc4
  have hn4_1 : env "d" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc4
  have hn4_2 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc4
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule26_nondegenerate, Defined, eval, Interp.real, hkm, Fn.csc] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule26_nondegenerate, Defined, eval, Interp.real, hkm, hkk, Fn.csc] at h
  have hb2 : -1 < m := by
    have h := hc (.ge (.var "m") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1))))) (by simp [rule26_nondegenerate])
    have h' : (-1 : ℝ) < ((m : ℤ) : ℝ) := by
      rw [← (intValue?_eq _ _).1 hkm]
      simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_neg_one] at h
      rcases h with h | h <;> linarith
    exact_mod_cast h'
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
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule26_nondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹)) ≠ 0) ∧
          (k < 0 → (env "d" * (Real.sin ((env "e" + (env "f" * w))))⁻¹) ≠ 0) := by
    intro w h
    simp [rule26_nondegenerate, Defined, eval, Interp.real, hkm, hkk, Fn.csc] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule26_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, hkm, emk1, Fn.csc] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule26_nondegenerate, Defined, eval, recEnv, Interp.real, hkm, hkk, Toolkit.intValue_real_neg_one,
        Fn.csc] at h hn3_0 hn3_1 hn4_0 hn4_1 hn4_2 ⊢
    tauto
  · simp only [rule26_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m) *
        ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (k + 1)) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkm, emk1, Fn.csc, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule26_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule26_nondegenerate.result) =
            fun w => (((((-1) *
            (Real.cos ((env "e" + (env "f" * w))) / Real.sin ((env "e" + (env "f" * w))))) *
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹))) ^ (m)) *
            ((env "d" * (Real.sin ((env "e" + (env "f" * w))))⁻¹)) ^ (k)) *
            ((env "f" * (env "m" + 1)))⁻¹) +
            ((env "a" * env "m") * (((env "b" * env "d") * (env "m" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rule26_nondegenerate, eval, recEnv, Interp.real, hkm, hkk, Toolkit.intValue_real_neg_one, Fn.csc,
          Real.cot_eq_cos_div_sin, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule26_nondegenerate.body =
        ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m) *
        ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (k) := by
      simp [rule26_nondegenerate, eval, Interp.real, hkm, hkk, Fn.csc]
    rw [hfun, hEF]
    obtain ⟨hs0, hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t ((-1))).mul (((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).div ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))) hs0)).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).inv hs0))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k) _ (hdzk (k) (by omega))) ((hasDerivAt_const t (env "d")).mul (((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).inv hs0)))).mul (hasDerivAt_const t (((env "f" * (env "m" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.inv_apply]
    have hr1c : (((m : ℤ) : ℝ) + ((k : ℤ) : ℝ)) + 1 - (0) = 0 :=
        by rw [← (intValue?_eq _ _).1 hkm, ← (intValue?_eq _ _).1 hkk]; exact hr1
    have hn3_1c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn3_1
    have hn4_2c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn4_2
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        subst hk0
        simp only [zero_add, zero_sub, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (1) * hP + (0) * hr0 + (1 - S^2) * hr1c
      · subst hm0
        simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ k =
            ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (k - 1) *
            ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (k + 1) =
            ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (k - 1) *
            ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (k + 2) =
            ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (k - 1) *
            ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k]
        generalize ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (k - 1) = Pk
        generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (Pk*((k : ℤ) : ℝ) + Pk) * hP + (0) * hr0 + (-Pk*S^2 + Pk) * hr1c
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zero_sub, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ m -
            1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ m =
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
              1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 1) =
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
              1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 2) =
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
              1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        generalize ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) = Pm
        generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (env "a"*env "b"*Pm*S + env "b"^2*Pm*((m : ℤ) : ℝ) + env "b"^2*Pm) *
            hP + (Pm*S^2*((m : ℤ) : ℝ)) * hr0 +
            (-env "a"*env "b"*Pm*S^3 + env "a"*env "b"*Pm*S - env "b"^2*Pm*S^2 + env "b"^2*Pm) *
            hr1c
      · have hdmm : (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ m -
          1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ m =
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
              1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 1) =
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
              1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 2) =
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
              1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        have hdmk : (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ k =
            ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (k - 1) *
            ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (k + 1) =
            ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (k - 1) *
            ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (k + 2) =
            ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (k - 1) *
            ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) = Pm
        generalize ((env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (k - 1) = Pk
        generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (env "a"*env "b"*env "d"*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) +
            env "a"*env "b"*env "d"*env "f"*Pk*Pm*S +
            env "b"^2*env "d"*env "f"*Pk*Pm*((k : ℤ) : ℝ) +
            env "b"^2*env "d"*env "f"*Pk*Pm*((m : ℤ) : ℝ) + env "b"^2*env "d"*env "f"*Pk*Pm) * hP +
            (env "d"*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ)) * hr0 +
            (-env "a"*env "b"*env "d"*env "f"*Pk*Pm*S^3 + env "a"*env "b"*env "d"*env "f"*Pk*Pm*S -
            env "b"^2*env "d"*env "f"*Pk*Pm*S^2 + env "b"^2*env "d"*env "f"*Pk*Pm) * hr1c

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1000000 in
theorem rule50_nondegenerate_real : rule50_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule50_nondegenerate.conditions rule50_nondegenerate.body
    rule50_nondegenerate.result rule50_nondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "a") ^ 2 + ((-1) * (env "b") ^ 2) ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rule50_nondegenerate])
  have hn0v : (env "a") ^ 2 + -(env "b") ^ 2 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rule50_nondegenerate])
  have hc2 :=
      hc (.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule50_nondegenerate])
  have hn2_0 : env "f" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc2
  have hn2_1 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule50_nondegenerate, Defined, eval, Interp.real, hkm, Toolkit.intValue_real_two, Fn.csc] at h
  have hb1 : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule50_nondegenerate])
    have h' : (0 : ℝ) < ((m : ℤ) : ℝ) := by
      rw [← (intValue?_eq _ _).1 hkm]
      simp [Cond.Holds, Defined, eval, Interp.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule50_nondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹)) ≠ 0) := by
    intro w h
    simp [rule50_nondegenerate, Defined, eval, Interp.real, hkm, Toolkit.intValue_real_two, Fn.csc] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule50_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, emmm1, Fn.csc] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule50_nondegenerate, Defined, eval, recEnv, Interp.real, hkm, Toolkit.intValue_real_neg_one,
        Fn.csc] at h hn0 hn2_0 hn2_1 ⊢
    tauto
  · simp only [rule50_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((Real.sin ((env "e" + (env "f" * t))))⁻¹ *
        ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1)) *
        (env "b" + (env "a" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) t := by
      convert hΦ using 1
      simp [eval, Interp.real, emmm1, Fn.csc, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule50_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule50_nondegenerate.result) =
            fun w => ((((-1) *
            (Real.cos ((env "e" + (env "f" * w))) / Real.sin ((env "e" + (env "f" * w))))) *
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹))) ^ (m)) *
            ((env "f" * (env "m" + 1)))⁻¹) + (env "m" * ((env "m" + 1))⁻¹) * Φ "I1" w := by
      funext w
      simp [rule50_nondegenerate, eval, recEnv, Interp.real, hkm, Toolkit.intValue_real_neg_one, Fn.csc,
          Real.cot_eq_cos_div_sin, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule50_nondegenerate.body =
        ((Real.sin ((env "e" + (env "f" * t))))⁻¹) ^ 2 *
        ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m) := by
      simp [rule50_nondegenerate, eval, Interp.real, hkm, Toolkit.intValue_real_two, Fn.csc]
    rw [hfun, hEF]
    obtain ⟨hs0, hBm0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((-1))).mul (((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).div ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))) hs0)).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).inv hs0))))).mul (hasDerivAt_const t (((env "f" * (env "m" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.inv_apply]
    have hn2_1c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn2_1
    rw [(intValue?_eq _ _).1 hkm] at *
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd hb1 (by omega)
    · have hdmm : (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ m -
        1 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have e0m : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ m =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
            1) 1 hdmm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1m : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 1) =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
            1) 2 hdmm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2m : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 2) =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
            1) 3 hdmm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0m]
      generalize ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) = Pm
      generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (env "a"*env "f"*Pm*S + env "b"*env "f"*Pm*((m : ℤ) : ℝ) +
          env "b"*env "f"*Pm) * hP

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
open OSR OSR.Calculus

/-- `rubi4512r30` with the condition `f ≠ 0`. -/
def rule30_nondegenerate : CRule :=
  { rule30 with
    id := rule30.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .gt (.var "n") (.int 2),
    .or (.int (.app2 .mul (.int 2) (.var "m"))) (.int (.var "m")),
    .or (.int (.app2 .mul (.int 2) (.var "n"))) (.int (.var "m"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #30: raising `m` by 1 and lowering `n` by 2. -/
theorem rubi4512r30Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0)
    (ord2 : (∀ a, I.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
      ∀ a, I.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0) :
    AntiderivRecHoldsF I P "x" rule30_nondegenerate.conditions
      rule30_nondegenerate.body
        rule30_nondegenerate.result
      rule30_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule30_nondegenerate, rule30, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hl1, hl2, -, -, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 := ord2.2 _ hl2
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.fn Op1.csc (e + f * x)) (n + (-2)) :=
    hbd.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬2 * m + 1 = 0 := by grind
  have hg2 : ¬a = 0 := by grind
  have hg3 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc (e + f * v)) hbb.self_of_nhds
    (((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp'
    (f := fun v => d * I.fn Op1.csc (e + f * v)) hd2.self_of_nhds
    ((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.csc (e + f * t)) (m + 1) = P.pow
    (a + b * I.fn Op1.csc (e + f * t)) m * (a + b * I.fn Op1.csc (e + f * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * I.fn Op1.csc (e + f * t)) (n + (-2)) = P.pow (d * I.fn Op1.csc (e + f * t))
    n / (d * I.fn Op1.csc (e + f * t)) ^ 2 := by
    rw [K.pow_shift hbd0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + 1) = W1 at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) (n + (-2)) = W2 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W3 at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) n = W4 at *
  have hsc4 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  have hbd_d : d ≠ 0 := by
    rintro rfl
    simp at hbd0
  have hbd_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbd0
  generalize hw1 : 2 * m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule30_nondegenerate_fractional_real : rule30_nondegenerate.HoldsF
  .real :=
  rubi4512r30Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one Toolkit.real_ne_of_two_lt_or_lt_neg_two

theorem rule30_nondegenerate_fractional_complex : rule30_nondegenerate.HoldsF
  .complex :=
  rubi4512r30Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one Toolkit.complex_ne_of_two_lt_or_lt_neg_two

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus

/-- `rubi4512r31` with the condition `f ≠ 0`. -/
def rule31_nondegenerate : CRule :=
  { rule31 with
    id := rule31.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .or (.int (.app2 .mul (.int 2) (.var "m"))) (.int (.var "m")),
    .or (.int (.app2 .mul (.int 2) (.var "n"))) (.int (.var "m"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #31: raising `m` by 1. -/
theorem rubi4512r31Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule31_nondegenerate.conditions
      rule31_nondegenerate.body
        rule31_nondegenerate.result
      rule31_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule31_nondegenerate, rule31, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hl1, -, -, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬2 * m + 1 = 0 := by grind
  have hg2 : ¬a ^ 2 = 0 := by grind
  have hg3 : ¬a = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc (e + f * v)) hbb.self_of_nhds
    (((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp'
    (f := fun v => d * I.fn Op1.csc (e + f * v)) hbd.self_of_nhds
    ((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.csc (e + f * t)) (m + 1) = P.pow
    (a + b * I.fn Op1.csc (e + f * t)) m * (a + b * I.fn Op1.csc (e + f * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W2 at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) n = W3 at *
  have hsc3 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  have hbd_d : d ≠ 0 := by
    rintro rfl
    simp at hbd0
  have hbd_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbd0
  generalize hw1 : 2 * m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule31_nondegenerate_fractional_real : rule31_nondegenerate.HoldsF .real
  :=
  rubi4512r31Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule31_nondegenerate_fractional_complex : rule31_nondegenerate.HoldsF
  .complex :=
  rubi4512r31Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi4512r27` with the conditions `f ≠ 0` and `n ≠ 0`. -/
def rule27_nondegenerate : CRule :=
  { rule27 with
    id := rule27.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 1),
    .or (.gt (.int (-1)) (.var "n")) (.eq (.var "m") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))),
    .or (.gt (.int (-1)) (.var "n")) (.eq (.var "n") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1))))),
    .int (.app2 .mul (.int 2) (.var "m"))] ++ [.ne (.var "f") (.int 0), .ne
      (.var "n") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #27: lowering `m` by 2 and raising `n` by 1. -/
theorem rubi4512r27Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule27_nondegenerate.conditions
      rule27_nondegenerate.body
        rule27_nondegenerate.result
      rule27_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule27_nondegenerate, rule27, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hl1, -, -, hi1, hn1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.csc (e + f * x)) (m + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.fn Op1.csc (e + f * x)) (n + 1) :=
    hbd.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc (e + f * v)) hd1.self_of_nhds
    (((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp'
    (f := fun v => d * I.fn Op1.csc (e + f * v)) hbd.self_of_nhds
    ((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.csc (e + f * t)) (m + (-2)) = P.pow
    (a + b * I.fn Op1.csc (e + f * t)) m / (a + b * I.fn Op1.csc (e + f * t)) ^ 2 := by
    rw [K.pow_shift hbb0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (d * I.fn Op1.csc (e + f * t)) (n + 1) = P.pow (d * I.fn Op1.csc (e + f * t)) n
    * (d * I.fn Op1.csc (e + f * t)) ^ 1 :=
    K.pow_shift hbd0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + (-2)) = W1 at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) (n + 1) = W2 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W3 at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) n = W4 at *
  have hsc4 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  have hbd_d : d ≠ 0 := by
    rintro rfl
    simp at hbd0
  have hbd_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbd0
  field_simp
  subst hz2
  grind

theorem rule27_nondegenerate_fractional_real : rule27_nondegenerate.HoldsF .real
  :=
  rubi4512r27Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule27_nondegenerate_fractional_complex : rule27_nondegenerate.HoldsF
  .complex :=
  rubi4512r27Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi4512r32` with the condition `f ≠ 0`. -/
def rule32_nondegenerate : CRule :=
  { rule32 with
    id := rule32.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "n") (.int 1)] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #32: lowering `n` by 2. -/
theorem rubi4512r32Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule32_nondegenerate.conditions
      rule32_nondegenerate.body
        rule32_nondegenerate.result
      rule32_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule32_nondegenerate, rule32, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hl1, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.fn Op1.csc (e + f * x)) (n + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬f = 0 ∧ ¬a + b * I.fn Op1.csc (e + f * x) = 0 ∨ P.powDefined
    (f * (a + b * I.fn Op1.csc (e + f * x))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd] with x hba hbb hbc hbd
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_of_closed_neg_one hbd
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => d * I.fn Op1.csc (e + f * v)) hd1.self_of_nhds
    ((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).fun_mul (((((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_csc fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).const_mul _).fun_inv
    (by grind))).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d * I.fn Op1.csc (e + f * t)) (n + (-2)) = P.pow (d * I.fn Op1.csc (e + f * t))
    n / (d * I.fn Op1.csc (e + f * t)) ^ 2 := by
    rw [K.pow_shift hbb0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) (n + (-2)) = W1 at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) n = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hbb_d : d ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hz4 : a + b * sn1⁻¹ = z4 at *
  field_simp
  subst hz4
  grind

theorem rule32_nondegenerate_fractional_real : rule32_nondegenerate.HoldsF .real
  :=
  rubi4512r32Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule32_nondegenerate_fractional_complex : rule32_nondegenerate.HoldsF
  .complex :=
  rubi4512r32Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi4512r28` with the condition `f ≠ 0`. -/
def rule28_nondegenerate : CRule :=
  { rule28 with
    id := rule28.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0),
    .int (.app2 .mul (.int 2) (.var "m"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #28: lowering `m` by 2. -/
theorem rubi4512r28Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule28_nondegenerate.conditions
      rule28_nondegenerate.body
        rule28_nondegenerate.result
      rule28_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule28_nondegenerate, rule28, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hl1, hn1, hi1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.csc (e + f * x)) (m + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc (e + f * v)) hd1.self_of_nhds
    (((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp'
    (f := fun v => d * I.fn Op1.csc (e + f * v)) hbd.self_of_nhds
    ((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.csc (e + f * t)) (m + (-2)) = P.pow
    (a + b * I.fn Op1.csc (e + f * t)) m / (a + b * I.fn Op1.csc (e + f * t)) ^ 2 := by
    rw [K.pow_shift hbb0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + (-2)) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W2 at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) n = W3 at *
  have hsc3 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  have hbd_d : d ≠ 0 := by
    rintro rfl
    simp at hbd0
  have hbd_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbd0
  generalize hw1 : m + n + -1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule28_nondegenerate_fractional_real : rule28_nondegenerate.HoldsF .real
  :=
  rubi4512r28Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule28_nondegenerate_fractional_complex : rule28_nondegenerate.HoldsF
  .complex :=
  rubi4512r28Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi4512r33` with the condition `f ≠ 0`. -/
def rule33_nondegenerate : CRule :=
  { rule33 with
    id := rule33.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int 0) (.var "n")] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #33: rewriting as another integral. -/
theorem rubi4512r33Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule33_nondegenerate.conditions
      rule33_nondegenerate.body
        rule33_nondegenerate.result
      rule33_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule33_nondegenerate, rule33, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬a ^ 2 = 0 := by grind
  have hg2 : ¬a = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬f = 0 ∧ ¬a + b * I.fn Op1.csc (e + f * x) = 0 ∨ P.powDefined
    (f * (a + b * I.fn Op1.csc (e + f * x))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd] with x hba hbb hbc hbd
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_of_closed_neg_one hbd
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => d * I.fn Op1.csc (e + f * v)) hbb.self_of_nhds
    ((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).fun_mul (((((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_csc fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).const_mul _).fun_inv
    (by grind))).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  clear hba hbb hbc hbd h1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) n = W1 at *
  have hsc1 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hbb_d : d ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hz4 : a + b * sn1⁻¹ = z4 at *
  field_simp
  subst hz4
  grind

theorem rule33_nondegenerate_fractional_real : rule33_nondegenerate.HoldsF .real
  :=
  rubi4512r33Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule33_nondegenerate_fractional_complex : rule33_nondegenerate.HoldsF
  .complex :=
  rubi4512r33Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi4512r34` with the condition `f ≠ 0`. -/
def rule34_nondegenerate : CRule :=
  { rule34 with
    id := rule34.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #34: lowering `n` by 1. -/
theorem rubi4512r34Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule34_nondegenerate.conditions
      rule34_nondegenerate.body
        rule34_nondegenerate.result
      rule34_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule34_nondegenerate, rule34, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.fn Op1.csc (e + f * x)) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, (¬a = 0 ∧ ¬f = 0) ∧ ¬a + b * I.fn Op1.csc (e + f * x) = 0 ∨ P.powDefined
    (a * f * (a + b * I.fn Op1.csc (e + f * x))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd] with x hba hbb hbc hbd
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_of_closed_neg_one hbd
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => d * I.fn Op1.csc (e + f * v)) hd1.self_of_nhds
    ((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).fun_mul (((((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_csc fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).const_mul _).fun_inv
    (by grind))).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d * I.fn Op1.csc (e + f * t)) (n + (-1)) = P.pow (d * I.fn Op1.csc (e + f * t))
    n / (d * I.fn Op1.csc (e + f * t)) ^ 1 := by
    rw [K.pow_shift hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) (n + (-1)) = W1 at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) n = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hbb_d : d ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hz4 : a + b * sn1⁻¹ = z4 at *
  field_simp
  subst hz4
  grind

theorem rule34_nondegenerate_fractional_real : rule34_nondegenerate.HoldsF .real
  :=
  rubi4512r34Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule34_nondegenerate_fractional_complex : rule34_nondegenerate.HoldsF
  .complex :=
  rubi4512r34Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi4512r44` with the condition `f ≠ 0`. -/
def rule44_nondegenerate : CRule :=
  { rule44 with
    id := rule44.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 1),
    .int (.app2 .mul (.int 2) (.var "m"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #44: lowering `m` by 2. -/
theorem rubi4512r44Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule44_nondegenerate.conditions
      rule44_nondegenerate.body
        rule44_nondegenerate.result
      rule44_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule44_nondegenerate, rule44, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, hi1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.csc (e + f * x)) (m + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.csc (e + f * x)) (m + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬m = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc (e + f * v)) hd2.self_of_nhds
    (((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.csc (e + f * t)) (m + (-1)) = P.pow
    (a + b * I.fn Op1.csc (e + f * t)) m / (a + b * I.fn Op1.csc (e + f * t)) ^ 1 := by
    rw [K.pow_shift hbb0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a + b * I.fn Op1.csc (e + f * t)) (m + (-2)) = P.pow
    (a + b * I.fn Op1.csc (e + f * t)) m / (a + b * I.fn Op1.csc (e + f * t)) ^ 2 := by
    rw [K.pow_shift hbb0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + (-1)) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + (-2)) = W2 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W3 at *
  have hsc3 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule44_nondegenerate_fractional_real : rule44_nondegenerate.HoldsF .real
  :=
  rubi4512r44Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule44_nondegenerate_fractional_complex : rule44_nondegenerate.HoldsF
  .complex :=
  rubi4512r44Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi4512r47` with the condition `f ≠ 0`. -/
def rule48_nondegenerate : CRule :=
  { rule48 with
    id := rule48.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .int (.app2 .mul (.int 2) (.var "m"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #47: raising `m` by 1. -/
theorem rubi4512r47Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule48_nondegenerate.conditions
      rule48_nondegenerate.body
        rule48_nondegenerate.result
      rule48_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule48_nondegenerate, rule48, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, hi1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc (e + f * v)) hd1.self_of_nhds
    (((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.csc (e + f * t)) (m + 1) = P.pow
    (a + b * I.fn Op1.csc (e + f * t)) m * (a + b * I.fn Op1.csc (e + f * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rule48_nondegenerate_fractional_real : rule48_nondegenerate.HoldsF .real
  :=
  rubi4512r47Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule48_nondegenerate_fractional_complex : rule48_nondegenerate.HoldsF
  .complex :=
  rubi4512r47Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #35: splitting into two integrals. -/
theorem rubi4512r35_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (hp : HalfPow I P) (ic : InvCalc I) (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule35.conditions
      rule35.body rule35.result
      rule35.integrals := by
  intro env hcs t hF
  simp [rule35, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [Toolkit.not_exists_toInt_three_halves I, false_or] at *
  simp only [hp.pow_three, hp.def_three, Filter.eventually_and] at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  have he1 := hcs
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hbd0 := fc.csc_ne _ hbd.self_of_nhds
  have hbe2 := ic.root_sq _ hbe.self_of_nhds
  have hbfu0 := ic.radicand_ne hbe.self_of_nhds (K.ne_of_closed_neg_one hbf.self_of_nhds)
  have hbf0 := K.ne_of_closed_neg_one hbf.self_of_nhds
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbf h1 h2
  simp only [fc.csc_eq] at *
  generalize I.root (a + b * (I.sin (e + f * t))⁻¹) 2 = z1 at *
  generalize I.root (d * (I.sin (e + f * t))⁻¹) 2 = z2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hbc_d : d ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  field_simp
  grind

theorem rule35_fractional_real : rule35.HoldsF .real :=
  rubi4512r35_holdsF Interp.real PowerExt.real PowerCalc.real HalfPow.real InvCalc.real FunCalc.real

theorem rule35_fractional_complex : rule35.HoldsF .complex :=
  rubi4512r35_holdsF Interp.complex PowerExt.complex PowerCalc.complex HalfPow.complex
    InvCalc.complex FunCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S4_5_10.rule8
  _root_.OSR.Rubi.S4_5_1_2.rule50
  _root_.OSR.Rubi.S4_5_10.rule5
  _root_.OSR.Rubi.S4_5_10.rule7
  _root_.OSR.Rubi.S4_5_10.rule9_listRule9
  _root_.OSR.Rubi.S4_5_1_2.rule2
  _root_.OSR.Rubi.S4_5_1_2.rule23
  _root_.OSR.Rubi.S4_5_1_2.rule51_listRule50
  _root_.OSR.Rubi.S4_5_1_2.rule54
  _root_.OSR.Rubi.S4_5_1_4.rule3_listRule3
  _root_.OSR.Rubi.S4_5_10.rule6
  _root_.OSR.Rubi.S4_5_1_2.rule1
  _root_.OSR.Rubi.S4_5_1_2.rule53
  _root_.OSR.Rubi.S4_5_1_2.rule7
  _root_.OSR.Rubi.S4_5_11.rule17_x
  _root_.OSR.Rubi.S4_5_11.rule18
  _root_.OSR.Rubi.S4_5_1_2.rule26
  _root_.OSR.Rubi.S4_5_1_2.rule55
  _root_.OSR.Rubi.S4_5_1_2.rule56
  _root_.OSR.Rubi.S4_5_1_3.rule4
  _root_.OSR.Rubi.S4_5_1_1.rule10
  _root_.OSR.Rubi.S4_5_1_1.rule12
  _root_.OSR.Rubi.S4_5_1_1.rule17
  _root_.OSR.Rubi.S4_5_1_1.rule20
  _root_.OSR.Rubi.S4_5_1_3.rule5
  _root_.OSR.Rubi.S4_5_1_4.rule10
  _root_.OSR.Rubi.S4_5_1_2.rule36
  _root_.OSR.Rubi.S4_5_1_2.rule37
  _root_.OSR.Rubi.S4_5_1_2.rule75
  _root_.OSR.Rubi.S4_5_1_2.rule78
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

theorem real_ord3 (a : ℝ) (h : Interp.real.lt a 0) : ¬a = 0 := by
  rintro rfl
  simp [Interp.real] at h

theorem complex_ord3 (a : ℂ) (h : Interp.complex.lt a 0) : ¬a = 0 := by
  rintro rfl
  simp [Interp.complex] at h

/-- 4.5.1.2 #26: raising `n` by 1. -/
theorem rubi4512r26Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" rule26_nondegenerate.conditions
      rule26_nondegenerate.body
      rule26_nondegenerate.result rule26_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule26_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨he1, he2, -, ⟨hn1, hn2⟩, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc (e + f * v))
    hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => d * I.fn Op1.csc (e + f * v)) hb4.self_of_nhds
    ((hcs').const_mul _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb40]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn Op1.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : m + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz2 hz4
    clear hn1 hn2 hn3 hn4 hn5 hb20 hb40
    grind
  · field_simp
    subst hw1 hz2 hz4
    clear hn1 hn2 hn3 hn4 hn5 hb20 hb40
    grind

theorem rule26_nondegenerate_fractional_real : rule26_nondegenerate.HoldsF .real :=
  rubi4512r26Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq Toolkit.hasDerivAt_real_csc_linear

theorem rule26_nondegenerate_fractional_complex : rule26_nondegenerate.HoldsF .complex :=
  rubi4512r26Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq Toolkit.hasDerivAt_complex_csc_linear

/-- 4.5.1.2 #36: lowering `n` by 2. -/
theorem r4512c36Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 → I.root u 2 ^ 2 = u ∧
      HasDerivAt (fun w => I.root w 2) ((2 * I.root u 2)⁻¹) u)
    (ord2 : (∀ a, I.lt a (-1) ∨ -1 = a → ¬2 * a + 1 = 0) ∧
      (∀ a, I.lt 2 a → ¬a + -1 = 0 ∧ ¬2 * a + -3 = 0) ∧
      (∀ a, I.lt a (-2⁻¹) → ¬2 * a + 1 = 0) ∧
      ∀ a b, I.lt 1 a → I.lt 0 b → ¬a + b + -1 = 0) :
    AntiderivRecHoldsF I P "x" rule36_nondegenerate.conditions
      rule36_nondegenerate.body
      rule36_nondegenerate.result rule36_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule36_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hz, hl, -, hf⟩ := hcs
  have hn := (ord2.2.1 _ hl).2
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.fn .csc (e + f * x)) n := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, I.fnDefined .csc (e + f * x) := by tauto
  have hr : ∀ᶠ x in 𝓝 t, I.rootDefined (a + b * I.fn .csc (e + f * x)) 2 := by tauto
  have hr1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * I.fn .csc (e + f * x)) 2 = 0 := by
    have h : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * I.fn .csc (e + f * x)) 2 = 0 ∨
        P.powDefined (I.root (a + b * I.fn .csc (e + f * x)) 2) (-1) := by tauto
    exact h.mono fun x h => K.ne_of_closed_neg_one h
  have hb3 := hb2.mono fun x h => cotd _ h
  obtain ⟨hR, hRd⟩ := root _ hr.self_of_nhds hr1.self_of_nhds
  have hR0 := hr1.self_of_nhds
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd0 := left_ne_zero_of_mul hb10
  have hu0 := right_ne_zero_of_mul hb10
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb1k := hb1.mono fun x h => Toolkit.powDefined_add_neg_three K h
  have hb : ¬b = 0 := by
    rintro rfl
    have ha : a = 0 := by simpa using hz
    exact pow_ne_zero 2 hR0 (by rw [hR]; simp [ha])
  have hg : ∀ᶠ x in 𝓝 t, (¬f = 0 ∧ ¬2 * n + -3 = 0) ∧ ¬I.root (a + b * I.fn .csc (e + f * x)) 2 = 0
    ∨
      P.powDefined (f * (2 * n + -3) * I.root (a + b * I.fn .csc (e + f * x)) 2) (-1) :=
    hr1.mono fun x h => Or.inl (by tauto)
  have hden : f * (2 * n + -3) * I.root (a + b * I.fn .csc (e + f * t)) 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hf hn) hR0
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb2.self_of_nhds
  have hsc := cscr _ hb2.self_of_nhds
  have hRt := hRd.comp t ((hcs'.const_mul b).const_add a)
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => d * I.fn .csc (e + f * v))
    hb1n.self_of_nhds (hcs'.const_mul _))).mul
      ((hRt.const_mul _).fun_inv hden)).neg.add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [K.pow_add_neg_two _ hb10]
  generalize P.pow (d * I.fn .csc (e + f * t)) n = V
  generalize I.root (a + b * I.fn .csc (e + f * t)) 2 = R at *
  generalize I.fn .csc (e + f * t) = u at *
  generalize I.fn .cot (e + f * t) = C at *
  clear hRd hRt hcs' hco hden hg hb1 hb2 hb3 hr hr1
  generalize hw : 2 * n + -3 = w at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 hz)
  · field_simp
    subst hw
    grind
  · field_simp
    subst hw
    grind

theorem rule36_nondegenerate_fractional_real : rule36_nondegenerate.HoldsF .real :=
  r4512c36Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq Toolkit.hasDerivAt_real_csc_linear
    Toolkit.real_root_two_facts Toolkit.real_order_exclusions

theorem rule36_nondegenerate_fractional_complex : rule36_nondegenerate.HoldsF .complex :=
  r4512c36Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq
    Toolkit.hasDerivAt_complex_csc_linear Toolkit.complex_root_two_facts Toolkit.complex_order_exclusions

/-- 4.5.1.2 #37: raising `n` by 1. -/
theorem r4512c37Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 → I.root u 2 ^ 2 = u ∧
      HasDerivAt (fun w => I.root w 2) ((2 * I.root u 2)⁻¹) u)
    (ord3 : ∀ a, I.lt a 0 → ¬a = 0) :
    AntiderivRecHoldsF I P "x" rule37_nondegenerate.conditions
      rule37_nondegenerate.body
      rule37_nondegenerate.result rule37_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule37_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hz, hl, -, hf⟩ := hcs
  have hn := ord3 _ hl
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.fn .csc (e + f * x)) n := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, I.fnDefined .csc (e + f * x) := by tauto
  have hr : ∀ᶠ x in 𝓝 t, I.rootDefined (a + b * I.fn .csc (e + f * x)) 2 := by tauto
  have hr1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * I.fn .csc (e + f * x)) 2 = 0 := by
    have h : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * I.fn .csc (e + f * x)) 2 = 0 ∨
        P.powDefined (I.root (a + b * I.fn .csc (e + f * x)) 2) (-1) := by tauto
    exact h.mono fun x h => K.ne_of_closed_neg_one h
  have hb3 := hb2.mono fun x h => cotd _ h
  obtain ⟨hR, hRd⟩ := root _ hr.self_of_nhds hr1.self_of_nhds
  have hR0 := hr1.self_of_nhds
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd0 := left_ne_zero_of_mul hb10
  have hu0 := right_ne_zero_of_mul hb10
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb : ¬b = 0 := by
    rintro rfl
    have ha : a = 0 := by simpa using hz
    exact pow_ne_zero 2 hR0 (by rw [hR]; simp [ha])
  have hg : ∀ᶠ x in 𝓝 t, (¬f = 0 ∧ ¬n = 0) ∧ ¬I.root (a + b * I.fn .csc (e + f * x)) 2 = 0 ∨
      P.powDefined (f * n * I.root (a + b * I.fn .csc (e + f * x)) 2) (-1) :=
    hr1.mono fun x h => Or.inl (by tauto)
  have hden : f * n * I.root (a + b * I.fn .csc (e + f * t)) 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hf hn) hR0
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb2.self_of_nhds
  have hsc := cscr _ hb2.self_of_nhds
  have hRt := hRd.comp t ((hcs'.const_mul b).const_add a)
  refine (((hco.mul (K.hasDerivAt_comp' (f := fun v => d * I.fn .csc (e + f * v))
    hb1.self_of_nhds (hcs'.const_mul _))).mul
      ((hRt.const_mul _).fun_inv hden)).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (d * I.fn .csc (e + f * t)) n = V
  generalize I.root (a + b * I.fn .csc (e + f * t)) 2 = R at *
  generalize I.fn .csc (e + f * t) = u at *
  generalize I.fn .cot (e + f * t) = C at *
  clear hRd hRt hcs' hco hden hg hb1 hb2 hb3 hr hr1
  generalize hw : 2 * n + 1 = w at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 hz)
  · field_simp
    subst hw
    grind
  · field_simp
    subst hw
    grind

theorem rule37_nondegenerate_fractional_real : rule37_nondegenerate.HoldsF .real :=
  r4512c37Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq Toolkit.hasDerivAt_real_csc_linear
    Toolkit.real_root_two_facts real_ord3

theorem rule37_nondegenerate_fractional_complex : rule37_nondegenerate.HoldsF .complex :=
  r4512c37Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq
    Toolkit.hasDerivAt_complex_csc_linear Toolkit.complex_root_two_facts complex_ord3

/-- 4.5.1.2 #49: lowering `m` by 1. -/
theorem rubi4512r49Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" rule50_nondegenerate.conditions
      rule50_nondegenerate.body
      rule50_nondegenerate.result rule50_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule50_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, -, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc (e + f * v))
    hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hb20
  grind

theorem rule50_nondegenerate_fractional_real : rule50_nondegenerate.HoldsF .real :=
  rubi4512r49Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq Toolkit.hasDerivAt_real_csc_linear

theorem rule50_nondegenerate_fractional_complex : rule50_nondegenerate.HoldsF .complex :=
  rubi4512r49Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq Toolkit.hasDerivAt_complex_csc_linear

/-- 4.5.1.2 #50: raising `m` by 1. -/
theorem rubi4512r50Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" rule51_nondegenerate.conditions
      rule51_nondegenerate.body
      rule51_nondegenerate.result rule51_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule51_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, -, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.csc
    (e + f * v)) hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).add
    ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn Op1.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hn4 hb20
  grind

theorem rule51_nondegenerate_fractional_real : rule51_nondegenerate.HoldsF .real :=
  rubi4512r50Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq Toolkit.hasDerivAt_real_csc_linear

theorem rule51_nondegenerate_fractional_complex : rule51_nondegenerate.HoldsF .complex :=
  rubi4512r50Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq Toolkit.hasDerivAt_complex_csc_linear

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule29_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule29.conditions rule29.body rule29.result rule29.integrals := by
  refine L.reduction (derivative% rule29) rfl (by decide) fun env hc x hF => ?_
  simp only [rule29, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "d" = d,
      env "n" = n at *
  obtain ⟨hq1, Ho1, Ho2, Ho3, -, -, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + -1 * 1) (r := P.pow (d * I.fn .csc
      (e + f * x)) n * (d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + -1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + -1 * 1 + -1) (r := P.pow
      (d * I.fn .csc (e + f * x)) n * ((d * I.fn .csc (e + f * x)) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + 1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : 2 * m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 1 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * f * (2 * m + 1) ≠ 0 := by
    rw [show a * f * (2 * m + 1) = a * f * (2 * m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H1) (H3)) (hn1)
  have hn3 : a * b * (2 * m + 1) ≠ 0 := by
    rw [show a * b * (2 * m + 1) = a * b * (2 * m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H1) (H2)) (hn1)
  refine ⟨⟨⟨⟨H8, hp4.1⟩, H8, hp1.1⟩, H8⟩, ⟨⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H6)), H8, H7⟩, H8,
      hp1.1⟩, hn2⟩, hn3⟩, ⟨fun _ => FnDeriv.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H6)) rfl,
      fun _ => FnDeriv.csc L.fn H8 rfl⟩, fun _ => FnDeriv.csc L.fn H8 rfl⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (a + b * I.fn .csc (e + f * x)) m * P.pow (d * I.fn .csc
      (e + f * x)) n * b * (a * n + b * I.fn .csc (e + f * x) * m + b * I.fn .csc
      (e + f * x) * n))) / (a * I.fn .csc (e + f * x) * (2 * m + 1) * (a + b * I.fn .csc
      (e + f * x)))) (L.fn.cot_sq_csc (L.fn.csc_ne _ H6)) ?_
  refine eq_of_relation ((-(P.pow (a + b * I.fn .csc (e + f * x)) m * P.pow (d * I.fn .csc
      (e + f * x)) n * (a * n - a + b * I.fn .csc (e + f * x) * m + b * I.fn .csc
      (e + f * x) * n - b * I.fn .csc (e + f * x)))) / (a * b * I.fn .csc (e + f * x) *
      (2 * m + 1) * (a + b * I.fn .csc (e + f * x)))) hq1 ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H6)
  have hx2 : a + b * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn4 : 2 * m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (d * X1) n = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 2 * m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule29_fractional_real : rule29.HoldsF .real := rule29_reduction Laws.real .real

theorem rule29_fractional_complex : rule29.HoldsF .complex := rule29_reduction Laws.complex .complex

theorem rule38_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule38.conditions rule38.body rule38.result rule38.integrals := by
  refine L.reduction (derivative% rule38) rfl (by decide) fun env hc x hF => ?_
  simp only [rule38, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "d" = d,
      env "n" = n at *
  obtain ⟨hq1, Ho1, H1, ⟨k1, rfl⟩, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hn1 : I.fn .csc (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H10)
      (by linear_combination d * h)
  have hp1 := L.int_pow (v := d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜)) (r := I.fn .csc
      (e + f * x) ^ k1 * d ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (by
      rw [show d * I.fn .csc (e + f * x) = I.fn .csc (e + f * x) * d by ring, mul_zpow])
  have hz1 : I.fn .csc (e + f * x) ^ (k1 - 2) = I.fn .csc (e + f * x) ^ k1 * (I.fn .csc
      (e + f * x) ^ 2)⁻¹ := zpow_shift (n := k1) hn1 1 (-2) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : d ^ (k1 - 2) = d ^ k1 * (d ^ 2)⁻¹ := zpow_shift (n := k1) H6 1 (-2) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp2 := L.int_pow (v := d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) + -1 * 2) (r := I.fn .csc
      (e + f * x) ^ k1 * (I.fn .csc (e + f * x) ^ 2)⁻¹ * (d ^ k1 * (d ^ 2)⁻¹)) (k1 - 2)
      ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show d * I.fn .csc (e + f * x) = I.fn .csc (e + f * x) * d by ring, mul_zpow, hz1, hz2])
  have hp3 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + -1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hz3 : I.fn .csc (e + f * x) ^ (k1 - 3) = I.fn .csc (e + f * x) ^ k1 * (I.fn .csc
      (e + f * x) ^ 3)⁻¹ := zpow_shift (n := k1) hn1 1 (-3) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : d ^ (k1 - 3) = d ^ k1 * (d ^ 3)⁻¹ := zpow_shift (n := k1) H6 1 (-3) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.int_pow (v := d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) + -1 * 2 + -1) (r :=
      I.fn .csc (e + f * x) ^ k1 * (I.fn .csc (e + f * x) ^ 3)⁻¹ * (d ^ k1 * (d ^ 3)⁻¹)) (k1 - 3)
      ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show d * I.fn .csc (e + f * x) = I.fn .csc (e + f * x) * d by ring, mul_zpow, hz3, hz4])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨⟨H9, H8⟩, H9, hp2.1⟩, H9⟩, ⟨⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H7)), H9, H8⟩, H9,
      hp2.1⟩, mul_ne_zero (H4) (H1)⟩, mul_ne_zero (H3) (H1)⟩, ⟨fun _ => FnDeriv.cot L.fn
      (L.fn.cot_of _ (L.fn.csc_ne _ H7)) rfl, fun _ => FnDeriv.csc L.fn H9 rfl⟩,
      fun _ => FnDeriv.csc L.fn H9 rfl⟩, ?_⟩
  refine eq_of_relation ((P.pow (a + b * I.fn .csc (e + f * x)) m * I.fn .csc
      (e + f * x) ^ k1 * d ^ k1 * (a * (k1 : 𝕜) - a + b * I.fn .csc (e + f * x) * m + b * I.fn .csc
      (e + f * x) * (k1 : 𝕜) - b * I.fn .csc (e + f * x))) / (I.fn .csc (e + f * x) ^ 2 * (m +
      (k1 : 𝕜) - 1) * (a + b * I.fn .csc (e + f * x)))) (L.fn.cot_sq_csc (L.fn.csc_ne _ H7)) ?_
  refine eq_of_relation ((P.pow (a + b * I.fn .csc (e + f * x)) m * I.fn .csc
      (e + f * x) ^ k1 * d ^ k1 * m) / (b * I.fn .csc (e + f * x) * (m + (k1 : 𝕜) - 1) *
      (a + b * I.fn .csc (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  rw [show m + (k1 : 𝕜) - 1 = m + (k1 : 𝕜) + -1 * 1 by ring]
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize X1 ^ k1 = X3 at *
  generalize d ^ k1 = X4 at *
  generalize I.fn .cot (e + f * x) = X5 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : m + (k1 : 𝕜) + -1 * 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule38_fractional_real : rule38.HoldsF .real := rule38_reduction Laws.real

theorem rule38_fractional_complex : rule38.HoldsF .complex := rule38_reduction Laws.complex

end

end OSR.Rubi.S4_5_1_2

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S4_5_1_2.rule36_fractional_complex : OSR.Rubi.S4_5_1_2.rule36.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_5_1_2.rule36_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule36, OSR.Rubi.S4_5_1_2.rule36_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule36_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_5_1_2.rule36_fractional_real : OSR.Rubi.S4_5_1_2.rule36.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_5_1_2.rule36_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule36, OSR.Rubi.S4_5_1_2.rule36_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule36_nondegenerate_fractional_real

theorem OSR.Rubi.S4_5_1_2.rule36_real : OSR.Rubi.S4_5_1_2.rule36.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_5_1_2.rule36_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule36, OSR.Rubi.S4_5_1_2.rule36_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule36_nondegenerate_real

theorem OSR.Rubi.S4_5_1_2.rule37_fractional_complex : OSR.Rubi.S4_5_1_2.rule37.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_5_1_2.rule37_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule37, OSR.Rubi.S4_5_1_2.rule37_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule37_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_5_1_2.rule37_fractional_real : OSR.Rubi.S4_5_1_2.rule37.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_5_1_2.rule37_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule37, OSR.Rubi.S4_5_1_2.rule37_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule37_nondegenerate_fractional_real

theorem OSR.Rubi.S4_5_1_2.rule37_real : OSR.Rubi.S4_5_1_2.rule37.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_5_1_2.rule37_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule37, OSR.Rubi.S4_5_1_2.rule37_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule37_nondegenerate_real

theorem OSR.Rubi.S4_5_1_2.rule26_fractional_complex : OSR.Rubi.S4_5_1_2.rule26.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_5_1_2.rule26_nondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_5_1_2.rule26, OSR.Rubi.S4_5_1_2.rule26_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule26])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule26])
      have h2 := h (.ge (.var "m") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S4_5_1_2.rule26])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule26])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule26])
      have h5 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule26])
      have h6 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule26])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_5_1_2.rule26_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_5_1_2.rule26_fractional_real : OSR.Rubi.S4_5_1_2.rule26.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_5_1_2.rule26_nondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_5_1_2.rule26, OSR.Rubi.S4_5_1_2.rule26_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule26])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule26])
      have h2 := h (.ge (.var "m") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S4_5_1_2.rule26])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule26])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule26])
      have h5 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule26])
      have h6 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule26])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_5_1_2.rule26_nondegenerate_fractional_real

theorem OSR.Rubi.S4_5_1_2.rule26_real : OSR.Rubi.S4_5_1_2.rule26.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_5_1_2.rule26_nondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_5_1_2.rule26, OSR.Rubi.S4_5_1_2.rule26_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule26])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule26])
      have h2 := h (.ge (.var "m") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S4_5_1_2.rule26])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule26])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule26])
      have h5 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule26])
      have h6 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule26])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_5_1_2.rule26_nondegenerate_real

theorem OSR.Rubi.S4_5_1_2.rule27_fractional_complex : OSR.Rubi.S4_5_1_2.rule27.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_5_1_2.rule27_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule27, OSR.Rubi.S4_5_1_2.rule27_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule27_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_5_1_2.rule27_fractional_real : OSR.Rubi.S4_5_1_2.rule27.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_5_1_2.rule27_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule27, OSR.Rubi.S4_5_1_2.rule27_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule27_nondegenerate_fractional_real

theorem OSR.Rubi.S4_5_1_2.rule28_fractional_complex : OSR.Rubi.S4_5_1_2.rule28.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_5_1_2.rule28_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule28, OSR.Rubi.S4_5_1_2.rule28_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule28_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_5_1_2.rule28_fractional_real : OSR.Rubi.S4_5_1_2.rule28.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_5_1_2.rule28_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule28, OSR.Rubi.S4_5_1_2.rule28_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule28_nondegenerate_fractional_real

theorem OSR.Rubi.S4_5_1_2.rule30_fractional_complex : OSR.Rubi.S4_5_1_2.rule30.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_5_1_2.rule30_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule30, OSR.Rubi.S4_5_1_2.rule30_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule30_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_5_1_2.rule30_fractional_real : OSR.Rubi.S4_5_1_2.rule30.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_5_1_2.rule30_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule30, OSR.Rubi.S4_5_1_2.rule30_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule30_nondegenerate_fractional_real

theorem OSR.Rubi.S4_5_1_2.rule31_fractional_complex : OSR.Rubi.S4_5_1_2.rule31.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_5_1_2.rule31_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule31, OSR.Rubi.S4_5_1_2.rule31_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule31_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_5_1_2.rule31_fractional_real : OSR.Rubi.S4_5_1_2.rule31.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_5_1_2.rule31_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule31, OSR.Rubi.S4_5_1_2.rule31_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule31_nondegenerate_fractional_real

theorem OSR.Rubi.S4_5_1_2.rule32_fractional_complex : OSR.Rubi.S4_5_1_2.rule32.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_5_1_2.rule32_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule32, OSR.Rubi.S4_5_1_2.rule32_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule32_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_5_1_2.rule32_fractional_real : OSR.Rubi.S4_5_1_2.rule32.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_5_1_2.rule32_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule32, OSR.Rubi.S4_5_1_2.rule32_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule32_nondegenerate_fractional_real

theorem OSR.Rubi.S4_5_1_2.rule33_fractional_complex : OSR.Rubi.S4_5_1_2.rule33.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_5_1_2.rule33_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule33, OSR.Rubi.S4_5_1_2.rule33_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule33_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_5_1_2.rule33_fractional_real : OSR.Rubi.S4_5_1_2.rule33.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_5_1_2.rule33_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule33, OSR.Rubi.S4_5_1_2.rule33_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule33_nondegenerate_fractional_real

theorem OSR.Rubi.S4_5_1_2.rule34_fractional_complex : OSR.Rubi.S4_5_1_2.rule34.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_5_1_2.rule34_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule34, OSR.Rubi.S4_5_1_2.rule34_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule34_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_5_1_2.rule34_fractional_real : OSR.Rubi.S4_5_1_2.rule34.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_5_1_2.rule34_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule34, OSR.Rubi.S4_5_1_2.rule34_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule34_nondegenerate_fractional_real

theorem OSR.Rubi.S4_5_1_2.rule44_fractional_complex : OSR.Rubi.S4_5_1_2.rule44.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_5_1_2.rule44_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule44, OSR.Rubi.S4_5_1_2.rule44_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule44_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_5_1_2.rule44_fractional_real : OSR.Rubi.S4_5_1_2.rule44.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_5_1_2.rule44_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule44, OSR.Rubi.S4_5_1_2.rule44_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule44_nondegenerate_fractional_real

theorem OSR.Rubi.S4_5_1_2.rule46_real : OSR.Rubi.S4_5_1_2.rule46.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_5_1_2.rule46_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule46, OSR.Rubi.S4_5_1_2.rule46_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule46_nondegenerate_real

theorem OSR.Rubi.S4_5_1_2.rule48_fractional_complex : OSR.Rubi.S4_5_1_2.rule48.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_5_1_2.rule48_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule48, OSR.Rubi.S4_5_1_2.rule48_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule48_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_5_1_2.rule48_fractional_real : OSR.Rubi.S4_5_1_2.rule48.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_5_1_2.rule48_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_1_2.rule48, OSR.Rubi.S4_5_1_2.rule48_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_1_2.rule48_nondegenerate_fractional_real

theorem OSR.Rubi.S4_5_1_2.rule50_fractional_complex : OSR.Rubi.S4_5_1_2.rule50.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_5_1_2.rule50_nondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_5_1_2.rule50, OSR.Rubi.S4_5_1_2.rule50_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule50])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule50])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_5_1_2.rule50_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_5_1_2.rule50_fractional_real : OSR.Rubi.S4_5_1_2.rule50.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_5_1_2.rule50_nondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_5_1_2.rule50, OSR.Rubi.S4_5_1_2.rule50_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule50])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule50])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_5_1_2.rule50_nondegenerate_fractional_real

theorem OSR.Rubi.S4_5_1_2.rule50_real : OSR.Rubi.S4_5_1_2.rule50.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_5_1_2.rule50_nondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_5_1_2.rule50, OSR.Rubi.S4_5_1_2.rule50_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule50])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule50])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_5_1_2.rule50_nondegenerate_real

theorem OSR.Rubi.S4_5_1_2.rule51_listRule50_fractional_complex : OSR.Rubi.S4_5_1_2.rule51_listRule50.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_5_1_2.rule51_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [OSR.Rubi.S4_5_1_2.rule51_listRule50, OSR.Rubi.S4_5_1_2.rule51_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule51_listRule50])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S4_5_1_2.rule51_listRule50])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule51_listRule50])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule51_listRule50])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule51_listRule50])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_5_1_2.rule51_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_5_1_2.rule51_listRule50_fractional_real : OSR.Rubi.S4_5_1_2.rule51_listRule50.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_5_1_2.rule51_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [OSR.Rubi.S4_5_1_2.rule51_listRule50, OSR.Rubi.S4_5_1_2.rule51_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule51_listRule50])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S4_5_1_2.rule51_listRule50])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule51_listRule50])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule51_listRule50])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule51_listRule50])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_5_1_2.rule51_nondegenerate_fractional_real

theorem OSR.Rubi.S4_5_1_2.rule51_listRule50_real : OSR.Rubi.S4_5_1_2.rule51_listRule50.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_5_1_2.rule51_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [OSR.Rubi.S4_5_1_2.rule51_listRule50, OSR.Rubi.S4_5_1_2.rule51_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule51_listRule50])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S4_5_1_2.rule51_listRule50])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule51_listRule50])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule51_listRule50])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule51_listRule50])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_5_1_2.rule51_nondegenerate_real

theorem OSR.Rubi.S4_5_1_2.rule43_source_real : OSR.Rubi.S4_5_1_2.rule43_source.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_5_1_2.rule43_sourceNondegenerate) rfl [(.or (.ne (.var "f") (.int 0)) (.ne (.app2 .add (.app2 .mul (.var "a") (.app1 .sin (.var "e"))) (.var "b")) (.int 0)))]
    (by simp [OSR.Rubi.S4_5_1_2.rule43_source, OSR.Rubi.S4_5_1_2.rule43_sourceNondegenerate, OSR.Toolkit.Statements.Helpers.integrationRecovered_add, OSR.Toolkit.Statements.Helpers.integrationRecovered_pow, OSR.Toolkit.Statements.Helpers.integrationRecovered_v, OSR.Toolkit.Statements.Helpers.integrationRecovered_z, OSR.Toolkit.Statements.Helpers.integrationRecovered_mul, OSR.Handoff.Lp37TrigRepairs.Helpers.extra]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule43_source, OSR.Toolkit.Statements.Helpers.integrationRecovered_add, OSR.Toolkit.Statements.Helpers.integrationRecovered_pow, OSR.Toolkit.Statements.Helpers.integrationRecovered_v, OSR.Toolkit.Statements.Helpers.integrationRecovered_z, OSR.Toolkit.Statements.Helpers.integrationRecovered_mul])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule43_source, OSR.Toolkit.Statements.Helpers.integrationRecovered_add, OSR.Toolkit.Statements.Helpers.integrationRecovered_pow, OSR.Toolkit.Statements.Helpers.integrationRecovered_v, OSR.Toolkit.Statements.Helpers.integrationRecovered_z, OSR.Toolkit.Statements.Helpers.integrationRecovered_mul])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule43_source, OSR.Toolkit.Statements.Helpers.integrationRecovered_add, OSR.Toolkit.Statements.Helpers.integrationRecovered_pow, OSR.Toolkit.Statements.Helpers.integrationRecovered_v, OSR.Toolkit.Statements.Helpers.integrationRecovered_z, OSR.Toolkit.Statements.Helpers.integrationRecovered_mul])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_5_1_2.rule43_source, OSR.Toolkit.Statements.Helpers.integrationRecovered_add, OSR.Toolkit.Statements.Helpers.integrationRecovered_pow, OSR.Toolkit.Statements.Helpers.integrationRecovered_v, OSR.Toolkit.Statements.Helpers.integrationRecovered_z, OSR.Toolkit.Statements.Helpers.integrationRecovered_mul])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_5_1_2.rule43_sourceNondegenerate_real
