module

public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C7.S7_1.Lemmas
public import OSR.Rubi.C7.S7_1_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.InverseHyperbolic
public import OSR.Toolkit.InverseHyperbolicSine
public import OSR.Toolkit.Statements
public import OSRTest.Calculus
public import OSR.Toolkit.RealRule
public import OSR.Toolkit.WeightedPower

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_1_3

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

/-- No defined source and second residual can coexist in the integer-power interpreter. -/
theorem asinhLowerPower_no_residual (env:String→ℝ) (t w:ℝ)
    (F:Defined Interp.real (Function.update env "x" t) rule6.body)
    (H:Defined Interp.real (Function.update env "x" w) rule6.integrals[1]!.2) : False := by
  norm_num [rule6,Defined,eval,Interp.real] at F H
  have P : ∃ a,intValue? (env "p")=some a := by grind
  have J : ∃ b,intValue? (env "p"+-(1/2))=some b := by grind
  obtain ⟨a,ha⟩:=P
  obtain ⟨b,hb⟩:=J
  exact Toolkit.intHalfShift ha (Or.inr hb)

theorem asinhLowerPower_witness :
    (∀ g∈rule6.conditions,g.Holds .real (_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness true false)) ∧
    (∀ᶠ u in 𝓝 (0:ℝ),Defined Interp.real (Function.update (_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness true false) "x" u) rule6.body) ∧
    eval Interp.real (Function.update (_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness true false) "x" 0) rule6.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [rule6,Defined,eval,Interp.real,Cond.Holds,_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness]
  · filter_upwards [eventually_gt_nhds (by norm_num :(-1:ℝ)<0),eventually_lt_nhds (by norm_num :(0:ℝ)<1)] with z lo hi
    have pos : 0<1-z^2 := by nlinarith [mul_pos (by linarith:0<1+z) (by linarith:0<1-z)]
    have az : |z|≤1 := abs_le.mpr ⟨lo.le,hi.le⟩
    have nz : 1+ -(z^2)≠0 := by linarith
    have hypnz : 1+z^2≠0 := by positivity
    norm_num [rule6,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness,lo.le,hi.le,az,nz,hypnz,sq_nonneg]
  · norm_num [rule6,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness]

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule6_counterexample_real : ¬ rule6.Holds .real := by
  change ¬ AntiderivRecHolds Interp.real "x" rule6.conditions rule6.body rule6.result rule6.integrals
  apply not_antiderivRecHolds_integrand (I:=Interp.real) (_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness true false) 0 asinhLowerPower_witness.1 asinhLowerPower_witness.2.1
  exact ⟨rule6.integrals[1]!, by simp [rule6],asinhLowerPower_no_residual _ 0 0 asinhLowerPower_witness.2.1.self_of_nhds⟩

/-- No defined source and second residual can coexist in the integer-power interpreter. -/
theorem asinhRaisePower_no_residual (env:String→ℝ) (t w:ℝ)
    (F:Defined Interp.real (Function.update env "x" t) rule8.body)
    (H:Defined Interp.real (Function.update env "x" w) rule8.integrals[1]!.2) : False := by
  norm_num [rule8,Defined,eval,Interp.real] at F H
  have P : ∃ a,intValue? (env "p")=some a := by grind
  have J : ∃ b,intValue? (env "p"+(1/2))=some b := by grind
  obtain ⟨a,ha⟩:=P
  obtain ⟨b,hb⟩:=J
  exact Toolkit.intHalfShift ha (Or.inl hb)

theorem asinhRaisePower_witness :
    (∀ g∈rule8.conditions,g.Holds .real (_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness true true)) ∧
    (∀ᶠ u in 𝓝 (0:ℝ),Defined Interp.real (Function.update (_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness true true) "x" u) rule8.body) ∧
    eval Interp.real (Function.update (_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness true true) "x" 0) rule8.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [rule8,Defined,eval,Interp.real,Cond.Holds,_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness]
  · filter_upwards [eventually_gt_nhds (by norm_num :(-1:ℝ)<0),eventually_lt_nhds (by norm_num :(0:ℝ)<1)] with z lo hi
    have pos : 0<1-z^2 := by nlinarith [mul_pos (by linarith:0<1+z) (by linarith:0<1-z)]
    have az : |z|≤1 := abs_le.mpr ⟨lo.le,hi.le⟩
    have nz : 1+ -(z^2)≠0 := by linarith
    have hypnz : 1+z^2≠0 := by positivity
    norm_num [rule8,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness,lo.le,hi.le,az,nz,hypnz,sq_nonneg]
  · norm_num [rule8,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness]

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rule8_counterexample_real : ¬ rule8.Holds .real := by
  change ¬ AntiderivRecHolds Interp.real "x" rule8.conditions rule8.body rule8.result rule8.integrals
  apply not_antiderivRecHolds_integrand (I:=Interp.real) (_root_.OSR.Handoff.Lp51HyperBoundaries.Helpers.witness true true) 0 asinhRaisePower_witness.1 asinhRaisePower_witness.2.1
  exact ⟨rule8.integrals[1]!, by simp [rule8],asinhRaisePower_no_residual _ 0 0 asinhRaisePower_witness.2.1.self_of_nhds⟩

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule5_real : rule5.Holds .real := by
  change AntiderivRecHolds Interp.real "x" rule5.conditions rule5.body rule5.result rule5.integrals
  intro env gs t source
  have g0:=gs _ (show rule5.conditions[0]! ∈ rule5.conditions by simp [rule5])
  have g1:=gs _ (show rule5.conditions[1]! ∈ rule5.conditions by simp [rule5])
  norm_num [rule5,Defined,eval,Interp.real,Cond.Holds] at g0 g1
  rcases hn:intValue? (env "n") with _ | j
  · have hs:=source.self_of_nhds
    simp [rule5,Defined,eval,Interp.real,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have jpos : 0<j := by exact_mod_cast (show (0:ℝ)<(j:ℝ) by linarith)
  have hj : intValue? (env "n"+ -1)=some (j-1) := (intValue?_eq _ _).2 (by push_cast;linarith)
  have E : env "e"=env "d"*((env "c")^2) := by linarith
  have pos : 0<1+((env "c")^2)*t^2 := by positivity
  have hs:=source.self_of_nhds
  norm_num [rule5,Defined,eval,Interp.real,hn] at hs
  have q:0≤env "d"+env "e"*t^2 := by tauto
  have hd:0≤env "d" := by
    have H:0≤env "d"*(1+((env "c")^2)*t^2) := by convert q using 1;rw [E];ring
    exact nonneg_of_mul_nonneg_left H pos
  have rq := Toolkit.lp51HyperRootKernel_scaleRoot _ _ _ hd E
  let R : ℝ→ℝ := fun z=> Real.sqrt (1+((env "c")^2)*z^2)
  let P : ℝ→ℝ := fun z=> (env "a"+env "b"*Real.arsinh (env "c"*z))^j
  have rt : R t≠0 := (Real.sqrt_pos.mpr pos).ne'
  have cont:Continuous (fun z:ℝ=>1+((env "c")^2)*z^2) := by fun_prop
  have reg : ∀ᶠ z in 𝓝 t,0<1+((env "c")^2)*z^2 := (continuousAt_const (y:=0)).eventually_lt cont.continuousAt pos
  have line : HasDerivAt (fun z:ℝ=>env "c"*z) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have aD : HasDerivAt (fun y:ℝ=>env "a"+env "b"*Real.arsinh (env "c"*y)) (((env "b"*env "c"))/R t) t := by
    apply ((((Real.hasDerivAt_arsinh (env "c"*t)).comp t line).const_mul (env "b")).const_add (env "a")).congr_deriv
    dsimp [R]
    simp only [mul_pow,neg_mul,sub_eq_add_neg,div_eq_mul_inv]
    ring
  have pD : HasDerivAt P (((env "b"*env "c"))*env "n"*(env "a"+env "b"*Real.arsinh (env "c"*t))^(j-1)/R t) t := by
    apply ((hasDerivAt_zpow j (env "a"+env "b"*Real.arsinh (env "c"*t)) (Or.inr (by omega))).comp t aD).congr_deriv
    rw [en]
    ring
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro l hl
    simp only [rule5,List.mem_cons,List.not_mem_nil,or_false] at hl
    filter_upwards [reg,source] with z good hz
    have rpos := Real.sqrt_pos.mpr good
    have jn : ¬ j<0 := by omega
    have j1 : ¬ j-1<0 := by omega

    rcases hl with rfl | rfl <;> norm_num [rule5,Defined,eval,Interp.real,hn,hj,jn,j1,good.le,good.ne',rpos.ne'] at hz ⊢
  · filter_upwards [reg,source] with z good hz
    have rpos := Real.sqrt_pos.mpr good
    have jn : ¬ j<0 := by omega

    norm_num [rule5,Defined,eval,Interp.real,hn,recEnv,jn,good.le,good.ne',rpos.ne'] at hz ⊢;grind
  · have sr:=slopes _ (show rule5.integrals[0]!∈rule5.integrals by simp [rule5])
    have ss:=slopes _ (show rule5.integrals[1]!∈rule5.integrals by simp [rule5])
    norm_num [rule5,Defined,eval,Interp.real,hn,hj,recEnv] at sr ss ⊢
    have result := Toolkit.rootPartsKernel R P (Φ "I1") (Φ "I2") (Real.sqrt (env "d")) ((env "c")^2) ((env "b"*env "c")) (env "n")
      ((env "a"+env "b"*Real.arsinh (env "c"*t))^(j-1)) t rt (Real.sq_sqrt pos.le) (Toolkit.lp51HyperRootKernel_radicalSlope _ t pos) pD
      (by simpa only [sub_eq_add_neg] using sr)
      (by simpa only [P,R,neg_mul,div_eq_mul_inv] using ss)
    rw [rq t]
    apply result.congr_of_eventuallyEq
    filter_upwards [reg] with z hz
    have nz := (Real.sqrt_pos.mpr hz).ne'
    dsimp [R,P]
    rw [rq z]

    field_simp [nz]
    ring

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
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_7_1_3_r2 with non-degeneracy conditions (numerically checked) -/
def rule3_nondegenerate : CRule where
  id := "integration.rubi_7_1_3_r2_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n:2"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1))))
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 12305
  description := "RUBI 7.1.3 #2"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n:2" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n.m#2"

/-- integration.rubi_7_1_3_r7 with non-degeneracy conditions (numerically checked) -/
def rule9_nondegenerate : CRule where
  id := "integration.rubi_7_1_3_r7_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n:7"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.app1 .sech (.var "x"))))]
  substs := [("I1", (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.app2 .mul (.var "c") (.var "d")) (.int 0)]
  priority := 19374
  description := "RUBI 7.1.3 #7"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n:7" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n.m#7"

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

theorem rule9_nondegenerate_real : rule9_nondegenerate.Holds .real := by
  show AntiderivSubstHolds Interp.real "x" rule9_nondegenerate.conditions
    rule9_nondegenerate.body rule9_nondegenerate.result rule9_nondegenerate.integrals
    rule9_nondegenerate.substs
  intro env hc t hF
  have hrel : env "e" = env "c" ^ 2 * env "d" := by
    have h := hc (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")))
      (by simp [rule9_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  have hpos : 0 < env "n" := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rule9_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hW : env "c" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "c") (.var "d")) (.int 0)) (by simp [rule9_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule9_nondegenerate, Defined, eval, Interp.real, hkn] at h
  have hn : env "n" = (k : ℝ) := (intValue?_eq _ _).1 hkn
  have hk : 0 < k := by rw [hn] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule9_nondegenerate.body →
      env "d" + env "e" * w ^ 2 ≠ 0 := by
    intro w h
    simp [rule9_nondegenerate, Defined, eval, Interp.real, hkn, hk0, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h
    exact h
  have hD0 := hD t hF.self_of_nhds
  have hsub : substAt Interp.real env rule9_nondegenerate.substs "x" "I1" t =
      Real.arsinh (env "c" * t) := by
    simp [rule9_nondegenerate, substAt, eval, Interp.real]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rule9_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards with w
      intro g hg
      simp only [rule9_nondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined, eval, Interp.real]
    · filter_upwards with u
      simp [Defined, eval, Interp.real, hkn, hk0]
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rule9_nondegenerate, Defined, eval, Interp.real, substEnv, Toolkit.intValue_real_neg_one, hW]
    · simp only [rule9_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k *
            Fn.sech (Real.arsinh (env "c" * t))) (Real.arsinh (env "c" * t)) := by
        convert hΦ using 1 <;> simp [substAt, eval, Interp.real, hkn,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      have h := (hΦ'.comp t (Toolkit.hasDerivAt_arsinh_mul (env "c") t)).const_mul (env "c" * env "d")⁻¹
      have hfun : (fun w => eval Interp.real
          (substEnv Interp.real env (rule9_nondegenerate.integrals.map (·.1))
            rule9_nondegenerate.substs Φ "x" w) rule9_nondegenerate.result) =
          fun w => (env "c" * env "d")⁻¹ * Φ "I1" (Real.arsinh (env "c" * w)) := by
        funext w
        simp [rule9_nondegenerate, substEnv, substAt, eval, Interp.real, Toolkit.intValue_real_neg_one]
      rw [hfun]
      apply h.congr_deriv
      have hEF : eval Interp.real (Function.update env "x" t) rule9_nondegenerate.body =
          (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k * (env "d" + env "e" * t ^ 2)⁻¹ := by
        simp [rule9_nondegenerate, eval, Interp.real, hkn, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
      rw [hEF]
      have hQ : 0 < 1 + env "c" ^ 2 * t ^ 2 := by positivity
      have hS0 : Real.sqrt (1 + env "c" ^ 2 * t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
      have hS2 : Real.sqrt (1 + env "c" ^ 2 * t ^ 2) ^ 2 = 1 + env "c" ^ 2 * t ^ 2 :=
        Real.sq_sqrt hQ.le
      have hcz : env "c" ≠ 0 := left_ne_zero_of_mul hW
      have hd : env "d" ≠ 0 := right_ne_zero_of_mul hW
      rw [Fn.sech, Real.cosh_arsinh, mul_pow, hrel]
      have hD1 : env "d" + env "c" ^ 2 * env "d" * t ^ 2 ≠ 0 := by rwa [hrel] at hD0
      generalize (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k = R
      generalize Real.sqrt (1 + env "c" ^ 2 * t ^ 2) = S at hS0 hS2 ⊢
      field_simp
      rw [hS2]

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule3_nondegenerate_real : rule3_nondegenerate.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule3_nondegenerate.conditions rule3_nondegenerate.body
    rule3_nondegenerate.result
  intro env hc t hF
  have hrel : env "e" = env "c" ^ 2 * env "d" := by
    have h := hc (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")))
      (by simp [rule3_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  have hW : env "b" * env "c" * (env "n" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n")
      (.int 1))) (.int 0)) (by simp [rule3_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨⟨hb, hcz⟩, hn1⟩ := hW'
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule3_nondegenerate, Defined, eval, Interp.real, hkn] at h
  have hn : env "n" = (k : ℝ) := (intValue?_eq _ _).1 hkn
  have en1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [hn]; push_cast; ring)
  have hk1' : k + 1 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule3_nondegenerate.body →
      (k < 0 → env "a" + env "b" * Real.arsinh (env "c" * w) ≠ 0) ∧
        0 < env "d" + env "e" * w ^ 2 := by
    intro w h
    simp [rule3_nondegenerate, Defined, eval, Interp.real, hkn, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h
    refine ⟨h.1, ?_⟩
    have hs : Real.sqrt (env "d" + env "e" * w ^ 2) ≠ 0 := by tauto
    exact Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs))
  obtain ⟨hA0, hT0⟩ := hD t hF.self_of_nhds
  have hdpos : 0 < env "d" := by
    have h1 : 0 < 1 + env "c" ^ 2 * t ^ 2 := by positivity
    have : env "d" + env "e" * t ^ 2 = env "d" * (1 + env "c" ^ 2 * t ^ 2) := by
      rw [hrel]; ring
    rw [this] at hT0
    exact pos_of_mul_pos_left hT0 h1.le
  have hsd : Real.sqrt (env "d") ≠ 0 := (Real.sqrt_pos.mpr hdpos).ne'
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    obtain ⟨hAw, hTw⟩ := hD w hw
    have hS : 0 < 1 + env "c" ^ 2 * w ^ 2 := by positivity
    simp [rule3_nondegenerate, Defined, eval, Interp.real, en1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb, hcz, hn1, hS.le,
      hTw.le, hTw.ne']
    exact fun h => hAw (hk1' h)
  · have hfun : (fun w => eval Interp.real (Function.update env "x" w) rule3_nondegenerate.result) =
        fun w => (env "b" * env "c" * (env "n" + 1))⁻¹ * (Real.sqrt (env "d"))⁻¹ *
          (env "a" + env "b" * Real.arsinh (env "c" * w)) ^ (k + 1) := by
      funext w
      have hS0 : Real.sqrt (1 + env "c" ^ 2 * w ^ 2) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity)).ne'
      simp [rule3_nondegenerate, eval, Interp.real, en1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, S7_1.sqrt_factor hrel hdpos.le w,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      field_simp
    rw [hfun]
    have hA := ((Toolkit.hasDerivAt_arsinh_mul (env "c") t).const_mul (env "b")).const_add (env "a")
    have hor : env "a" + env "b" * Real.arsinh (env "c" * t) ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases hk : k < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hP := (hasDerivAt_zpow (k + 1) _ hor).comp t hA
    refine (hP.const_mul _).congr_deriv ?_
    have hEF : eval Interp.real (Function.update env "x" t) rule3_nondegenerate.body =
        (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k *
          (Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹ := by
      simp [rule3_nondegenerate, eval, Interp.real, hkn, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hEF, S7_1.sqrt_factor hrel hdpos.le t, show k + 1 - 1 = k by ring]
    have hkr : ((k + 1 : ℤ) : ℝ) = env "n" + 1 := by rw [hn]; push_cast; ring
    rw [hkr]
    have hS0 : Real.sqrt (1 + env "c" ^ 2 * t ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    generalize (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k = R
    field_simp

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.1.3 #2: closed form. -/
theorem rubi713r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivHoldsUnderF I P "x" rule3_nondegenerate.conditions
      rule3_nondegenerate.body rule3_nondegenerate.result := by
  intro env hcs t hF
  simp [rule3_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  subst he1
  have hban := ic.arcsinh_near (r := fun x => 1 + c ^ 2 * x ^ 2) hba (fun x => by ring)
  have hbar4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := hban.1
  have hbas4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  have hbdu0 := ic.radicand_ne hbc.self_of_nhds (K.ne_of_closed_neg_one hbd.self_of_nhds)
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hbar42 := ic.root_sq _ hbar4.self_of_nhds
  have hbas4u0 := ic.radicand_ne hbar4.self_of_nhds (K.ne_of_closed_neg_one hbas4.self_of_nhds)
  have hbas40 := K.ne_of_closed_neg_one hbas4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arcsinh (c * x)) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine ((((chain (f := fun v => 1 + c ^ 2 * v ^ 2) (ic.root _ hbar4.self_of_nhds hbas4u0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    ((chain (f := fun v => d + c ^ 2 * d * v ^ 2) (ic.root _ hbc.self_of_nhds hbdu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbd0)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arcsinh (c * v)) hd1.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arcsinh_at (r := 1 + c ^ 2 * t ^ 2) hba.self_of_nhds
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arcsinh (c * t)) (n + 1) = P.pow
    (a + b * I.fn Op1.arcsinh (c * t)) n * (a + b * I.fn Op1.arcsinh (c * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbar4 hbas4 hd1 hp1
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) n = W2 at *
  generalize I.root (d + c ^ 2 * d * t ^ 2) 2 = z1 at *
  generalize I.root (1 + c ^ 2 * t ^ 2) 2 = z2 at *
  generalize I.fn Op1.arcsinh (c * t) = z3 at *
  generalize hz2 : a + b * z3 = z2 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule3_nondegenerate_fractional_real : rule3_nondegenerate.HoldsF .real :=
  rubi713r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rule3_nondegenerate_fractional_complex : rule3_nondegenerate.HoldsF .complex :=
  rubi713r2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

/-- 7.1.3 #5: splitting into two integrals. -/
theorem asinhRootParts_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule5.conditions
      rule5.body rule5.result
      rule5.integrals := by
  intro env hcs t hF
  simp [rule5, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, ho1⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hbbn := ic.arcsinh_near (r := fun x => 1 + c ^ 2 * x ^ 2) hbb (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba2 := ic.root_sq _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne hbbr3.self_of_nhds (K.ne_of_closed_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_of_closed_neg_one hbbs3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arcsinh (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbr3, hbbs3] with x hba hbb hbc hbbr3 hbbs3
    have hbc0 := K.ne_zero _ _ hbc
    have hbbs30 := K.ne_of_closed_neg_one hbbs3
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  rcases eq_or_ne d 0 with rfl | hsp
  · have hz0 : I.root 0 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by simpa using hba2)
    simpa [hz0] using hasDerivAt_const t (0 : 𝕜)
  refine ((((((hasDerivAt_id' t).fun_mul (chain (f := fun v => d + c ^ 2 * d * v ^ 2)
    (ic.root _ hba.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arcsinh (c * v))
    hbc.self_of_nhds (((chain (f := fun v => c * v) (ic.arcsinh_at (r := 1 + c ^ 2 * t ^ 2)
    hbb.self_of_nhds (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add
    _))).mul_const _).fun_add (((((chain (f := fun v => d + c ^ 2 * d * v ^ 2)
    (ic.root _ hba.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_mul ((chain (f := fun v => 1 + c ^ 2 * v ^ 2) (ic.root _ hbbr3.self_of_nhds hbbs3u0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbbs30)).const_mul
    _).fun_mul h1).fun_neg)).fun_add ((((chain (f := fun v => d + c ^ 2 * d * v ^ 2)
    (ic.root _ hba.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_mul ((chain (f := fun v => 1 + c ^ 2 * v ^ 2) (ic.root _ hbbr3.self_of_nhds hbbs3u0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbbs30)).const_mul
    _).fun_mul h2)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arcsinh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn Op1.arcsinh (c * t)) n / (a + b * I.fn Op1.arcsinh (c * t)) ^ 1 := by
    rw [K.pow_shift hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1]
  clear hba hbb hbc hbbr3 hbbs3 hd1 h1 h2 hp1
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) n = W2 at *
  generalize I.root (d + c ^ 2 * d * t ^ 2) 2 = z1 at *
  generalize I.root (1 + c ^ 2 * t ^ 2) 2 = z2 at *
  generalize I.fn Op1.arcsinh (c * t) = z3 at *
  generalize hz3 : a + b * z3 = z3 at *
  field_simp
  subst hz3
  grind

theorem rule5_fractional_real : rule5.HoldsF .real :=
  asinhRootParts_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rule5_fractional_complex : rule5.HoldsF .complex :=
  asinhRootParts_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.1.3 #10: rewriting as another integral. -/
theorem rubi713r10_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule14.conditions
      rule14.body rule14.result
      rule14.integrals := by
  intro env hcs t hF
  simp [rule14, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hn1, hi1, -, -⟩ := hcs
  have hbbn := ic.arcsinh_near (r := fun x => 1 + (c * x) ^ 2) hbb (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c * x) ^ 2) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c * x) ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c * x) ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne hbbr3.self_of_nhds (K.ne_of_closed_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_of_closed_neg_one hbbs3.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbbr3 hbbs3 h1
  generalize P.pow (a + b * I.fn Op1.arcsinh (c * t)) n = W1 at *
  generalize I.root (1 + (c * t) ^ 2) 2 = z1 at *
  generalize I.fn Op1.arcsinh (c * t) = z2 at *
  generalize P.pow (d + e * t ^ 2) p = W2 at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hz3 : a + b * z2 = z3 at *
  field_simp

theorem rule14_fractional_real : rule14.HoldsF .real :=
  rubi713r10_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rule14_fractional_complex : rule14.HoldsF .complex :=
  rubi713r10_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

omit [CharZero 𝕜] in
/-- 7.1.3 #11: rewriting as the same integral. -/
theorem rubi713r11_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule15.conditions
      rule15.body rule15.result
      rule15.integrals := by
  intro env _ t hF
  simp [rule15, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rule15_fractional_real : rule15.HoldsF .real :=
  rubi713r11_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule15_fractional_complex : rule15.HoldsF .complex :=
  rubi713r11_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- A base raised to `3/2` (not an integer) is defined only when it is positive. -/
theorem pos_of_three_halves {u : ℝ}
    (h : (∃ n, Interp.real.toInt? (3 * 2⁻¹) = some n ∧ (n < 0 → ¬u = 0)) ∨
      0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, (3 * 2⁻¹ : ℝ) = ↑k) : 0 < u := by
  rcases h with ⟨m, hm, -⟩ | h | ⟨-, k, hk⟩
  · exact absurd ((Interp.real.toInt?_eq _ _).1 hm) (Toolkit.three_halves_ne_intCast m)
  · exact h
  · exact absurd hk (Toolkit.three_halves_ne_intCast k)

/-- `arsinh (c x)` has derivative `c / √(1 + c² x²)`. -/
theorem arsinh_d (c t : ℝ) :
    HasDerivAt (fun w => Real.arsinh (c * w)) (c * (Real.sqrt (1 + c ^ 2 * t ^ 2))⁻¹) t := by
  have hA := (Real.hasDerivAt_arsinh (c * t)).comp t ((hasDerivAt_id' t).const_mul c)
  refine hA.congr_deriv ?_
  rw [mul_pow]
  ring

/-- 7.1.3 #5, recurrence for `(a + b arsinh(c x))^n / (d + e x²)^(3/2)` with `e = c² d`: the
base is positive, so `d > 0` and `√(d + e x²) = √d √(1 + c² x²)`. -/
theorem rule7_fractional_real : rule7.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule7.conditions
    rule7.body rule7.result
      rule7.integrals
  intro env hcs t hF
  simp [rule7, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_arcsinh_eq, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨⟨hS, hA⟩, hQd, -⟩ := hF
  obtain ⟨he, hn⟩ := hcs
  change 0 < n at hn
  subst he
  have hQp : ∀ᶠ x in 𝓝 t, 0 < d + c ^ 2 * d * x ^ 2 := hQd.mono fun x h => pos_of_three_halves h
  have hd : 0 < d := by
    have h0 := hQp.self_of_nhds
    rw [show d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) by ring] at h0
    exact pos_of_mul_pos_left h0 (by positivity)
  have key : ∀ x, √(d + c ^ 2 * d * x ^ 2) = √d * √(1 + c ^ 2 * x ^ 2) := by
    intro x
    rw [show d + c ^ 2 * d * x ^ 2 = d * (1 + c ^ 2 * x ^ 2) by ring, Real.sqrt_mul hd.le]
  have hA1 : ∀ᶠ x in 𝓝 t, 0 < a + b * Real.arsinh (c * x) ∨
      a + b * Real.arsinh (c * x) ≠ 0 ∧ ∃ k : ℤ, n + -1 = ↑k :=
    hA.mono fun x h => h.imp_right fun h =>
      ⟨h.1, h.2.elim fun k hk => ⟨k - 1, by push_cast; linarith⟩⟩
  have hV1 : ∀ᶠ x in 𝓝 t, ¬1 + c ^ 2 * x ^ 2 = 0 ∨ 0 < 1 + c ^ 2 * x ^ 2 ∨
      1 + c ^ 2 * x ^ 2 ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    Filter.Eventually.of_forall fun x => Or.inl (by positivity)
  have hR : ∀ᶠ x in 𝓝 t, 0 ≤ d + c ^ 2 * d * x ^ 2 := hQp.mono fun x h => h.le
  have hRV : ∀ᶠ x in 𝓝 t, 0 ≤ 1 + c ^ 2 * x ^ 2 :=
    Filter.Eventually.of_forall fun x => by positivity
  have hdQ : ∀ᶠ x in 𝓝 t, ¬d = 0 ∧ ¬√(d + c ^ 2 * d * x ^ 2) = 0 ∨
      0 < d * √(d + c ^ 2 * d * x ^ 2) ∨
        d * √(d + c ^ 2 * d * x ^ 2) ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    hQp.mono fun x h => Or.inl ⟨hd.ne', (Real.sqrt_pos.2 h).ne'⟩
  have hd' : ¬d = 0 ∨ 0 < d ∨ d ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k := Or.inl hd.ne'
  have hsq : ∀ᶠ x in 𝓝 t, ¬√(d + c ^ 2 * d * x ^ 2) = 0 ∨ 0 < √(d + c ^ 2 * d * x ^ 2) ∨
      √(d + c ^ 2 * d * x ^ 2) ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = ↑k :=
    hQp.mono fun x h => Or.inl (Real.sqrt_pos.2 h).ne'
  refine ⟨?_, fun Φ i1 => ⟨?_, ?_⟩⟩
  · repeat' apply And.intro
    all_goals assumption
  · repeat' apply And.intro
    all_goals assumption
  have hQt := hQp.self_of_nhds
  have hV0 : 0 < 1 + c ^ 2 * t ^ 2 := by positivity
  have hA0 : a + b * Real.arsinh (c * t) ≠ 0 := by
    rcases hA.self_of_nhds with h | h
    · exact h.ne'
    · exact h.1
  have dQ : HasDerivAt (fun x => d + c ^ 2 * d * x ^ 2) (c ^ 2 * d * (2 * t)) t := by
    refine (((hasDerivAt_pow 2 t).const_mul (c ^ 2 * d)).const_add d).congr_deriv ?_
    push_cast
    ring
  have hs0 : d * √(d + c ^ 2 * d * t ^ 2) ≠ 0 := mul_ne_zero hd.ne' (Real.sqrt_pos.2 hQt).ne'
  have dS := ((dQ.sqrt hQt.ne').const_mul d).inv hs0
  have dP := (((arsinh_d c t).const_mul b).const_add a).rpow_const (p := n) (Or.inl hA0)
  simp only [sub_eq_add_neg] at dP
  have main := (((hasDerivAt_id t).mul dP).mul dS).sub (i1.const_mul (b * c * n * d⁻¹ * (√d)⁻¹))
  have hk : √d ≠ 0 := Real.sqrt_ne_zero'.2 hd
  refine (main.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv ?_
  · have v0 : √(1 + c ^ 2 * x ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 (by positivity)
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.inv_apply, id]
    rw [key x]
    generalize √(1 + c ^ 2 * x ^ 2) = v at v0 ⊢
    field_simp
    ring
  · have e32 : (d + c ^ 2 * d * t ^ 2) ^ (3 * 2⁻¹ : ℝ) =
        (d + c ^ 2 * d * t ^ 2) * √(d + c ^ 2 * d * t ^ 2) := by
      rw [show (3 : ℝ) * 2⁻¹ = 1 + 1 / 2 by norm_num, Real.rpow_add hQt, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have v0 : √(1 + c ^ 2 * t ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 hV0
    have hv := Real.sq_sqrt hV0.le
    have hk2 := Real.sq_sqrt hd.le
    have hV1 : 1 + c ^ 2 * t ^ 2 ≠ 0 := hV0.ne'
    simp only [Pi.mul_apply, Pi.inv_apply, id]
    rw [e32, key t]
    field_simp
    ring_nf
    rw [hk2, show √(1 + c ^ 2 * t ^ 2) ^ 3 = √(1 + c ^ 2 * t ^ 2) ^ 2 * √(1 + c ^ 2 * t ^ 2) by
      ring,
      hv]
    ring

end

/-! Substitutions with a factor that is constant over ℝ -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule12_fractional_real : CRule.HoldsF rule12 .real :=
  antiderivSubstHoldsF_near (by decide) fun env H₀ => by
    have hb : env "b" ≠ 0 := value_ne_zero (e := .var "b") (H₀ _ (List.mem_of_getElem? (i := 6)
      rfl))
    have hc : env "c" ≠ 0 := value_ne_zero (e := .var "c") (H₀ _ (List.mem_of_getElem? (i := 7)
      rfl))
    have hd : env "d" ≠ 0 := value_ne_zero (e := .var "d") (H₀ _ (List.mem_of_getElem? (i := 3)
      rfl))
    have hq : env "e" = env "c" ^ 2 * env "d" := by
      simpa [CondF, evalF, DefinedF, RealRule.pow_eq] using (H₀ _ (List.mem_of_getElem? (i := 0)
        rfl))
    refine ⟨(env "b" * env "c")⁻¹ * env "d" ^ env "p", fun v => env "a" + env "b" * Real.arsinh (env
      "c" * v), fun v hF => ?_⟩
    dsimp only [rule12] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_nat, RealRule.def_quarter, RealRule.def_root,
      RealRule.def_funs, RealRule.def_pow, evalF, RealRule.casts, RealRule.pow_eq, RealRule.evals,
      Function.update_self, Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true] at hF ⊢
    have hF₀ := hF.self_of_nhds
    obtain ⟨k₁, k₂⟩ := hF₀
    have hu : 0 < 1 + (env "c" * v) ^ 2 := by positivity
    have e : 1 + env "c" ^ 2 * v ^ 2 = 1 + (env "c" * v) ^ 2 := by ring
    have e₁ : env "d" + env "e" * v ^ 2 = env "d" * (1 + (env "c" * v) ^ 2) := by
      rw [hq]
      ring
    have e₂ : -1 * env "a" * (env "b")⁻¹ + (env "a" + env "b" * Real.arsinh (env "c" * v)) * (env
      "b")⁻¹ = Real.arsinh (env "c" * v) := by
      field_simp
      ring
    rw [e₁] at k₁
    have hp : (∃ k : ℤ, env "p" = k) ∨ 0 < env "d" :=
      k₁.symm.imp (fun h => h.2) fun h => (mul_pos_iff_of_pos_right hu).1 h
    rw [e₁, e₂, RealRule.mul_base hp hu, Real.cosh_arsinh, RealRule.sqrt_rpow hu]
    have s := Real.sqrt_pos.2 hu
    have q := Real.rpow_pos_of_pos hu (env "p")
    have r := RealRule.rpow_ne hp hd
    refine ⟨fun E hE hx => ?_, ⟨k₂, ⟨hb, hb⟩, .inl s⟩, _,
      (((Real.hasStrictDerivAt_arsinh (env "c" * v)).comp v ((hasStrictDerivAt_id v).const_mul
        (env "c"))).const_mul (env "b")).const_add (env "a"), ?_, ?_⟩
    · rw [hx, hE "b" (by decide) (by decide), hE "c" (by decide) (by decide), hE "d" (by decide) (by
      decide), hE "e" (by decide) (by decide), hE "p" (by decide) (by decide), e, e₁,
      RealRule.mul_base hp hu]
      exact ⟨⟨mul_ne_zero hb hc, k₁, .inl hu, q.ne'⟩, by
        generalize (1 + (env "c" * v) ^ 2) ^ env "p" = Q at q ⊢
        field_simp⟩
    · simp [hb, hc, s.ne']
    · generalize (1 + (env "c" * v) ^ 2) ^ env "p" = Q at q ⊢
      generalize √(1 + (env "c" * v) ^ 2) = S at s ⊢
      generalize (env "a" + env "b" * Real.arsinh (env "c" * v)) ^ env "n" = T
      field_simp

end

end OSR.Rubi.S7_1_3

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S7_1_3.rule3_fractional_complex : OSR.Rubi.S7_1_3.rule3.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_1_3.rule3_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_1_3.rule3, OSR.Rubi.S7_1_3.rule3_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [OSR.Rubi.S7_1_3.rule3])
      have h1 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S7_1_3.rule3])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_1_3.rule3])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_1_3.rule3])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S7_1_3.rule3])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_1_3.rule3_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_1_3.rule3_fractional_real : OSR.Rubi.S7_1_3.rule3.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_1_3.rule3_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_1_3.rule3, OSR.Rubi.S7_1_3.rule3_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [OSR.Rubi.S7_1_3.rule3])
      have h1 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S7_1_3.rule3])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_1_3.rule3])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_1_3.rule3])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S7_1_3.rule3])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_1_3.rule3_nondegenerate_fractional_real

theorem OSR.Rubi.S7_1_3.rule3_real : OSR.Rubi.S7_1_3.rule3.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_1_3.rule3_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_1_3.rule3, OSR.Rubi.S7_1_3.rule3_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [OSR.Rubi.S7_1_3.rule3])
      have h1 := h (.ne (.var "n") (.int (-1))) (by simp [OSR.Rubi.S7_1_3.rule3])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_1_3.rule3])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_1_3.rule3])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S7_1_3.rule3])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_1_3.rule3_nondegenerate_real

theorem OSR.Rubi.S7_1_3.rule9_real : OSR.Rubi.S7_1_3.rule9.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_1_3.rule9_nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.var "d")) (.int 0))]
    (by simp [OSR.Rubi.S7_1_3.rule9, OSR.Rubi.S7_1_3.rule9_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [OSR.Rubi.S7_1_3.rule9])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_1_3.rule9])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_1_3.rule9])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_1_3.rule9_nondegenerate_real

namespace OSR.Rubi.S7_1_3
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule6_fractional_real : rule6.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule6.conditions
    rule6.body rule6.result rule6.integrals
  intro env hcs t hF
  simp [rule6, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
    env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_arcsinh_eq] at *
  obtain ⟨hq, -, hp1, hd, -, -, -⟩ := hcs
  obtain ⟨hW, hS, hUn⟩ := hF
  change 0 < p at hp1
  have hr : ∀ᶠ x in 𝓝 t, 0 < 1 + 1 * c ^ 2 * x ^ 2 := .of_forall fun x => by positivity
  have hU : HasDerivAt (fun x => a + b * Real.arsinh (c * x))
      (1 * b * c * (√(1 + 1 * c ^ 2 * t ^ 2))⁻¹) t := by
    have h := (((Real.hasDerivAt_arsinh (c * t)).comp t
      ((hasDerivAt_id' t).const_mul c)).const_mul b).const_add a
    refine h.congr_deriv ?_
    rw [show 1 + (c * t) ^ 2 = 1 + 1 * c ^ 2 * t ^ 2 by ring]
    ring
  have he : e = 1 * c ^ 2 * d := by linear_combination hq
  have eW : ∀ x : ℝ, d + e * x ^ 2 = d * (1 + 1 * c ^ 2 * x ^ 2) := fun x => by rw [he]; ring
  have hp : 0 < d ∨ ∃ k : ℤ, p = k := hW.self_of_nhds.imp
    (fun h => (mul_pos_iff_of_pos_right hr.self_of_nhds).1 (eW t ▸ h)) fun h => h.2
  have hU0 : a + b * Real.arsinh (c * t) ≠ 0 := hUn.self_of_nhds.elim (fun h => h.ne') (·.1)
  have main := fun Φ₁ Φ₂ => weighted_power_down (Φ₁ := Φ₁) (Φ₂ := Φ₂) (σ := 1) (s := 1)
    (b := b) (n := n) he hr hd hp (fun h => by linarith) hU hU0
  refine ⟨?_, fun Φ i1 i2 => ⟨?_, ?_⟩⟩
  · repeat' apply And.intro
    all_goals first
      | exact hW
      | exact hW
      | exact hUn
      | exact hW.mono fun x h => powDefined_shift (-1) h (by push_cast; ring1)
      | exact hW.mono fun x h => powDefined_shift 1 h (by push_cast; ring1)
      | exact hUn.mono fun x h => powDefined_shift (-1) h (by push_cast; ring1)
      | exact hr.mono fun x h => .inl (by linarith)
      | exact hr.mono fun x h => .inl (Real.rpow_pos_of_pos (by linarith) _).ne'
      | exact Or.inl fun h => by linarith
      | exact Or.inl ⟨hd, fun h => by linarith⟩
      | (tauto)
  · repeat' apply And.intro
    all_goals first
      | exact hW
      | exact hW
      | exact hUn
      | exact hW.mono fun x h => powDefined_shift (-1) h (by push_cast; ring1)
      | exact hW.mono fun x h => powDefined_shift 1 h (by push_cast; ring1)
      | exact hUn.mono fun x h => powDefined_shift (-1) h (by push_cast; ring1)
      | exact hr.mono fun x h => .inl (by linarith)
      | exact hr.mono fun x h => .inl (Real.rpow_pos_of_pos (by linarith) _).ne'
      | exact Or.inl fun h => by linarith
      | exact Or.inl ⟨hd, fun h => by linarith⟩
      | (tauto)
  · refine (main (Φ "I1") (Φ "I2") ?_ ?_).congr_of_eventuallyEq (.of_forall fun x => ?_)
    · convert i1 using 1
      all_goals ring_nf
    · convert i2 using 1
      all_goals ring_nf
    · ring_nf

end
end OSR.Rubi.S7_1_3

namespace OSR.Rubi.S7_1_3
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule8_fractional_real : rule8.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule8.conditions
    rule8.body rule8.result rule8.integrals
  intro env hcs t hF
  simp [rule8, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
    env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_arcsinh_eq] at *
  obtain ⟨hq, -, hp1, -, hd, -, -, -⟩ := hcs
  obtain ⟨hW, hS, hUn⟩ := hF
  change p < -1 at hp1
  have hr : ∀ᶠ x in 𝓝 t, 0 < 1 + 1 * c ^ 2 * x ^ 2 := .of_forall fun x => by positivity
  have hU : HasDerivAt (fun x => a + b * Real.arsinh (c * x))
      (1 * b * c * (√(1 + 1 * c ^ 2 * t ^ 2))⁻¹) t := by
    have h := (((Real.hasDerivAt_arsinh (c * t)).comp t
      ((hasDerivAt_id' t).const_mul c)).const_mul b).const_add a
    refine h.congr_deriv ?_
    rw [show 1 + (c * t) ^ 2 = 1 + 1 * c ^ 2 * t ^ 2 by ring]
    ring
  have he : e = 1 * c ^ 2 * d := by linear_combination hq
  have eW : ∀ x : ℝ, d + e * x ^ 2 = d * (1 + 1 * c ^ 2 * x ^ 2) := fun x => by rw [he]; ring
  have hp : 0 < d ∨ ∃ k : ℤ, p = k := hW.self_of_nhds.imp
    (fun h => (mul_pos_iff_of_pos_right hr.self_of_nhds).1 (eW t ▸ h)) fun h => h.2
  have hU0 : a + b * Real.arsinh (c * t) ≠ 0 := hUn.self_of_nhds.elim (fun h => h.ne') (·.1)
  have main := fun Φ₁ Φ₂ => weighted_power_up (Φ₁ := Φ₁) (Φ₂ := Φ₂) (σ := 1) (s := 1)
    (b := b) (n := n) he hr hd hp (fun h => by linarith) hU hU0
  refine ⟨?_, fun Φ i1 i2 => ⟨?_, ?_⟩⟩
  · repeat' apply And.intro
    all_goals first
      | exact hW
      | exact hW
      | exact hUn
      | exact hW.mono fun x h => powDefined_shift (-1) h (by push_cast; ring1)
      | exact hW.mono fun x h => powDefined_shift 1 h (by push_cast; ring1)
      | exact hUn.mono fun x h => powDefined_shift (-1) h (by push_cast; ring1)
      | exact hr.mono fun x h => .inl (by linarith)
      | exact hr.mono fun x h => .inl (Real.rpow_pos_of_pos (by linarith) _).ne'
      | exact Or.inl fun h => by linarith
      | exact Or.inl ⟨hd, fun h => by linarith⟩
      | (tauto)
  · repeat' apply And.intro
    all_goals first
      | exact hW
      | exact hW
      | exact hUn
      | exact hW.mono fun x h => powDefined_shift (-1) h (by push_cast; ring1)
      | exact hW.mono fun x h => powDefined_shift 1 h (by push_cast; ring1)
      | exact hUn.mono fun x h => powDefined_shift (-1) h (by push_cast; ring1)
      | exact hr.mono fun x h => .inl (by linarith)
      | exact hr.mono fun x h => .inl (Real.rpow_pos_of_pos (by linarith) _).ne'
      | exact Or.inl fun h => by linarith
      | exact Or.inl ⟨hd, fun h => by linarith⟩
      | (tauto)
  · refine (main (Φ "I1") (Φ "I2") ?_ ?_).congr_of_eventuallyEq (.of_forall fun x => ?_)
    · convert i1 using 1
      all_goals ring_nf
    · convert i2 using 1
      all_goals ring_nf
    · ring_nf

end
end OSR.Rubi.S7_1_3
