module

public import Mathlib.Analysis.Real.Pi.Bounds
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
public import OSR.Rubi.C7.S7.Lemmas
public import OSR.Rubi.C7.S7_3.Lemmas
public import OSR.Rubi.C7.S7_3_4.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.InverseFunctionPowers
public import OSR.Toolkit.InverseHyperbolic
public import OSR.Toolkit.InverseHyperbolicTangent
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RealTrigRule
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_3_4

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology

theorem rule46_real : rule46.Holds .real := by
  change AntiderivRecHolds Interp.real "x" rule46.conditions rule46.body rule46.result rule46.integrals
  intro env _ t source
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule46,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> filter_upwards [source] with z h
    all_goals norm_num [rule46,Defined,eval,Interp.real] at h ⊢
    all_goals (repeat' apply And.intro) <;> first | tauto | (have b := h; grind)
  · apply Eventually.of_forall
    intro w
    norm_num [rule46,Defined,eval,recEnv,Interp.real]
  · have s₁ := slopes (rule46.integrals[0]!) (by simp [rule46])
    have s₂ := slopes (rule46.integrals[1]!) (by simp [rule46])
    have h := source.self_of_nhds
    norm_num [rule46,Defined,eval,recEnv,Interp.real] at s₁ s₂ h ⊢
    apply ((s₁.const_mul (1/2:ℝ)).add (s₂.const_mul (1/2:ℝ)).neg).congr_deriv
    rw [Toolkit.artanh_eq_half_log_difference _ (by tauto) (by tauto)]
    ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule34_real : rule34.Holds .real := by
  change AntiderivRecHolds Interp.real "x" rule34.conditions rule34.body rule34.result rule34.integrals
  intro env gs t source
  have gE := gs _ (show rule34.conditions[0]! ∈ rule34.conditions by simp [rule34])
  have gQ := gs _ (show rule34.conditions[1]! ∈ rule34.conditions by simp [rule34])
  norm_num [rule34,Defined,eval,Interp.real,Cond.Holds] at gE gQ
  have EE : env "e"=-((env "c")^2*env "d") := by linarith
  rcases hq : intValue? (env "q") with _ | k
  · have hs := source.self_of_nhds
    simp [rule34,Defined,eval,Interp.real,hq] at hs
  have eq := (intValue?_eq _ _).1 hq
  have hK : k < -1 := by exact_mod_cast (show (k:ℝ) < -1 by rwa [←eq])
  have shift : intValue? (env "q"+(1))=some (k+1) := (intValue?_eq _ _).2 (by rw [eq];push_cast;ring)
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) rule34.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + -((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.artanh (y⁻¹*(env "c")⁻¹)) (env "c"/(1 + -((env "c")^2*z^2))) z := by
    norm_num [rule34,Defined,eval,Interp.real,hq] at h
    have hc : env "c"≠0 := by tauto
    have hz : z≠0 := by tauto
    have line : HasDerivAt (fun y:ℝ => env "c"*y) (env "c") z := by simpa using (hasDerivAt_id' z).const_mul (env "c")
    have ct := mul_ne_zero hc hz
    have lo : -1 < (env "c"*z)⁻¹ := by rw [mul_inv_rev];tauto
    have hi : (env "c"*z)⁻¹ < 1 := by rw [mul_inv_rev];tauto
    have h := Toolkit.lp43HyperKernels_coth_deriv line ct lo hi
    have denEq : 1-(env "c"*z)^2=1 + -((env "c")^2*z^2) := by ring
    simp only [mul_inv_rev,denEq] at h
    exact ⟨hc,hz,h.1,h.2⟩
  obtain ⟨hc,ht,den,angle⟩ := point t source.self_of_nhds
  have base : (env "d"+env "e"*t^2)≠0 := by
    have h:=source.self_of_nhds
    norm_num [rule34,Defined,eval,Interp.real,hq] at h
    grind
  have hd : (env "d")≠0 := by intro z; simp [EE,z] at base
  have hden : env "q"+1≠0 := by linarith
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule34,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z h
    norm_num [rule34,Defined,eval,Interp.real,hq,shift] at h ⊢
    grind
  · filter_upwards [source] with z h
    norm_num [rule34,Defined,eval,Interp.real,recEnv,hq,shift,hden,hc,hd] at h ⊢
    grind
  · have sr := slopes _ (show rule34.integrals[0]! ∈ rule34.integrals by simp [rule34])
    norm_num [rule34,Defined,eval,Interp.real,recEnv,hq,shift] at sr ⊢
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have qSlope := (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d"))
    have pSlope := (hasDerivAt_zpow (k+1) (env "d"+env "e"*t^2) (Or.inl base)).comp t qSlope
    have ans := (((pSlope.const_mul (-(env "b"))).mul_const ((4*(env "c")*(env "d")*((env "q")+1)^2)⁻¹)).add (((((hasDerivAt_id' t).mul pSlope).mul aSlope).mul_const ((2*(env "d")*((env "q")+1))⁻¹)).neg)).add (sr.const_mul ((2*(env "q")+3)*(2*(env "d")*((env "q")+1))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      simp only [mul_inv_rev,inv_pow,neg_mul]
      ring
    · dsimp only [Pi.mul_apply, Function.comp_apply, id_eq] 
      simp only [add_sub_cancel_right, pow_one, one_mul]
      push_cast
      rw [←eq]
      have step := zpow_add_one₀ base k
      rw [step]
      simp only [mul_inv_rev, inv_pow, div_eq_mul_inv, neg_mul, mul_one, sub_self, zpow_zero] at *
      generalize (env "d"+env "e"*t^2)^k = P
      generalize Real.artanh (t⁻¹*(env "c")⁻¹) = A
      rw [EE]
      field_simp [hc,den,hden,hd]
      ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem cothAngleSubst_square (y:ℝ) (hy:y≠0) (lo:-1<y⁻¹) (hi:y⁻¹<1) :
    (Real.sinh (Real.artanh y⁻¹))^2 = (y^2-1)⁻¹ := by
  have pos : 0<1-(y⁻¹)^2 := by nlinarith [mul_pos (by linarith : 0<1-y⁻¹) (by linarith : 0<1+y⁻¹)]
  have nz : (y^2-1) ≠0 := by intro k;apply pos.ne';rw [inv_pow,show y^2=1 by linarith];norm_num
  rw [Real.sinh_artanh ⟨lo,hi⟩,div_pow,Real.sq_sqrt pos.le,inv_pow]
  field_simp [hy,nz]

theorem rule43_real : rule43.Holds .real := by
  change AntiderivSubstHolds Interp.real "x" rule43.conditions rule43.body rule43.result rule43.integrals rule43.substs
  intro env gs t source
  have g0 := gs _ (show rule43.conditions[0]! ∈ rule43.conditions by simp [rule43])
  have g2 := gs _ (show rule43.conditions[2]! ∈ rule43.conditions by simp [rule43])
  have g3 := gs _ (show rule43.conditions[3]! ∈ rule43.conditions by simp [rule43])
  norm_num [rule43,Defined,eval,Interp.real,Cond.Holds] at g0 g2 g3
  have EE : (env "e")=-((env "c")^2*(env "d")) := by linarith
  obtain ⟨q,hq⟩ := g3
  have eq := (intValue?_eq _ _).1 hq
  have bq : q < -1 := by exact_mod_cast (show (q:ℝ)< -1 by linarith)
  have h2 : intValue? (2*(env "q"+1))=some (2*(q+1)) := (intValue?_eq _ _).2 (by rw [eq];push_cast;rfl)
  rcases hp : intValue? (env "p") with _ | p
  · have hs := source.self_of_nhds
    simp [rule43,Defined,eval,Interp.real,hp,hq] at hs
  have point (z:ℝ) (h:Defined Interp.real (Function.update env "x" z) rule43.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + -((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.artanh (y⁻¹*(env "c")⁻¹)) (env "c"/(1 + -((env "c")^2*z^2))) z := by
    norm_num [rule43,Defined,eval,Interp.real,hp,hq,h2] at h
    have hc : env "c"≠0 := by tauto
    have hz : z≠0 := by tauto
    have line : HasDerivAt (fun y:ℝ => env "c"*y) (env "c") z := by simpa using (hasDerivAt_id' z).const_mul (env "c")
    have ct := mul_ne_zero hc hz
    have lo : -1 < (env "c"*z)⁻¹ := by rw [mul_inv_rev];tauto
    have hi : (env "c"*z)⁻¹ < 1 := by rw [mul_inv_rev];tauto
    have h := Toolkit.lp43HyperKernels_coth_deriv line ct lo hi
    have denEq : 1-(env "c"*z)^2=1 + -((env "c")^2*z^2) := by ring
    simp only [mul_inv_rev,denEq] at h
    exact ⟨hc,hz,h.1,h.2⟩
  obtain ⟨hc,ht,den,angle⟩ := point t source.self_of_nhds
  have hs := source.self_of_nhds
  norm_num [rule43,Defined,eval,Interp.real,hp,hq] at hs
  have base : ((env "d")+(env "e")*t^2)≠0 := by grind
  have hd : (env "d")≠0 := by intro z;simp [EE,z] at base
  have nzU : ((env "c"*t)^2-1)≠0 := by intro z;apply den;rw [mul_pow] at z;linarith
  have sq := cothAngleSubst_square (env "c"*t) (mul_ne_zero hc ht) (by rw [mul_inv_rev];tauto) (by rw [mul_inv_rev];tauto)
  simp only [mul_inv_rev] at sq
  have strig : Real.sinh (Real.artanh (t⁻¹*(env "c")⁻¹))≠0 := by intro z;apply inv_ne_zero nzU;rw [←sq,z];norm_num
  have goodT : ∀ᶠ u in 𝓝 (Real.artanh (t⁻¹*(env "c")⁻¹)), Real.sinh u ≠0 := Real.continuous_sinh.continuousAt.eventually_ne strig
  have goodP : ∀ᶠ u in 𝓝 (Real.artanh (t⁻¹*(env "c")⁻¹)), p<0 → env "a"+env "b"*u≠0 := by
    by_cases h:p<0
    · have hA : env "a"+env "b"*(Real.artanh (t⁻¹*(env "c")⁻¹))≠0 := by grind
      have cont : Continuous (fun u:ℝ => env "a"+env "b"*u) := by fun_prop
      filter_upwards [cont.continuousAt.eventually_ne hA] with z hz using fun _ => hz
    · exact Eventually.of_forall (fun _ z => False.elim (h z))
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule43,List.mem_singleton] at hj
    subst j
    constructor
    · filter_upwards [source] with z h
      norm_num [rule43,Defined,eval,Interp.real,hp,hq] at h ⊢
      tauto
    · have atEq : substAt Interp.real env rule43.substs "x" "I1" t = Real.artanh (t⁻¹*(env "c")⁻¹) := by norm_num [rule43,substAt,eval,Interp.real]
      rw [atEq]
      filter_upwards [goodT,goodP] with z hz dz
      norm_num [rule43,Defined,eval,Interp.real,hp,hq,h2,hz,dz]
      exact ⟨dz,zpow_ne_zero _ hz⟩
  · filter_upwards with z
    norm_num [rule43,Defined,eval,Interp.real,substEnv,hp,hq,h2,hd,hc]
  · have sr := slopes _ (show rule43.integrals[0]! ∈ rule43.integrals by simp [rule43])
    norm_num [rule43,Defined,eval,Interp.real,substAt,substEnv,hq,hp,h2] at sr ⊢
    have ans := (sr.comp t angle).const_mul (-(-env "d")^q*(env "c")⁻¹)
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      ring
    · have hZ : (Real.sinh (Real.artanh (t⁻¹*(env "c")⁻¹)))^(2*(q+1)) = (((env "c"*t)^2-1)⁻¹)^(q+1) := by
        rw [zpow_mul]
        simp only [zpow_ofNat]
        rw [sq]
      rw [hZ,inv_zpow,inv_inv,zpow_add_one₀ nzU]
      have eB : ((env "d")+(env "e")*t^2)=(-env "d")*((env "c"*t)^2-1) := by rw [EE];ring
      rw [eB,mul_zpow]
      have eD : 1+-((env "c")^2*t^2) = -((env "c"*t)^2-1) := by ring
      rw [eD]
      generalize ((env "c"*t)^2-1) = W at nzU ⊢
      field_simp [hc,nzU]

end

section
attribute [local simp] _root_.OSR.Toolkit.notNegHalf _root_.OSR.Toolkit.intValue_real_neg_half_eq_none _root_.OSR.Toolkit.notHalf _root_.OSR.Toolkit.intValue_real_half_eq_none _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

end

section
open OSR OSR.Calculus

def rule41_nondegenerate : CRule := {rule41 with id := rule41.id ++ "_nondegenerate", conditions := [.eq (Toolkit.Statements.lp50HyperRules_add (Toolkit.Statements.lp50HyperRules_mul (Toolkit.Statements.lp50HyperRules_pow (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .int (Toolkit.Statements.lp50HyperRules_mul (.int (2)) (Toolkit.Statements.lp50HyperRules_add (.var "q") (.int (1)))), .gt (.int (0)) (Toolkit.Statements.lp50HyperRules_mul (.int (2)) (Toolkit.Statements.lp50HyperRules_add (.var "q") (.int (1)))), .or (.int (.var "q")) (.gt (.var "d") (.int (0)))] ++ [.ne (.var "c") (.int 0)]}

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule41_nondegenerate_real : rule41_nondegenerate.Holds .real := by
  change AntiderivSubstHolds Interp.real "x" rule41_nondegenerate.conditions rule41_nondegenerate.body rule41_nondegenerate.result rule41_nondegenerate.integrals rule41_nondegenerate.substs
  intro env gs t source
  have g0 := gs _ (show rule41_nondegenerate.conditions[0]! ∈ rule41_nondegenerate.conditions by simp [rule41_nondegenerate,rule41])
  have g2 := gs _ (show rule41_nondegenerate.conditions[2]! ∈ rule41_nondegenerate.conditions by simp [rule41_nondegenerate,rule41])
  have gc := gs _ (show Cond.ne (.var "c") (.int 0) ∈ rule41_nondegenerate.conditions by simp [rule41_nondegenerate,rule41])
  norm_num [rule41_nondegenerate,rule41,Defined,eval,Interp.real,Cond.Holds] at g0 g2 gc
  have EE : env "e"=-((env "c")^2*(env "d")) := by linarith
  rcases hq:intValue? (env "q") with _ | q
  · have hs:=source.self_of_nhds
    simp [rule41_nondegenerate,rule41,Defined,eval,Interp.real,hq] at hs
  rcases hp:intValue? (env "p") with _ | p
  · have hs:=source.self_of_nhds
    simp [rule41_nondegenerate,rule41,Defined,eval,Interp.real,hp,hq] at hs
  have eq := (intValue?_eq _ _).1 hq
  have bq : q < -1 := by exact_mod_cast (show (q:ℝ)< -1 by linarith)
  have h2 : intValue? (2*(env "q"+1))=some (2*(q+1)) := (intValue?_eq _ _).2 (by rw [eq];push_cast;rfl)
  have hs := source.self_of_nhds
  norm_num [rule41_nondegenerate,rule41,Defined,eval,Interp.real,hp,hq] at hs
  have base : env "d"+env "e"*t^2 ≠0 := by grind
  have hd : env "d"≠0 := by intro z;simp [EE,z] at base
  have line : HasDerivAt (fun z:ℝ=>env "c"*z) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have lo : -1<env "c"*t := by tauto
  have hi : env "c"*t<1 := by tauto
  have pos : 0<1-(env "c"*t)^2 := by nlinarith [mul_pos (by linarith:0<1-env "c"*t) (by linarith:0<1+env "c"*t)]
  have angle := (Toolkit.hasDerivAt_artanh_of_mem lo hi).comp t line
  have sq : Real.cosh (Real.artanh (env "c"*t)) ^ 2 = (1-(env "c"*t)^2)⁻¹ := by
    rw [Real.cosh_artanh ⟨lo,hi⟩,div_pow,Real.sq_sqrt pos.le];simp
  have snz : Real.cosh (Real.artanh (env "c"*t)) ≠0 := by intro z;apply inv_ne_zero pos.ne';rw [←sq,z];norm_num
  have goodT := Real.continuous_cosh.continuousAt.eventually_ne snz
  have goodP : ∀ᶠ u in 𝓝 (Real.artanh (env "c"*t)), p<0 → env "a"+env "b"*u≠0 := by
    by_cases h:p<0
    · have hA : env "a"+env "b"*(Real.artanh (env "c"*t))≠0 := by grind
      have cont : Continuous (fun u:ℝ=>env "a"+env "b"*u) := by fun_prop
      filter_upwards [cont.continuousAt.eventually_ne hA] with z hz using fun _ => hz
    · exact Eventually.of_forall (fun _ z=>False.elim (h z))
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rule41_nondegenerate,rule41,List.mem_singleton] at hj
    subst j
    constructor
    · filter_upwards [source] with z hz
      norm_num [rule41_nondegenerate,rule41,Defined,eval,Interp.real,hq,hp] at hz ⊢;tauto
    · have E : substAt Interp.real env rule41_nondegenerate.substs "x" "I1" t = Real.artanh (env "c"*t) := by norm_num [rule41_nondegenerate,rule41,Defined,eval,Interp.real,substAt]
      rw [E]
      filter_upwards [goodT,goodP] with z hz dz
      norm_num [rule41_nondegenerate,rule41,Defined,eval,Interp.real,hp,hq,h2,hz,dz]
      exact ⟨dz,zpow_ne_zero _ hz⟩
  · filter_upwards with z
    norm_num [rule41_nondegenerate,rule41,Defined,eval,Interp.real,substEnv,hp,hq,h2,hd,gc]
  · have sr := slopes _ (show rule41_nondegenerate.integrals[0]! ∈ rule41_nondegenerate.integrals by simp [rule41_nondegenerate,rule41])
    norm_num [rule41_nondegenerate,rule41,Defined,eval,Interp.real,substAt,substEnv,hq,hp,h2] at sr ⊢
    have ans := (sr.comp t angle).const_mul ((env "d")^q*(env "c")⁻¹)
    convert ans using 1
    · funext y
      dsimp [Function.comp]
    · have hZ : (Real.cosh (Real.artanh (env "c"*t)))^(2*(q+1)) = ((1-(env "c"*t)^2)⁻¹)^(q+1) := by
        rw [zpow_mul]
        simp only [zpow_ofNat]
        rw [sq]
      rw [hZ,inv_zpow,inv_inv,zpow_add_one₀ pos.ne']
      have eB : env "d"+env "e"*t^2=env "d"*(1-(env "c"*t)^2) := by rw [EE];ring
      rw [eB,mul_zpow]
      generalize (1-(env "c"*t)^2)=W at pos ⊢
      field_simp [gc,pos.ne']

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
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_7_3_1_r43 with non-degeneracy conditions (numerically checked) -/
def rule29_listRule43Section7_3_1_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r43_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:43"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1)))) (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.pow (.int 2) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 10011
  description := "RUBI 7.3.1 #43"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:43" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#43"

/-- integration.rubi_7_3_1_r44 with non-degeneracy conditions (numerically checked) -/
def rule30_listRule44Section7_3_1_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r44_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:44"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1)))) (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.pow (.int 2) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 15415
  description := "RUBI 7.3.1 #44"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:44" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#44"

/-- integration.rubi_7_3_1_r47 with non-degeneracy conditions (numerically checked) -/
def rule33_listRule47Section7_3_1_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r47_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:47"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3)) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))))]
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.int (-1)) (.var "q"),
    .ne (.var "q") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1)))),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0)]
  priority := 10012
  description := "RUBI 7.3.1 #47"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:47" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#47"

/-- integration.rubi_7_3_1_r51 with non-degeneracy conditions (numerically checked) -/
def rule37_listRule51Section7_3_1_nondegenerate : CRule where
  id := "integration.rubi_7_3_1_r51_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:51"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3)) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.int 4) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "p", "q"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.int (-1)) (.var "q"),
    .gt (.var "p") (.int 1),
    .ne (.var "q") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1)))),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0)]
  priority := 10014
  description := "RUBI 7.3.1 #51"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:51" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#51"

/-- integration.rubi_7_3_4_r23 with non-degeneracy conditions (numerically checked) -/
def rule29_listRule23_nondegenerate : CRule where
  id := "integration.rubi_7_3_4_r23_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1)))) (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.pow (.int 2) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 10113
  description := "RUBI 7.3.4 #23"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:23" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#23"

/-- integration.rubi_7_3_4_r24 with non-degeneracy conditions (numerically checked) -/
def rule30_listRule24_nondegenerate : CRule where
  id := "integration.rubi_7_3_4_r24_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1)))) (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.pow (.int 2) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 15411
  description := "RUBI 7.3.4 #24"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:24" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#24"

/-- integration.rubi_7_3_4_r27 with non-degeneracy conditions (numerically checked) -/
def rule33_listRule27_nondegenerate : CRule where
  id := "integration.rubi_7_3_4_r27_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3)) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))))]
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.int (-1)) (.var "q"),
    .ne (.var "q") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1)))),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0)]
  priority := 10114
  description := "RUBI 7.3.4 #27"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:27" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#27"

/-- integration.rubi_7_3_4_r31 with non-degeneracy conditions (numerically checked) -/
def rule37_listRule31_nondegenerate : CRule where
  id := "integration.rubi_7_3_4_r31_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3)) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.int 4) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "p", "q"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.int (-1)) (.var "q"),
    .gt (.var "p") (.int 1),
    .ne (.var "q") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1)))),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0)]
  priority := 10116
  description := "RUBI 7.3.4 #31"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:31" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#31"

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
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi734r41_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule47_listRule41.conditions rule47_listRule41.body rule47_listRule41.result rule47_listRule41.integrals := by
  intro env hc t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule47_listRule41, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> filter_upwards [hF] with w hw <;> simp [rule47_listRule41, Defined, eval, Toolkit.toInt_zero, Toolkit.toInt_one, Toolkit.toInt_two, Toolkit.toInt_three, Toolkit.toInt_four, Toolkit.toInt_neg_one, Toolkit.toInt_neg_two, Toolkit.toInt_neg_three, Toolkit.toInt_neg_four] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun w => by simp [rule47_listRule41, Defined, eval, recEnv, Toolkit.toInt_zero, Toolkit.toInt_one, Toolkit.toInt_two, Toolkit.toInt_three, Toolkit.toInt_four, Toolkit.toInt_neg_one, Toolkit.toInt_neg_two, Toolkit.toInt_neg_three, Toolkit.toInt_neg_four]
  · simp only [rule47_listRule41, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval I (recEnv env (rule47_listRule41.integrals.map (·.1)) Φ "x" w) rule47_listRule41.result) =
        fun w => eval I env (.var "a") * Φ "I1" w + eval I env (.var "b") * Φ "I2" w := by
      funext w; simp [rule47_listRule41, eval, recEnv, Toolkit.toInt_zero, Toolkit.toInt_one, Toolkit.toInt_two, Toolkit.toInt_three, Toolkit.toInt_four, Toolkit.toInt_neg_one, Toolkit.toInt_neg_two, Toolkit.toInt_neg_three, Toolkit.toInt_neg_four]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rule47_listRule41, eval, Toolkit.toInt_zero, Toolkit.toInt_one, Toolkit.toInt_two, Toolkit.toInt_three, Toolkit.toInt_four, Toolkit.toInt_neg_one, Toolkit.toInt_neg_two, Toolkit.toInt_neg_three, Toolkit.toInt_neg_four]
    try ring

theorem rubi731r61_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule47_listRule61Section7_3_1.conditions rule47_listRule61Section7_3_1.body rule47_listRule61Section7_3_1.result rule47_listRule61Section7_3_1.integrals := by
  intro env hc t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule47_listRule61Section7_3_1, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> filter_upwards [hF] with w hw <;> simp [rule47_listRule61Section7_3_1, Defined, eval, Toolkit.toInt_zero, Toolkit.toInt_one, Toolkit.toInt_two, Toolkit.toInt_three, Toolkit.toInt_four, Toolkit.toInt_neg_one, Toolkit.toInt_neg_two, Toolkit.toInt_neg_three, Toolkit.toInt_neg_four] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun w => by simp [rule47_listRule61Section7_3_1, Defined, eval, recEnv, Toolkit.toInt_zero, Toolkit.toInt_one, Toolkit.toInt_two, Toolkit.toInt_three, Toolkit.toInt_four, Toolkit.toInt_neg_one, Toolkit.toInt_neg_two, Toolkit.toInt_neg_three, Toolkit.toInt_neg_four]
  · simp only [rule47_listRule61Section7_3_1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval I (recEnv env (rule47_listRule61Section7_3_1.integrals.map (·.1)) Φ "x" w) rule47_listRule61Section7_3_1.result) =
        fun w => eval I env (.var "a") * Φ "I1" w + eval I env (.var "b") * Φ "I2" w := by
      funext w; simp [rule47_listRule61Section7_3_1, eval, recEnv, Toolkit.toInt_zero, Toolkit.toInt_one, Toolkit.toInt_two, Toolkit.toInt_three, Toolkit.toInt_four, Toolkit.toInt_neg_one, Toolkit.toInt_neg_two, Toolkit.toInt_neg_three, Toolkit.toInt_neg_four]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rule47_listRule61Section7_3_1, eval, Toolkit.toInt_zero, Toolkit.toInt_one, Toolkit.toInt_two, Toolkit.toInt_three, Toolkit.toInt_four, Toolkit.toInt_neg_one, Toolkit.toInt_neg_two, Toolkit.toInt_neg_three, Toolkit.toInt_neg_four]
    try ring

theorem rule47_listRule41_real : rule47_listRule41.Holds .real := rubi734r41_holds Interp.real

theorem rule47_listRule41_complex : rule47_listRule41.Holds .complex := rubi734r41_holds Interp.complex

theorem rule47_listRule61Section7_3_1_real : rule47_listRule61Section7_3_1.Holds .real := rubi731r61_holds Interp.real

theorem rule47_listRule61Section7_3_1_complex : rule47_listRule61Section7_3_1.Holds .complex := rubi731r61_holds Interp.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule45_listRule39_real : rule45_listRule39.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule45_listRule39.conditions rule45_listRule39.body rule45_listRule39.result rule45_listRule39.integrals
  intro env hc t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule45_listRule39, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> filter_upwards [hF] with w hw <;>
      simp [rule45_listRule39, Defined, eval, Interp.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four] at hw ⊢ <;>
      repeat' (first | assumption | linarith | (constructor; done) | constructor | tauto | (trace_state; sorry))
  · exact Eventually.of_forall fun w => by simp [rule45_listRule39, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four]
  · simp only [rule45_listRule39, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hb := hF.self_of_nhds
    simp [rule45_listRule39, Defined, eval, Interp.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four] at hb
    have hfun : (fun w => eval Interp.real (recEnv env (rule45_listRule39.integrals.map (·.1)) Φ "x" w) rule45_listRule39.result) =
        fun w => eval Interp.real env (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) * Φ "I1" w + eval Interp.real env (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) * Φ "I2" w := by
      funext w; simp [rule45_listRule39, eval, recEnv, Interp.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rule45_listRule39, eval, Interp.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four]
    rw [Toolkit.artanh_eq_half_log_sub_half_log]
    · ring_nf
    all_goals (first | tauto | linarith | (trace_state; sorry))

theorem rule45_listRule59Section7_3_1_real : rule45_listRule59Section7_3_1.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule45_listRule59Section7_3_1.conditions rule45_listRule59Section7_3_1.body rule45_listRule59Section7_3_1.result rule45_listRule59Section7_3_1.integrals
  intro env hc t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule45_listRule59Section7_3_1, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> filter_upwards [hF] with w hw <;>
      simp [rule45_listRule59Section7_3_1, Defined, eval, Interp.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four] at hw ⊢ <;>
      repeat' (first | assumption | linarith | (constructor; done) | constructor | tauto | (trace_state; sorry))
  · exact Eventually.of_forall fun w => by simp [rule45_listRule59Section7_3_1, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four]
  · simp only [rule45_listRule59Section7_3_1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hb := hF.self_of_nhds
    simp [rule45_listRule59Section7_3_1, Defined, eval, Interp.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four] at hb
    have hfun : (fun w => eval Interp.real (recEnv env (rule45_listRule59Section7_3_1.integrals.map (·.1)) Φ "x" w) rule45_listRule59Section7_3_1.result) =
        fun w => eval Interp.real env (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) * Φ "I1" w + eval Interp.real env (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) * Φ "I2" w := by
      funext w; simp [rule45_listRule59Section7_3_1, eval, recEnv, Interp.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rule45_listRule59Section7_3_1, eval, Interp.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four]
    rw [Toolkit.artanh_eq_half_log_sub_half_log]
    · ring_nf
    all_goals (first | tauto | linarith | (trace_state; sorry))

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule48_listRule62Section7_3_1_real : rule48_listRule62Section7_3_1.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule48_listRule62Section7_3_1.conditions rule48_listRule62Section7_3_1.body rule48_listRule62Section7_3_1.result rule48_listRule62Section7_3_1.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rule48_listRule62Section7_3_1, Defined, eval, Interp.real, i2, im1, Cond.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule48_listRule62Section7_3_1, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule48_listRule62Section7_3_1, Defined, eval, Interp.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rule48_listRule62Section7_3_1, Defined, eval, recEnv, Interp.real, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rule48_listRule62Section7_3_1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rule48_listRule62Section7_3_1, eval, recEnv, Interp.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).sub (hΦ2.const_mul _)
        | exact (hΦ1.mul_const _).add (hΦ2.mul_const _)
        | (trace_state; sorry)) ?_
    first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | (rw [Real.sin_add (env "c")] <;> ring1)
      | (rw [Real.cos_add (env "c")] <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2)
           | linear_combination (mul_inv_cancel₀ hc.2.1)
           | linear_combination (mul_inv_cancel₀ hc.2.2))
      | (trace_state; sorry)

theorem rule48_listRule42_real : rule48_listRule42.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule48_listRule42.conditions rule48_listRule42.body rule48_listRule42.result rule48_listRule42.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rule48_listRule42, Defined, eval, Interp.real, i2, im1, Cond.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule48_listRule42, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule48_listRule42, Defined, eval, Interp.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rule48_listRule42, Defined, eval, recEnv, Interp.real, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rule48_listRule42, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rule48_listRule42, eval, recEnv, Interp.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).sub (hΦ2.const_mul _)
        | exact (hΦ1.mul_const _).add (hΦ2.mul_const _)
        | (trace_state; sorry)) ?_
    first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | (rw [Real.sin_add (env "c")] <;> ring1)
      | (rw [Real.cos_add (env "c")] <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2)
           | linear_combination (mul_inv_cancel₀ hc.2.1)
           | linear_combination (mul_inv_cancel₀ hc.2.2))
      | (trace_state; sorry)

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

theorem rule33_listRule47Section7_3_1_nondegenerate_real : rule33_listRule47Section7_3_1_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule33_listRule47Section7_3_1_nondegenerate.conditions rule33_listRule47Section7_3_1_nondegenerate.body
    rule33_listRule47Section7_3_1_nondegenerate.result rule33_listRule47Section7_3_1_nondegenerate.integrals
  intro env hc t hF
  have hW : 4 * env "c" * env "d" * (env "q" + 1) ^ 2 ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d"))
      (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0)) (by simp [rule33_listRule47Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rule33_listRule47Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  have hneg : env "q" < -1 := by
    have h := hc (.gt (.int (-1)) (.var "q")) (by simp [rule33_listRule47Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff, pow_ne_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at hW'
  obtain ⟨⟨⟨-, hcz⟩, hd⟩, hq1⟩ := hW'
  rcases hkq : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule33_listRule47Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkq] at h
  have hq : env "q" = (k : ℝ) := (intValue?_eq _ _).1 hkq
  have hk : k < -1 := by rw [hq] at hneg; exact_mod_cast hneg
  have e1 : intValue? (env "q" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [hq]; push_cast; ring)
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule33_listRule47Section7_3_1_nondegenerate.body →
      env "d" + env "e" * w ^ 2 ≠ 0 ∧ (-1 < env "c" * w ∧ env "c" * w < 1) := by
    intro w h
    simp [rule33_listRule47Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkq, Toolkit.intValue_real_two] at h
    have hk0 : k < 0 := by omega
    tauto
  obtain ⟨hD0, hc1, hc2⟩ := hBody t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule33_listRule47Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hb := hBody w hw
    simp [Defined, eval, Interp.real, e1, Toolkit.intValue_real_two, hb.1, hb.2.1, hb.2.2]
  · filter_upwards [hF] with w hw
    have hb := hBody w hw
    simp [rule33_listRule47Section7_3_1_nondegenerate, Defined, eval, recEnv, Interp.real, e1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hcz, hd, hq1,
      hb.1, hb.2.1, hb.2.2]
  · simp only [rule33_listRule47Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t ^ 2) ^ (k + 1) *
        (env "a" + env "b" * Real.artanh (env "c" * t))) t := by
      convert hΦ using 1
      simp [eval, Interp.real, e1, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule33_listRule47Section7_3_1_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule33_listRule47Section7_3_1_nondegenerate.result) =
        fun w => -env "b" * (env "d" + env "e" * w ^ 2) ^ (k + 1) *
            (4 * env "c" * env "d" * (env "q" + 1) ^ 2)⁻¹ +
          -w * (env "d" + env "e" * w ^ 2) ^ (k + 1) *
            (env "a" + env "b" * Real.artanh (env "c" * w)) * (2 * env "d" * (env "q" + 1))⁻¹ +
          (2 * env "q" + 3) * (2 * env "d" * (env "q" + 1))⁻¹ * Φ "I1" w := by
      funext w; simp [rule33_listRule47Section7_3_1_nondegenerate, eval, recEnv, Interp.real, e1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hEF : eval Interp.real (Function.update env "x" t) rule33_listRule47Section7_3_1_nondegenerate.body =
        (env "d" + env "e" * t ^ 2) ^ k * (env "a" + env "b" * Real.artanh (env "c" * t)) := by
      simp [rule33_listRule47Section7_3_1_nondegenerate, eval, Interp.real, hkq, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hP := (hasDerivAt_zpow (k + 1) _ (Or.inl hD0)).comp t
      (Toolkit.hasDerivAt_real_even_quadratic (env "d") (env "e") t)
    have hA := (((Toolkit.hasDerivAt_artanh_of_mem hc1 hc2).comp t
      ((hasDerivAt_id' t).const_mul (env "c"))).const_mul (env "b")).const_add (env "a")
    refine ((((hP.const_mul (-env "b")).mul_const _).add (((((hasDerivAt_id' t).neg).mul hP).mul
      hA).mul_const _)).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply, Pi.mul_apply, Pi.neg_apply, add_sub_cancel_right]
    rw [Toolkit.real_zpow_succ_of _ _ (Or.inl hD0)]
    have hk1 : ((k + 1 : ℤ) : ℝ) = env "q" + 1 := by rw [hq]; push_cast; ring
    rw [hk1]
    have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hrel
    have hD := Toolkit.one_sub_sq_ne_zero_of_mem hc1 hc2
    have hD' : 1 - env "c" ^ 2 * t ^ 2 ≠ 0 := by rwa [mul_pow] at hD
    generalize (env "d" + env "e" * t ^ 2) ^ k = P
    generalize Real.artanh (env "c" * t) = T
    rw [he]
    field_simp
    ring

theorem rule33_listRule27_nondegenerate_real : rule33_listRule27_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule33_listRule27_nondegenerate.conditions rule33_listRule27_nondegenerate.body
    rule33_listRule27_nondegenerate.result rule33_listRule27_nondegenerate.integrals
  exact rule33_listRule47Section7_3_1_nondegenerate_real

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule29_listRule43Section7_3_1_nondegenerate_real : rule29_listRule43Section7_3_1_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule29_listRule43Section7_3_1_nondegenerate.conditions rule29_listRule43Section7_3_1_nondegenerate.body
    rule29_listRule43Section7_3_1_nondegenerate.result rule29_listRule43Section7_3_1_nondegenerate.integrals
  intro env hc t hF
  have hW : 2 * env "b" * env "c" * env "d" ^ 2 * (env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b"))
      (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1)))
      (.int 0)) (by simp [rule29_listRule43Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, Toolkit.intValue_real_two] using h
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rule29_listRule43Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule29_listRule43Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff, pow_ne_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    true_and] at hW'
  obtain ⟨⟨⟨hb, hcz⟩, hd⟩, hp1⟩ := hW'
  have he' : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hrel
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule29_listRule43Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkp] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hk1' : ¬ k < 1 := by omega
  have hk1'' : ¬ k - 1 < 0 := by omega
  have hkp1 : ¬ k + 1 < 0 := by omega
  have e1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have ep : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have ep' : intValue? (env "p" - 1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have ep'' : intValue? (-1 + env "p") = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule29_listRule43Section7_3_1_nondegenerate.body →
      env "d" + env "e" * w ^ 2 ≠ 0 ∧ (-1 < env "c" * w ∧ env "c" * w < 1) := by
    intro w h
    simp [rule29_listRule43Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hk0] at h
    tauto
  obtain ⟨hD0, hc1, hc2⟩ := hBody t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule29_listRule43Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hB := hBody w hw
    simp [Defined, eval, Interp.real, ep, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hk1'', hB.1, hB.2.1,
      hB.2.2]
  · filter_upwards [hF] with w hw
    have hB := hBody w hw
    simp [rule29_listRule43Section7_3_1_nondegenerate, Defined, eval, recEnv, Interp.real, e1, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, Toolkit.intValue_real_two, hb,
      hcz, hd, hp1, hk0, hkp1, hB.1, hB.2.1, hB.2.2]
  · simp only [rule29_listRule43Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (t * (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) *
        ((env "d" + env "e" * t ^ 2) ^ 2)⁻¹) t := by
      convert hΦ using 1
      simp [eval, Interp.real, ep, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule29_listRule43Section7_3_1_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule29_listRule43Section7_3_1_nondegenerate.result) =
        fun w => w * (env "a" + env "b" * Real.artanh (env "c" * w)) ^ k *
            (2 * env "d" * (env "d" + env "e" * w ^ 2))⁻¹ +
          (env "a" + env "b" * Real.artanh (env "c" * w)) ^ (k + 1) *
            (2 * env "b" * env "c" * env "d" ^ 2 * (env "p" + 1))⁻¹ +
          -env "b" * env "c" * env "p" * 2⁻¹ * Φ "I1" w := by
      funext w; simp [rule29_listRule43Section7_3_1_nondegenerate, eval, recEnv, Interp.real, e1, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, Toolkit.intValue_real_two]
    have hEF : eval Interp.real (Function.update env "x" t) rule29_listRule43Section7_3_1_nondegenerate.body =
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k *
          ((env "d" + env "e" * t ^ 2) ^ 2)⁻¹ := by
      simp [rule29_listRule43Section7_3_1_nondegenerate, eval, Interp.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA := ((S7_3.hasDerivAt_artanh_mul hc1 hc2).const_mul (env "b")).const_add (env "a")
    have hP1 := (hasDerivAt_zpow (k + 1) _ (Or.inr (by omega))).comp t hA
    have hP0 := (hasDerivAt_zpow k _ (Or.inr hk.le)).comp t hA
    have hden : 2 * env "d" * (env "d" + env "e" * t ^ 2) ≠ 0 := by
      simp [hd, hD0]
    have hQ := ((Toolkit.hasDerivAt_real_even_quadratic (env "d") (env "e") t).const_mul
      (2 * env "d")).inv (by simpa [mul_assoc] using hden)
    refine (((((hasDerivAt_id' t).mul hP0).mul hQ).add (hP1.mul_const _)).add
      (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply, Pi.mul_apply, Pi.inv_apply, add_sub_cancel_right]
    have hAk : (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k =
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) *
          (env "a" + env "b" * Real.artanh (env "c" * t)) := by
      have := Toolkit.real_zpow_succ_of (env "a" + env "b" * Real.artanh (env "c" * t)) (k - 1)
        (Or.inr (by omega))
      rwa [sub_add_cancel] at this
    rw [hAk]
    have hk1 : ((k + 1 : ℤ) : ℝ) = env "p" + 1 := by rw [hp]; push_cast; ring
    rw [hk1, ← hp]
    have hD := S7_3.one_sub_sq_mul_ne hc1 hc2
    have hD' : 1 - t ^ 2 * env "c" ^ 2 ≠ 0 := by rwa [mul_comm] at hD
    have hD2 : 1 - t ^ 2 * env "c" ^ 2 * 2 + t ^ 4 * env "c" ^ 4 ≠ 0 := by
      have : 1 - t ^ 2 * env "c" ^ 2 * 2 + t ^ 4 * env "c" ^ 4 = (1 - t ^ 2 * env "c" ^ 2) ^ 2 := by
        ring
      rw [this]; exact pow_ne_zero 2 hD'
    have hdenD : env "d" + env "e" * t ^ 2 = env "d" * (1 - env "c" ^ 2 * t ^ 2) := by
      rw [he']; ring
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) = P
    generalize env "a" + env "b" * Real.artanh (env "c" * t) = T
    rw [hdenD, he']
    field_simp
    ring

theorem rule29_listRule23_nondegenerate_real : rule29_listRule23_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule29_listRule23_nondegenerate.conditions rule29_listRule23_nondegenerate.body
    rule29_listRule23_nondegenerate.result rule29_listRule23_nondegenerate.integrals
  exact rule29_listRule43Section7_3_1_nondegenerate_real

theorem rule30_listRule44Section7_3_1_nondegenerate_real : rule30_listRule44Section7_3_1_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule30_listRule44Section7_3_1_nondegenerate.conditions rule30_listRule44Section7_3_1_nondegenerate.body
    rule30_listRule44Section7_3_1_nondegenerate.result rule30_listRule44Section7_3_1_nondegenerate.integrals
  intro env hc t hF
  have hW : 2 * env "b" * env "c" * env "d" ^ 2 * (env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b"))
      (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1)))
      (.int 0)) (by simp [rule30_listRule44Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, Toolkit.intValue_real_two] using h
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rule30_listRule44Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule30_listRule44Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff, pow_ne_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    true_and] at hW'
  obtain ⟨⟨⟨hb, hcz⟩, hd⟩, hp1⟩ := hW'
  have he' : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hrel
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule30_listRule44Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkp] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hk1' : ¬ k < 1 := by omega
  have hk1'' : ¬ k - 1 < 0 := by omega
  have hkp1 : ¬ k + 1 < 0 := by omega
  have e1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have ep : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have ep' : intValue? (env "p" - 1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have ep'' : intValue? (-1 + env "p") = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hBody : ∀ w, Defined Interp.real (Function.update env "x" w) rule30_listRule44Section7_3_1_nondegenerate.body →
      env "d" + env "e" * w ^ 2 ≠ 0 ∧ (¬ env "c" = 0 ∧ ¬ w = 0) ∧
        (-1 < w⁻¹ * (env "c")⁻¹ ∧ w⁻¹ * (env "c")⁻¹ < 1) := by
    intro w h
    simp [rule30_listRule44Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hk0] at h
    tauto
  obtain ⟨hD0, ⟨-, ht0⟩, hc1, hc2⟩ := hBody t hF.self_of_nhds
  have hct : env "c" * t ≠ 0 := mul_ne_zero hcz ht0
  have h1 : -1 < (env "c" * t)⁻¹ := by rw [mul_inv_rev]; exact hc1
  have h2 : (env "c" * t)⁻¹ < 1 := by rw [mul_inv_rev]; exact hc2
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule30_listRule44Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hB := hBody w hw
    simp [Defined, eval, Interp.real, ep, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hk1'', hB.1, hB.2.1,
      hB.2.2]
  · filter_upwards [hF] with w hw
    have hB := hBody w hw
    simp [rule30_listRule44Section7_3_1_nondegenerate, Defined, eval, recEnv, Interp.real, e1, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, Toolkit.intValue_real_two, hb,
      hcz, hd, hp1, hk0, hkp1, hB.1, hB.2.1.2, hB.2.2.1, hB.2.2.2]
  · simp only [rule30_listRule44Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (t * (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ (k - 1) *
        ((env "d" + env "e" * t ^ 2) ^ 2)⁻¹) t := by
      convert hΦ using 1
      simp [eval, Interp.real, ep, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule30_listRule44Section7_3_1_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule30_listRule44Section7_3_1_nondegenerate.result) =
        fun w => w * (env "a" + env "b" * Real.artanh (env "c" * w)⁻¹) ^ k *
            (2 * env "d" * (env "d" + env "e" * w ^ 2))⁻¹ +
          (env "a" + env "b" * Real.artanh (env "c" * w)⁻¹) ^ (k + 1) *
            (2 * env "b" * env "c" * env "d" ^ 2 * (env "p" + 1))⁻¹ +
          -env "b" * env "c" * env "p" * 2⁻¹ * Φ "I1" w := by
      funext w; simp [rule30_listRule44Section7_3_1_nondegenerate, eval, recEnv, Interp.real, e1, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, Toolkit.intValue_real_two]
    have hEF : eval Interp.real (Function.update env "x" t) rule30_listRule44Section7_3_1_nondegenerate.body =
        (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ k *
          ((env "d" + env "e" * t ^ 2) ^ 2)⁻¹ := by
      simp [rule30_listRule44Section7_3_1_nondegenerate, eval, Interp.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA := ((S7_3.hasDerivAt_artanh_inv hct h1 h2).const_mul (env "b")).const_add (env "a")
    have hP1 := (hasDerivAt_zpow (k + 1) _ (Or.inr (by omega))).comp t hA
    have hP0 := (hasDerivAt_zpow k _ (Or.inr hk.le)).comp t hA
    have hden : 2 * env "d" * (env "d" + env "e" * t ^ 2) ≠ 0 := by
      simp [hd, hD0]
    have hQ := ((Toolkit.hasDerivAt_real_even_quadratic (env "d") (env "e") t).const_mul
      (2 * env "d")).inv (by simpa [mul_assoc] using hden)
    refine (((((hasDerivAt_id' t).mul hP0).mul hQ).add (hP1.mul_const _)).add
      (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply, Pi.mul_apply, Pi.inv_apply, add_sub_cancel_right]
    have hAk : (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ k =
        (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ (k - 1) *
          (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) := by
      have := Toolkit.real_zpow_succ_of (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) (k - 1)
        (Or.inr (by omega))
      rwa [sub_add_cancel] at this
    rw [hAk]
    have hk1 : ((k + 1 : ℤ) : ℝ) = env "p" + 1 := by rw [hp]; push_cast; ring
    rw [hk1, ← hp]
    have hD := S7_3.one_sub_sq_inv_ne hct h1 h2
    have hD' : 1 - t ^ 2 * env "c" ^ 2 ≠ 0 := by rwa [mul_comm] at hD
    have hD2 : 1 - t ^ 2 * env "c" ^ 2 * 2 + t ^ 4 * env "c" ^ 4 ≠ 0 := by
      have : 1 - t ^ 2 * env "c" ^ 2 * 2 + t ^ 4 * env "c" ^ 4 = (1 - t ^ 2 * env "c" ^ 2) ^ 2 := by
        ring
      rw [this]; exact pow_ne_zero 2 hD'
    have hdenD : env "d" + env "e" * t ^ 2 = env "d" * (1 - env "c" ^ 2 * t ^ 2) := by
      rw [he']; ring
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ (k - 1) = P
    generalize env "a" + env "b" * Real.artanh (env "c" * t)⁻¹ = T
    rw [hdenD, he']
    field_simp
    ring

theorem rule30_listRule24_nondegenerate_real : rule30_listRule24_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule30_listRule24_nondegenerate.conditions rule30_listRule24_nondegenerate.body
    rule30_listRule24_nondegenerate.result rule30_listRule24_nondegenerate.integrals
  exact rule30_listRule44Section7_3_1_nondegenerate_real

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule37_listRule51Section7_3_1_nondegenerate_real : rule37_listRule51Section7_3_1_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule37_listRule51Section7_3_1_nondegenerate.conditions rule37_listRule51Section7_3_1_nondegenerate.body
    rule37_listRule51Section7_3_1_nondegenerate.result rule37_listRule51Section7_3_1_nondegenerate.integrals
  intro env hc t hF
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rule37_listRule51Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  have hqlt : env "q" < -1 := by
    have h := hc (.gt (.int (-1)) (.var "q")) (by simp [rule37_listRule51Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hpgt : 1 < env "p" := by
    have h := hc (.gt (.var "p") (.int 1)) (by simp [rule37_listRule51Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hW : 4 * env "c" * env "d" * (env "q" + 1) ^ 2 ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d"))
      (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0)) (by simp [rule37_listRule51Section7_3_1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  have hW' := hW
  simp only [mul_ne_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, true_and,
    pow_eq_zero_iff] at hW'
  obtain ⟨⟨hcz, hd⟩, hq1⟩ := hW'
  have he' : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hrel
  rcases hkq : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule37_listRule51Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkq] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rule37_listRule51Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkq, hkp] at h
  have hq : env "q" = (k : ℝ) := (intValue?_eq _ _).1 hkq
  have hp : env "p" = (l : ℝ) := (intValue?_eq _ _).1 hkp
  have hk : k < -1 := by
    have : (k : ℝ) < -1 := hq ▸ hqlt
    exact_mod_cast this
  have hl : 1 < l := by
    have : (1 : ℝ) < l := hp ▸ hpgt
    exact_mod_cast this
  have hk0 : k < 0 := by omega
  have hk1 : k + 1 < 0 := by omega
  have hl0 : ¬ l < 0 := by omega
  have hl1 : ¬ l - 1 < 0 := by omega
  have hl1' : ¬ l < 1 := by omega
  have hl2 : ¬ l - 2 < 0 := by omega
  have hl2' : ¬ l < 2 := by omega
  have eq1 : intValue? (env "q" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [hq]; push_cast; ring)
  have ep1 : intValue? (env "p" + -1) = some (l - 1) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have ep2 : intValue? (env "p" + -2) = some (l - 2) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule37_listRule51Section7_3_1_nondegenerate.body →
      env "d" + env "e" * w ^ 2 ≠ 0 ∧ (-1 < env "c" * w ∧ env "c" * w < 1) := by
    intro w h
    simp [rule37_listRule51Section7_3_1_nondegenerate, Defined, eval, Interp.real, hkq, hkp, hk0, hl0, Toolkit.intValue_real_two] at h
    tauto
  obtain ⟨hD0, h1, h2⟩ := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule37_listRule51Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have hB := hD w hw
      simp [Defined, eval, Interp.real, eq1, hkp, Toolkit.intValue_real_two, hl0, hB.1, hB.2.1, hB.2.2]
    · filter_upwards [hF] with w hw
      have hB := hD w hw
      simp [Defined, eval, Interp.real, hkq, ep2, Toolkit.intValue_real_two, hl2, hB.1, hB.2.1, hB.2.2]
  · filter_upwards [hF] with w hw
    have hB := hD w hw
    simp [rule37_listRule51Section7_3_1_nondegenerate, Defined, eval, recEnv, Interp.real, eq1, ep1, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hcz,
      hd, hq1, hl1, hl0, hB.1, hB.2.1, hB.2.2]
  · simp only [rule37_listRule51Section7_3_1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t ^ 2) ^ (k + 1) *
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ l) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, eq1, hkp, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "d" + env "e" * t ^ 2) ^ k *
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (l - 2)) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, hkq, ep2, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule37_listRule51Section7_3_1_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule37_listRule51Section7_3_1_nondegenerate.result) =
        fun w => -(env "b" * env "p") * (4 * env "c" * env "d" * (env "q" + 1) ^ 2)⁻¹ *
              ((env "d" + env "e" * w ^ 2) ^ (k + 1) *
                (env "a" + env "b" * Real.artanh (env "c" * w)) ^ (l - 1)) +
            w * (env "d" + env "e" * w ^ 2) ^ (k + 1) *
              (env "a" + env "b" * Real.artanh (env "c" * w)) ^ l *
              -(2 * env "d" * (env "q" + 1))⁻¹ +
            (2 * env "q" + 3) * (2 * env "d" * (env "q" + 1))⁻¹ * Φ "I1" w +
            env "b" ^ 2 * env "p" * (env "p" - 1) * (4 * (env "q" + 1) ^ 2)⁻¹ * Φ "I2" w := by
      funext w
      simp [rule37_listRule51Section7_3_1_nondegenerate, eval, recEnv, Interp.real, eq1, ep1, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      ring
    have hEF : eval Interp.real (Function.update env "x" t) rule37_listRule51Section7_3_1_nondegenerate.body =
        (env "d" + env "e" * t ^ 2) ^ k * (env "a" + env "b" * Real.artanh (env "c" * t)) ^ l := by
      simp [rule37_listRule51Section7_3_1_nondegenerate, eval, Interp.real, hkq, hkp, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA := ((S7_3.hasDerivAt_artanh_mul h1 h2).const_mul (env "b")).const_add (env "a")
    have hDq := (hasDerivAt_zpow (k + 1) _ (Or.inl hD0)).comp t
      (Toolkit.hasDerivAt_real_even_quadratic_alt (env "d") (env "e") t)
    have hAl1 := (hasDerivAt_zpow (l - 1) _ (Or.inr (by omega))).comp t hA
    have hAl := (hasDerivAt_zpow l _ (Or.inr (by omega))).comp t hA
    refine ((((hDq.mul hAl1).const_mul _).add
      ((((hasDerivAt_id' t).mul hDq).mul hAl).mul_const _)).add (hΦ1'.const_mul _) |>.add
      (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Pi.mul_apply, Function.comp_apply]
    have eD : (env "d" + env "e" * t ^ 2) ^ (k + 1) =
        (env "d" + env "e" * t ^ 2) ^ k * (env "d" + env "e" * t ^ 2) := zpow_add_one₀ hD0 k
    have eA : (env "a" + env "b" * Real.artanh (env "c" * t)) ^ l =
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (l - 2) *
          (env "a" + env "b" * Real.artanh (env "c" * t)) ^ 2 := by
      have := Toolkit.real_zpow_add_natCast (env "a" + env "b" * Real.artanh (env "c" * t)) (l - 2) 2 (by omega)
      rwa [show l - 2 + ((2 : ℕ) : ℤ) = l by push_cast; ring] at this
    have eA1 : (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (l - 1) =
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (l - 2) *
          (env "a" + env "b" * Real.artanh (env "c" * t)) := by
      have := Toolkit.real_zpow_add_natCast (env "a" + env "b" * Real.artanh (env "c" * t)) (l - 2) 1 (by omega)
      rwa [show l - 2 + ((1 : ℕ) : ℤ) = l - 1 by push_cast; ring, pow_one] at this
    have eA2 : (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (l - 1 - 1) =
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (l - 2) := by
      rw [show l - 1 - 1 = l - 2 by ring]
    have eD1 : (env "d" + env "e" * t ^ 2) ^ (k + 1 - 1) = (env "d" + env "e" * t ^ 2) ^ k := by
      rw [show k + 1 - 1 = k by ring]
    rw [eA2, eD1, eD, eA, eA1]
    have hkr : ((k + 1 : ℤ) : ℝ) = env "q" + 1 := by rw [hq]; push_cast; ring
    have hlr : ((l : ℤ) : ℝ) = env "p" := hp.symm
    have hl1r : ((l - 1 : ℤ) : ℝ) = env "p" - 1 := by rw [hp]; push_cast; ring
    rw [hkr, hlr, hl1r]
    have hD' := S7_3.one_sub_sq_mul_ne h1 h2
    have hD'' : 1 - t ^ 2 * env "c" ^ 2 ≠ 0 := by rwa [mul_comm] at hD'
    generalize (env "d" + env "e" * t ^ 2) ^ k = P
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (l - 2) = R
    generalize env "a" + env "b" * Real.artanh (env "c" * t) = T
    rw [he']
    field_simp
    ring

theorem rule37_listRule31_nondegenerate_real : rule37_listRule31_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule37_listRule31_nondegenerate.conditions rule37_listRule31_nondegenerate.body
    rule37_listRule31_nondegenerate.result rule37_listRule31_nondegenerate.integrals
  exact rule37_listRule51Section7_3_1_nondegenerate_real

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.1 #47: raising `q` by 1. -/
theorem rubi731r47Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule33_listRule47Section7_3_1_nondegenerate.conditions
      rule33_listRule47Section7_3_1_nondegenerate.body rule33_listRule47Section7_3_1_nondegenerate.result
      rule33_listRule47Section7_3_1_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule33_listRule47Section7_3_1_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hl1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hl1 := ord.2 _ hl1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬q + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).mul_const
    _).fun_neg).fun_add (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp'
    (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((chain (f := fun v => c * v) (ic.arctanh_at _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _).fun_neg)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbbi hd1 h1 hp1
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W2 at *
  generalize I.fn Op1.arctanh (c * t) = z1 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hw1 : (q + 1) ^ 2 = w1 at *
  generalize hw2 : q + 1 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rule33_listRule47Section7_3_1_nondegenerate_fractional_real : rule33_listRule47Section7_3_1_nondegenerate.HoldsF .real :=
  rubi731r47Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule33_listRule47Section7_3_1_nondegenerate_fractional_complex : rule33_listRule47Section7_3_1_nondegenerate.HoldsF .complex :=
  rubi731r47Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 7.3.1 #43: lowering `p` by 1. -/
theorem rubi731r43Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule29_listRule43Section7_3_1_nondegenerate.conditions
      rule29_listRule43Section7_3_1_nondegenerate.body rule29_listRule43Section7_3_1_nondegenerate.result
      rule29_listRule43Section7_3_1_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule29_listRule43Section7_3_1_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, ho1, ⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbai : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hba.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hbai0 := K.ne_of_closed_neg_one hbai.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh (c * x)) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh (c * x)) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬d = 0 ∧ ¬d + (-(c ^ 2 * d)) * x ^ 2 = 0 ∨ P.powDefined
    (2 * d * (d + (-(c ^ 2 * d)) * x ^ 2)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbai] with x hba hbb hbc hbai
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := K.ne_of_closed_neg_one hbc
    have hbc1 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := fun h => hbc0 (by rw [h]; simp)
    have hbai0 := K.ne_of_closed_neg_one hbai
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.fn Op1.arctanh (c * v)) hbb.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arctanh_at _ hba.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).fun_mul
    ((((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).const_mul _).fun_inv
    (by grind))).fun_add ((K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh (c * v))
    hd2.self_of_nhds (((chain (f := fun v => c * v) (ic.arctanh_at _ hba.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _)).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-1)) = P.pow
    (a + b * I.fn Op1.arctanh (c * t)) p / (a + b * I.fn Op1.arctanh (c * t)) ^ 1 := by
    rw [K.pow_shift hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + 1) = P.pow
    (a + b * I.fn Op1.arctanh (c * t)) p * (a + b * I.fn Op1.arctanh (c * t)) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbai hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + 1) = W2 at *
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) p = W3 at *
  generalize I.fn Op1.arctanh (c * t) = z1 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz2 : a + b * z1 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rule29_listRule43Section7_3_1_nondegenerate_fractional_real : rule29_listRule43Section7_3_1_nondegenerate.HoldsF .real :=
  rubi731r43Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rule29_listRule43Section7_3_1_nondegenerate_fractional_complex : rule29_listRule43Section7_3_1_nondegenerate.HoldsF .complex :=
  rubi731r43Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

/-- 7.3.1 #44: lowering `p` by 1. -/
theorem rubi731r44Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule30_listRule44Section7_3_1_nondegenerate.conditions
      rule30_listRule44Section7_3_1_nondegenerate.body rule30_listRule44Section7_3_1_nondegenerate.result
      rule30_listRule44Section7_3_1_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule30_listRule44Section7_3_1_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, ho1, ⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_of_closed_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh ((c * x)⁻¹)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh ((c * x)⁻¹)) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬d = 0 ∧ ¬d + (-(c ^ 2 * d)) * x ^ 2 = 0 ∨ P.powDefined
    (2 * d * (d + (-(c ^ 2 * d)) * x ^ 2)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbbi] with x hba hbb hbc hbd hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := K.ne_of_closed_neg_one hbd
    have hbd1 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := fun h => hbd0 (by rw [h]; simp)
    have hbbi0 := K.ne_of_closed_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.fn Op1.arctanh ((c * v)⁻¹)) hbc.self_of_nhds
    (((chain (f := fun v => (c * v)⁻¹) (ic.arctanh_at _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).fun_mul
    ((((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).const_mul _).fun_inv
    (by grind))).fun_add ((K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh ((c * v)⁻¹))
    hd2.self_of_nhds (((chain (f := fun v => (c * v)⁻¹) (ic.arctanh_at _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _)).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + (-1)) = P.pow
    (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p / (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) ^ 1 := by
    rw [K.pow_shift hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + 1) = P.pow
    (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p * (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbbi hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) (p + 1) = W2 at *
  generalize P.pow (a + b * I.fn Op1.arctanh ((c * t)⁻¹)) p = W3 at *
  generalize I.fn Op1.arctanh ((c * t)⁻¹) = z1 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  have hfa2 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbbi0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz5 : a + b * z1 = z5 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz5
  grind

theorem rule30_listRule44Section7_3_1_nondegenerate_fractional_real : rule30_listRule44Section7_3_1_nondegenerate.HoldsF .real :=
  rubi731r44Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rule30_listRule44Section7_3_1_nondegenerate_fractional_complex : rule30_listRule44Section7_3_1_nondegenerate.HoldsF .complex :=
  rubi731r44Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

/-- 7.3.1 #51: splitting into two integrals. -/
theorem rubi731r51Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule37_listRule51Section7_3_1_nondegenerate.conditions
      rule37_listRule51Section7_3_1_nondegenerate.body rule37_listRule51Section7_3_1_nondegenerate.result
      rule37_listRule51Section7_3_1_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule37_listRule51Section7_3_1_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, hl1, hl2, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hl1 := ord.2 _ hl1
  have hl2 := ord.1 _ hl2
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh (c * x)) (p + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn Op1.arctanh (c * x)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬q + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((((K.hasDerivAt_comp' (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh (c * v)) hd3.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arctanh_at _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp' (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.fn Op1.arctanh (c * v)) hbc.self_of_nhds
    (((chain (f := fun v => c * v) (ic.arctanh_at _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_neg)).fun_add
    (h1.const_mul _)).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-1)) = P.pow
    (a + b * I.fn Op1.arctanh (c * t)) p / (a + b * I.fn Op1.arctanh (c * t)) ^ 1 := by
    rw [K.pow_shift hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-2)) = P.pow
    (a + b * I.fn Op1.arctanh (c * t)) p / (a + b * I.fn Op1.arctanh (c * t)) ^ 2 := by
    rw [K.pow_shift hbc0 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp3 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbbi hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) (p + (-2)) = W2 at *
  generalize P.pow (a + b * I.fn Op1.arctanh (c * t)) p = W3 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = W4 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W5 at *
  generalize I.fn Op1.arctanh (c * t) = z1 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz3 : a + b * z1 = z3 at *
  generalize hw1 : (q + 1) ^ 2 = w1 at *
  generalize hw2 : q + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz3
  grind

theorem rule37_listRule51Section7_3_1_nondegenerate_fractional_real : rule37_listRule51Section7_3_1_nondegenerate.HoldsF .real :=
  rubi731r51Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule37_listRule51Section7_3_1_nondegenerate_fractional_complex : rule37_listRule51Section7_3_1_nondegenerate.HoldsF .complex :=
  rubi731r51Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

/-! Substitutions with a factor that changes sign -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule44_fractional_real : CRule.HoldsF rule44 .real :=
  antiderivSubstHoldsF_sign (by decide) fun env H₀ => by
    have hc : env "c" ≠ 0 := value_ne_zero (e := .var "c") (H₀ _ (List.mem_of_getElem? (i := 7)
      rfl))
    have hq : env "e" = -(env "c" ^ 2 * env "d") := by
      have : env "c" ^ 2 * env "d" + env "e" = 0 := by
        simpa [CondF, evalF, DefinedF, RealRule.pow_eq] using (H₀ _ (List.mem_of_getElem? (i := 0)
          rfl))
      linarith
    have hk : ∃ k : ℤ, 2 * (env "q" + 1) = k := by
      simpa [evalF] using RealRule.int (H₀ _ (List.mem_of_getElem? (i := 1) rfl))
    have hq₀ : ¬ ∃ k : ℤ, env "q" = k := RealRule.not_int (H₀ _ (List.mem_of_getElem? (i := 3) rfl))
    refine ⟨-(-env "d") ^ env "q" * (|env "c"|)⁻¹, fun v => Real.artanh (env "c" * v)⁻¹, fun v hF =>
      ?_⟩
    dsimp only [rule44] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_nat, RealRule.def_quarter, RealRule.def_root,
      RealRule.def_funs, RealRule.def_ratios, RealRule.def_pow, evalF, RealRule.casts,
      RealRule.pow_eq, RealRule.evals, RealRule.eval_ratios, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have hF₀ := hF.self_of_nhds
    obtain ⟨k₁, ⟨hcv, z₁, z₂⟩, k⟩ := hF₀
    have hv : v ≠ 0 := right_ne_zero_of_mul hcv
    have hz : (env "c" * v)⁻¹ ≠ 0 := inv_ne_zero hcv
    have hv' := abs_pos.2 hv
    have hc' := abs_pos.2 hc
    have hR : 0 < 1 - ((env "c" * v)⁻¹) ^ 2 := by nlinarith
    have eU : env "d" + env "e" * v ^ 2 = -env "d" * ((env "c" * v) ^ 2 * (1 - ((env "c" * v)⁻¹) ^
      2)) := by
      rw [hq]
      field_simp
      ring
    have pU : 0 < env "d" + env "e" * v ^ 2 := RealRule.pos_of_not_int hq₀ k₁
    have hd : 0 < -env "d" := by
      rw [eU] at pU
      exact (mul_pos_iff_of_pos_right (by positivity)).1 pU
    have hr := Real.sqrt_pos.2 hR
    have hr₂ := Real.sq_sqrt hR.le
    have s := Real.sqrt_pos.2 hd
    have e₁ : √(env "d" + env "e" * v ^ 2) = √(-env "d") * (|env "c"| * |v| * √(1 - ((env "c" *
      v)⁻¹) ^ 2)) := by
      rw [eU, Real.sqrt_mul hd.le, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_mul]
    have hI : HasStrictDerivAt (fun w => (env "c" * w)⁻¹) (-((env "c" * v) ^ 2)⁻¹ * (env "c" * 1)) v
      :=
      (hasStrictDerivAt_inv hcv).comp v ((hasStrictDerivAt_id v).const_mul (env "c"))
    have hD : HasStrictDerivAt (fun w => Real.artanh (env "c" * w)⁻¹)
        (-(env "c" * ((env "c" * v) ^ 2)⁻¹) * (1 - ((env "c" * v)⁻¹) ^ 2)⁻¹) v :=
      (HasStrictDerivAt.comp v (h₂ := Real.artanh) (RealRule.hasStrictDerivAt_artanh z₁ z₂)
        hI).congr_deriv
        (by ring)
    have hD₀ : -(env "c" * ((env "c" * v) ^ 2)⁻¹) * (1 - ((env "c" * v)⁻¹) ^ 2)⁻¹ ≠ 0 :=
      mul_ne_zero (neg_ne_zero.2 (mul_ne_zero hc (inv_ne_zero (pow_ne_zero 2 hcv))))
        (inv_ne_zero hR.ne')
    have hz₂ : 0 < ((env "c" * v)⁻¹ / √(1 - ((env "c" * v)⁻¹) ^ 2)) ^ 2 := by positivity
    have e₂ : (env "d" + env "e" * v ^ 2) ^ env "q" =
        (-env "d") ^ env "q" * ((((env "c" * v)⁻¹ / √(1 - ((env "c" * v)⁻¹) ^ 2)) ^ 2) ^ env "q")⁻¹
          := by
      rw [← Real.inv_rpow hz₂.le, ← Real.mul_rpow hd.le (inv_pos.2 hz₂).le, eU, div_pow, hr₂]
      congr 1
      field_simp
    have e₃ : √((env "c" ^ 2 * v ^ 2 + -1) * (env "c" ^ 2 * v ^ 2)⁻¹) = √(1 - ((env "c" * v)⁻¹) ^ 2)
      := by
      congr 1
      field_simp
      ring
    have e₄ : (env "c" ^ 2 * v ^ 2 + -1) * (env "c" ^ 2 * v ^ 2)⁻¹ = 1 - ((env "c" * v)⁻¹) ^ 2 := by
      field_simp
      ring
    have p₁ := Real.rpow_pos_of_pos hd (env "q")
    have p₂ := Real.rpow_pos_of_pos hz₂ (env "q")
    rw [Real.sinh_artanh ⟨z₁, z₂⟩, e₂, RealRule.rpow_odd (div_ne_zero hz hr.ne') hk hq₀]
    have hz' := abs_pos.2 (div_ne_zero hz hr.ne')
    refine ⟨hv, ⟨hcv, z₁, z₂⟩, fun E hE hx => ?_, ⟨k, .inr ⟨div_ne_zero hz hr.ne', hk⟩,
      mul_ne_zero p₂.ne' (mul_ne_zero (div_ne_zero hz hr.ne') hz'.ne')⟩, _, hD, hD₀, ?_⟩
    · rw [hx, hE "c" (by decide) (by decide), hE "d" (by decide) (by decide), hE "e" (by decide) (by
      decide), hE "q" (by decide) (by decide), neg_one_mul, e₃, e₄, e₁, Real.rpow_add hd, ← one_div
      (2 : ℝ), ← Real.sqrt_eq_rpow]
      refine ⟨⟨⟨.inl hd, mul_ne_zero (pow_ne_zero 2 hc) (pow_ne_zero 2 hv), hR.le⟩, pU.le, by
        positivity⟩, ?_⟩
      generalize (-env "d") ^ env "q" = Q at *
      generalize Real.artanh (env "c" * v)⁻¹ = A at *
      generalize √(1 - ((env "c" * v)⁻¹) ^ 2) = R at *
      generalize √(-env "d") = S at *
      have a₁ := abs_mul_abs_self v
      have a₂ := abs_mul_abs_self (env "c")
      generalize |v| = a at *
      generalize |env "c"| = b at *
      field_simp
      linear_combination a₁
    · rw [abs_div, abs_of_pos hr, abs_inv, abs_mul]
      generalize (((env "c" * v)⁻¹ / √(1 - ((env "c" * v)⁻¹) ^ 2)) ^ 2) ^ env "q" = B at *
      generalize (-env "d") ^ env "q" = Q at *
      generalize Real.artanh (env "c" * v)⁻¹ = A at *
      generalize √(1 - ((env "c" * v)⁻¹) ^ 2) = R at *
      generalize √(-env "d") = S at *
      have a₁ := abs_mul_abs_self v
      have a₂ := abs_mul_abs_self (env "c")
      generalize |v| = a at *
      generalize |env "c"| = b at *
      rw [← hr₂]
      generalize (env "a" + env "b" * A) ^ env "p" = T
      field_simp
      linear_combination -T * a₁

end

end OSR.Rubi.S7_3_4

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S7_3_4.rule41_real : OSR.Rubi.S7_3_4.rule41.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule41_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_4.rule41, OSR.Rubi.S7_3_4.rule41_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_4.rule41_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1_fractional_complex : OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1, OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1_fractional_real : OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1, OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1_real : OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1, OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1_fractional_complex : OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1, OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1_fractional_real : OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1, OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1_real : OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1, OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1_fractional_complex : OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1, OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1])
      have h1 := h (.gt (.int (-1)) (.var "q")) (by simp [OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1])
      have h2 := h (.ne (.var "q") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1_fractional_real : OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1, OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1])
      have h1 := h (.gt (.int (-1)) (.var "q")) (by simp [OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1])
      have h2 := h (.ne (.var "q") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1_real : OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1, OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1])
      have h1 := h (.gt (.int (-1)) (.var "q")) (by simp [OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1])
      have h2 := h (.ne (.var "q") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1_fractional_complex : OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1, OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1])
      have h1 := h (.gt (.int (-1)) (.var "q")) (by simp [OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1])
      have h2 := h (.ne (.var "q") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1_fractional_real : OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1, OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1])
      have h1 := h (.gt (.int (-1)) (.var "q")) (by simp [OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1])
      have h2 := h (.ne (.var "q") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1_real : OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1, OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1])
      have h1 := h (.gt (.int (-1)) (.var "q")) (by simp [OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1])
      have h2 := h (.ne (.var "q") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule29_listRule23_fractional_complex : OSR.Rubi.S7_3_4.rule29_listRule23.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule29_listRule23, OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule29_listRule23])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule29_listRule23])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule29_listRule23])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule29_listRule23])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule29_listRule23])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule29_listRule23_fractional_real : OSR.Rubi.S7_3_4.rule29_listRule23.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule29_listRule23, OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule29_listRule23])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule29_listRule23])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule29_listRule23])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule29_listRule23])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule29_listRule23])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule29_listRule23_real : OSR.Rubi.S7_3_4.rule29_listRule23.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule29_listRule23, OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule29_listRule23])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule29_listRule23])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule29_listRule23])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule29_listRule23])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule29_listRule23])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule29_listRule43Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule30_listRule24_fractional_complex : OSR.Rubi.S7_3_4.rule30_listRule24.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule30_listRule24, OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule30_listRule24])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule30_listRule24])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule30_listRule24])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule30_listRule24])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule30_listRule24])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule30_listRule24_fractional_real : OSR.Rubi.S7_3_4.rule30_listRule24.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule30_listRule24, OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule30_listRule24])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule30_listRule24])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule30_listRule24])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule30_listRule24])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule30_listRule24])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule30_listRule24_real : OSR.Rubi.S7_3_4.rule30_listRule24.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule30_listRule24, OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule30_listRule24])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule30_listRule24])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule30_listRule24])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule30_listRule24])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule30_listRule24])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule30_listRule44Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule33_listRule27_fractional_complex : OSR.Rubi.S7_3_4.rule33_listRule27.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule33_listRule27, OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule33_listRule27])
      have h1 := h (.gt (.int (-1)) (.var "q")) (by simp [OSR.Rubi.S7_3_4.rule33_listRule27])
      have h2 := h (.ne (.var "q") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S7_3_4.rule33_listRule27])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule33_listRule27])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule33_listRule27])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule33_listRule27_fractional_real : OSR.Rubi.S7_3_4.rule33_listRule27.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule33_listRule27, OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule33_listRule27])
      have h1 := h (.gt (.int (-1)) (.var "q")) (by simp [OSR.Rubi.S7_3_4.rule33_listRule27])
      have h2 := h (.ne (.var "q") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S7_3_4.rule33_listRule27])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule33_listRule27])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule33_listRule27])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule33_listRule27_real : OSR.Rubi.S7_3_4.rule33_listRule27.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule33_listRule27, OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule33_listRule27])
      have h1 := h (.gt (.int (-1)) (.var "q")) (by simp [OSR.Rubi.S7_3_4.rule33_listRule27])
      have h2 := h (.ne (.var "q") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S7_3_4.rule33_listRule27])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule33_listRule27])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule33_listRule27])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule33_listRule47Section7_3_1_nondegenerate_real

theorem OSR.Rubi.S7_3_4.rule37_listRule31_fractional_complex : OSR.Rubi.S7_3_4.rule37_listRule31.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule37_listRule31, OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule37_listRule31])
      have h1 := h (.gt (.int (-1)) (.var "q")) (by simp [OSR.Rubi.S7_3_4.rule37_listRule31])
      have h2 := h (.ne (.var "q") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S7_3_4.rule37_listRule31])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule37_listRule31])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule37_listRule31])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_4.rule37_listRule31_fractional_real : OSR.Rubi.S7_3_4.rule37_listRule31.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule37_listRule31, OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule37_listRule31])
      have h1 := h (.gt (.int (-1)) (.var "q")) (by simp [OSR.Rubi.S7_3_4.rule37_listRule31])
      have h2 := h (.ne (.var "q") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S7_3_4.rule37_listRule31])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule37_listRule31])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule37_listRule31])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_4.rule37_listRule31_real : OSR.Rubi.S7_3_4.rule37_listRule31.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_4.rule37_listRule31, OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule37_listRule31])
      have h1 := h (.gt (.int (-1)) (.var "q")) (by simp [OSR.Rubi.S7_3_4.rule37_listRule31])
      have h2 := h (.ne (.var "q") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S7_3_4.rule37_listRule31])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule37_listRule31])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S7_3_4.rule37_listRule31])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_4.rule37_listRule51Section7_3_1_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S7_3_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule51_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule51.conditions rule51.body rule51.result rule51.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule51, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceLT, zpow_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, Hg1, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7, H8⟩ := hF
  have hp1 := L.int_pow (v := d + e * x ^ 2) (e := (k1 : 𝕜)) (r := (d + e
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hn1 : a + I.fn .arctanh (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination h)
  have hp2 := L.int_pow (v := a + b * I.fn .arctanh (c
      * x)) (e := (k2 : 𝕜)) (r := (a + I.fn .arctanh (c * x) * b) ^ k2) k2 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (c * x) = (a + I.fn .arctanh (c * x) * b) by ring, ])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨H7, hp2.1⟩, hp1.1⟩, ?_⟩
  ring

theorem rule51_fractional_real : rule51.HoldsF .real := rule51_linear Laws.real

theorem rule51_fractional_complex : rule51.HoldsF .complex := rule51_linear Laws.complex

theorem rule52_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule52.conditions rule52.body rule52.result rule52.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule52, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, Hg1, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, ⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.int_pow (v := d + e * x ^ 2) (e := (k1 : 𝕜)) (r := (d + e
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hn1 : a + I.fn .arctanh (c * x)⁻¹
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by linear_combination h)
  have hp2 := L.int_pow (v := a + b * I.fn .arctanh (c
      * x)⁻¹) (e := (k2 : 𝕜)) (r := (a + I.fn .arctanh (c * x)⁻¹
      * b) ^ k2) k2 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (c * x)⁻¹ = (a + I.fn .arctanh (c * x)⁻¹ * b) by ring, ])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨⟨H7, H8⟩, hp2.1⟩, hp1.1⟩, ?_⟩
  ring

theorem rule52_fractional_real : rule52.HoldsF .real := rule52_linear Laws.real

theorem rule52_fractional_complex : rule52.HoldsF .complex := rule52_linear Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule35_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule35.conditions rule35.body rule35.result rule35.integrals := by
  refine L.reduction (derivative% rule35) rfl (by decide) fun env hc x hF => ?_
  simp only [rule35, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨hq1, Ho1, H1, H2, H3, H4⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H5, H6⟩, H7, H8⟩ := hF
  replace H7 := H7.resolve_left (Laws.not_int 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H7 (by push_cast; ring)
  have hp1 := L.half_pow (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := 3
      * 2⁻¹) (r := I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 * (d + (-(c ^ 2 * d)) * x ^ 2)) 1 H7
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arctanh (c * x)) (e := p + -1 * 1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)) p * (a + b * I.fn .arctanh (c * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arctanh (c * x)) (e := p + -1
      * 1 + -1) (r := P.pow (a + b * I.fn .arctanh (c * x)) p * ((a + b * I.fn .arctanh (c
      * x)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.fn .arctanh (c * x)) (e := p + -1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)) p * (a + b * I.fn .arctanh (c * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * I.fn .arctanh (c * x)) (e := p + -1 * 2) (r := P.pow (a + b
      * I.fn .arctanh (c * x)) p * ((a + b * I.fn .arctanh (c * x)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H8 ⊢
  have hn1 : c * d * I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := by
    rw [show c * d * I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = c * d * I.root (d + (-(c ^ 2 * d))
        * x ^ 2) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (H3)) ((L.root_ne hr1 (L.pow.ne_zero _ _ H7)))
  have hn2 : d * I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := by
    rw [show d * I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = d * I.root (d + (-(c ^ 2 * d))
        * x ^ 2) 2 by ring]
    exact mul_ne_zero (H3) ((L.root_ne hr1 (L.pow.ne_zero _ _ H7)))
  refine ⟨⟨⟨H5, hp5.1⟩, Or.inr hp1.1, H8⟩, ⟨⟨⟨⟨H5, hp2.1⟩, hr1, hn1⟩, ⟨H5, H6⟩, hr1, hn2⟩,
      ⟨fun _ => FnDeriv.arctanh ic H5 rfl, fun _ => (L.pow.ne_zero _ _ H7)⟩,
      fun _ => FnDeriv.arctanh ic H5 rfl, fun _ => (L.pow.ne_zero _ _ H7)⟩, ?_⟩
  have hx1 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H7))
  have hx2 : a + b * I.fn .arctanh (c * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn3 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H5)
      (by linear_combination (-(c * x) - 1) * h)
  have hn4 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H5)
      (by linear_combination (-(c * x) + 1) * h)
  have hn5 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn3)) (hn4)
  have hx3 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.fn .arctanh (c * x) = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 1 + -(c * x) ^ 2 = D2 at *
  generalize eD3 : d + (-(c ^ 2 * d)) * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule35_fractional_real : rule35.HoldsF .real := rule35_reduction Laws.real .real

theorem rule35_fractional_complex : rule35.HoldsF .complex := rule35_reduction Laws.complex .complex

theorem rule36_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule36.conditions rule36.body rule36.result rule36.integrals := by
  refine L.reduction (derivative% rule36) rfl (by decide) fun env hc x hF => ?_
  simp only [rule36, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨hq1, Ho1, H1, H2, H3, H4⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨⟨H5, H6⟩, H7⟩, H8, H9⟩ := hF
  replace H8 := H8.resolve_left (Laws.not_int 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H8 (by push_cast; ring)
  have hp1 := L.half_pow (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := 3
      * 2⁻¹) (r := I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 * (d + (-(c ^ 2 * d)) * x ^ 2)) 1 H8
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1 * 1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)⁻¹) p * (a + b * I.fn .arctanh (c * x)⁻¹)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1
      * 1 + -1) (r := P.pow (a + b * I.fn .arctanh (c * x)⁻¹) p * ((a + b * I.fn .arctanh (c
      * x)⁻¹) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)⁻¹) p * (a + b * I.fn .arctanh (c * x)⁻¹)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1 * 2) (r := P.pow (a + b
      * I.fn .arctanh (c * x)⁻¹) p * ((a + b * I.fn .arctanh (c * x)⁻¹) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H9 ⊢
  have hn1 : c * d * I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := by
    rw [show c * d * I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = c * d * I.root (d + (-(c ^ 2 * d))
        * x ^ 2) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (H3)) ((L.root_ne hr1 (L.pow.ne_zero _ _ H8)))
  have hn2 : d * I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := by
    rw [show d * I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = d * I.root (d + (-(c ^ 2 * d))
        * x ^ 2) 2 by ring]
    exact mul_ne_zero (H3) ((L.root_ne hr1 (L.pow.ne_zero _ _ H8)))
  refine ⟨⟨⟨⟨H5, H6⟩, hp5.1⟩, Or.inr hp1.1, H9⟩, ⟨⟨⟨⟨⟨H5, H6⟩, hp2.1⟩, hr1, hn1⟩, ⟨⟨H5, H6⟩, H7⟩,
      hr1, hn2⟩, ⟨fun _ => FnDeriv.arctanh ic H6 rfl, fun _ => (L.pow.ne_zero _ _ H8)⟩,
      fun _ => FnDeriv.arctanh ic H6 rfl, fun _ => (L.pow.ne_zero _ _ H8)⟩, ?_⟩
  have hn3 : x ≠ 0 := fun h => H5 (by linear_combination c * h)
  have hx1 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H8))
  have hx2 : a + b * I.fn .arctanh (c * x)⁻¹ ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn4 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H6) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x - 1) * ((c * x + 1) / (c ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn5 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H6) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x + 1) * ((c * x - 1) / (c ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn6 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x)⁻¹ ^ 2 = ((c * x - 1) * (c * x + 1)) / (c ^ 2
        * x ^ 2) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (hn4) (hn5)) (mul_ne_zero (pow_ne_zero _ H2) (pow_ne_zero _ hn3))
  have hx3 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize I.fn .arctanh (c * x)⁻¹ = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 1 + -(c * x)⁻¹ ^ 2 = D2 at *
  generalize eD3 : d + (-(c ^ 2 * d)) * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule36_fractional_real : rule36.HoldsF .real := rule36_reduction Laws.real .real

theorem rule36_fractional_complex : rule36.HoldsF .complex := rule36_reduction Laws.complex .complex

theorem rule38_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule38.conditions rule38.body rule38.result rule38.integrals := by
  refine L.reduction (derivative% rule38) rfl (by decide) fun env hc x hF => ?_
  simp only [rule38, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨hq1, Ho1, Ho2, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨H6, ⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d + (-(c ^ 2
      * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1 * 1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)⁻¹) p * (a + b * I.fn .arctanh (c * x)⁻¹)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + (-(c ^ 2 * d))
      * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1
      * 1 + -1) (r := P.pow (a + b * I.fn .arctanh (c * x)⁻¹) p * ((a + b * I.fn .arctanh (c
      * x)⁻¹) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)⁻¹) p * (a + b * I.fn .arctanh (c * x)⁻¹)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1 * 2) (r := P.pow (a + b
      * I.fn .arctanh (c * x)⁻¹) p * ((a + b * I.fn .arctanh (c * x)⁻¹) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : q + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : 4 * c * d * (q + 1) ^ 2 ≠ 0 := by
    rw [show 4 * c * d * (q + 1) ^ 2 = 4 * c * d * (q + 1) ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H2)) (pow_ne_zero _ hn1)
  have hn3 : 2 * d * (q + 1) ≠ 0 := by
    rw [show 2 * d * (q + 1) = 2 * d * (q + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (hn1)
  have hn4 : 4 * (q + 1) ^ 2 ≠ 0 := by
    rw [show 4 * (q + 1) ^ 2 = 4 * (q + 1) ^ 2 by ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hn1)
  refine ⟨⟨⟨hp1.1, ⟨H7, H8⟩, H9⟩, H6, ⟨H7, H8⟩, hp6.1⟩, ⟨⟨⟨⟨⟨⟨hp1.1, ⟨H7, H8⟩, hp2.1⟩, hn2⟩,
      ⟨hp1.1, ⟨H7, H8⟩, H9⟩, hn3⟩, hn3⟩, hn4⟩, fun _ => FnDeriv.arctanh ic H8 rfl,
      fun _ => FnDeriv.arctanh ic H8 rfl⟩, ?_⟩
  have hn5 : x ≠ 0 := fun h => H7 (by linear_combination c * h)
  have hx1 : a + b * I.fn .arctanh (c * x)⁻¹ ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn6 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H8) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x - 1) * ((c * x + 1) / (c ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn7 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H8) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x + 1) * ((c * x - 1) / (c ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn8 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x)⁻¹ ^ 2 = ((c * x - 1) * (c * x + 1)) / (c ^ 2
        * x ^ 2) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (hn6) (hn7)) (mul_ne_zero (pow_ne_zero _ H5) (pow_ne_zero _ hn5))
  have hn9 : q + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arctanh (c * x)⁻¹ = X1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 1 + -(c * x)⁻¹ ^ 2 = D2 at *
  generalize eD3 : q + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule38_fractional_real : rule38.HoldsF .real := rule38_reduction Laws.real .real .real

theorem rule38_fractional_complex : rule38.HoldsF .complex :=
    rule38_reduction Laws.complex .complex .complex

theorem rule39_listRule53Section7_3_1_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule39_listRule53Section7_3_1.conditions
        rule39_listRule53Section7_3_1.body rule39_listRule53Section7_3_1.result
        rule39_listRule53Section7_3_1.integrals := by
  refine L.reduction (derivative% rule39_listRule53Section7_3_1) rfl
      (by decide) fun env hc x hF => ?_
  simp only [rule39_listRule53Section7_3_1, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨hq1, Ho1, Ho2, H1, H2, H3, H4⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨H5, H6, H7⟩ := hF
  have hp1 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d + (-(c ^ 2
      * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arctanh (c * x)) (e := p + 1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)) p * (a + b * I.fn .arctanh (c * x))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + (-(c ^ 2 * d))
      * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * I.fn .arctanh (c * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : b * c * d * (p + 1) ≠ 0 := by
    rw [show b * c * d * (p + 1) = b * c * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) (H1)) (hn1)
  have hn3 : b * (p + 1) ≠ 0 := by
    rw [show b * (p + 1) = b * (p + 1) by ring]
    exact mul_ne_zero (H3) (hn1)
  refine ⟨⟨H5, H6, hp2.1⟩, ⟨⟨⟨⟨hp1.1, H6, hp2.1⟩, hn2⟩, hn3⟩, fun _ => FnDeriv.arctanh ic H6 rfl⟩,
      ?_⟩
  have hn4 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H6)
      (by linear_combination (-(c * x) - 1) * h)
  have hn5 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H6)
      (by linear_combination (-(c * x) + 1) * h)
  have hn6 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn5)
  have hn7 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arctanh (c * x) = X1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : 1 + -(c * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule39_listRule53Section7_3_1_fractional_real : rule39_listRule53Section7_3_1.HoldsF .real
    := rule39_listRule53Section7_3_1_reduction Laws.real .real .real

theorem rule39_listRule53Section7_3_1_fractional_complex : rule39_listRule53Section7_3_1.HoldsF
    .complex := rule39_listRule53Section7_3_1_reduction Laws.complex .complex .complex

theorem rule39_listRule33_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule39_listRule33.conditions rule39_listRule33.body
        rule39_listRule33.result rule39_listRule33.integrals := by
  refine L.reduction (derivative% rule39_listRule33) rfl (by decide) fun env hc x hF => ?_
  simp only [rule39_listRule33, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨hq1, Ho1, Ho2, H1, H2, H3, H4⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨H5, H6, H7⟩ := hF
  have hp1 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d + (-(c ^ 2
      * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arctanh (c * x)) (e := p + 1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)) p * (a + b * I.fn .arctanh (c * x))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + (-(c ^ 2 * d))
      * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * I.fn .arctanh (c * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : b * c * d * (p + 1) ≠ 0 := by
    rw [show b * c * d * (p + 1) = b * c * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) (H1)) (hn1)
  have hn3 : b * (p + 1) ≠ 0 := by
    rw [show b * (p + 1) = b * (p + 1) by ring]
    exact mul_ne_zero (H3) (hn1)
  refine ⟨⟨H5, H6, hp2.1⟩, ⟨⟨⟨⟨hp1.1, H6, hp2.1⟩, hn2⟩, hn3⟩, fun _ => FnDeriv.arctanh ic H6 rfl⟩,
      ?_⟩
  have hn4 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H6)
      (by linear_combination (-(c * x) - 1) * h)
  have hn5 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H6)
      (by linear_combination (-(c * x) + 1) * h)
  have hn6 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn5)
  have hn7 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arctanh (c * x) = X1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : 1 + -(c * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule39_listRule33_fractional_real : rule39_listRule33.HoldsF .real :=
    rule39_listRule33_reduction Laws.real .real .real

theorem rule39_listRule33_fractional_complex : rule39_listRule33.HoldsF .complex :=
    rule39_listRule33_reduction Laws.complex .complex .complex

theorem rule40_listRule54Section7_3_1_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule40_listRule54Section7_3_1.conditions
        rule40_listRule54Section7_3_1.body rule40_listRule54Section7_3_1.result
        rule40_listRule54Section7_3_1.integrals := by
  refine L.reduction (derivative% rule40_listRule54Section7_3_1) rfl
      (by decide) fun env hc x hF => ?_
  simp only [rule40_listRule54Section7_3_1, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨hq1, Ho1, Ho2, H1, H2, H3, H4⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨H5, ⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d + (-(c ^ 2
      * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + 1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)⁻¹) p * (a + b * I.fn .arctanh (c * x)⁻¹)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + (-(c ^ 2 * d))
      * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + 1 + -1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)⁻¹) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : b * c * d * (p + 1) ≠ 0 := by
    rw [show b * c * d * (p + 1) = b * c * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) (H1)) (hn1)
  have hn3 : b * (p + 1) ≠ 0 := by
    rw [show b * (p + 1) = b * (p + 1) by ring]
    exact mul_ne_zero (H3) (hn1)
  refine ⟨⟨H5, ⟨H6, H7⟩, hp2.1⟩, ⟨⟨⟨⟨hp1.1, ⟨H6, H7⟩, hp2.1⟩, hn2⟩, hn3⟩,
      fun _ => FnDeriv.arctanh ic H7 rfl⟩, ?_⟩
  have hn4 : x ≠ 0 := fun h => H6 (by linear_combination c * h)
  have hn5 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H7) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x - 1) * ((c * x + 1) / (c ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn6 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H7) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x + 1) * ((c * x - 1) / (c ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn7 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x)⁻¹ ^ 2 = ((c * x - 1) * (c * x + 1)) / (c ^ 2
        * x ^ 2) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (hn5) (hn6)) (mul_ne_zero (pow_ne_zero _ H4) (pow_ne_zero _ hn4))
  have hn8 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arctanh (c * x)⁻¹ = X1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : 1 + -(c * x)⁻¹ ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule40_listRule54Section7_3_1_fractional_real : rule40_listRule54Section7_3_1.HoldsF .real
    := rule40_listRule54Section7_3_1_reduction Laws.real .real .real

theorem rule40_listRule54Section7_3_1_fractional_complex : rule40_listRule54Section7_3_1.HoldsF
    .complex := rule40_listRule54Section7_3_1_reduction Laws.complex .complex .complex

theorem rule40_listRule34_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule40_listRule34.conditions rule40_listRule34.body
        rule40_listRule34.result rule40_listRule34.integrals := by
  refine L.reduction (derivative% rule40_listRule34) rfl (by decide) fun env hc x hF => ?_
  simp only [rule40_listRule34, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨hq1, Ho1, Ho2, H1, H2, H3, H4⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨H5, ⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d + (-(c ^ 2
      * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + 1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)⁻¹) p * (a + b * I.fn .arctanh (c * x)⁻¹)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + (-(c ^ 2 * d))
      * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + 1 + -1) (r := P.pow (a + b
      * I.fn .arctanh (c * x)⁻¹) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : b * c * d * (p + 1) ≠ 0 := by
    rw [show b * c * d * (p + 1) = b * c * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) (H1)) (hn1)
  have hn3 : b * (p + 1) ≠ 0 := by
    rw [show b * (p + 1) = b * (p + 1) by ring]
    exact mul_ne_zero (H3) (hn1)
  refine ⟨⟨H5, ⟨H6, H7⟩, hp2.1⟩, ⟨⟨⟨⟨hp1.1, ⟨H6, H7⟩, hp2.1⟩, hn2⟩, hn3⟩,
      fun _ => FnDeriv.arctanh ic H7 rfl⟩, ?_⟩
  have hn4 : x ≠ 0 := fun h => H6 (by linear_combination c * h)
  have hn5 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H7) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x - 1) * ((c * x + 1) / (c ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn6 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H7) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x + 1) * ((c * x - 1) / (c ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn7 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x)⁻¹ ^ 2 = ((c * x - 1) * (c * x + 1)) / (c ^ 2
        * x ^ 2) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (hn5) (hn6)) (mul_ne_zero (pow_ne_zero _ H4) (pow_ne_zero _ hn4))
  have hn8 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arctanh (c * x)⁻¹ = X1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : 1 + -(c * x)⁻¹ ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule40_listRule34_fractional_real : rule40_listRule34.HoldsF .real :=
    rule40_listRule34_reduction Laws.real .real .real

theorem rule40_listRule34_fractional_complex : rule40_listRule34.HoldsF .complex :=
    rule40_listRule34_reduction Laws.complex .complex .complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule34_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule34.conditions rule34.body rule34.result rule34.integrals := by
  refine L.reduction (derivative% rule34) rfl (by decide) fun env hc x hF => ?_
  simp only [rule34, OSR.Toolkit.Statements.lp47HyperRules_mul,
      OSR.Toolkit.Statements.lp47HyperRules_pow, OSR.Toolkit.Statements.lp47HyperRules_add,
      OSR.Rubi.S7_3_4.lp47HyperRules_atanh, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
      String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
      ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and,
      false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
      OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hq1, Ho1, H1⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨H2, H3, H4⟩ := hF
  have hp1 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)) 1 1 H2 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1 + -1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q) 1 0 H2 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : c ≠ 0 := fun h => H3 (by linear_combination x * h)
  have hn2 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination -((c * x - 1) * (c * x + 1)) * h)
  have hn3 : q + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn4 : 4 * c * d * (q + 1) ^ 2 ≠ 0 := by
    rw [show 4 * c * d * (q + 1) ^ 2 = 4 * c * d * (q + 1) ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (pow_ne_zero _ hn3)
  have hn5 : 2 * d * (q + 1) ≠ 0 := by
    rw [show 2 * d * (q + 1) = 2 * d * (q + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn3)
  refine ⟨⟨hp1.1, H3, H4⟩, ⟨⟨⟨⟨hp1.1, hn4⟩, ⟨hp1.1, H3, H4⟩, hn5⟩, hn5⟩,
      fun _ => FnDeriv.arctanh ic H4 rfl⟩, ?_⟩
  have hn6 : x ≠ 0 := fun h => H3 (by linear_combination c * h)
  have hn7 : q + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn8 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H4) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x - 1) * ((c * x + 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn9 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H4) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x + 1) * ((c * x - 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn10 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x)⁻¹ ^ 2 = ((c * x - 1) * (c * x + 1)) / (c ^ 2 * x ^ 2) by
        (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (hn8) (hn9)) (mul_ne_zero (pow_ne_zero _ hn1)
        (pow_ne_zero _ hn6))
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q = X1 at *
  generalize I.fn .arctanh (c * x)⁻¹ = X2 at *
  generalize eD1 : q + 1 = D1 at *
  generalize eD2 : 1 + -(c * x)⁻¹ ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule34_fractional_real : rule34.HoldsF .real := rule34_reduction Laws.real .real .real

theorem rule34_fractional_complex : rule34.HoldsF .complex :=
    rule34_reduction Laws.complex .complex .complex

theorem rule41_fractional_real : CRule.HoldsF rule41 .real :=
  antiderivSubstHoldsF_near (by decide) fun env H₀ => by
    have hq : (env "c") ^ 2 * (env "d") + (env "e") = 0 := by
      simpa [CondF, evalF, DefinedF, RealRule.pow_eq, Interp.real] using (H₀ _
          (List.mem_of_getElem? (i := 0) rfl))
    have hd : (env "d") ≠ 0 := value_ne_zero (e := .var "d") (H₀ _ (List.mem_of_getElem? (i :=
        4) rfl))
    have hc : (env "c") ≠ 0 := value_ne_zero (e := .var "c") (H₀ _ (List.mem_of_getElem? (i :=
        8) rfl))
    refine ⟨(env "d") ^ (env "q") * ((env "c"))⁻¹, fun v => Real.artanh ((env "c") * v),
        fun v hF => ?_⟩
    dsimp only [rule41] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_nat,
      RealRule.def_funs, RealRule.def_pow, evalF, RealRule.casts, RealRule.pow_eq, RealRule.evals,
      Function.update_self, Function.update_of_ne, true_and, and_true, ne_eq
      ] at hF ⊢
    have hF₀ := hF.self_of_nhds
    obtain ⟨k₁, k₂, k₄⟩ := hF₀
    have hu : 0 < 1 - ((env "c") * v) ^ 2 := by nlinarith [k₂.1, k₂.2]
    have e₁ : (env "d") + (env "e") * v ^ 2 = (env "d") * (1 - ((env "c") * v) ^ 2) := by
      rw [show (env "e") = -((env "c") ^ 2 * (env "d")) by linarith]
      ring
    rw [e₁] at k₁
    have hp : (∃ k : ℤ, (env "q") = k) ∨ 0 < (env "d") :=
      k₁.symm.imp (fun h => h.2) fun h => (mul_pos_iff_of_pos_right hu).1 h
    have s := Real.sqrt_pos.2 hu
    have q := Real.rpow_pos_of_pos hu (env "q")
    rw [e₁, RealRule.mul_base hp hu, Real.cosh_artanh k₂, RealRule.inv_sqrt_rpow hu]
    refine ⟨k₂, fun E hE hx => ?_, ⟨k₄, .inl (one_div_pos.2 s), (inv_pos.2 (mul_pos q hu)).ne'⟩, _,
      (RealRule.hasStrictDerivAt_artanh k₂.1 k₂.2).comp v ((hasStrictDerivAt_id v).const_mul
          (env "c")), ?_, ?_⟩
    · rw [hE "c" (by decide) (by decide), hE "d" (by decide) (by decide), hE "q" (by decide)
        (by decide)]
      exact ⟨⟨RealRule.defined_of hp hd, hc⟩, rfl⟩
    · simp [hc, hu.ne']
    · generalize (1 - ((env "c") * v) ^ 2) ^ (env "q") = Q at q ⊢
      generalize ((env "a") + (env "b") * Real.artanh ((env "c") * v)) ^ (env "p") = T
      generalize (env "d") ^ (env "q") = D
      generalize 1 - ((env "c") * v) ^ 2 = u at hu ⊢
      field_simp

theorem rule43_fractional_real : CRule.HoldsF rule43 .real :=
  antiderivSubstHoldsF_near (by decide) fun env H₀ => by
    have hq : (env "c") ^ 2 * (env "d") + (env "e") = 0 := by
      simpa [CondF, evalF, DefinedF, RealRule.pow_eq, Interp.real] using (H₀ _
          (List.mem_of_getElem? (i := 0) rfl))
    have hi : ∃ k : ℤ, (env "q") = k := RealRule.int (H₀ _ (List.mem_of_getElem? (i := 3) rfl))
    refine ⟨-(-(env "d")) ^ (env "q") * ((env "c"))⁻¹, fun v => Real.artanh ((env "c") * v)⁻¹,
        fun v hF => ?_⟩
    dsimp only [rule43] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_nat,
      RealRule.def_funs, RealRule.def_pow, evalF, RealRule.casts, RealRule.pow_eq, RealRule.evals,
      Function.update_self, Function.update_of_ne, true_and, and_true, ne_eq
      ] at hF ⊢
    have hF₀ := hF.self_of_nhds
    obtain ⟨k₁, k₂, k₄⟩ := hF₀
    have hw : (env "c") * v ≠ 0 := k₂.1
    have hc : (env "c") ≠ 0 := left_ne_zero_of_mul hw
    have hv : v ≠ 0 := right_ne_zero_of_mul hw
    have hV : 0 < 1 - ((env "c") * v)⁻¹ ^ 2 := by nlinarith [k₂.2.1, k₂.2.2]
    have eU : ((env "c") * v) ^ 2 * (1 - ((env "c") * v)⁻¹ ^ 2) = ((env "c") * v) ^ 2 - 1 :=
        by field_simp
    have hu : 0 < ((env "c") * v) ^ 2 - 1 := eU ▸ mul_pos (by positivity) hV
    have e₁ : (env "d") + (env "e") * v ^ 2 = -(env "d") * (((env "c") * v) ^ 2 - 1) := by
      rw [show (env "e") = -((env "c") ^ 2 * (env "d")) by linarith]
      ring
    rw [e₁] at k₁
    have hd : -(env "d") ≠ 0 := fun h => by rw [h, zero_mul] at k₁; simp at k₁
    have q := Real.rpow_pos_of_pos hu (env "q")
    have z : ((env "c") * v)⁻¹ / √(1 - ((env "c") * v)⁻¹ ^ 2) ≠ 0 := div_ne_zero (inv_ne_zero hw)
        (Real.sqrt_pos.2 hV).ne'
    rw [e₁, RealRule.mul_base (.inl hi) hu, Real.sinh_artanh k₂.2,
        RealRule.div_sqrt_rpow hV hw eU hi]
    refine ⟨k₂, fun E hE hx => ?_, ⟨k₄, .inr ⟨z, RealRule.two_mul_int hi⟩, (inv_pos.2
        (mul_pos q hu)).ne'⟩, _,
      HasStrictDerivAt.comp (h₂ := Real.artanh) (h := fun v => ((env "c") * v)⁻¹) v
          (RealRule.hasStrictDerivAt_artanh k₂.2.1 k₂.2.2) ((RealRule.hasStrictDerivAt_inv hw).comp
          v
        ((hasStrictDerivAt_id v).const_mul (env "c"))), ?_, ?_⟩
    · rw [hE "c" (by decide) (by decide), hE "d" (by decide) (by decide), hE "q" (by decide)
        (by decide), neg_one_mul, neg_one_mul]
      exact ⟨⟨.inr ⟨hd, hi⟩, hc⟩, rfl⟩
    · refine mul_ne_zero (by simpa using hV.ne') ?_
      simp [hc, hv]
    · generalize (((env "c") * v) ^ 2 - 1) ^ (env "q") = Q at q ⊢
      generalize ((env "a") + (env "b") * Real.artanh ((env "c") * v)⁻¹) ^ (env "p") = T
      generalize (-(env "d")) ^ (env "q") = D
      rw [← eU]
      generalize 1 - ((env "c") * v)⁻¹ ^ 2 = V at hV ⊢
      field_simp

end

end OSR.Rubi.S7_3_4
