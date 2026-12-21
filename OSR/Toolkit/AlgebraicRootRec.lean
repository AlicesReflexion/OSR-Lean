module

public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1_2_1_3List.Proofs2
public import OSR.Rubi.C1.S1_2_1_4List.Proofs3
public import OSR.Rubi.C1.S1_2_2_3.Proofs5
public import OSR.Rubi.C1.S1_2_2_4.Proofs4
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.AlgebraicRootSplit
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology

theorem ivalCast (k : ℤ) : intValue? (k : ℝ) = some k := (intValue?_eq _ _).2 rfl

theorem ivalm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology
attribute [local simp] _root_.OSR.Toolkit.ivalm4

theorem ivalm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology
attribute [local simp] _root_.OSR.Toolkit.ivalm4
attribute [local simp] _root_.OSR.Toolkit.ivalm3

theorem ivalm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology
attribute [local simp] _root_.OSR.Toolkit.ivalm4
attribute [local simp] _root_.OSR.Toolkit.ivalm3
attribute [local simp] _root_.OSR.Toolkit.ivalm2

theorem ivalm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology
attribute [local simp] _root_.OSR.Toolkit.ivalm4
attribute [local simp] _root_.OSR.Toolkit.ivalm3
attribute [local simp] _root_.OSR.Toolkit.ivalm2
attribute [local simp] _root_.OSR.Toolkit.ivalm1

theorem ival0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology
attribute [local simp] _root_.OSR.Toolkit.ivalm4
attribute [local simp] _root_.OSR.Toolkit.ivalm3
attribute [local simp] _root_.OSR.Toolkit.ivalm2
attribute [local simp] _root_.OSR.Toolkit.ivalm1
attribute [local simp] _root_.OSR.Toolkit.ival0

theorem ival1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology
attribute [local simp] _root_.OSR.Toolkit.ivalm4
attribute [local simp] _root_.OSR.Toolkit.ivalm3
attribute [local simp] _root_.OSR.Toolkit.ivalm2
attribute [local simp] _root_.OSR.Toolkit.ivalm1
attribute [local simp] _root_.OSR.Toolkit.ival0
attribute [local simp] _root_.OSR.Toolkit.ival1

theorem ival2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology
attribute [local simp] _root_.OSR.Toolkit.ivalm4
attribute [local simp] _root_.OSR.Toolkit.ivalm3
attribute [local simp] _root_.OSR.Toolkit.ivalm2
attribute [local simp] _root_.OSR.Toolkit.ivalm1
attribute [local simp] _root_.OSR.Toolkit.ival0
attribute [local simp] _root_.OSR.Toolkit.ival1
attribute [local simp] _root_.OSR.Toolkit.ival2

theorem ival3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology
attribute [local simp] _root_.OSR.Toolkit.ivalm4
attribute [local simp] _root_.OSR.Toolkit.ivalm3
attribute [local simp] _root_.OSR.Toolkit.ivalm2
attribute [local simp] _root_.OSR.Toolkit.ivalm1
attribute [local simp] _root_.OSR.Toolkit.ival0
attribute [local simp] _root_.OSR.Toolkit.ival1
attribute [local simp] _root_.OSR.Toolkit.ival2
attribute [local simp] _root_.OSR.Toolkit.ival3

theorem ival4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology
attribute [local simp] _root_.OSR.Toolkit.ivalm4
attribute [local simp] _root_.OSR.Toolkit.ivalm3
attribute [local simp] _root_.OSR.Toolkit.ivalm2
attribute [local simp] _root_.OSR.Toolkit.ivalm1
attribute [local simp] _root_.OSR.Toolkit.ival0
attribute [local simp] _root_.OSR.Toolkit.ival1
attribute [local simp] _root_.OSR.Toolkit.ival2
attribute [local simp] _root_.OSR.Toolkit.ival3
attribute [local simp] _root_.OSR.Toolkit.ival4

theorem ival5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology
attribute [local simp] _root_.OSR.Toolkit.ivalm4
attribute [local simp] _root_.OSR.Toolkit.ivalm3
attribute [local simp] _root_.OSR.Toolkit.ivalm2
attribute [local simp] _root_.OSR.Toolkit.ivalm1
attribute [local simp] _root_.OSR.Toolkit.ival0
attribute [local simp] _root_.OSR.Toolkit.ival1
attribute [local simp] _root_.OSR.Toolkit.ival2
attribute [local simp] _root_.OSR.Toolkit.ival3
attribute [local simp] _root_.OSR.Toolkit.ival4
attribute [local simp] _root_.OSR.Toolkit.ival5

theorem intShiftm2 (k : ℤ) : intValue? ((k : ℝ) + (-2)) = some (k + (-2)) :=
  (intValue?_eq _ _).2 (by push_cast; ring)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology
attribute [local simp] _root_.OSR.Toolkit.ivalm4
attribute [local simp] _root_.OSR.Toolkit.ivalm3
attribute [local simp] _root_.OSR.Toolkit.ivalm2
attribute [local simp] _root_.OSR.Toolkit.ivalm1
attribute [local simp] _root_.OSR.Toolkit.ival0
attribute [local simp] _root_.OSR.Toolkit.ival1
attribute [local simp] _root_.OSR.Toolkit.ival2
attribute [local simp] _root_.OSR.Toolkit.ival3
attribute [local simp] _root_.OSR.Toolkit.ival4
attribute [local simp] _root_.OSR.Toolkit.ival5
attribute [local simp] _root_.OSR.Toolkit.intShiftm2

theorem intShiftm1 (k : ℤ) : intValue? ((k : ℝ) + (-1)) = some (k + (-1)) :=
  (intValue?_eq _ _).2 (by push_cast; ring)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology
attribute [local simp] _root_.OSR.Toolkit.ivalm4
attribute [local simp] _root_.OSR.Toolkit.ivalm3
attribute [local simp] _root_.OSR.Toolkit.ivalm2
attribute [local simp] _root_.OSR.Toolkit.ivalm1
attribute [local simp] _root_.OSR.Toolkit.ival0
attribute [local simp] _root_.OSR.Toolkit.ival1
attribute [local simp] _root_.OSR.Toolkit.ival2
attribute [local simp] _root_.OSR.Toolkit.ival3
attribute [local simp] _root_.OSR.Toolkit.ival4
attribute [local simp] _root_.OSR.Toolkit.ival5
attribute [local simp] _root_.OSR.Toolkit.intShiftm2
attribute [local simp] _root_.OSR.Toolkit.intShiftm1

theorem intShift1 (k : ℤ) : intValue? ((k : ℝ) + (1)) = some (k + (1)) :=
  (intValue?_eq _ _).2 (by push_cast; ring)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology
attribute [local simp] _root_.OSR.Toolkit.ivalm4
attribute [local simp] _root_.OSR.Toolkit.ivalm3
attribute [local simp] _root_.OSR.Toolkit.ivalm2
attribute [local simp] _root_.OSR.Toolkit.ivalm1
attribute [local simp] _root_.OSR.Toolkit.ival0
attribute [local simp] _root_.OSR.Toolkit.ival1
attribute [local simp] _root_.OSR.Toolkit.ival2
attribute [local simp] _root_.OSR.Toolkit.ival3
attribute [local simp] _root_.OSR.Toolkit.ival4
attribute [local simp] _root_.OSR.Toolkit.ival5
attribute [local simp] _root_.OSR.Toolkit.intShiftm2
attribute [local simp] _root_.OSR.Toolkit.intShiftm1
attribute [local simp] _root_.OSR.Toolkit.intShift1

theorem intShift2 (k : ℤ) : intValue? ((k : ℝ) + (2)) = some (k + (2)) :=
  (intValue?_eq _ _).2 (by push_cast; ring)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology
attribute [local simp] _root_.OSR.Toolkit.ivalm4
attribute [local simp] _root_.OSR.Toolkit.ivalm3
attribute [local simp] _root_.OSR.Toolkit.ivalm2
attribute [local simp] _root_.OSR.Toolkit.ivalm1
attribute [local simp] _root_.OSR.Toolkit.ival0
attribute [local simp] _root_.OSR.Toolkit.ival1
attribute [local simp] _root_.OSR.Toolkit.ival2
attribute [local simp] _root_.OSR.Toolkit.ival3
attribute [local simp] _root_.OSR.Toolkit.ival4
attribute [local simp] _root_.OSR.Toolkit.ival5
attribute [local simp] _root_.OSR.Toolkit.intShiftm2
attribute [local simp] _root_.OSR.Toolkit.intShiftm1
attribute [local simp] _root_.OSR.Toolkit.intShift1
attribute [local simp] _root_.OSR.Toolkit.intShift2
attribute [local simp] _root_.OSR.Toolkit.ivalCast

theorem twoMinusOne : intValue? (2 + -1 : ℝ) = some 1 := by norm_num

theorem fourMinusOne : intValue? (4 + -1 : ℝ) = some 3 := by norm_num

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology
attribute [local simp] _root_.OSR.Toolkit.ivalm4
attribute [local simp] _root_.OSR.Toolkit.ivalm3
attribute [local simp] _root_.OSR.Toolkit.ivalm2
attribute [local simp] _root_.OSR.Toolkit.ivalm1
attribute [local simp] _root_.OSR.Toolkit.ival0
attribute [local simp] _root_.OSR.Toolkit.ival1
attribute [local simp] _root_.OSR.Toolkit.ival2
attribute [local simp] _root_.OSR.Toolkit.ival3
attribute [local simp] _root_.OSR.Toolkit.ival4
attribute [local simp] _root_.OSR.Toolkit.ival5
attribute [local simp] _root_.OSR.Toolkit.intShiftm2
attribute [local simp] _root_.OSR.Toolkit.intShiftm1
attribute [local simp] _root_.OSR.Toolkit.intShift1
attribute [local simp] _root_.OSR.Toolkit.intShift2
attribute [local simp] _root_.OSR.Toolkit.ivalCast
attribute [local simp] _root_.OSR.Toolkit.twoMinusOne _root_.OSR.Toolkit.fourMinusOne

theorem algebraicRootRec_shiftOne {x : ℝ} {m : ℤ} (h : m < 0 → x ≠ 0) :
    x ^ (m + 1) = x ^ m * x := by
  by_cases hx : x = 0
  · have hm : 0 ≤ m := by by_contra! hn; exact h hn hx
    lift m to ℕ using hm
    rw [show (m : ℤ) + 1 = ((m+1 : ℕ) : ℤ) by omega, zpow_natCast, zpow_natCast, pow_succ]
  · exact zpow_add_one₀ hx m

set_option maxHeartbeats 1800000 in
theorem rubi1213r32Nondeg_real : Rubi.S1_2_1_3List.listRule32_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" Rubi.S1_2_1_3List.listRule32_nondegenerate.conditions Rubi.S1_2_1_3List.listRule32_nondegenerate.body Rubi.S1_2_1_3List.listRule32_nondegenerate.result Rubi.S1_2_1_3List.listRule32_nondegenerate.integrals
  refine antiderivRec_open Calc.real _ (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int (-1)))) (Rubi.S1_2_1_3List.listRule32_nondegenerate.integrals.head!.2) (.app2 .mul (.app2 .add (.app2 .mul (.var "m") (.app2 .add (.app2 .mul (.var "g") (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "f")))) (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have ht := hF.self_of_nhds
    simp [Rubi.S1_2_1_3List.listRule32_nondegenerate, Defined, eval, Interp.real, hm] at ht
  have hmcast : env "m" = (km : ℝ) := (intValue?_eq _ _).1 hm
  rcases hp : intValue? (env "p") with _ | kp
  · have ht := hF.self_of_nhds
    simp [Rubi.S1_2_1_3List.listRule32_nondegenerate, Defined, eval, Interp.real, hp] at ht
  have hpcast : env "p" = (kp : ℝ) := (intValue?_eq _ _).1 hp
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [Rubi.S1_2_1_3List.listRule32_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc0
  have hc1 := hcs (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [Rubi.S1_2_1_3List.listRule32_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc1
  have hc2 := hcs (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)) (by simp [Rubi.S1_2_1_3List.listRule32_nondegenerate])
  simp [Cond.Holds, Defined, eval, hmcast, hpcast] at hc2
  have hc4 := hcs (.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0)) (by simp [Rubi.S1_2_1_3List.listRule32_nondegenerate])
  simp [Cond.Holds, Defined, eval, hmcast, hpcast] at hc4
  have hc5 := hcs (.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0)) (by simp [Rubi.S1_2_1_3List.listRule32_nondegenerate])
  simp [Cond.Holds, Defined, eval, hmcast, hpcast] at hc5
  have ht := hF.self_of_nhds
  simp [Rubi.S1_2_1_3List.listRule32_nondegenerate, Defined, eval, Interp.real, hmcast, hpcast, intValue?_eq] at ht
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Rubi.S1_2_1_3List.listRule32_nondegenerate, Defined, eval, d, Ok, Calc.real, Interp.real, Expr.varList, hmcast, hpcast, intValue?_eq]
  all_goals try solve | tauto | grind (splits := 4) (ematch := 0)
  have hPshift := algebraicRootRec_shiftOne (x := env "a" + env "b" * t + env "c" * t^2) (m := kp) (by assumption)
  have hfactor : (env "e")^2 * (env "a" + env "b" * t + env "c" * t^2) = (env "d" + env "e" * t) * (env "e"*env "c"*t + env "e"*env "b" - env "c"*env "d") := by
    linear_combination hc1
  rw [hPshift]
  by_cases hx : env "d" + env "e" * t = 0
  · have hZ : env "a" + env "b" * t + env "c" * t^2 = 0 := by
      rw [hx, zero_mul] at hfactor
      rcases mul_eq_zero.mp hfactor with he | h
      · have : env "e" = 0 := by simpa using he
        contradiction
      · exact h
    by_cases hm0 : km = 0 <;> by_cases hp0 : kp = 0
    all_goals simp [hx, hZ, hm0, hp0, zero_zpow_eq]
    field_simp [*]
    ring1
  · rw [zpow_add₀ hx, zpow_neg_one]
    generalize (env "d" + env "e" * t) ^ km = P
    generalize (env "a" + env "b" * t + env "c" * t^2) ^ kp = Q
    field_simp (disch := first | positivity | assumption | grind (ematch := 0))
    grind (splits := 0)

set_option maxHeartbeats 1800000 in
theorem rubi1214r70Nondeg_real : Rubi.S1_2_1_4List.listRule70_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" Rubi.S1_2_1_4List.listRule70_nondegenerate.conditions Rubi.S1_2_1_4List.listRule70_nondegenerate.body Rubi.S1_2_1_4List.listRule70_nondegenerate.result Rubi.S1_2_1_4List.listRule70_nondegenerate.integrals
  refine antiderivRec_open Calc.real _ (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 5))) (.int (-1)))) (Rubi.S1_2_1_4List.listRule70_nondegenerate.integrals.head!.2) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 5))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have ht := hF.self_of_nhds
    simp [Rubi.S1_2_1_4List.listRule70_nondegenerate, Defined, eval, Interp.real, hm] at ht
  have hmcast : env "m" = (km : ℝ) := (intValue?_eq _ _).1 hm
  have hc0 := hcs (.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0)) (by simp [Rubi.S1_2_1_4List.listRule70_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc0
  have hc1 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [Rubi.S1_2_1_4List.listRule70_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc1
  have hc2 := hcs (.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [Rubi.S1_2_1_4List.listRule70_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc2
  have hc4 := hcs (.ge (.var "m") (.int (-1))) (by simp [Rubi.S1_2_1_4List.listRule70_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, hmcast] at hc4
  have hc5 := hcs (.ne (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 5))) (.int 0)) (by simp [Rubi.S1_2_1_4List.listRule70_nondegenerate])
  simp [Cond.Holds, Defined, eval, hmcast] at hc5
  have ht := hF.self_of_nhds
  simp [Rubi.S1_2_1_4List.listRule70_nondegenerate, Defined, eval, Interp.real, hmcast, intValue?_eq] at ht
  repeat' casesm* _ ∧ _
  have hP : 0 < env "f" + env "g"*t := by
    apply affineRootPos (d := env "d") (e := env "e") (by convert hc0 using 1; ring)
    filter_upwards [hF] with w hw
    simp [Rubi.S1_2_1_4List.listRule70_nondegenerate, Defined, eval, Interp.real, hmcast, intValue?_eq] at hw
    tauto
  have hQ : 0 < env "a" + env "b"*t + env "c"*t^2 := by
    apply quadraticRootPos (by convert hc1 using 1; ring)
    filter_upwards [hF] with w hw
    simp [Rubi.S1_2_1_4List.listRule70_nondegenerate, Defined, eval, Interp.real, hmcast, intValue?_eq] at hw
    tauto
  have hsP := Real.sq_sqrt hP.le
  have hsQ := Real.sq_sqrt hQ.le
  have hsPd := (Real.sqrt_pos.mpr hP).ne'
  have hsQd := (Real.sqrt_pos.mpr hQ).ne'
  have hkm : -1 ≤ km := by exact_mod_cast (show (-1 : ℝ) ≤ (km : ℝ) by grind)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Rubi.S1_2_1_4List.listRule70_nondegenerate, Defined, eval, d, Ok, Calc.real, Interp.real, Expr.varList, hmcast, intValue?_eq]
  all_goals try solve | tauto | grind (splits := 4) (ematch := 0)
  rw [algebraicRootRec_shiftOne (x := env "d" + env "e" * t) (m := km) (by assumption)]
  generalize (env "d" + env "e" * t) ^ km = P
  generalize Real.sqrt (env "a" + env "b" * t + env "c" * t^2) = S at *
  generalize Real.sqrt (env "f"+env "g"*t) = T at *
  field_simp (disch := first | positivity | assumption | grind (ematch := 0))
  grind (splits := 0)

set_option maxHeartbeats 1800000 in
theorem rubi1223r39Nondeg_real : Rubi.S1_2_2_3.listRule39_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" Rubi.S1_2_2_3.listRule39_nondegenerate.conditions Rubi.S1_2_2_3.listRule39_nondegenerate.body Rubi.S1_2_2_3.listRule39_nondegenerate.result Rubi.S1_2_2_3.listRule39_nondegenerate.integrals
  refine antiderivRec_open Calc.real _ (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (Rubi.S1_2_2_3.listRule39_nondegenerate.integrals.head!.2) (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hq : intValue? (env "q") with _ | kq
  · have ht := hF.self_of_nhds
    simp [Rubi.S1_2_2_3.listRule39_nondegenerate, Defined, eval, Interp.real, hq] at ht
  have hqcast : env "q" = (kq : ℝ) := (intValue?_eq _ _).1 hq
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [Rubi.S1_2_2_3.listRule39_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc0
  have hc2 := hcs (.gt (.int (-1)) (.var "q")) (by simp [Rubi.S1_2_2_3.listRule39_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, hqcast] at hc2
  have hc3 := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int 0)) (by simp [Rubi.S1_2_2_3.listRule39_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, hqcast] at hc3
  have ht := hF.self_of_nhds
  simp [Rubi.S1_2_2_3.listRule39_nondegenerate, Defined, eval, Interp.real, hqcast, intValue?_eq] at ht
  repeat' casesm* _ ∧ _
  have hQ : 0 < env "a" + env "b" * t^2 + env "c" * t^4 := by grind
  have hsQ := Real.sq_sqrt hQ.le
  have hsN := (Real.sqrt_pos.mpr hQ).ne'
  have hkq : kq < -1 := by exact_mod_cast hc2
  have hX : env "d" + env "e"*t^2 ≠ 0 := by grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Rubi.S1_2_2_3.listRule39_nondegenerate, Defined, eval, d, Ok, Calc.real, Interp.real, Expr.varList, hqcast, intValue?_eq]
  all_goals try solve | tauto | grind (splits := 4) (ematch := 0)
  rw [algebraicRootRec_shiftOne (x := env "d" + env "e" * t^2) (m := kq) (by assumption)]
  generalize (env "d" + env "e" * t^2) ^ kq = P
  generalize Real.sqrt (env "a" + env "b" * t^2 + env "c" * t^4) = S at *
  field_simp (disch := first | positivity | assumption | grind (ematch := 0))
  ring_nf
  simp only [hsQ]
  ring1

set_option maxHeartbeats 1800000 in
theorem rubi1223r40Nondeg_real : Rubi.S1_2_2_3.listRule40_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" Rubi.S1_2_2_3.listRule40_nondegenerate.conditions Rubi.S1_2_2_3.listRule40_nondegenerate.body Rubi.S1_2_2_3.listRule40_nondegenerate.result Rubi.S1_2_2_3.listRule40_nondegenerate.integrals
  refine antiderivRec_open Calc.real _ (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (Rubi.S1_2_2_3.listRule40_nondegenerate.integrals.head!.2) (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hq : intValue? (env "q") with _ | kq
  · have ht := hF.self_of_nhds
    simp [Rubi.S1_2_2_3.listRule40_nondegenerate, Defined, eval, Interp.real, hq] at ht
  have hqcast : env "q" = (kq : ℝ) := (intValue?_eq _ _).1 hq
  have hc1 := hcs (.gt (.int (-1)) (.var "q")) (by simp [Rubi.S1_2_2_3.listRule40_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, hqcast] at hc1
  have hc2 := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int 0)) (by simp [Rubi.S1_2_2_3.listRule40_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, hqcast] at hc2
  have ht := hF.self_of_nhds
  simp [Rubi.S1_2_2_3.listRule40_nondegenerate, Defined, eval, Interp.real, hqcast, intValue?_eq] at ht
  repeat' casesm* _ ∧ _
  have hQ : 0 < env "a" + env "c" * t^4 := by grind
  have hsQ := Real.sq_sqrt hQ.le
  have hsN := (Real.sqrt_pos.mpr hQ).ne'
  have hkq : kq < -1 := by exact_mod_cast hc1
  have hX : env "d" + env "e"*t^2 ≠ 0 := by grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Rubi.S1_2_2_3.listRule40_nondegenerate, Defined, eval, d, Ok, Calc.real, Interp.real, Expr.varList, hqcast, intValue?_eq]
  all_goals try solve | tauto | grind (splits := 4) (ematch := 0)
  rw [algebraicRootRec_shiftOne (x := env "d" + env "e" * t^2) (m := kq) (by assumption)]
  generalize (env "d" + env "e" * t^2) ^ kq = P
  generalize Real.sqrt (env "a" + env "c" * t^4) = S at *
  field_simp (disch := first | positivity | assumption | grind (ematch := 0))
  grind (splits := 0)

set_option maxHeartbeats 1800000 in
theorem rubi1224r69Nondeg_real : Rubi.S1_2_2_4.rule99_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" Rubi.S1_2_2_4.rule99_nondegenerate.conditions Rubi.S1_2_2_4.rule99_nondegenerate.body Rubi.S1_2_2_4.rule99_nondegenerate.result Rubi.S1_2_2_4.rule99_nondegenerate.integrals
  refine antiderivRec_open Calc.real _ (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (Rubi.S1_2_2_4.rule99_nondegenerate.integrals.head!.2) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have ht := hF.self_of_nhds
    simp [Rubi.S1_2_2_4.rule99_nondegenerate, Defined, eval, Interp.real, hm] at ht
  have hmcast : env "m" = (km : ℝ) := (intValue?_eq _ _).1 hm
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [Rubi.S1_2_2_4.rule99_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc0
  have hc2 := hcs (.gt (.int 0) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))) (by simp [Rubi.S1_2_2_4.rule99_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, hmcast] at hc2
  have hc3 := hcs (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [Rubi.S1_2_2_4.rule99_nondegenerate])
  simp [Cond.Holds, Defined, eval, hmcast] at hc3
  have ht := hF.self_of_nhds
  simp [Rubi.S1_2_2_4.rule99_nondegenerate, Defined, eval, Interp.real, hmcast, intValue?_eq] at ht
  repeat' casesm* _ ∧ _
  have hQ : 0 < env "a" + env "b" * t^2 + env "c" * t^4 := by grind
  have hsQ := Real.sq_sqrt hQ.le
  have hsN := (Real.sqrt_pos.mpr hQ).ne'
  have hkm : km < 0 := by exact_mod_cast (show (km : ℝ) < 0 by linarith)
  have htN : t ≠ 0 := by grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Rubi.S1_2_2_4.rule99_nondegenerate, Defined, eval, d, Ok, Calc.real, Interp.real, Expr.varList, hmcast, intValue?_eq]
  all_goals try solve | tauto | grind (splits := 4) (ematch := 0)
  rw [algebraicRootRec_shiftOne (x := t) (m := km) (by assumption)]
  rw [zpow_add₀ htN km 2, zpow_ofNat]
  generalize (t) ^ km = P
  generalize Real.sqrt (env "a" + env "b" * t^2 + env "c" * t^4) = S at *
  field_simp (disch := first | positivity | assumption | grind (ematch := 0))
  grind (splits := 0)

set_option maxHeartbeats 1800000 in
theorem rubi1224r70Nondeg_real : Rubi.S1_2_2_4.rule100_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" Rubi.S1_2_2_4.rule100_nondegenerate.conditions Rubi.S1_2_2_4.rule100_nondegenerate.body Rubi.S1_2_2_4.rule100_nondegenerate.result Rubi.S1_2_2_4.rule100_nondegenerate.integrals
  refine antiderivRec_open Calc.real _ (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (Rubi.S1_2_2_4.rule100_nondegenerate.integrals.head!.2) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have ht := hF.self_of_nhds
    simp [Rubi.S1_2_2_4.rule100_nondegenerate, Defined, eval, Interp.real, hm] at ht
  have hmcast : env "m" = (km : ℝ) := (intValue?_eq _ _).1 hm
  have hc1 := hcs (.gt (.int 0) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))) (by simp [Rubi.S1_2_2_4.rule100_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, hmcast] at hc1
  have hc2 := hcs (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [Rubi.S1_2_2_4.rule100_nondegenerate])
  simp [Cond.Holds, Defined, eval, hmcast] at hc2
  have ht := hF.self_of_nhds
  simp [Rubi.S1_2_2_4.rule100_nondegenerate, Defined, eval, Interp.real, hmcast, intValue?_eq] at ht
  repeat' casesm* _ ∧ _
  have hQ : 0 < env "a" + env "c" * t^4 := by grind
  have hsQ := Real.sq_sqrt hQ.le
  have hsN := (Real.sqrt_pos.mpr hQ).ne'
  have hkm : km < 0 := by exact_mod_cast (show (km : ℝ) < 0 by linarith)
  have htN : t ≠ 0 := by grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Rubi.S1_2_2_4.rule100_nondegenerate, Defined, eval, d, Ok, Calc.real, Interp.real, Expr.varList, hmcast, intValue?_eq]
  all_goals try solve | tauto | grind (splits := 4) (ematch := 0)
  rw [algebraicRootRec_shiftOne (x := t) (m := km) (by assumption)]
  rw [zpow_add₀ htN km 2, zpow_ofNat]
  generalize (t) ^ km = P
  generalize Real.sqrt (env "a" + env "c" * t^4) = S at *
  field_simp (disch := first | positivity | assumption | grind (ematch := 0))
  grind (splits := 0)

end

end OSR.Toolkit
