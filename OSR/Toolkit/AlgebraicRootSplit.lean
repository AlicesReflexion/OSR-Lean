module

public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1_2_1_4.Proofs2
public import OSR.Rubi.C1.S1_2_1_4List.Proofs3
public import OSR.Rubi.C1.S1_2_1_4List.Proofs4
public import OSR.Rubi.C1.S1_2_1_7List.Proofs2
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology

theorem affineRootPos {f g d e t : ℝ}
    (hne : e*f + -d*g ≠ 0) (hh : ∀ᶠ x in 𝓝 t, 0 ≤ f+g*x) : 0 < f+g*t := by
  by_contra! hn
  have hz := le_antisymm hn hh.self_of_nhds
  have hmin : IsLocalMin (fun x : ℝ => f+g*x) t := by
    change ∀ᶠ x in 𝓝 t, f+g*t ≤ f+g*x
    simpa [hz] using hh
  have hder : HasDerivAt (fun x : ℝ => f+g*x) g t := by
    simpa using ((hasDerivAt_id t).const_mul g).const_add f
  have hg := hmin.hasDerivAt_eq_zero hder
  simp [hg] at hz
  simp [hg, hz] at hne

theorem quadraticRootPos {a b c t : ℝ}
    (hne : b^2 + -(4*a)*c ≠ 0) (hh : ∀ᶠ x in 𝓝 t, 0 ≤ a+b*x+c*x^2) :
    0 < a+b*t+c*t^2 := by
  by_contra! hn
  have hz := le_antisymm hn hh.self_of_nhds
  have hmin : IsLocalMin (fun x : ℝ => a+b*x+c*x^2) t := by
    change ∀ᶠ x in 𝓝 t, a+b*t+c*t^2 ≤ a+b*x+c*x^2
    simpa [hz] using hh
  have hd := hmin.hasDerivAt_eq_zero
    ((((hasDerivAt_id t).const_mul b).const_add a).add (((hasDerivAt_id t).pow 2).const_mul c))
  apply hne
  simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at hd
  linear_combination (b + 2*c*t) * hd - 4*c*hz

theorem algebraicRootSplit_intTwo : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem intNegOne : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology
attribute [local simp] _root_.OSR.Toolkit.algebraicRootSplit_intTwo _root_.OSR.Toolkit.intNegOne

theorem rubi1214r74Nondeg_real : Rubi.S1_2_1_4List.listRule74_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" Rubi.S1_2_1_4List.listRule74_nondegenerate.conditions Rubi.S1_2_1_4List.listRule74_nondegenerate.body Rubi.S1_2_1_4List.listRule74_nondegenerate.result Rubi.S1_2_1_4List.listRule74_nondegenerate.integrals
  refine antiderivRec_lin2 Calc.real _ ((Rubi.S1_2_1_4List.listRule74_nondegenerate.integrals[0]!).2) ((Rubi.S1_2_1_4List.listRule74_nondegenerate.integrals[1]!).2) (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.pow (.pow (.var "e") (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.pow (.var "e") (.int 2)) (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have hc0 := hcs (.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0)) (by simp [Rubi.S1_2_1_4List.listRule74_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc0
  have hc1 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [Rubi.S1_2_1_4List.listRule74_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc1
  have hc2 := hcs (.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [Rubi.S1_2_1_4List.listRule74_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc2
  have hc3 := hcs (.ne (.pow (.var "e") (.int 2)) (.int 0)) (by simp [Rubi.S1_2_1_4List.listRule74_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc3
  have h0 := hF.self_of_nhds
  simp [Rubi.S1_2_1_4List.listRule74_nondegenerate, Defined, eval, Interp.real] at h0
  have hp : 0 < env "a" + env "b" * t + env "c" * t ^ 2 := by
    apply quadraticRootPos (by convert hc1 using 1; ring)
    filter_upwards [hF] with x hx
    simp [Rubi.S1_2_1_4List.listRule74_nondegenerate, Defined, eval, Interp.real] at hx
    tauto
  repeat' casesm* _ ∧ _
  have hs := Real.sq_sqrt hp.le
  have hs0 := (Real.sqrt_pos.mpr hp).ne'
  have hp2 : 0 < env "f" + env "g" * t := by grind
  have hs2 := (Real.sqrt_pos.mpr hp2).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Rubi.S1_2_1_4List.listRule74_nondegenerate, Ok, Calc.real, Expr.varList, Defined, eval, Interp.real]
  all_goals try solve | tauto | grind (splits := 0) (ematch := 0)
  generalize Real.sqrt (env "a" + env "b" * t + env "c" * t ^ 2) = S at *
  field_simp [*]
  have hn : t * env "e" + env "d" ≠ 0 := by
    simpa [add_comm, mul_comm] using (show env "d" + env "e" * t ≠ 0 by assumption)
  ring_nf
  simp only [hs]
  field_simp [hn]
  ring

theorem rubi1214r90Nondeg_real : Rubi.S1_2_1_4List.listRule90_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" Rubi.S1_2_1_4List.listRule90_nondegenerate.conditions Rubi.S1_2_1_4List.listRule90_nondegenerate.body Rubi.S1_2_1_4List.listRule90_nondegenerate.result Rubi.S1_2_1_4List.listRule90_nondegenerate.integrals
  refine antiderivRec_lin2 Calc.real _ ((Rubi.S1_2_1_4List.listRule90_nondegenerate.integrals[0]!).2) ((Rubi.S1_2_1_4List.listRule90_nondegenerate.integrals[1]!).2) (.app2 .mul (.var "g") (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.pow (.var "e") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have hc0 := hcs (.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0)) (by simp [Rubi.S1_2_1_4List.listRule90_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc0
  have hc1 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [Rubi.S1_2_1_4List.listRule90_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc1
  have hc2 := hcs (.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [Rubi.S1_2_1_4List.listRule90_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc2
  have hc3 := hcs (.ne (.var "e") (.int 0)) (by simp [Rubi.S1_2_1_4List.listRule90_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc3
  have h0 := hF.self_of_nhds
  simp [Rubi.S1_2_1_4List.listRule90_nondegenerate, Defined, eval, Interp.real] at h0
  have hp : 0 < env "f" + env "g" * t := by
    apply affineRootPos (d := env "d") (e := env "e") (by convert hc0 using 1; ring)
    filter_upwards [hF] with x hx
    simp [Rubi.S1_2_1_4List.listRule90_nondegenerate, Defined, eval, Interp.real] at hx
    tauto
  repeat' casesm* _ ∧ _
  have hs := Real.sq_sqrt hp.le
  have hs0 := (Real.sqrt_pos.mpr hp).ne'
  have hp2 : 0 < env "a" + env "b" * t + env "c" * t ^ 2 := by grind
  have hs2 := (Real.sqrt_pos.mpr hp2).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Rubi.S1_2_1_4List.listRule90_nondegenerate, Ok, Calc.real, Expr.varList, Defined, eval, Interp.real]
  all_goals first | tauto | grind (splits := 0) (ematch := 0)

theorem rubi1214r91Nondeg_real : Rubi.S1_2_1_4List.listRule91_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" Rubi.S1_2_1_4List.listRule91_nondegenerate.conditions Rubi.S1_2_1_4List.listRule91_nondegenerate.body Rubi.S1_2_1_4List.listRule91_nondegenerate.result Rubi.S1_2_1_4List.listRule91_nondegenerate.integrals
  refine antiderivRec_lin2 Calc.real _ ((Rubi.S1_2_1_4List.listRule91_nondegenerate.integrals[0]!).2) ((Rubi.S1_2_1_4List.listRule91_nondegenerate.integrals[1]!).2) (.app2 .mul (.var "g") (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.pow (.var "e") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have hc0 := hcs (.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0)) (by simp [Rubi.S1_2_1_4List.listRule91_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc0
  have hc1 := hcs (.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [Rubi.S1_2_1_4List.listRule91_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc1
  have hc2 := hcs (.ne (.var "e") (.int 0)) (by simp [Rubi.S1_2_1_4List.listRule91_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc2
  have h0 := hF.self_of_nhds
  simp [Rubi.S1_2_1_4List.listRule91_nondegenerate, Defined, eval, Interp.real] at h0
  have hp : 0 < env "f" + env "g" * t := by
    apply affineRootPos (d := env "d") (e := env "e") (by convert hc0 using 1; ring)
    filter_upwards [hF] with x hx
    simp [Rubi.S1_2_1_4List.listRule91_nondegenerate, Defined, eval, Interp.real] at hx
    tauto
  repeat' casesm* _ ∧ _
  have hs := Real.sq_sqrt hp.le
  have hs0 := (Real.sqrt_pos.mpr hp).ne'
  have hp2 : 0 < env "a" + env "c"*t^2 := by grind
  have hs2 := (Real.sqrt_pos.mpr hp2).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Rubi.S1_2_1_4List.listRule91_nondegenerate, Ok, Calc.real, Expr.varList, Defined, eval, Interp.real]
  all_goals first | tauto | grind (splits := 0) (ematch := 0)

theorem rubi1215r16Nondeg_real : Rubi.S1_2_1_4.rule33_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" Rubi.S1_2_1_4.rule33_nondegenerate.conditions Rubi.S1_2_1_4.rule33_nondegenerate.body Rubi.S1_2_1_4.rule33_nondegenerate.result Rubi.S1_2_1_4.rule33_nondegenerate.integrals
  refine antiderivRec_lin2 Calc.real _ ((Rubi.S1_2_1_4.rule33_nondegenerate.integrals[0]!).2) ((Rubi.S1_2_1_4.rule33_nondegenerate.integrals[1]!).2) (.app2 .mul (.var "c") (.pow (.var "f") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "f") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [Rubi.S1_2_1_4.rule33_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc0
  have hc1 := hcs (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [Rubi.S1_2_1_4.rule33_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc1
  have hc2 := hcs (.ne (.var "f") (.int 0)) (by simp [Rubi.S1_2_1_4.rule33_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc2
  have h0 := hF.self_of_nhds
  simp [Rubi.S1_2_1_4.rule33_nondegenerate, Defined, eval, Interp.real] at h0
  have hp : 0 < env "a" + env "b" * t + env "c" * t ^ 2 := by
    apply quadraticRootPos (by convert hc0 using 1; ring)
    filter_upwards [hF] with x hx
    simp [Rubi.S1_2_1_4.rule33_nondegenerate, Defined, eval, Interp.real] at hx
    tauto
  repeat' casesm* _ ∧ _
  have hs := Real.sq_sqrt hp.le
  have hs0 := (Real.sqrt_pos.mpr hp).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Rubi.S1_2_1_4.rule33_nondegenerate, Ok, Calc.real, Expr.varList, Defined, eval, Interp.real]
  all_goals first | tauto | grind (splits := 0) (ematch := 0)

theorem rubi1215r17Nondeg_real : Rubi.S1_2_1_4.rule34_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" Rubi.S1_2_1_4.rule34_nondegenerate.conditions Rubi.S1_2_1_4.rule34_nondegenerate.body Rubi.S1_2_1_4.rule34_nondegenerate.result Rubi.S1_2_1_4.rule34_nondegenerate.integrals
  refine antiderivRec_lin2 Calc.real _ ((Rubi.S1_2_1_4.rule34_nondegenerate.integrals[0]!).2) ((Rubi.S1_2_1_4.rule34_nondegenerate.integrals[1]!).2) (.app2 .mul (.var "c") (.pow (.var "f") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "f") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [Rubi.S1_2_1_4.rule34_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc0
  have hc1 := hcs (.ne (.var "f") (.int 0)) (by simp [Rubi.S1_2_1_4.rule34_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc1
  have h0 := hF.self_of_nhds
  simp [Rubi.S1_2_1_4.rule34_nondegenerate, Defined, eval, Interp.real] at h0
  have hp : 0 < env "a" + env "b" * t + env "c" * t ^ 2 := by
    apply quadraticRootPos (by convert hc0 using 1; ring)
    filter_upwards [hF] with x hx
    simp [Rubi.S1_2_1_4.rule34_nondegenerate, Defined, eval, Interp.real] at hx
    tauto
  repeat' casesm* _ ∧ _
  have hs := Real.sq_sqrt hp.le
  have hs0 := (Real.sqrt_pos.mpr hp).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Rubi.S1_2_1_4.rule34_nondegenerate, Ok, Calc.real, Expr.varList, Defined, eval, Interp.real]
  all_goals first | tauto | grind (splits := 0) (ematch := 0)

theorem rubi1217r27Nondeg_real : Rubi.S1_2_1_7List.listRule27_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" Rubi.S1_2_1_7List.listRule27_nondegenerate.conditions Rubi.S1_2_1_7List.listRule27_nondegenerate.body Rubi.S1_2_1_7List.listRule27_nondegenerate.result Rubi.S1_2_1_7List.listRule27_nondegenerate.integrals
  refine antiderivRec_lin2 Calc.real _ ((Rubi.S1_2_1_7List.listRule27_nondegenerate.integrals[0]!).2) ((Rubi.S1_2_1_7List.listRule27_nondegenerate.integrals[1]!).2) (.app2 .mul (.var "C") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [Rubi.S1_2_1_7List.listRule27_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc0
  have hc1 := hcs (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [Rubi.S1_2_1_7List.listRule27_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc1
  have hc2 := hcs (.ne (.var "c") (.int 0)) (by simp [Rubi.S1_2_1_7List.listRule27_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc2
  have h0 := hF.self_of_nhds
  simp [Rubi.S1_2_1_7List.listRule27_nondegenerate, Defined, eval, Interp.real] at h0
  repeat' casesm* _ ∧ _
  have hp2 : 0 < env "d" + env "e" * t + env "f" * t^2 := by grind
  have hs2 := (Real.sqrt_pos.mpr hp2).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Rubi.S1_2_1_7List.listRule27_nondegenerate, Ok, Calc.real, Expr.varList, Defined, eval, Interp.real]
  all_goals first | tauto | grind (splits := 0) (ematch := 0)

theorem rubi1217r28Nondeg_real : Rubi.S1_2_1_7List.listRule28_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" Rubi.S1_2_1_7List.listRule28_nondegenerate.conditions Rubi.S1_2_1_7List.listRule28_nondegenerate.body Rubi.S1_2_1_7List.listRule28_nondegenerate.result Rubi.S1_2_1_7List.listRule28_nondegenerate.integrals
  refine antiderivRec_lin2 Calc.real _ ((Rubi.S1_2_1_7List.listRule28_nondegenerate.integrals[0]!).2) ((Rubi.S1_2_1_7List.listRule28_nondegenerate.integrals[1]!).2) (.app2 .mul (.var "C") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [Rubi.S1_2_1_7List.listRule28_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc0
  have hc1 := hcs (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [Rubi.S1_2_1_7List.listRule28_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc1
  have hc2 := hcs (.ne (.var "c") (.int 0)) (by simp [Rubi.S1_2_1_7List.listRule28_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc2
  have h0 := hF.self_of_nhds
  simp [Rubi.S1_2_1_7List.listRule28_nondegenerate, Defined, eval, Interp.real] at h0
  repeat' casesm* _ ∧ _
  have hp2 : 0 < env "d" + env "e" * t + env "f" * t^2 := by grind
  have hs2 := (Real.sqrt_pos.mpr hp2).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Rubi.S1_2_1_7List.listRule28_nondegenerate, Ok, Calc.real, Expr.varList, Defined, eval, Interp.real]
  all_goals first | tauto | grind (splits := 0) (ematch := 0)

end

end OSR.Toolkit
