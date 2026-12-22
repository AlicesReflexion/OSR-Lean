module

public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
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
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.Statements
public import OSR.Toolkit.Syntax
public import OSR.Toolkit.Tangent
public import OSR.Toolkit.Trigonometric
public import OSR.Toolkit.TrigonometricValues
public import OSRTest.Calculus
public import OSR.Toolkit.RealTrigRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_3_1_2

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology

theorem splitSecant (a b d angle q : ℝ) (hd : d ≠ 0) (hc : Real.cos angle ≠ 0)
    (hg : a^2 + b^2 ≠ 0) (hx : a+b*Real.tan angle ≠ 0) :
    q*(a+b*Real.tan angle)⁻¹ = (a^2+b^2)⁻¹*(q*(a + -(b*Real.tan angle))) +
      b^2*((a^2+b^2)⁻¹*(d^2)⁻¹)*(q*(d*(Real.cos angle)⁻¹)^2*(a+b*Real.tan angle)⁻¹) := by
  rw [Real.tan_eq_sin_div_cos] at hx ⊢
  have hn : a*Real.cos angle+b*Real.sin angle ≠ 0 := by
    intro h
    apply hx
    field_simp
    linarith
  have circle := Real.sin_sq_add_cos_sq angle
  field_simp [*]
  grobner

theorem listRule26_source_real : listRule26_source.Holds .real := by
  apply Toolkit.pointwise listRule26_source.body (listRule26_source.integrals[0]!).2 (listRule26_source.integrals[1]!).2 (Toolkit.firstCoeff listRule26_source.result) (Toolkit.secondCoeff listRule26_source.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show listRule26_source.conditions[0]! ∈ listRule26_source.conditions by simp [listRule26_source])
  have g1 := guards _ (show listRule26_source.conditions[1]! ∈ listRule26_source.conditions by simp [listRule26_source])
  have g2 := guards _ (show listRule26_source.conditions[2]! ∈ listRule26_source.conditions by simp [listRule26_source])
  norm_num [listRule26_source, Toolkit.firstCoeff, Toolkit.secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.sec, Fn.csc, Real.cot_eq_cos_div_sin] at g0 g1 g2 hw ⊢

  obtain ⟨k,hk⟩ := g1
  have hm := (intValue?_eq _ _).1 hk
  rw [hm] at g2 hw ⊢
  have neg : k < 0 := by exact_mod_cast g2
  simp only [Toolkit.intValue_real_intCast, Toolkit.intValue_real_add_two, Option.some.injEq, exists_eq_left', neg, true_implies] at hw ⊢
  have d0 : env "d" ≠ 0 := by tauto
  have c0 : Real.cos (env "e" + env "f" * w) ≠ 0 := by tauto
  have x0 : env "a"+env "b"*Real.tan (env "e"+env "f"*w) ≠ 0 := by tauto
  have s0 := mul_ne_zero d0 (inv_ne_zero c0)
  rw [zpow_add₀ s0, zpow_ofNat]
  exact ⟨g0, ⟨d0,g0⟩, by tauto, by tauto, splitSecant _ _ _ _ _ d0 c0 g0 x0⟩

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

/-- integration.rubi_4_3_1_2_r23 with non-degeneracy conditions (numerically checked) -/
def listRule23_nondegenerate : CRule where
  id := "integration.rubi_4_3_1_2_r23_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.var "m") (.int 2))) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "d", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 12685
  description := "RUBI 4.3.1.2 #23"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:23" "4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n.m#23"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1750000 in
theorem listRule23_nondegenerate_real : listRule23_nondegenerate.Holds .real := by
  refine antiderivRec_open Calc.real listRule23_nondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (listRule23_nondegenerate.integrals[0]!).2 (.app2 .mul (.int 1) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [listRule23_nondegenerate, Interp.real, Defined, eval, hm] at h
  have em := (intValue?_eq _ _).mp hm
  have idx0 : intValue? (((m:ℝ) + -1) : ℝ) = some (m - 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx1 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx2 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx3 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx4 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx5 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx6 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx7 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx8 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8
  have guard0 := hcs (listRule23_nondegenerate.conditions[0]!) (by simp [listRule23_nondegenerate])
  norm_num [listRule23_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8] at guard0
  have guard1 := hcs (listRule23_nondegenerate.conditions[1]!) (by simp [listRule23_nondegenerate])
  norm_num [listRule23_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8] at guard1
  have guard2 := hcs (listRule23_nondegenerate.conditions[2]!) (by simp [listRule23_nondegenerate])
  norm_num [listRule23_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8] at guard2
  have intGuard1 : (m : ℤ) ≠ -1 := by exact_mod_cast guard1
  have h0 := hF.self_of_nhds
  norm_num [listRule23_nondegenerate, Defined, eval, Interp.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [listRule23_nondegenerate, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8]
  all_goals try solve | grind -ring (splits := 5)
  by_cases boundaryCase : m = 0
  · norm_num [boundaryCase]
    nextTrig at *
    have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
    generalize Real.sin (env "e" + (env "f" * t)) = S at *
    generalize Real.cos (env "e" + (env "f" * t)) = C at *
    field_simp [*]
    grobner
  ·
    have dom0 : (env "d" * (Fn.sec (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ (m + (-1)) := by nextDom
    have power0_1 : (env "d" * (Fn.sec (env "e" + (env "f" * t))))^m = (env "d" * (Fn.sec (env "e" + (env "f" * t))))^(m + (-1)) * (env "d" * (Fn.sec (env "e" + (env "f" * t))))^1 := by
      exact (congrArg (fun exponent : ℤ => (env "d" * (Fn.sec (env "e" + (env "f" * t))))^exponent)
        (show m = (m + (-1))+(1:ℕ) by omega)).trans (TrigPower.shift (env "d" * (Fn.sec (env "e" + (env "f" * t)))) (m + (-1)) 1 dom0)
    try simp only [power0_1]
    generalize (env "d" * (Fn.sec (env "e" + (env "f" * t))))^(m + (-1)) = W0
    nextTrig at *
    have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
    generalize Real.sin (env "e" + (env "f" * t)) = S at *
    generalize Real.cos (env "e" + (env "f" * t)) = C at *
    field_simp [*]
    grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_3_1_2_r25 with non-degeneracy conditions (numerically checked) -/
def listRule25_nondegenerate : CRule where
  id := "integration.rubi_4_3_1_2_r25_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "d", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 1),
    .ne (.pow (.var "b") (.int 2)) (.int 0)]
  priority := 12827
  description := "RUBI 4.3.1.2 #25"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:25" "4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n.m#25"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1750000 in
theorem listRule25_nondegenerate_real : listRule25_nondegenerate.Holds .real := by
  refine antiderivRec_lin2 Calc.real listRule25_nondegenerate.body (listRule25_nondegenerate.integrals[0]!).2 (listRule25_nondegenerate.integrals[1]!).2 (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [listRule25_nondegenerate, Interp.real, Defined, eval, hm] at h
  have em := (intValue?_eq _ _).mp hm
  have idx0 : intValue? (((m:ℝ) + (-1*2)) : ℝ) = some (m - 2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx1 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx2 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx3 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx4 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx5 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx6 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx7 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7
  have guard0 := hcs (listRule25_nondegenerate.conditions[0]!) (by simp [listRule25_nondegenerate])
  norm_num [listRule25_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7] at guard0
  have guard2 := hcs (listRule25_nondegenerate.conditions[2]!) (by simp [listRule25_nondegenerate])
  norm_num [listRule25_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7] at guard2
  have bound2 : 1 < m := by nextBound guard2
  have guard3 := hcs (listRule25_nondegenerate.conditions[3]!) (by simp [listRule25_nondegenerate])
  norm_num [listRule25_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7] at guard3

  have h0 := hF.self_of_nhds
  norm_num [listRule25_nondegenerate, Defined, eval, Interp.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [listRule25_nondegenerate, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "d" * (Fn.sec (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ (m + (-2)) := by nextDom
  have power0_2 : (env "d" * (Fn.sec (env "e" + (env "f" * t))))^m = (env "d" * (Fn.sec (env "e" + (env "f" * t))))^(m + (-2)) * (env "d" * (Fn.sec (env "e" + (env "f" * t))))^2 := by
    exact (congrArg (fun exponent : ℤ => (env "d" * (Fn.sec (env "e" + (env "f" * t))))^exponent)
      (show m = (m + (-2))+(2:ℕ) by omega)).trans (TrigPower.shift (env "d" * (Fn.sec (env "e" + (env "f" * t)))) (m + (-2)) 2 dom0)
  try simp only [power0_2]
  generalize (env "d" * (Fn.sec (env "e" + (env "f" * t))))^(m + (-2)) = W0
  nextTrig at *
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  have coef : env "a"+env "b"*(S*C⁻¹) ≠ 0 := by assumption
  have hc : C ≠ 0 := by assumption
  have hdc : C*env "a"+env "b"*S ≠ 0 := by
    have step : C*env "a"+env "b"*S = C*(env "a"+env "b"*(S*C⁻¹)) := by field_simp
    exact step ▸ mul_ne_zero hc coef
  field_simp [*]
  grobner

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem primitive {a b e f t : ℝ} (hf : f ≠ 0) (hc : Real.cos (e+f*t) ≠ 0) :
    HasDerivAt (fun v => b^2 * Real.artanh (Real.sin (e+f*v))*f⁻¹ +
      (-2*a*b)*Real.cos (e+f*v)*f⁻¹ + (a^2 + -b^2)*Real.sin (e+f*v)*f⁻¹)
      ((a+b*Real.tan (e+f*t))^2 * Real.cos (e+f*t)) t := by
  have hl : HasDerivAt (fun v : ℝ => e+f*v) f t := by
    simpa using ((hasDerivAt_id t).const_mul f).const_add e
  obtain ⟨hs1,hs2⟩ := Toolkit.sin_bounds hc
  have hA := (Toolkit.hasDerivAt_artanh_of_mem hs1 hs2).comp t hl.sin
  have h12 := ((hA.const_mul (b^2)).mul_const f⁻¹).add ((hl.cos.const_mul (-2*a*b)).mul_const f⁻¹)
  have h := h12.add ((hl.sin.const_mul (a^2 + -b^2)).mul_const f⁻¹)
  apply h.congr_deriv
  have hsc := Real.sin_sq_add_cos_sq (e+f*t)
  rw [show 1 - Real.sin (e+f*t)^2 = Real.cos (e+f*t)^2 by linarith, Real.tan_eq_sin_div_cos]
  field_simp
  grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_3_1_2_r22 with non-degeneracy conditions (numerically checked) -/
def listRule22_nondegenerate : CRule where
  id := "integration.rubi_4_3_1_2_r22_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:22"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app1 .arctanh (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.var "f") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.var "f") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.var "f") (.int (-1)))))
  independent := ["a", "b", "e", "f"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 13600
  description := "RUBI 4.3.1.2 #22"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:22" "4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n.m#22"

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem listRule22_nondegenerate_real : listRule22_nondegenerate.Holds .real := by
  change AntiderivHoldsUnder Interp.real "x" listRule22_nondegenerate.conditions _ _
  intro env hcs t hF
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have hf := hcs (listRule22_nondegenerate.conditions[1]!) (by simp [listRule22_nondegenerate])
  norm_num [listRule22_nondegenerate, Cond.Holds, Defined, eval, Interp.real] at hf
  have hc : ∀ᶠ v in 𝓝 t, Real.cos (env "e"+env "f"*v) ≠ 0 := by
    filter_upwards [hF] with v hv
    simp [listRule22_nondegenerate, Defined, eval, Interp.real, i2, im] at hv
    tauto
  constructor
  · filter_upwards [hc] with v hv
    have bounds := Toolkit.sin_bounds hv
    norm_num [listRule22_nondegenerate, Defined, eval, Interp.real, i2, im, hf, bounds]
  · convert primitive (a := env "a") (b := env "b") hf hc.self_of_nhds using 1 <;>
      simp [listRule22_nondegenerate, eval, Interp.real, Fn.sec, i2, im, one_div]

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

/-- `r4312c29` with the conditions `f ≠ 0` and `m + 1 ≠ 0`. -/
def rule29_nondegenerate : CRule :=
  { rule29 with
    id := rule29.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .nint (.var "m")] ++ [.ne (.var "f") (.int 0), .ne (.app2
      .add (.var "m") (.int 1)) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.3.1.2 #29: rewriting as another integral. -/
theorem r4312c29Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule29_nondegenerate.conditions
      rule29_nondegenerate.body
        rule29_nondegenerate.result
      rule29_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule29_nondegenerate, rule29, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, -, hn2, hn3⟩ := hcs
  have hba0 := fc.sec_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.tan_ne _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => d * I.fn Op1.sec (e + f * v)) hbb.self_of_nhds
    ((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_sec fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (((chain (f := fun v => e + f * v) (Toolkit.hasDerivAt_interp_tan fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _)).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  clear hba hbb hbc h1
  simp only [fc.tan_eq, fc.sec_eq] at *
  generalize P.pow (d * (I.cos (e + f * t))⁻¹) m = W1 at *
  have hsc1 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hbb_d : d ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rule29_nondegenerate_fractional_real : rule29_nondegenerate.HoldsF .real :=
  r4312c29Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule29_nondegenerate_fractional_complex : rule29_nondegenerate.HoldsF
  .complex :=
  r4312c29Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- 4.3.1.2 #30: the prefactor `(d cos)ᵐ (d sec)ᵐ` is locally constant. -/
theorem rule34_fractional_real : rule34.HoldsF .real := by
  have K := PowerCalc.real
  have A := PowerAlg.real
  have fc := FunCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule34.conditions
    rule34.body rule34.result
      rule34.integrals
  intro env hcs t hF
  simp [rule34, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hd, h1, h2⟩ := hF
  simp only [fc.sec_eq] at *
  have hn : ∀ᶠ x in 𝓝 t, PowerExt.real.powDefined (d * (Interp.real.cos (e + f * x))⁻¹) m :=
    hd.mono fun x h => S4.real_def_inv h
  have h3 : ∀ᶠ x in 𝓝 t, Interp.real.fnDefined .sec (e + f * x) :=
    h1.mono fun x h => fc.sec_of _ (fc.tan_ne _ h)
  refine ⟨⟨⟨h1, h2⟩, ⟨h3, hn⟩, hn.mono fun x h => Or.inl (A.ne_zero _ _ h)⟩, fun Φ h =>
    ⟨⟨hd, h3, hn⟩, ?_⟩⟩
  have hp := S4.real_pair (u := fun v => Interp.real.cos (e + f * v))
    (chain (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul f).const_add e))
    hd.self_of_nhds hn.self_of_nhds
  refine S4.const_mul_d hp h ?_
  have n1 := A.ne_zero _ _ hn.self_of_nhds
  generalize PowerExt.real.pow (d * (Interp.real.cos (e + f * t))⁻¹) m = W at n1 ⊢
  field_simp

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

/-- 4.3.1.2 #23: rewriting as another integral. -/
theorem rubi4312r23Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    AntiderivRecHoldsF I P "x" listRule23_nondegenerate.conditions
      listRule23_nondegenerate.body
      listRule23_nondegenerate.result listRule23_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule23_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  have ht := Toolkit.hasDerivAt_interp_tan_linear trig tri.1 e f t hc0
  have hse := Toolkit.hasDerivAt_interp_sec_linear trig tri.2.1 e f t hc0
  refine (((((K.hasDerivAt_comp' (f := fun v => d * I.fn Op1.sec (e + f * v)) hb2.self_of_nhds
    (hse.const_mul _)).const_mul _).mul ((ht.const_mul _).const_add _)).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  generalize P.pow (d * I.fn Op1.sec (e + f * t)) m = V
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear trig
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2
  clear hn1 hn2 hn3 hn4 hb20 hb2c tri hc0
  grind

theorem listRule23_nondegenerate_fractional_real : listRule23_nondegenerate.HoldsF .real :=
  rubi4312r23Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients

theorem listRule23_nondegenerate_fractional_complex : listRule23_nondegenerate.HoldsF .complex :=
  rubi4312r23Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives
    Toolkit.complex_trig_quotients

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule28_fractional_real : CRule.HoldsF rule28 .real :=
  trig_near (a := "e") (b := "f") .cos (by decide) fun env H₀ => by
    have hf₀ : env "f" ≠ 0 := value_ne_zero (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 2)
      rfl))
    have hb₀ : env "b" ≠ 0 := value_ne_zero (e := .var "b") (H₀ _ (List.mem_of_getElem? (i := 5)
      rfl))
    have hm : ∃ k : ℤ, (env "m" + -1) * 2⁻¹ = k := by
      simpa [evalF, RealRule.pow_eq, Real.rpow_neg_one] using RealRule.int (H₀ _
        (List.mem_of_getElem? (i := 1) rfl))
    refine ⟨fun σ => (env "b" * env "f")⁻¹ * σ, fun v => env "b" * (Real.sin (env "e" + env "f" * v)
      * (Real.cos (env "e" + env "f" * v))⁻¹), fun v hF => ?_⟩
    dsimp only [rule28, TrigPoint] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_nat, RealRule.def_quarter, RealRule.def_root,
      RealRule.def_funs, RealRule.def_ratios, RealRule.def_pow, evalF, RealRule.casts,
      RealRule.pow_eq, RealRule.evals, RealRule.eval_ratios, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have hc : Real.cos (env "e" + env "f" * v) ≠ 0 := hF.1.1
    have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
    obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign hc
    have hc' := abs_pos.2 hc
    have hf₁ : Real.cos (env "e" + env "f" * v) * env "f" ≠ 0 := mul_ne_zero hc hf₀
    have hD := RealRule.hasStrictDerivAt_tan_line (a := env "e") (b := env "f") hc
    have e₁ : 1 + (env "b" * (Real.sin (env "e" + env "f" * v) * (Real.cos (env "e" + env "f" *
      v))⁻¹)) ^ 2 * (env "b" ^ 2)⁻¹ = (|Real.cos (env "e" + env "f" * v)| ^ 2)⁻¹ := by
      rw [← RealRule.one_add_ratio_sq hc hsc]
      field_simp
    have k₁ : 0 < (|Real.cos (env "e" + env "f" * v)| ^ 2)⁻¹ := by positivity
    have e₂ : ((|Real.cos (env "e" + env "f" * v)| ^ 2)⁻¹) ^ (env "m" * 2⁻¹ + -1) = (|Real.cos (env
      "e" + env "f" * v)| ^ (env "m" + -1) * |Real.cos (env "e" + env "f" * v)|⁻¹)⁻¹ := by
      rw [Real.inv_rpow (sq_nonneg _), ← Real.rpow_two, ← Real.rpow_mul hc'.le, ← Real.rpow_neg_one
        (|Real.cos (env "e" + env "f" * v)|), ← Real.rpow_add hc']
      congr 2
      ring
    have k₂ := (Real.rpow_pos_of_pos hc' (env "m" + -1)).ne'
    have e₃ : ((Real.cos (env "e" + env "f" * v))⁻¹) ^ env "m" = (Real.cos (env "e" + env "f" *
      v))⁻¹ * (|Real.cos (env "e" + env "f" * v)| ^ (env "m" + -1))⁻¹ := by
      have : ((Real.cos (env "e" + env "f" * v))⁻¹) ^ env "m" = (Real.cos (env "e" + env "f" * v))⁻¹
        ^ (env "m" + -1) * (Real.cos (env "e" + env "f" * v))⁻¹ := by
        rw [← Real.rpow_add_one (inv_ne_zero hc)]
        ring_nf
      rw [this, RealRule.rpow_even hm, abs_inv, Real.inv_rpow hc'.le, mul_comm]
    have e₄ : √(((Real.cos (env "e" + env "f" * v))⁻¹) ^ 2) = |Real.cos (env "e" + env "f" * v)|⁻¹
      := by rw [Real.sqrt_sq_eq_abs, abs_inv]
    rw [s₀, e₁, e₂, e₃]
    refine ⟨hc, hc, fun E hE hx => ?_, by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), _, hD.const_mul (env "b"), mul_ne_zero hb₀ (mul_ne_zero
              (inv_ne_zero (pow_ne_zero 2 hc)) hf₀), ?_⟩
    · rw [hx, hE "b" (by decide) (by decide), hE "e" (by decide) (by decide), hE "f" (by decide) (by
      decide)]
      refine ⟨by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), ?_⟩
      rw [e₄]
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
      exact s₂.symm
    · skip
      generalize |Real.cos (env "e" + env "f" * v)| ^ (env "m" + -1) = K at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
      skip

end

end OSR.Rubi.S4_3_1_2

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S4_3_1_2.rule29_fractional_complex : OSR.Rubi.S4_3_1_2.rule29.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_3_1_2.rule29_nondegenerate) rfl [(.ne (.app2 .add (.var "m") (.int 1)) (.int 0))]
    (by simp [OSR.Rubi.S4_3_1_2.rule29, OSR.Rubi.S4_3_1_2.rule29_nondegenerate]) (by
      intro env h
      have h0 := h (.nint (.var "m")) (by simp [OSR.Rubi.S4_3_1_2.rule29])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_3_1_2.rule29_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_3_1_2.rule29_fractional_real : OSR.Rubi.S4_3_1_2.rule29.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_3_1_2.rule29_nondegenerate) rfl [(.ne (.app2 .add (.var "m") (.int 1)) (.int 0))]
    (by simp [OSR.Rubi.S4_3_1_2.rule29, OSR.Rubi.S4_3_1_2.rule29_nondegenerate]) (by
      intro env h
      have h0 := h (.nint (.var "m")) (by simp [OSR.Rubi.S4_3_1_2.rule29])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_3_1_2.rule29_nondegenerate_fractional_real

theorem OSR.Rubi.S4_3_1_2.listRule22_real : OSR.Rubi.S4_3_1_2.listRule22.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_3_1_2.listRule22_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_3_1_2.listRule22, OSR.Rubi.S4_3_1_2.listRule22_nondegenerate]) (by simp)
    OSR.Rubi.S4_3_1_2.listRule22_nondegenerate_real

theorem OSR.Rubi.S4_3_1_2.listRule23_fractional_complex : OSR.Rubi.S4_3_1_2.listRule23.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_3_1_2.listRule23_nondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_3_1_2.listRule23, OSR.Rubi.S4_3_1_2.listRule23_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S4_3_1_2.listRule23])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_3_1_2.listRule23])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_3_1_2.listRule23])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_3_1_2.listRule23_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_3_1_2.listRule23_fractional_real : OSR.Rubi.S4_3_1_2.listRule23.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_3_1_2.listRule23_nondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_3_1_2.listRule23, OSR.Rubi.S4_3_1_2.listRule23_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S4_3_1_2.listRule23])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_3_1_2.listRule23])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_3_1_2.listRule23])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_3_1_2.listRule23_nondegenerate_fractional_real

theorem OSR.Rubi.S4_3_1_2.listRule23_real : OSR.Rubi.S4_3_1_2.listRule23.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_3_1_2.listRule23_nondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_3_1_2.listRule23, OSR.Rubi.S4_3_1_2.listRule23_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S4_3_1_2.listRule23])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_3_1_2.listRule23])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_3_1_2.listRule23])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_3_1_2.listRule23_nondegenerate_real

theorem OSR.Rubi.S4_3_1_2.listRule25_real : OSR.Rubi.S4_3_1_2.listRule25.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_3_1_2.listRule25_nondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [OSR.Rubi.S4_3_1_2.listRule25, OSR.Rubi.S4_3_1_2.listRule25_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [OSR.Rubi.S4_3_1_2.listRule25])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_3_1_2.listRule25])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_3_1_2.listRule25_nondegenerate_real
