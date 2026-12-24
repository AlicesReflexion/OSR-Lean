module

public import OSR.Rubi.C3.S3_3.Stated9
public import OSR.Toolkit.BranchCutResult
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.OffLogLaws

@[expose] public section

/-! # Rubi section 3.3: a locally constant logarithm, over ℂ -/

namespace OSR.Rubi.S3_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- RUBI 3.3 #4 for all `c, d ≠ 0`, off the branch cuts. -/
theorem rule4_corrected_v2fractional_complex : rule4_corrected.HoldsFX rule4_corrected.heads .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule4_corrected.heads])
    (fun E _ => cutThin_of_varies (x := "x") fun env hcs t hF e he => by
      have K := PowerCalc.complexWith E
      simp [rule4_corrected, CondF, DefinedF, evalF, K.pow_neg_one, -eventually_and, -mul_eq_zero] at hcs hF he
      have v1 : Varies t fun v => env "d" + env "e" * v := ((Varies.var t).const_mul hcs.2.2).const_add _
      have v2 : Varies t fun v => 1 + env "e" * (env "d")⁻¹ * v :=
        ((Varies.var t).const_mul (mul_ne_zero hcs.2.2 (inv_ne_zero hcs.2.1))).const_add _
      rcases he with rfl | rfl | rfl
      · exact ⟨.of_forall fun v => by simp [DefinedF], (v1.const_mul hcs.1).congr fun v => by simp [evalF, Function.update]⟩
      · exact ⟨.of_forall fun v => by simp [DefinedF, evalF, hcs.2.1], v2.congr fun v => by
          simp [evalF, K.pow_neg_one]; ring⟩
      · exact ⟨.of_forall fun v => by simp [DefinedF], (Varies.var t).congr fun v => by simp [evalF, Function.update]⟩) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have L := Toolkit.LogCalc.offLog E
    simp [rule4_corrected, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_eq_zero] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
    obtain ⟨c0, d0, e0⟩ := hcs
    have w := hF.self_of_nhds
    have z := hD.self_of_nhds
    have x0 : ∀ v, (¬v = 0 ∨ (offLogPower E).powDefined v (-1)) → v ≠ 0 := fun v h => K.ne_of_closed_neg_one h
    have y0 := Complex.slitPlane_ne_zero z.1
    have s0 := right_ne_zero_of_mul y0
    have h1 := chain (f := fun v => c * (d + e * v)) (L.ln _ z.1)
      ((((hasDerivAt_id' t).const_mul e).const_add d).const_mul c)
    have h2 := chain (f := fun v => 1 + e * v * d⁻¹) (L.ln _ z.2.1)
      ((((hasDerivAt_id' t).const_mul e).mul_const d⁻¹).const_add 1)
    have h3 := L.ln _ z.2.2
    refine ⟨(hF.and hD).mono fun v w => ⟨⟨.inl d0, w.2.2.1⟩, w.1.2⟩, fun Φ hΦ =>
      ⟨(hF.and hD).mono fun v w => ⟨⟨w.1.1, .inl d0, w.2.2.1⟩, w.2.2.2⟩, ?_⟩⟩
    refine (((((h1.fun_add h2.fun_neg).const_mul b).const_add a).fun_mul h3).fun_add (hΦ.const_mul b)).congr_deriv ?_
    have e1 : (c * (d + e * t))⁻¹ * (c * (e * 1)) + -((1 + e * t * d⁻¹)⁻¹ * (e * 1 * d⁻¹)) = 0 := by
      rw [show 1 + e * t * d⁻¹ = (d + e * t) * d⁻¹ by field_simp]
      field_simp
      ring
    rw [e1]
    ring

end OSR.Rubi.S3_3
