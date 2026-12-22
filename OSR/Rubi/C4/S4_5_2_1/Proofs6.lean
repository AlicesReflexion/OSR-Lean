module

public import OSR.Rubi.C4.S4_5_2_1.Proofs2
public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.OppositeFactors

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.2.1: proofs (core v2 layout, docs/core-v2.md)

A rule whose result divides by the cotangent, away from the zeros of the cotangent. -/

namespace OSR.Rubi.S4_5_2_1

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
/-- RUBI 4.5.2.1 #29 away from `cot(e + f x) = 0`. -/
def rule30_source_nonzero_cotangent : CRule := { rule30_source with
  id := rule30_source.id ++ "_nonzero_cotangent"
  excluded := [.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))] }

/-- The heads `rule30_source_nonzero_cotangent` uses, with their registered meanings. -/
def rule30_source_nonzero_cotangent.heads : List OSR.HeadSem := []

/-- RUBI 4.5.2.1 #29 away from `cot(e + f x) = 0`, over ℝ: the factor is locally constant. -/
theorem rule30_source_nonzero_cotangent_v2fractional_real :
    CRule.HoldsFX rule30_source_nonzero_cotangent.heads rule30_source_nonzero_cotangent .real := by
  refine ⟨⟨by simp [rule30_source_nonzero_cotangent.heads], by
    simp [rule30_source_nonzero_cotangent.heads]⟩, fun E _ => ⟨fun env hcs t _ e he => ?_,
    antiderivRecHoldsF_away.2 fun env hcs t hF => ?_⟩⟩
  · simp [rule30_source_nonzero_cotangent, rule30_source, Toolkit.rubi_4_5_2_1_r29, CondF, DefinedF,
      evalF] at hcs he
    subst he
    have hf : env "f" ≠ 0 := hcs.2.2.2.2.2.1
    refine (sin_cos_isolated (env "e") hf t).mono fun v h => ?_
    simp only [DefinedF, evalF]
    exact ⟨⟨⟨trivial, trivial, trivial⟩, h.1⟩, cot_ne_zero h⟩
  have K := PowerCalc.realWith E
  simp [rule30_source_nonzero_cotangent, rule30_source, Toolkit.rubi_4_5_2_1_r29, NearAway, recEnv,
    CondF, DefinedF, evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.real,
    intValue?_two_real, intValue?_neg_one_real] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h1, h2, h3, -, -, hf, -, -⟩ := hcs
  obtain ⟨⟨⟨hs, hA⟩, -, hB⟩, -, hc⟩ := hF
  refine ⟨hs, fun Φ hΦ => ⟨⟨⟨⟨hs, hA⟩, hs, hB⟩, hs, hc.mono fun v h => Or.inl h⟩, ?_⟩⟩
  have hs0 := hs.self_of_nhds
  have hc' : ∀ v, Real.cot (e + f * v) = Real.cos (e + f * v) * (Real.sin (e + f * v))⁻¹ :=
    fun v => by rw [Real.cot_eq_cos_div_sin, div_eq_mul_inv]
  have htan : ∀ v, Real.tan (e + f * v) =
      (Real.cos (e + f * v) * (Real.sin (e + f * v))⁻¹)⁻¹ := fun v => by
    rw [Real.tan_eq_sin_div_cos, mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
  simp only [hc', htan, Fn.csc, one_div] at *
  have hr := ratio_const (T := fun v => √(a + b * (Real.sin (e + f * v))⁻¹) *
    √(c + d * (Real.sin (e + f * v))⁻¹))
    (C := fun v => Real.cos (e + f * v) * (Real.sin (e + f * v))⁻¹) (M := -(a * c)) (t := t)
    (by fun_prop (disch := assumption)) hc.self_of_nhds (by
      filter_upwards [hA, hB, hs] with v hA hB hs
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB,
        opposite_factors h1 h2 h3, mul_pow, Real.cos_sq']
      field_simp
      ring)
  refine ((hΦ.const_mul _).congr_of_eventuallyEq
    (hr.mono fun v h => congrArg (· * Φ "osrIntegral1" v) h)).congr_deriv ?_
  have h4 := hc.self_of_nhds
  rw [mul_assoc, inv_mul_cancel₀ h4, mul_one]

end

end OSR.Rubi.S4_5_2_1
