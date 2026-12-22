module

public import OSR.Rubi.C4.S4_1_2_3.Proofs1
public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.OppositeFactors

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.3: proofs (core v2 layout, docs/core-v2.md)

A rule whose result divides by the cosine, away from the zeros of the cosine. -/

namespace OSR.Rubi.S4_1_2_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- RUBI 4.1.2.3 #21 away from `cos(e + f x) = 0`. -/
def rule21_source_nonzero_cosine : CRule := { rule21_source with
  id := rule21_source.id ++ "_nonzero_cosine"
  excluded := [.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))] }

/-- The heads `rule21_source_nonzero_cosine` uses, with their registered meanings. -/
def rule21_source_nonzero_cosine.heads : List OSR.HeadSem := []

/-- RUBI 4.1.2.3 #21 away from `cos(e + f x) = 0`, over ℝ: the factor is locally constant. -/
theorem rule21_source_nonzero_cosine_v2fractional_real :
    CRule.HoldsFX rule21_source_nonzero_cosine.heads rule21_source_nonzero_cosine .real := by
  refine ⟨⟨by simp [rule21_source_nonzero_cosine.heads], by
    simp [rule21_source_nonzero_cosine.heads]⟩, fun E _ => ⟨fun env hcs t _ e he => ?_,
    antiderivRecHoldsF_away.2 fun env hcs t hF => ?_⟩⟩
  · simp [rule21_source_nonzero_cosine, rule21_source, Toolkit.rubi_4_1_2_3_r21, CondF, DefinedF,
      evalF] at hcs he
    subst he
    simp only [DefinedF, evalF, true_and]
    exact cos_isolated _ (by tauto) t
  have K := PowerCalc.realWith E
  simp [rule21_source_nonzero_cosine, rule21_source, Toolkit.rubi_4_1_2_3_r21, NearAway, recEnv,
    CondF, DefinedF, evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.real,
    intValue?_two_real, intValue?_neg_one_real] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h1, h2, h3, -, -, hf, -, -⟩ := hcs
  obtain ⟨⟨⟨hA, hB⟩, hs⟩, hc⟩ := hF
  have hs' : ∀ᶠ v in 𝓝 t, Real.sin (e + f * v) ≠ 0 :=
    hs.mono fun v h => h.elim id (K.ne_zero _ _)
  refine ⟨hs', fun Φ hΦ => ⟨⟨⟨hA, hB⟩, hc.mono fun v h => Or.inl h⟩, ?_⟩⟩
  have hr := ratio_const (T := fun v => √(a + b * Real.sin (e + f * v)) *
    √(c + d * Real.sin (e + f * v))) (C := fun v => Real.cos (e + f * v)) (M := a * c) (t := t)
    (by fun_prop) hc.self_of_nhds (by
      filter_upwards [hA, hB] with v hA hB
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB, opposite_factors h1 h2 h3, Real.cos_sq'])
  refine ((hΦ.const_mul _).congr_of_eventuallyEq
    (hr.mono fun v h => congrArg (· * Φ "osrIntegral1" v) h)).congr_deriv ?_
  have h4 := hc.self_of_nhds
  have h5 := hs'.self_of_nhds
  rw [Real.cot_eq_cos_div_sin]
  field_simp

end

end OSR.Rubi.S4_1_2_3
