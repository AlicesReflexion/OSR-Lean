module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_3_7.Stated3
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_3_7

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule5_holdsF (K : PowerCalc I P) (A : FunCalc I) (T : TrigStrict I) :
    AntiderivSubstHoldsF I P "x" rule5.conditions rule5.body
      rule5.result rule5.integrals rule5.substs := by
  refine antiderivSubstHoldsF_of_local fun env hcs t hF =>
    ⟨env "c" * I.ext.fn "ff" [env "e", env "f"] * (env "f")⁻¹,
      env "c" * (env "f" * (1 + I.tan (env "e" + env "f" * t) ^ 2)) * (I.ext.fn "ff" [env "e", env "f"])⁻¹, ?_⟩
  obtain ⟨hd, hc, h, hf⟩ : (I.ext.fnDefined "ff" [env "e", env "f"] ∧ I.ext.fn "ff" [env "e", env "f"] ≠ 0 ∧ env "c" ≠ 0 ∧
      env "f" ≠ 0) := by
    have h1 := hcs (.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0)) (by simp [rule5])
    have h2 := hcs (.ne (.var "c") (.int 0)) (by simp [rule5])
    have h3 := hcs (.ne (.var "f") (.int 0)) (by simp [rule5])
    simp [CondF, DefinedF, DefinedArgsF, evalF, evalArgsF] at h1 h2 h3
    exact ⟨h1.1, h1.2, h2, h3⟩
  clear hcs
  simp [rule5, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF,
    substAtF, K.pow_neg_one, K.pow_ofNat] at hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f,
    env "p" = p, env "c" = c, env "n" = n at *
  generalize I.ext.fn "ff" [e, f] = d at *
  obtain ⟨⟨ht, hn⟩, hp⟩ := hF
  have h1 : ∀ v, d * (c * I.tan (e + f * v) * d⁻¹) = c * I.tan (e + f * v) :=
    fun v => by field_simp
  have h2 : ∀ v, c ^ 2 + d ^ 2 * (c * I.tan (e + f * v) * d⁻¹) ^ 2 =
      c ^ 2 * (1 + I.tan (e + f * v) ^ 2) := fun v => by field_simp
  have h3 := A.one_add_tan_sq_ne ht.self_of_nhds
  simp only [h1, h2]
  refine ⟨⟨ht, hd, .inl hc⟩, ((T.tan A ht.self_of_nhds).const_mul c).mul_const _,
    ⟨⟨h, hf, h3⟩, hc⟩, ⟨⟨⟨hd, hn⟩, hp⟩, hd, ?_⟩, ?_, hd, .inl hf⟩
  · filter_upwards [ht] with v h4
    exact .inl (mul_ne_zero (pow_ne_zero 2 h) (A.one_add_tan_sq_ne h4))
  · field_simp

theorem rule5_v2fractional_real : CRule.HoldsFX rule5.heads rule5 .real :=
  ⟨by simp [Supported, rule5.heads], fun E _ => rule5_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (TrigStrict.realWith E)⟩

theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  ⟨by simp [Supported, rule5.heads], fun E _ => rule5_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (TrigStrict.complexWith E)⟩

end

end OSR.Rubi.S4_3_7
