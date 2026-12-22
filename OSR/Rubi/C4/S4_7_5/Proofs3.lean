module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_7_5.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_7_5

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule34_holdsF (K : PowerCalc I P) (A : FunCalc I) (T : TrigStrict I) :
    AntiderivSubstHoldsF I P "x" listRule34.conditions listRule34.body
      listRule34.result listRule34.integrals listRule34.substs := by
  refine antiderivSubstHoldsF_of_local fun env hcs t hF =>
    ⟨I.ext.fn "ff" [env "e", env "f"] * (env "f")⁻¹,
      env "f" * (1 + I.tan (env "e" + env "f" * t) ^ 2) * (I.ext.fn "ff" [env "e", env "f"])⁻¹, ?_⟩
  simp [listRule34, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF, substAtF,
    K.pow_neg_one, K.pow_ofNat] at hcs hF ⊢
  generalize env "e" = e, env "f" = f at *
  generalize I.ext.fn "ff" [e, f] = c at *
  obtain ⟨hf, hd, hc⟩ := hcs
  obtain ⟨ht, hu⟩ := hF
  have h1 : ∀ v, 1 + c ^ 2 * (I.tan (e + f * v) * c⁻¹) ^ 2 = 1 + I.tan (e + f * v) ^ 2 :=
    fun v => by field_simp
  have h2 : ∀ v, c * (I.tan (e + f * v) * c⁻¹) = I.tan (e + f * v) := fun v => by field_simp
  have h3 := A.one_add_tan_sq_ne ht.self_of_nhds
  simp only [h1, h2]
  refine ⟨⟨ht, hd, .inl hc⟩, (T.tan A ht.self_of_nhds).mul_const _, ⟨⟨hf, h3⟩, hc⟩,
    ⟨⟨hd, ht.mono fun v h => .inl (A.one_add_tan_sq_ne h)⟩, hd, hu⟩, ?_, hd, .inl hf⟩
  field_simp

theorem listRule34_v2fractional_real : CRule.HoldsFX listRule34.heads listRule34 .real :=
  ⟨by simp [Supported, listRule34.heads], fun E _ => listRule34_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (TrigStrict.realWith E)⟩

theorem listRule34_v2fractional_complex : CRule.HoldsFX listRule34.heads listRule34 .complex :=
  ⟨by simp [Supported, listRule34.heads], fun E _ => listRule34_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (TrigStrict.complexWith E)⟩

theorem listRule33_holdsF (K : PowerCalc I P) (A : FunCalc I) (T : TrigStrict I) :
    AntiderivSubstHoldsF I P "x" listRule33.conditions listRule33.body
      listRule33.result listRule33.integrals listRule33.substs := by
  refine antiderivSubstHoldsF_of_local fun env hcs t hF =>
    ⟨-(I.ext.fn "ff" [env "e", env "f"] * (env "f")⁻¹),
      -(env "f" * (1 + I.fn .cot (env "e" + env "f" * t) ^ 2)) * (I.ext.fn "ff" [env "e", env "f"])⁻¹, ?_⟩
  simp [listRule33, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF, substAtF,
    K.pow_neg_one, K.pow_ofNat] at hcs hF ⊢
  generalize env "e" = e, env "f" = f at *
  generalize I.ext.fn "ff" [e, f] = c at *
  obtain ⟨hf, hd, hc⟩ := hcs
  obtain ⟨ht, hu⟩ := hF
  have h1 : ∀ v, 1 + c ^ 2 * (I.fn .cot (e + f * v) * c⁻¹) ^ 2 = 1 + I.fn .cot (e + f * v) ^ 2 :=
    fun v => by field_simp
  have h2 : ∀ v, c * (I.fn .cot (e + f * v) * c⁻¹) = I.fn .cot (e + f * v) := fun v => by field_simp
  have h3 := A.one_add_cot_sq_ne ht.self_of_nhds
  simp only [h1, h2]
  refine ⟨⟨ht, hd, .inl hc⟩, ?_, ⟨⟨hf, h3⟩, hc⟩,
    ⟨⟨hd, ht.mono fun v h => .inl (A.one_add_cot_sq_ne h)⟩, hd, hu⟩, ?_, hd, .inl hf⟩
  · simpa using (T.cot A ht.self_of_nhds).mul_const c⁻¹
  · field_simp

theorem listRule33_v2fractional_real : CRule.HoldsFX listRule33.heads listRule33 .real :=
  ⟨by simp [Supported, listRule33.heads], fun E _ => listRule33_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (TrigStrict.realWith E)⟩

theorem listRule33_v2fractional_complex : CRule.HoldsFX listRule33.heads listRule33 .complex :=
  ⟨by simp [Supported, listRule33.heads], fun E _ => listRule33_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (TrigStrict.complexWith E)⟩

end

end OSR.Rubi.S4_7_5
