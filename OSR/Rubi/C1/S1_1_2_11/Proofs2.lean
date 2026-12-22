module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_2_11.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.11: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_2_11

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule1_holdsF [CharZero 𝕜] (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" rule1.conditions rule1.body
      rule1.result rule1.integrals rule1.substs := by
  refine antiderivSubstHoldsF_of_local fun env hcs t hF => ⟨2⁻¹, 2 * t, ?_⟩
  simp [rule1, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF, substAtF, K.pow_neg_one,
    K.pow_ofNat] at hcs hF ⊢
  generalize env "m" = m at *
  obtain ⟨⟨k, hk⟩, -⟩ := hcs
  obtain ⟨⟨hm, hq⟩, hp⟩ := hF
  have hk := (I.toInt?_eq _ _).1 hk
  have ht := K.ne_zero _ _ hm.self_of_nhds
  have hm' : m = ((2 * k + 1 : ℤ) : 𝕜) := by push_cast; rw [← hk]; field_simp; ring
  refine ⟨by simpa using hasStrictDerivAt_pow 2 t, ht, ⟨⟨?_, hq⟩, hp⟩, ?_⟩
  · filter_upwards [hm] with v hv
    rw [hk]
    exact K.int_defined _ _ (pow_ne_zero 2 (K.ne_zero _ _ hv))
  · rw [hk, hm', K.pow_int, K.pow_int, zpow_add₀ ht, zpow_mul]
    norm_cast
    field_simp

theorem rule1_v2fractional_real : CRule.HoldsFX rule1.heads rule1 .real :=
  ⟨by simp [Supported, rule1.heads, Heads.polyQ], fun E _ => rule1_holdsF (PowerCalc.realWith E)⟩

theorem rule1_v2fractional_complex : CRule.HoldsFX rule1.heads rule1 .complex :=
  ⟨by simp [Supported, rule1.heads, Heads.polyQ], fun E _ => rule1_holdsF (PowerCalc.complexWith E)⟩

end

end OSR.Rubi.S1_1_2_11
