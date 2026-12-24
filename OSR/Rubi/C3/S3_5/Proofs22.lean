module

public import OSR.Rubi.C3.S3_5.Stated5
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.BranchCutSubstitution
public import OSR.Toolkit.LogarithmRatios
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.SubstitutionPowers
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 3.5: substitutions for any function of a logarithm or of a root -/

namespace OSR.Rubi.S3_5

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

section
variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- RUBI 3.5 #44, for both domains. -/
theorem rule43_holdsF (K : PowerCalc I P) (L : LogCalc I) : AntiderivSubstHoldsF I P "x" rule43.conditions
    rule43.body rule43.result rule43.integrals rule43.substs := by
  refine antiderivSubstHoldsF_of_local fun env hcs t hF => ?_
  simp [rule43, CondF, DefinedF, evalF, DefinedArgsF, evalArgsF, K.pow_neg_one, substEnvF, substAtF, -eventually_and] at hcs hF ⊢
  generalize env "a" = a, env "n" = n at *
  obtain ⟨a0, n0⟩ := hcs
  have x0 : ∀ v, P.powDefined v n → v ≠ 0 := fun v h => K.ne_zero _ _ h
  have w := hF.self_of_nhds
  have hd : ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => I.ln (a * P.pow v n)) (n * v⁻¹) v := hF.mono fun v w =>
    (deriv_ln_of_logDeriv L (logDeriv_const_mul a (logDeriv_pow K
      ((hasDerivAt_id' v).congr_deriv (mul_inv_cancel₀ (x0 v w.1.1.1)).symm) w.1.1.1)) w.1.1.2).congr_deriv rfl
  refine ⟨hF.mono fun v w => w.1.1, n⁻¹, n * t⁻¹, hasStrictDerivAt_of_hasDerivAt_of_continuousAt hd
    (continuousAt_const.mul (continuousAt_inv₀ (x0 t w.1.1.1))), mul_ne_zero n0 (inv_ne_zero (x0 t w.1.1.1)),
    hF.mono fun v w => w.1.2, ?_, fun Φ v => ⟨.inl n0, .inl rfl⟩⟩
  field_simp

/-- RUBI 3.5 #39, for both domains. -/
theorem rule13_holdsF (L : Laws I P) : AntiderivSubstHoldsF I P "x" rule13.conditions
    rule13.body rule13.result rule13.integrals rule13.substs := by
  have K := L.pow
  refine antiderivSubstHoldsF_of_local fun env hcs t hF => ?_
  simp [rule13, CondF, DefinedF, evalF, DefinedArgsF, evalArgsF, K.pow_neg_one, substEnvF, substAtF, -eventually_and] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨⟨k, hk⟩, n0, e0⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have w := hF.self_of_nhds
  have hi : ∀ v, P.powDefined (d + e * v) (k : 𝕜)⁻¹ → P.pow (d + e * v) (k : 𝕜)⁻¹ ^ k = d + e * v := fun v h => by
    rw [← (L.alg.mul_int _ _ k h).2, inv_mul_cancel₀ n0, K.pow_one]
  have hz : ∀ v, P.powDefined (d + e * v) (k : 𝕜)⁻¹ → P.pow (d + e * v) (k : 𝕜)⁻¹ ≠ 0 := fun v => L.alg.ne_zero _ _
  have h2 : ∀ y : 𝕜, P.pow y (k + -1) = y ^ (k - 1) := fun y => by
    rw [← K.pow_int]
    push_cast
    rw [sub_eq_add_neg]
  have h3 : ∀ y : 𝕜, y ≠ 0 → P.powDefined y (k + -1) := fun y h => by
    have := K.int_defined y (k - 1) h
    push_cast at this
    rwa [sub_eq_add_neg] at this
  have hd : ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => P.pow (d + e * v) (k : 𝕜)⁻¹)
      ((k : 𝕜)⁻¹ * e * P.pow (d + e * v) (k : 𝕜)⁻¹ * (d + e * v)⁻¹) v := hF.mono fun v w =>
    (K.hasDerivAt_affine w.1.1.2).congr_deriv (by rw [div_eq_mul_inv])
  have y0 := K.ne_zero _ _ w.1.1.2
  have ha : ContinuousAt (fun v => d + e * v) t := by fun_prop
  refine ⟨hF.mono fun v w => w.1.1, k * e⁻¹, _, hasStrictDerivAt_of_hasDerivAt_of_continuousAt hd
    ((continuousAt_const.mul hd.self_of_nhds.continuousAt).mul (ha.inv₀ y0)), ?_,
    hF.mono fun v w => ⟨⟨h3 _ (hz v w.1.1.2), w.1.2⟩, w.2.1.2, w.2.2⟩, ?_, fun Φ v => ⟨.inl e0, .inl rfl⟩⟩
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero n0) e0) (hz t w.1.1.2)) (inv_ne_zero y0)
  · have h4 := hi t w.1.1.2
    have h5 := hz t w.1.1.2
    rw [h2]
    generalize P.pow (d + e * t) (k : 𝕜)⁻¹ = z at *
    generalize I.ext.fn "f" [z] = f0, I.ln (I.ext.fn "g" [z]) = g0 at *
    rw [← h4, zpow_sub_one₀ h5]
    field_simp
end

/-- RUBI 3.5 #44, over ℝ. -/
theorem rule43_v2fractional_real : rule43.HoldsFX rule43.heads .real :=
  ⟨by simp [Supported, rule43.heads], fun E _ => rule43_holdsF (PowerCalc.realWith E) (LogCalc.realWith E)⟩

/-- RUBI 3.5 #44, off the branch cut. -/
theorem rule43_v2fractional_complex : rule43.HoldsFX rule43.heads .complex :=
  holdsFX_offCut_subst (by decide) (by simp [Supported, rule43.heads]) (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule43_holdsF (Laws.offLog E).pow (LogCalc.offLog E)

/-- RUBI 3.5 #39, over ℝ. -/
theorem rule13_v2fractional_real : rule13.HoldsFX rule13.heads .real :=
  ⟨by simp [Supported, rule13.heads], fun E _ => rule13_holdsF (Laws.realWith E)⟩

/-- RUBI 3.5 #39, over ℂ. -/
theorem rule13_v2fractional_complex : rule13.HoldsFX rule13.heads .complex :=
  ⟨by simp [Supported, rule13.heads], fun E _ => rule13_holdsF (Laws.complexWith E)⟩

end OSR.Rubi.S3_5
