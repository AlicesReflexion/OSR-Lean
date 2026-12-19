module

public import OSR.FractionalPower.Toolkit
public import OSR.Integration

@[expose] public section

/-!
# Fractional powers: direct primitives

Rules whose replacement has no residual integral, proved once for every domain with a
`PowerCalc`, then instantiated over ℝ and ℂ.  `power_log_linear_nondegenerate` is
proved over ℝ only: over ℂ its logarithm is not differentiable on its cut.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.power` in the extension, for any domain satisfying `PowerCalc`. -/
theorem power_holds (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" Integration.power.conditions Integration.power.body
      Integration.power.result := by
  intro env hcs t hF
  simp [Integration.power, CondF, DefinedF, evalF] at hcs hF ⊢
  have hm : env "m" + 1 ≠ 0 := fun h => hcs (by linear_combination h)
  have h0 := hF.self_of_nhds
  have ht := K.ne_zero _ _ h0
  refine ⟨⟨hF.mono fun v hv => K.defined_of_eq 1 hv (by push_cast; ring), Or.inl hm⟩, ?_⟩
  convert (K.hasDerivAt_var (K.defined_of_eq 1 h0 (by push_cast; ring) : P.powDefined t (env "m" + 1))).mul_const (P.pow (env "m" + 1) (-1)) using 1
  rw [K.pow_neg_one, K.pow_eq 1 ht (show env "m" + 1 = env "m" + ((1:ℤ):𝕜) by push_cast; ring)]
  field_simp

theorem power_real : OSR.Integration.power.HoldsF .real :=
  power_holds Interp.real PowerExt.real PowerCalc.real

theorem power_complex : OSR.Integration.power.HoldsF .complex :=
  power_holds Interp.complex PowerExt.complex PowerCalc.complex

/-- `integration.linear_power_nondegenerate` in the extension, for any domain satisfying `PowerCalc`. -/
theorem linearPowerNondeg_holds (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" IntegrationRec37.linearPowerNondeg.conditions IntegrationRec37.linearPowerNondeg.body
      IntegrationRec37.linearPowerNondeg.result := by
  intro env hcs t hF
  simp [IntegrationRec37.linearPowerNondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m at *
  obtain ⟨-, hb, hm⟩ := hcs
  have h0 := hF.self_of_nhds
  have hA := K.ne_zero _ _ h0
  refine ⟨⟨hF.mono fun v hv => K.defined_add_one hv, Or.inl ⟨hb, hm⟩⟩, ?_⟩
  convert (K.hasDerivAt_affine (K.defined_add_one h0)).mul_const (P.pow (b * (m + 1)) (-1)) using 1
  rw [K.pow_neg_one, K.pow_add_one m hA]
  field_simp

theorem linearPowerNondeg_real : OSR.IntegrationRec37.linearPowerNondeg.HoldsF .real :=
  linearPowerNondeg_holds Interp.real PowerExt.real PowerCalc.real

theorem linearPowerNondeg_complex : OSR.IntegrationRec37.linearPowerNondeg.HoldsF .complex :=
  linearPowerNondeg_holds Interp.complex PowerExt.complex PowerCalc.complex

/-- `integration.linear_linear_power` in the extension, for any domain satisfying `PowerCalc`. -/
theorem linLinPow_holds (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" IntegrationRec16.linLinPow.conditions IntegrationRec16.linLinPow.body
      IntegrationRec16.linLinPow.result := by
  intro env hcs t hF
  simp [IntegrationRec16.linLinPow, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  obtain ⟨hD, hs, hm⟩ := hcs
  have hm1 : m + 1 ≠ 0 := fun h => hm (by linear_combination h)
  obtain ⟨hF1, hF2⟩ := hF
  have hA := K.ne_zero _ _ hF1.self_of_nhds
  have hC := K.ne_zero _ _ hF2.self_of_nhds
  refine ⟨⟨⟨hF1.mono fun v hv => K.defined_add_one hv, hF2.mono fun v hv => K.defined_add_one hv⟩,
    Or.inl ⟨hD, hm1⟩⟩, ?_⟩
  convert (((K.hasDerivAt_affine1 (K.defined_add_one hF1.self_of_nhds)).mul
    (K.hasDerivAt_affine1 (K.defined_add_one hF2.self_of_nhds))).mul_const
    (P.pow ((b * c + -(a * d)) * (m + 1)) (-1))) using 1
  simp only [add_sub_cancel_right]
  rw [K.pow_add_one m hA, K.pow_add_one n hC]
  have hi := K.mul_pow_neg_one (mul_ne_zero hD hm1)
  generalize P.pow ((b * c + -(a * d)) * (m + 1)) (-1) = Di at hi ⊢
  generalize P.pow (a + b * t) m = X, P.pow (c + d * t) n = Y
  obtain rfl : n = -m - 2 := by linear_combination hs
  linear_combination (-(X * Y)) * hi

theorem linLinPow_real : OSR.IntegrationRec16.linLinPow.HoldsF .real :=
  linLinPow_holds Interp.real PowerExt.real PowerCalc.real

theorem linLinPow_complex : OSR.IntegrationRec16.linLinPow.HoldsF .complex :=
  linLinPow_holds Interp.complex PowerExt.complex PowerCalc.complex

/-- `integration.rubi_1_1_3_2_r3_nondegenerate` in the extension, for any domain satisfying `PowerCalc`. -/
theorem rubi1132r3Nondeg_holds (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" IntegrationRec38.rubi1132r3Nondeg.conditions IntegrationRec38.rubi1132r3Nondeg.body
      IntegrationRec38.rubi1132r3Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationRec38.rubi1132r3Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨rfl, -, ⟨hb, hn⟩, hp⟩ := hcs
  obtain ⟨-, hFn, hFA⟩ := hF
  refine ⟨⟨⟨hFn, hFA.mono fun v hv => K.defined_add_one hv⟩,
    Or.inl ⟨⟨hb, hn⟩, hp⟩⟩, ?_⟩
  convert (K.hasDerivAt_binomial1 hFn.self_of_nhds (K.defined_add_one hFA.self_of_nhds)).mul_const
    (P.pow (b * n * (p + 1)) (-1)) using 1
  simp only [add_sub_cancel_right, ← sub_eq_add_neg]
  rw [K.pow_neg_one]
  generalize P.pow (a + b * P.pow t n) p = X at *
  generalize P.pow t (n - 1) = T at *
  field_simp

theorem rubi1132r3Nondeg_real : OSR.IntegrationRec38.rubi1132r3Nondeg.HoldsF .real :=
  rubi1132r3Nondeg_holds Interp.real PowerExt.real PowerCalc.real

theorem rubi1132r3Nondeg_complex : OSR.IntegrationRec38.rubi1132r3Nondeg.HoldsF .complex :=
  rubi1132r3Nondeg_holds Interp.complex PowerExt.complex PowerCalc.complex

/-- `integration.rubi_1_1_3_2_r6_nondegenerate` in the extension, for any domain satisfying `PowerCalc`. -/
theorem rubi1132r6Nondeg_holds (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" IntegrationRec38.rubi1132r6Nondeg.conditions IntegrationRec38.rubi1132r6Nondeg.body
      IntegrationRec38.rubi1132r6Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationRec38.rubi1132r6Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨hn, hs⟩, -, ⟨ha, hc⟩, hm⟩ := hcs
  have hn0 := K.ne_of_closed_neg_one hn
  rw [K.pow_neg_one] at hs
  obtain ⟨hFc, hFn, hFA⟩ := hF
  have ht := K.ne_zero _ _ hFn.self_of_nhds
  have hC := K.ne_zero _ _ hFc.self_of_nhds
  have hA := K.ne_zero _ _ hFA.self_of_nhds
  refine ⟨⟨⟨hFc.mono fun v hv => K.defined_add_one hv, hFn, hFA.mono fun v hv => K.defined_add_one hv⟩,
    Or.inl ⟨⟨ha, hc⟩, hm⟩⟩, ?_⟩
  convert (((K.hasDerivAt_scale1 (K.defined_add_one hFc.self_of_nhds)).mul
    (K.hasDerivAt_binomial1 hFn.self_of_nhds (K.defined_add_one hFA.self_of_nhds))).mul_const
    (P.pow (a * c * (m + 1)) (-1))) using 1
  simp only [add_sub_cancel_right]
  rw [K.pow_neg_one, K.pow_add_one p hA, K.pow_add_one m hC]
  rw [show P.pow t n = P.pow t (n - 1) * t by rw [← K.pow_add_one _ ht]; ring_nf]
  have hs' : m + 1 + n * (p + 1) = 0 := by
    field_simp at hs; linear_combination hs
  generalize P.pow (c * t) m = X at *
  generalize P.pow (a + b * P.pow t n) p = Y at *
  generalize P.pow t (n - 1) = T at *
  obtain rfl : m = -1 - n * (p + 1) := by linear_combination hs'
  field_simp
  ring

theorem rubi1132r6Nondeg_real : OSR.IntegrationRec38.rubi1132r6Nondeg.HoldsF .real :=
  rubi1132r6Nondeg_holds Interp.real PowerExt.real PowerCalc.real

theorem rubi1132r6Nondeg_complex : OSR.IntegrationRec38.rubi1132r6Nondeg.HoldsF .complex :=
  rubi1132r6Nondeg_holds Interp.complex PowerExt.complex PowerCalc.complex

/-- `integration.power_log_linear_nondegenerate` over ℝ in the extension. -/
theorem powerLogLinearNondeg_holds (P : PowerExt Interp.real) (K : PowerCalc Interp.real P) :
    AntiderivHoldsUnderF Interp.real P "x" OSR.IntegrationRec95.powerLogLinearNondeg.conditions OSR.IntegrationRec95.powerLogLinearNondeg.body
      OSR.IntegrationRec95.powerLogLinearNondeg.result := by
  intro env hcs t hF
  simp [OSR.IntegrationRec95.powerLogLinearNondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d,
    env "m" = m, env "n" = n at *
  simp only [Interp.real] at *
  obtain ⟨-, ⟨hd, hm⟩, -, h2⟩ := hcs
  obtain ⟨hD, hN, hL⟩ := hF
  have hD0 := hD.self_of_nhds; have hN0 := hN.self_of_nhds; have hL0 := hL.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have ht := K.ne_zero _ _ hN0
  have hcn : c ≠ 0 := by rintro rfl; simp at hL0
  have hTn : P.pow t n ≠ 0 := by rintro h; rw [h] at hL0; simp at hL0
  refine ⟨⟨⟨⟨hD.mono fun v hv => K.defined_add_one hv, hN, hL⟩, Or.inl ⟨hd, hm⟩⟩,
    hD.mono fun v hv => K.defined_add_one hv, Or.inl ⟨hd, h2⟩⟩, ?_⟩
  have hi1 := K.mul_pow_neg_one (mul_ne_zero hd hm)
  have hi2 := K.mul_pow_neg_one (mul_ne_zero hd h2)
  have D1 := K.hasDerivAt_scale1 (c := d) (K.defined_add_one hD0)
  have L := ((K.hasDerivAt_var1 hN0).const_mul c).log (mul_ne_zero hcn hTn)
  convert (((D1.mul ((L.const_mul b).const_add a)).mul_const (P.pow (d * (m + 1)) (-1))).add
    (((D1.const_mul (b * n)).mul_const (P.pow (d * P.pow (m + 1) 2) (-1))).neg)) using 1
  generalize P.pow (d * (m + 1)) (-1) = Di1 at hi1 ⊢
  generalize P.pow (d * P.pow (m + 1) 2) (-1) = Di2 at hi2 ⊢
  rw [K.pow_two] at hi2
  simp only [add_sub_cancel_right]
  rw [K.pow_add_one m hDn]
  rw [K.pow_eq_sub_one_mul n ht] at hTn ⊢
  have hT1 : P.pow t (n - 1) ≠ 0 := left_ne_zero_of_mul hTn
  rw [show c * (n * P.pow t (n - 1)) / (c * (P.pow t (n - 1) * t)) = n / t by field_simp]
  generalize Real.log (c * (P.pow t (n - 1) * t)) = Lg
  generalize P.pow (d * t) m = U
  field_simp
  linear_combination (-(U * (a + b * Lg)) - U * b * n * d * (m + 1) * Di2) * hi1 + (U * b * n * d * Di1) * hi2

theorem powerLogLinearNondeg_real : OSR.IntegrationRec95.powerLogLinearNondeg.HoldsF .real :=
  powerLogLinearNondeg_holds PowerExt.real PowerCalc.real

end OSR.FractionalPower
