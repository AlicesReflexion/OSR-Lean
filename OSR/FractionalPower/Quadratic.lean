module

public import OSR.FractionalPower.Toolkit
public import OSR.Integration

@[expose] public section

/-!
# Fractional powers: quadratic and quartic arguments

Rules whose integrand has a power of a quadratic (or of a quartic in `x^2`):
the linear factor over a trinomial power, the split of a linear factor
`c + d x`, and the substitution `u = x^2` for an odd integer power of `x`, and the
shift `u = d + e x` that completes the square of a trinomial.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.linear_times_trinomial_power_nondegenerate` in the extension, for any domain satisfying `PowerCalc`. -/
theorem linTrinomPowNondeg_holds (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" OSR.IntegrationRec93.linTrinomPowNondeg.conditions OSR.IntegrationRec93.linTrinomPowNondeg.body
      OSR.IntegrationRec93.linTrinomPowNondeg.result OSR.IntegrationRec93.linTrinomPowNondeg.integrals := by
  intro env hcs t hF
  simp [OSR.IntegrationRec93.linTrinomPowNondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨-, -, ⟨hc, hp1⟩, -⟩ := hcs
  refine ⟨hF, fun Φ h1 => ⟨⟨⟨hF.mono fun v hv => K.defined_add_one hv, Or.inl ⟨hc, hp1⟩⟩, Or.inl hc⟩, ?_⟩⟩
  have hQ0 := hF.self_of_nhds
  have hq : HasDerivAt (fun v => a + b * v + c * P.pow v 2) (b + c * (2 * t)) t := by
    have h : (fun v => a + b * v + c * P.pow v 2) = fun v => a + b * v + c * v ^ 2 :=
      funext fun v => by rw [K.pow_two]
    rw [h]
    convert (((hasDerivAt_id' t).const_mul b).const_add a).add ((hasDerivAt_pow 2 t).const_mul c) using 1
    simp
  have hD := K.hasDerivAt_comp (f := fun v => a + b * v + c * P.pow v 2) (K.defined_add_one hQ0) hq
  have hi1 := K.mul_pow_neg_one (mul_ne_zero (mul_ne_zero two_ne_zero hc) hp1)
  have hi2 := K.mul_pow_neg_one (mul_ne_zero (two_ne_zero (α := 𝕜)) hc)
  convert ((hD.const_mul e).mul_const (P.pow (2 * c * (p + 1)) (-1))).add
    (h1.const_mul ((2 * c * d + -(b * e)) * P.pow (2 * c) (-1))) using 1
  generalize P.pow (2 * c * (p + 1)) (-1) = D1 at hi1 ⊢
  generalize P.pow (2 * c) (-1) = D2 at hi2 ⊢
  simp only [add_sub_cancel_right]
  generalize P.pow (a + b * t + c * P.pow t 2) p = X
  linear_combination (-(X * e * (b + 2 * c * t) * D2)) * hi1 +
    (X * e * (b + 2 * c * t) * (p + 1) * D1 - X * (d + e * t)) * hi2

theorem linTrinomPowNondeg_real : OSR.IntegrationRec93.linTrinomPowNondeg.HoldsF .real :=
  linTrinomPowNondeg_holds Interp.real PowerExt.real PowerCalc.real

theorem linTrinomPowNondeg_complex : OSR.IntegrationRec93.linTrinomPowNondeg.HoldsF .complex :=
  linTrinomPowNondeg_holds Interp.complex PowerExt.complex PowerCalc.complex

/-- `integration.release4173_1_1_2_8_r43_nondegenerate` in the extension, for any domain satisfying `PowerCalc`. -/
theorem r1128c43Nondeg_holds (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" OSR.Lp45Algebra.r1128c43Nondeg.conditions OSR.Lp45Algebra.r1128c43Nondeg.body
      OSR.Lp45Algebra.r1128c43Nondeg.result OSR.Lp45Algebra.r1128c43Nondeg.integrals := by
  intro env hcs t hF
  simp [OSR.Lp45Algebra.r1128c43Nondeg, OSR.Lp45Algebra.r1128c43, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "m" = m, env "p" = p at *
  obtain ⟨hE, hA⟩ := hF
  refine ⟨⟨⟨hE, hA⟩, hE.mono fun v hv => K.defined_add_one hv, hA⟩, fun Φ h1 h2 => ⟨Or.inl hcs, ?_⟩⟩
  have hEn := K.ne_zero _ _ hE.self_of_nhds
  have hi := K.mul_pow_neg_one hcs
  convert (h1.const_mul c).add (h2.const_mul (d * P.pow e (-1))) using 1
  generalize P.pow e (-1) = Di at hi ⊢
  rw [K.pow_add_one m hEn]
  generalize P.pow (e * t) m = X, P.pow (a + b * P.pow t 2) p = Y
  linear_combination (-(X * Y * d * t)) * hi

theorem r1128c43Nondeg_real : OSR.Lp45Algebra.r1128c43Nondeg.HoldsF .real :=
  r1128c43Nondeg_holds Interp.real PowerExt.real PowerCalc.real

theorem r1128c43Nondeg_complex : OSR.Lp45Algebra.r1128c43Nondeg.HoldsF .complex :=
  r1128c43Nondeg_holds Interp.complex PowerExt.complex PowerCalc.complex

/-- `integration.release4173_1_1_2_8_r112_nondegenerate` in the extension, for any domain satisfying `PowerCalc`. -/
theorem r1128c112Nondeg_holds (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" OSR.Lp45Algebra.r1128c112Nondeg.conditions OSR.Lp45Algebra.r1128c112Nondeg.body
      OSR.Lp45Algebra.r1128c112Nondeg.result OSR.Lp45Algebra.r1128c112Nondeg.integrals := by
  intro env hcs t hF
  simp [OSR.Lp45Algebra.r1128c112Nondeg, OSR.Lp45Algebra.r1128c112, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d,
    env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨-, -, hd⟩ := hcs
  obtain ⟨⟨hX, hC⟩, hA⟩ := hF
  refine ⟨⟨⟨⟨hX.mono fun v hv => K.defined_add_neg_one hv, hC.mono fun v hv => K.defined_add_one hv⟩, hA⟩,
    ⟨hX.mono fun v hv => K.defined_add_neg_one hv, hC⟩, hA⟩, fun Φ h1 h2 => ⟨Or.inl hd, ?_⟩⟩
  have hT := K.ne_zero _ _ hX.self_of_nhds
  have hCn := K.ne_zero _ _ hC.self_of_nhds
  have hi := K.mul_pow_neg_one hd
  convert (h1.const_mul (P.pow d (-1))).add ((h2.const_mul (c * P.pow d (-1))).neg) using 1
  generalize P.pow d (-1) = Di at hi ⊢
  rw [K.pow_add_one n hCn, K.pow_shift hT m (m + -1) 1 (by push_cast; ring), pow_one]
  generalize P.pow t (m + -1) = X, P.pow (c + d * t) n = Y, P.pow (a + b * P.pow t 2) p = Z
  linear_combination (-(X * t * Y * Z)) * hi

theorem r1128c112Nondeg_real : OSR.Lp45Algebra.r1128c112Nondeg.HoldsF .real :=
  r1128c112Nondeg_holds Interp.real PowerExt.real PowerCalc.real

theorem r1128c112Nondeg_complex : OSR.Lp45Algebra.r1128c112Nondeg.HoldsF .complex :=
  r1128c112Nondeg_holds Interp.complex PowerExt.complex PowerCalc.complex

/-- `integration.release4173_1_1_2_4_r20` in the extension, for any domain satisfying `PowerCalc`. -/
theorem r1124c20_holds (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" OSR.Lp42Algebra.r1124c20.conditions OSR.Lp42Algebra.r1124c20.body
      OSR.Lp42Algebra.r1124c20.result OSR.Lp42Algebra.r1124c20.integrals OSR.Lp42Algebra.r1124c20.substs := by
  intro env hcs t hF
  simp [OSR.Lp42Algebra.r1124c20, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p, env "q" = q at *
  obtain ⟨-, k, hk⟩ := hcs
  obtain ⟨⟨hX, hA⟩, hC⟩ := hF
  have hk' := (I.toInt?_eq _ _).1 hk
  have hT := K.ne_zero _ _ hX.self_of_nhds
  have hT2 : P.pow t 2 ≠ 0 := by rw [K.pow_two]; exact pow_ne_zero 2 hT
  have hA0 := hA.self_of_nhds; have hC0 := hC.self_of_nhds
  refine ⟨⟨⟨by rw [hk']; exact K.int_defined_nhds hT2 k, K.defined_affine_nhds hA0⟩,
    K.defined_affine_nhds hC0⟩, fun Φ h1 => ?_⟩
  have hsq : HasDerivAt (fun v => P.pow v 2) (2 * t) t := by
    have h : (fun v => P.pow v 2) = fun v => v ^ 2 := funext fun v => K.pow_two v
    rw [h]; simpa using hasDerivAt_pow 2 t
  convert ((h1.comp t hsq).const_mul (P.pow 2 (-1))) using 1
  · rfl
  have hk2 := hk'
  rw [K.pow_neg_one] at hk2
  have hm : m = ((2 * k + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hk2
  rw [hk', hm, K.pow_int, K.pow_int, K.pow_neg_one, K.pow_two, zpow_add₀ hT, zpow_one, zpow_mul,
    zpow_two, pow_two]
  generalize (t * t) ^ k = Z, P.pow (a + b * P.pow t 2) p = A, P.pow (c + d * P.pow t 2) q = C
  field_simp

theorem r1124c20_real : OSR.Lp42Algebra.r1124c20.HoldsF .real :=
  r1124c20_holds Interp.real PowerExt.real PowerCalc.real

theorem r1124c20_complex : OSR.Lp42Algebra.r1124c20.HoldsF .complex :=
  r1124c20_holds Interp.complex PowerExt.complex PowerCalc.complex

/-- `integration.release4173_1_1_2_2_r4` in the extension, for any domain satisfying `PowerCalc`. -/
theorem r1122c4_holds (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" OSR.Lp42Algebra.r1122c4.conditions OSR.Lp42Algebra.r1122c4.body
      OSR.Lp42Algebra.r1122c4.result OSR.Lp42Algebra.r1122c4.integrals OSR.Lp42Algebra.r1122c4.substs := by
  intro env hcs t hF
  simp [OSR.Lp42Algebra.r1122c4, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "p" = p at *
  obtain ⟨k, hk⟩ := hcs
  obtain ⟨hX, hA⟩ := hF
  have hk' := (I.toInt?_eq _ _).1 hk
  have hT := K.ne_zero _ _ hX.self_of_nhds
  have hT2 : P.pow t 2 ≠ 0 := by rw [K.pow_two]; exact pow_ne_zero 2 hT
  have hA0 := hA.self_of_nhds
  refine ⟨⟨by rw [hk']; exact K.int_defined_nhds hT2 k, K.defined_affine_nhds hA0⟩, fun Φ h1 => ?_⟩
  have hsq : HasDerivAt (fun v => P.pow v 2) (2 * t) t := by
    have h : (fun v => P.pow v 2) = fun v => v ^ 2 := funext fun v => K.pow_two v
    rw [h]; simpa using hasDerivAt_pow 2 t
  convert ((h1.comp t hsq).const_mul (P.pow 2 (-1))) using 1
  · rfl
  have hk2 := hk'
  rw [K.pow_neg_one] at hk2
  have hm : m = ((2 * k + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hk2
  rw [hk', hm, K.pow_int, K.pow_int, K.pow_neg_one, K.pow_two, zpow_add₀ hT, zpow_one, zpow_mul,
    zpow_two, pow_two]
  generalize (t * t) ^ k = Z, P.pow (a + b * P.pow t 2) p = A
  field_simp

theorem r1122c4_real : OSR.Lp42Algebra.r1122c4.HoldsF .real :=
  r1122c4_holds Interp.real PowerExt.real PowerCalc.real

theorem r1122c4_complex : OSR.Lp42Algebra.r1122c4.HoldsF .complex :=
  r1122c4_holds Interp.complex PowerExt.complex PowerCalc.complex

/-- `integration.release4173_1_2_2_2_r16` in the extension, for any domain satisfying `PowerCalc`. -/
theorem r1222c16_holds (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" OSR.Lp42Algebra.r1222c16.conditions OSR.Lp42Algebra.r1222c16.body
      OSR.Lp42Algebra.r1222c16.result OSR.Lp42Algebra.r1222c16.integrals OSR.Lp42Algebra.r1222c16.substs := by
  intro env hcs t hF
  simp [OSR.Lp42Algebra.r1222c16, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "p" = p at *
  obtain ⟨k, hk⟩ := hcs
  obtain ⟨hX, hA⟩ := hF
  have hk' := (I.toInt?_eq _ _).1 hk
  have hT := K.ne_zero _ _ hX.self_of_nhds
  have hT2 : P.pow t 2 ≠ 0 := by rw [K.pow_two]; exact pow_ne_zero 2 hT
  have hA0 := hA.self_of_nhds
  have h4 : P.pow t 4 = P.pow (P.pow t 2) 2 := by
    have := K.pow_int t 4
    simp only [Int.cast_ofNat, zpow_ofNat] at this
    rw [this, K.pow_two, K.pow_two]; ring
  have hcont : Continuous fun w => a + b * w + c * P.pow w 2 := by
    simp only [K.pow_two]; fun_prop
  rw [h4] at hA0
  refine ⟨⟨by rw [hk']; exact K.int_defined_nhds hT2 k,
    (hcont.tendsto (P.pow t 2)).eventually (K.defined_nhds _ _ hA0)⟩, fun Φ h1 => ?_⟩
  have hsq : HasDerivAt (fun v => P.pow v 2) (2 * t) t := by
    have h : (fun v => P.pow v 2) = fun v => v ^ 2 := funext fun v => K.pow_two v
    rw [h]; simpa using hasDerivAt_pow 2 t
  convert ((h1.comp t hsq).const_mul (P.pow 2 (-1))) using 1
  · rfl
  have hk2 := hk'
  rw [K.pow_neg_one] at hk2
  have hm : m = ((2 * k + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hk2
  rw [h4, hk', hm, K.pow_int, K.pow_int, K.pow_neg_one, zpow_add₀ hT, zpow_one, zpow_mul, zpow_two]
  generalize P.pow (a + b * P.pow t 2 + c * P.pow (P.pow t 2) 2) p = A
  rw [K.pow_two]
  field_simp

theorem r1222c16_real : OSR.Lp42Algebra.r1222c16.HoldsF .real :=
  r1222c16_holds Interp.real PowerExt.real PowerCalc.real

theorem r1222c16_complex : OSR.Lp42Algebra.r1222c16.HoldsF .complex :=
  r1222c16_holds Interp.complex PowerExt.complex PowerCalc.complex

/-- `integration.rubi_1_2_1_2_r67_nondegenerate` in the extension, for any domain satisfying `PowerCalc`. -/
theorem rubi1212r67Nondeg_holds (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" OSR.IntegrationNum1.rubi1212r67Nondeg.conditions OSR.IntegrationNum1.rubi1212r67Nondeg.body
      OSR.IntegrationNum1.rubi1212r67Nondeg.result OSR.IntegrationNum1.rubi1212r67Nondeg.integrals OSR.IntegrationNum1.rubi1212r67Nondeg.substs := by
  intro env hcs t hF
  simp [OSR.IntegrationNum1.rubi1212r67Nondeg, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  obtain ⟨hdisc, hrel, he⟩ := hcs
  obtain ⟨hD, hA⟩ := hF
  have hc : c ≠ 0 := by
    rintro rfl
    have hb : b = 0 := (mul_eq_zero.1 (show b * e = 0 by linear_combination -hrel)).resolve_right he
    apply hdisc
    rw [K.pow_two, hb]; ring
  have he2 : P.pow e 2 ≠ 0 := by rw [K.pow_two]; exact pow_ne_zero 2 he
  have hg : ∀ v, a + -(P.pow b 2 * P.pow (4 * c) (-1)) + c * P.pow (d + e * v) 2 * P.pow (P.pow e 2) (-1) =
      a + b * v + c * P.pow v 2 := by
    intro v
    simp only [K.pow_two, K.pow_neg_one]
    have h : a + -(b ^ 2 * (4 * c)⁻¹) + c * (d + e * v) ^ 2 * (e ^ 2)⁻¹ - (a + b * v + c * v ^ 2) =
        (2 * c * d + -(b * e)) * (v * e⁻¹ + (2 * c * d + b * e) * (4 * c)⁻¹ * (e ^ 2)⁻¹) := by
      field_simp; ring
    rw [hrel, zero_mul, sub_eq_zero] at h
    exact h
  have hcont : Continuous fun u => a + -(P.pow b 2 * P.pow (4 * c) (-1)) + c * P.pow u 2 * P.pow (P.pow e 2) (-1) := by
    simp only [K.pow_two]; fun_prop
  refine ⟨⟨K.defined_nhds _ _ hD.self_of_nhds, ⟨Or.inl hc, Or.inl he2⟩,
    (hcont.tendsto (d + e * t)).eventually (K.defined_nhds _ _ (by rw [hg t]; exact hA.self_of_nhds))⟩,
    fun Φ h1 => ⟨Or.inl he, ?_⟩⟩
  have hl : HasDerivAt (fun v => d + e * v) e t := by
    simpa using ((hasDerivAt_id' t).const_mul e).const_add d
  convert ((h1.comp t hl).const_mul (P.pow e (-1))) using 1
  · rfl
  rw [hg t, K.pow_neg_one]
  field_simp

theorem rubi1212r67Nondeg_real : OSR.IntegrationNum1.rubi1212r67Nondeg.HoldsF .real :=
  rubi1212r67Nondeg_holds Interp.real PowerExt.real PowerCalc.real

theorem rubi1212r67Nondeg_complex : OSR.IntegrationNum1.rubi1212r67Nondeg.HoldsF .complex :=
  rubi1212r67Nondeg_holds Interp.complex PowerExt.complex PowerCalc.complex

/-- `integration.quadratic_power_reduction` in the extension, for any domain satisfying
`PowerCalc` whose order relation is irreflexive. -/
theorem quadPowReduce_holds (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) (hlt : ∀ x y : 𝕜, I.lt x y → x ≠ y) :
    AntiderivRecHoldsF I P "x" OSR.IntegrationRec10.quadPowReduce.conditions OSR.IntegrationRec10.quadPowReduce.body
      OSR.IntegrationRec10.quadPowReduce.result OSR.IntegrationRec10.quadPowReduce.integrals := by
  intro env hcs t hF
  simp [OSR.IntegrationRec10.quadPowReduce, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hdisc, hlt', -, -⟩ := hcs
  have hp1 : p + 1 ≠ 0 := fun h => hlt _ _ hlt' (by linear_combination h)
  refine ⟨hF.mono fun v hv => K.defined_add_one hv, fun Φ h1 =>
    ⟨⟨hF.mono fun v hv => K.defined_add_one hv, Or.inl ⟨hp1, hdisc⟩⟩, ?_⟩⟩
  have hQ0 := hF.self_of_nhds
  have hQn := K.ne_zero _ _ hQ0
  have hq : HasDerivAt (fun v => a + b * v + c * P.pow v 2) (b + c * (2 * t)) t := by
    have h : (fun v => a + b * v + c * P.pow v 2) = fun v => a + b * v + c * v ^ 2 :=
      funext fun v => by rw [K.pow_two]
    rw [h]
    convert (((hasDerivAt_id' t).const_mul b).const_add a).add ((hasDerivAt_pow 2 t).const_mul c) using 1
    simp
  have hD := K.hasDerivAt_comp (f := fun v => a + b * v + c * P.pow v 2) (K.defined_add_one hQ0) hq
  have hL : HasDerivAt (fun v => b + 2 * c * v) (2 * c) t := by
    simpa using ((hasDerivAt_id' t).const_mul (2 * c)).const_add b
  have hi := K.mul_pow_neg_one (mul_ne_zero hp1 hdisc)
  convert ((hL.mul hD).mul_const (P.pow ((p + 1) * (P.pow b 2 + -(4 * a * c))) (-1))).add
    ((h1.const_mul (2 * c * (2 * p + 3) * P.pow ((p + 1) * (P.pow b 2 + -(4 * a * c))) (-1))).neg) using 1
  generalize P.pow ((p + 1) * (P.pow b 2 + -(4 * a * c))) (-1) = D at hi ⊢
  simp only [add_sub_cancel_right]
  rw [K.pow_add_one p hQn]
  generalize P.pow (a + b * t + c * P.pow t 2) p = X
  simp only [K.pow_two] at hi ⊢
  linear_combination (-X) * hi

theorem quadPowReduce_real : OSR.IntegrationRec10.quadPowReduce.HoldsF .real :=
  quadPowReduce_holds Interp.real PowerExt.real PowerCalc.real fun _ _ h => ne_of_lt h

theorem quadPowReduce_complex : OSR.IntegrationRec10.quadPowReduce.HoldsF .complex :=
  quadPowReduce_holds Interp.complex PowerExt.complex PowerCalc.complex fun _ _ h e => by
    subst e; exact lt_irrefl _ h.2.2

end OSR.FractionalPower
