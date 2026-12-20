module

public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.Lp39AlgebraRepairs
public import OSR.Handoff.Lp47Algebra
public import OSR.Handoff.Lp49Algebra
public import OSR.Handoff.PolynomialEndpoints

@[expose] public section

/-! # RUBI 4.17.3.0 §1.1.1.1: powers of a linear binomial

Proofs under `fractional_powers/1` of the rules whose v1 proofs cover integer
exponents only: #2, #3, #5, #6, #9, #16 and #23.  Rules #9 and #23 are proved
in their nondegenerate variants; the rules as transcribed stay refuted.

Rule #14 is not proved here.  Its nondegenerate variant allows `a = 0` with
`m = 0`, and there the extension does not define the result's `a ^ (2 m)`,
whose exponent mentions a variable.
-/

namespace OSR.Rubi.Section1_1_1_1

open OSR OSR.Calculus OSR.FractionalPower Filter Topology
open OSR.Lp39NewAlgebra (scaledPower scaledAffine)
open OSR.Lp39AlgebraRepairs (scaledAffineNondeg)
open OSR.Lp47Algebra (r1111c2 r1111c3 r1111c5 r1111c6)
open OSR.Lp49Algebra (r1111c9 r1111c9Nondeg)
open OSR.PolynomialEndpoints (scaledFlat)

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- A zero constant term drops out of the binomial. -/
private theorem r1111c2_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" r1111c2.conditions r1111c2.body r1111c2.result
      r1111c2.integrals := by
  intro env hcs t hF
  simp [r1111c2, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  simp only [hcs, zero_add] at *
  exact ⟨hF, fun Φ h => h⟩

theorem r1111c2_holdsF_real : r1111c2.HoldsF .real :=
  r1111c2_holdsF Interp.real PowerExt.real

theorem r1111c2_holdsF_complex : r1111c2.HoldsF .complex :=
  r1111c2_holdsF Interp.complex PowerExt.complex

/-- A zero coefficient leaves a power of the constant term. -/
private theorem r1111c3_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" r1111c3.conditions r1111c3.body r1111c3.result
      r1111c3.integrals := by
  intro env hcs t hF
  simp [r1111c3, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  simp only [hcs, zero_mul, add_zero] at *
  exact ⟨hF.2.self_of_nhds, fun Φ h => h⟩

theorem r1111c3_holdsF_real : r1111c3.HoldsF .real :=
  r1111c3_holdsF Interp.real PowerExt.real

theorem r1111c3_holdsF_complex : r1111c3.HoldsF .complex :=
  r1111c3_holdsF Interp.complex PowerExt.complex

/-- A zero middle coefficient turns the trinomial into a binomial in `x ^ (2 n)`. -/
private theorem r1111c5_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" r1111c5.conditions r1111c5.body r1111c5.result
      r1111c5.integrals := by
  intro env hcs t hF
  simp [r1111c5, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  obtain ⟨hj, hb⟩ := hcs
  simp only [hj, hb, zero_mul, add_zero] at *
  exact ⟨⟨hF.1.2, hF.2⟩, fun Φ h => h⟩

theorem r1111c5_holdsF_real : r1111c5.HoldsF .real :=
  r1111c5_holdsF Interp.real PowerExt.real

theorem r1111c5_holdsF_complex : r1111c5.HoldsF .complex :=
  r1111c5_holdsF Interp.complex PowerExt.complex

/-- A zero leading coefficient turns the trinomial into a binomial in `x ^ n`. -/
private theorem r1111c6_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" r1111c6.conditions r1111c6.body r1111c6.result
      r1111c6.integrals := by
  intro env hcs t hF
  simp [r1111c6, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  obtain ⟨hj, hc⟩ := hcs
  simp only [hj, hc, zero_mul, add_zero] at *
  exact ⟨⟨hF.1.1, hF.2⟩, fun Φ h => h⟩

theorem r1111c6_holdsF_real : r1111c6.HoldsF .real :=
  r1111c6_holdsF Interp.real PowerExt.real

theorem r1111c6_holdsF_complex : r1111c6.HoldsF .complex :=
  r1111c6_holdsF Interp.complex PowerExt.complex

/-- An integer power of `x` is absorbed by the power of `a x`, for every exponent `p`. -/
private theorem r1111c9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" r1111c9Nondeg.conditions r1111c9Nondeg.body r1111c9Nondeg.result
      r1111c9Nondeg.integrals := by
  intro env hcs t hF
  have hm := hcs (.int (.var "m")) (by simp [r1111c9Nondeg, r1111c9])
  obtain ⟨-, k, hk⟩ := hm
  replace hk : env "m" = k := (I.toInt?_eq _ _).1 hk
  simp [r1111c9Nondeg, r1111c9, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "m" = m, env "p" = p, env "u" = u at *
  subst hk
  obtain ⟨hX, hA⟩ := hF
  have hat := K.ne_zero _ _ hA.self_of_nhds
  have ha : a ≠ 0 := left_ne_zero_of_mul hat
  have ht : t ≠ 0 := right_ne_zero_of_mul hat
  refine ⟨hA.mono fun v hv => K.defined_of_eq k hv (add_comm _ _), fun Φ hΦ =>
    ⟨⟨K.int_defined a k ha, Or.inl ?_⟩, ?_⟩⟩
  · rw [K.pow_int]; exact zpow_ne_zero k ha
  convert hΦ.const_mul (P.pow (P.pow a k) (-1)) using 1
  rw [K.pow_neg_one, K.pow_int, K.pow_int, K.pow_eq k hat (add_comm (k : 𝕜) p), mul_zpow]
  have hak := zpow_ne_zero k ha
  field_simp

theorem r1111c9Nondeg_holdsF_real : r1111c9Nondeg.HoldsF .real :=
  r1111c9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1111c9Nondeg_holdsF_complex : r1111c9Nondeg.HoldsF .complex :=
  r1111c9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- The power rule with a constant factor. -/
private theorem scaledPower_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" scaledPower.conditions scaledPower.body
      scaledPower.result := by
  intro env hcs t hF
  simp [scaledPower, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "m" = m at *
  have hm : m + 1 ≠ 0 := fun h => hcs (eq_neg_of_add_eq_zero_left h)
  refine ⟨⟨hF.mono fun v hv => K.defined_add_one hv, Or.inl hm⟩, ?_⟩
  convert ((K.hasDerivAt_var1 (K.defined_add_one hF.self_of_nhds)).const_mul a).mul_const
    (P.pow (m + 1) (-1)) using 1
  rw [K.pow_neg_one, add_sub_cancel_right]
  field_simp

theorem scaledPower_holdsF_real : scaledPower.HoldsF .real :=
  scaledPower_holdsF Interp.real PowerExt.real PowerCalc.real

theorem scaledPower_holdsF_complex : scaledPower.HoldsF .complex :=
  scaledPower_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- The power rule for an affine base of nonzero slope. -/
private theorem scaledAffineNondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" scaledAffineNondeg.conditions scaledAffineNondeg.body
      scaledAffineNondeg.result := by
  intro env hcs t hF
  simp [scaledAffineNondeg, scaledAffine, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m at *
  obtain ⟨hm', hb⟩ := hcs
  have hm : m + 1 ≠ 0 := fun h => hm' (eq_neg_of_add_eq_zero_left h)
  refine ⟨⟨hF.mono fun v hv => K.defined_add_one hv, Or.inl ⟨hb, hm⟩⟩, ?_⟩
  convert ((K.hasDerivAt_affine1 (K.defined_add_one hF.self_of_nhds)).const_mul c).mul_const
    (P.pow (b * (m + 1)) (-1)) using 1
  rw [K.pow_neg_one, add_sub_cancel_right]
  field_simp

theorem scaledAffineNondeg_holdsF_real : scaledAffineNondeg.HoldsF .real :=
  scaledAffineNondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem scaledAffineNondeg_holdsF_complex : scaledAffineNondeg.HoldsF .complex :=
  scaledAffineNondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- With zero slope the base is constant, and so is its power. -/
private theorem scaledFlat_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivHoldsUnderF I P "x" scaledFlat.conditions scaledFlat.body scaledFlat.result := by
  intro env hcs t hF
  simp [scaledFlat, OSR.PolynomialEndpoints.constantPower, OSR.LinearParts.affine, CondF,
    DefinedF, evalF] at hcs hF ⊢
  obtain ⟨-, hb⟩ := hcs
  simp only [hb, zero_mul, add_zero] at *
  refine ⟨hF.self_of_nhds, ?_⟩
  simpa using (hasDerivAt_id' t).mul_const (env "c" * P.pow (env "a") (env "m"))

theorem scaledFlat_holdsF_real : scaledFlat.HoldsF .real :=
  scaledFlat_holdsF Interp.real PowerExt.real

theorem scaledFlat_holdsF_complex : scaledFlat.HoldsF .complex :=
  scaledFlat_holdsF Interp.complex PowerExt.complex

end OSR.Rubi.Section1_1_1_1
