module

public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.Rubi.Stated.Section1_1_1_1
public import OSR.Handoff.Lp39AlgebraRepairs
public import OSR.Handoff.Lp47Algebra
public import OSR.Handoff.Lp49AlgebraProofs
public import OSR.Handoff.PolynomialEndpoints

@[expose] public section

/-! # RUBI 4.17.3.0 §1.1.1.1: powers of a linear binomial

Proofs under `fractional_powers/1`:

* #2, #3, #5, #6, #9, #16 and #23, whose v1 proofs cover integer exponents only (#9 and #23 in
  their existing variants; the rules as transcribed stay refuted);
* the mechanically stated #11, #12, #13, #25, #27 and #28;
* #14 with the added condition `a ≠ 0`.  The existing nondegenerate variant also allows `a = 0`
  with `m = 0`, where the extension does not define the residual's `a ^ (2 m)`, whose exponent
  mentions a variable.

The mechanically stated #29, #35 and #38 are refuted under v1: at `x = 0` their results divide
by a power of `x` that the integrand does not contain.

Open: #26 and #37.  Their conditions require a non-integer exponent, so a v1 proof would be
vacuous, and under the extension they fail at some negative `x`, where the integrand is defined
but the result's power of `x` is not.
-/

namespace OSR.Rubi.Section1_1_1_1

open OSR OSR.Calculus OSR.FractionalPower Filter Topology
open OSR.Lp39NewAlgebra (scaledPower scaledAffine)
open OSR.Lp39AlgebraRepairs (scaledAffineNondeg)
open OSR.Lp47Algebra (r1111c2 r1111c3 r1111c5 r1111c6)
open OSR.Lp49Algebra (r1111c9 r1111c9Nondeg r1111c14 r1111c14Nondeg)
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

/-! ## Mechanically stated rules under the extension

These rules move a power of `x` in or out of another power, which needs more than the
integer shifts of `PowerCalc`. -/

/-- Laws for products of exponents and of bases, where the powers involved are defined. -/
private structure PowerLaws (I : Interp 𝕜) (P : PowerExt I) : Prop where
  pow_ne : ∀ u p, P.powDefined u p → P.pow u p ≠ 0
  defined_mul_int : ∀ u p (k : ℤ), P.powDefined u p → P.powDefined u (p * k)
  pow_mul_int : ∀ u p (k : ℤ), P.powDefined u p → P.pow u (p * k) = P.pow u p ^ k
  defined_add : ∀ u p q, P.powDefined u p → P.powDefined u q → P.powDefined u (p + q)
  pow_add : ∀ u p q, P.powDefined u p → P.powDefined u q →
    P.pow u (p + q) = P.pow u p * P.pow u q
  pos_defined : ∀ e q, I.lt 0 e → P.powDefined e q
  pos_mul_defined : ∀ e u q, I.lt 0 e → P.powDefined u q → P.powDefined (e * u) q
  pos_mul_pow : ∀ e u q, I.lt 0 e → P.powDefined u q →
    P.pow (e * u) q = P.pow e q * P.pow u q

private theorem PowerLaws.real : PowerLaws Interp.real PowerExt.real where
  pow_ne u p h := by
    change u ^ p ≠ 0
    rcases h with h | ⟨h, k, rfl⟩
    · exact (Real.rpow_pos_of_pos h p).ne'
    · rw [Real.rpow_intCast]; exact zpow_ne_zero k h
  defined_mul_int u p k h := h.elim Or.inl fun ⟨hu, j, hj⟩ =>
    Or.inr ⟨hu, j * k, by rw [hj]; push_cast; ring⟩
  pow_mul_int u p k h := by
    change u ^ (p * (k : ℝ)) = (u ^ p) ^ k
    rcases h with h | ⟨h, j, rfl⟩
    · rw [Real.rpow_mul h.le, Real.rpow_intCast]
    · rw [← Int.cast_mul, Real.rpow_intCast, Real.rpow_intCast, zpow_mul]
  defined_add u p q h h' := by
    rcases h with h | ⟨h, j, rfl⟩
    · exact Or.inl h
    rcases h' with h' | ⟨-, k, rfl⟩
    · exact Or.inl h'
    · exact Or.inr ⟨h, j + k, by push_cast; ring⟩
  pow_add u p q h h' := by
    change u ^ (p + q) = u ^ p * u ^ q
    rcases h with h | ⟨h, j, rfl⟩
    · exact Real.rpow_add h p q
    rcases h' with h' | ⟨-, k, rfl⟩
    · exact Real.rpow_add h' _ _
    · rw [Real.rpow_add_intCast h, Real.rpow_intCast, Real.rpow_intCast]
  pos_defined e q h := Or.inl h
  pos_mul_defined e u q he h := h.elim (fun h => Or.inl (mul_pos he h))
    fun ⟨hu, hk⟩ => Or.inr ⟨mul_ne_zero (ne_of_gt he) hu, hk⟩
  pos_mul_pow e u q he h := by
    change (e * u) ^ q = e ^ q * u ^ q
    rcases h with h | ⟨h, j, rfl⟩
    · exact Real.mul_rpow (le_of_lt he) h.le
    · rw [Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, mul_zpow]

private theorem complex_pos {e : ℂ} (h : Interp.complex.lt 0 e) :
    ∃ r : ℝ, 0 < r ∧ e = r := by
  obtain ⟨-, h1, h2⟩ := h
  exact ⟨e.re, by simpa using h2, Complex.ext (by simp) (by simpa using h1)⟩

private theorem PowerLaws.complex : PowerLaws Interp.complex PowerExt.complex where
  pow_ne u p h := by
    change u ^ p ≠ 0
    have hu : u ≠ 0 := PowerCalc.complex.ne_zero u p h
    rw [Complex.cpow_def_of_ne_zero hu]; exact Complex.exp_ne_zero _
  defined_mul_int u p k h := h.elim Or.inl fun ⟨hu, j, hj⟩ =>
    Or.inr ⟨hu, j * k, by rw [hj]; push_cast; ring⟩
  pow_mul_int u p k _ := Complex.cpow_mul_int u p k
  defined_add u p q h h' := by
    rcases h with h | ⟨h, j, rfl⟩
    · exact Or.inl h
    rcases h' with h' | ⟨-, k, rfl⟩
    · exact Or.inl h'
    · exact Or.inr ⟨h, j + k, by push_cast; ring⟩
  pow_add u p q h _ := Complex.cpow_add p q (PowerCalc.complex.ne_zero u p h)
  pos_defined e q h := by
    obtain ⟨r, hr, rfl⟩ := complex_pos h
    exact Or.inl (Complex.ofReal_mem_slitPlane.2 hr)
  pos_mul_defined e u q he h := by
    obtain ⟨r, hr, rfl⟩ := complex_pos he
    rcases h with h | ⟨h, hk⟩
    · refine Or.inl ?_
      rw [Complex.mem_slitPlane_iff] at h ⊢
      simpa [hr, hr.ne'] using h
    · exact Or.inr ⟨mul_ne_zero (by exact_mod_cast hr.ne') h, hk⟩
  pos_mul_pow e u q he h := by
    obtain ⟨r, hr, rfl⟩ := complex_pos he
    have hu : u ≠ 0 := PowerCalc.complex.ne_zero u q h
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    change ((r : ℂ) * u) ^ q = (r : ℂ) ^ q * u ^ q
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr' hu), Complex.cpow_def_of_ne_zero hr',
      Complex.cpow_def_of_ne_zero hu, Complex.log_ofReal_mul hr hu, ← Complex.exp_add,
      Complex.ofReal_log hr.le, add_mul]

/-- A power of `a / x` with a non-integer exponent. -/
private theorem r1111c25_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" r1111c25.conditions r1111c25.body r1111c25.result := by
  intro env hcs t hF
  simp [r1111c25, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "p" = p at *
  have hp : p + -1 ≠ 0 := by
    intro h
    exact hcs 1 (by rw [eq_neg_of_add_eq_zero_left h]; simp)
  obtain ⟨hx, hA⟩ := hF
  simp only [K.pow_neg_one] at *
  have ht : t ≠ 0 := by
    have := K.ne_zero _ _ hA.self_of_nhds
    exact fun h => this (by simp [h])
  refine ⟨⟨⟨hx, hA.mono fun v hv => K.defined_add_neg_one hv⟩, Or.inl hp⟩, ?_⟩
  have hA0 := hA.self_of_nhds
  have hu := K.ne_zero _ _ hA0
  convert ((K.hasDerivAt_comp' (f := fun v => a * v⁻¹) (K.defined_add_neg_one hA0)
    ((hasDerivAt_inv ht).const_mul a)).const_mul (-a)).mul_const ((p + -1)⁻¹) using 1
  · funext v; ring
  rw [K.pow_add_neg_one p hu]
  have ha : a ≠ 0 := left_ne_zero_of_mul hu
  field_simp

theorem r1111c25_holdsF_real : r1111c25.HoldsF .real :=
  r1111c25_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1111c25_holdsF_complex : r1111c25.HoldsF .complex :=
  r1111c25_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- Substitution `u = x ^ n` when `(m + 1) / n` is an integer. -/
private theorem r1111c27_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (L : PowerLaws I P) :
    AntiderivSubstHoldsF I P "x" r1111c27.conditions r1111c27.body r1111c27.result
      r1111c27.integrals r1111c27.substs := by
  intro env hcs t hF
  have hc := hcs _ (List.mem_singleton.2 rfl)
  obtain ⟨hd, k, hk⟩ := hc
  replace hk := (I.toInt?_eq _ _).1 hk
  simp [DefinedF, evalF] at hd hk
  simp [r1111c27, DefinedF, evalF, substEnvF, substAtF] at hF ⊢
  generalize env "a" = a, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have hn : n ≠ 0 := hd.elim id (K.ne_zero _ _)
  obtain ⟨hM, hN, hA⟩ := hF
  have hM0 := hM.self_of_nhds; have hN0 := hN.self_of_nhds; have hA0 := hA.self_of_nhds
  have ht := K.ne_zero _ _ hM0
  have hu := K.ne_zero _ _ hA0
  have ha : a ≠ 0 := left_ne_zero_of_mul hu
  have hx : P.pow t n ≠ 0 := right_ne_zero_of_mul hu
  have hka : P.powDefined a ((m + 1) * n⁻¹ + -1) := by
    rw [hk, show (k : 𝕜) + -1 = ((k - 1 : ℤ) : 𝕜) by push_cast; ring]
    exact K.int_defined a _ ha
  have hkv : P.pow a ((m + 1) * n⁻¹ + -1) = a ^ (k - 1) := by
    rw [hk, show (k : 𝕜) + -1 = ((k - 1 : ℤ) : 𝕜) by push_cast; ring, K.pow_int]
  have hshift : (m + 1) * n⁻¹ + p + -1 = p + ((k - 1 : ℤ) : 𝕜) := by
    rw [hk]; push_cast; ring
  have hcont : Tendsto (fun u : 𝕜 => a * u) (𝓝 (P.pow t n)) (𝓝 (a * P.pow t n)) :=
    (continuous_const.mul continuous_id).tendsto _
  refine ⟨⟨hN, Or.inl hn, ?_⟩, fun Φ hΦ =>
    ⟨⟨⟨Or.inl hn, hka⟩, Or.inl ⟨hn, hkv ▸ zpow_ne_zero _ ha⟩⟩, ?_⟩⟩
  · rw [hshift]
    exact hcont.eventually (K.defined_nhds _ _ (K.shift_defined _ _ _ hA0))
  convert (hΦ.comp t (K.hasDerivAt_var hN0)).const_mul
    ((n * P.pow a ((m + 1) * n⁻¹ + -1))⁻¹) using 1
  · rfl
  have hm : P.pow t m * t = P.pow t n ^ k := by
    rw [← L.pow_mul_int t n k hN0, ← K.pow_add_one m ht, ← hk]
    congr 1; field_simp
  rw [hkv, hshift, K.pow_add_int _ _ _ hu, mul_zpow, zpow_sub_one₀ hx, ← hm]
  have hak := zpow_ne_zero (k - 1) ha
  field_simp

theorem r1111c27_holdsF_real : r1111c27.HoldsF .real :=
  r1111c27_holdsF Interp.real PowerExt.real PowerCalc.real PowerLaws.real

theorem r1111c27_holdsF_complex : r1111c27.HoldsF .complex :=
  r1111c27_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerLaws.complex

/-- A power of `x` is absorbed by the power of `a x ^ n` when `m / n` is an integer. -/
private theorem r1111c28_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (L : PowerLaws I P) :
    AntiderivRecHoldsF I P "x" r1111c28.conditions r1111c28.body r1111c28.result
      r1111c28.integrals := by
  intro env hcs t hF
  have hc := hcs (.int (.app2 .mul (.var "m") (.pow (.var "n") (.int (-1)))))
    (by simp [r1111c28])
  obtain ⟨hd, k, hk⟩ := hc
  replace hk := (I.toInt?_eq _ _).1 hk
  simp [DefinedF, evalF] at hd hk
  simp [r1111c28, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have hn : n ≠ 0 := hd.elim id (K.ne_zero _ _)
  obtain ⟨hM, hN, hA⟩ := hF
  have hN0 := hN.self_of_nhds; have hA0 := hA.self_of_nhds
  have hu := K.ne_zero _ _ hA0
  have ha : a ≠ 0 := left_ne_zero_of_mul hu
  have hak := zpow_ne_zero k ha
  rw [hk]
  refine ⟨⟨hN, Or.inl hn, hA.mono fun v hv => K.shift_defined _ _ k hv⟩, fun Φ hΦ =>
    ⟨⟨⟨Or.inl hn, K.int_defined a k ha⟩, Or.inl (by rw [K.pow_int]; exact hak)⟩, ?_⟩⟩
  convert hΦ.const_mul ((P.pow a k)⁻¹) using 1
  have hm : P.pow t m = P.pow t n ^ k := by
    rw [← L.pow_mul_int t n k hN0, ← hk]
    congr 1; field_simp
  rw [K.pow_int, K.pow_add_int _ _ _ hu, mul_zpow, hm]
  field_simp

theorem r1111c28_holdsF_real : r1111c28.HoldsF .real :=
  r1111c28_holdsF Interp.real PowerExt.real PowerCalc.real PowerLaws.real

theorem r1111c28_holdsF_complex : r1111c28.HoldsF .complex :=
  r1111c28_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerLaws.complex

/-- Splitting `x ^ s` as `x ^ r * x ^ (s - r)`. -/
private theorem _root_.OSR.FractionalPower.PowerCalc.lowered {I : Interp 𝕜} {P : PowerExt I}
    (_ : PowerCalc I P) (L : PowerLaws I P) {x r s : 𝕜} (hr : P.powDefined x r)
    (hs : P.powDefined x s) :
    P.powDefined x (s + -r) ∧ P.pow x s = P.pow x r * P.pow x (s + -r) := by
  have hn : P.powDefined x (-r) := by
    have := L.defined_mul_int x r (-1) hr
    rwa [show r * ((-1 : ℤ) : 𝕜) = -r by push_cast; ring] at this
  have hd := L.defined_add x s (-r) hs hn
  refine ⟨hd, ?_⟩
  rw [← L.pow_add x r _ hr hd]
  congr 1; ring

/-- Moving the power `(x ^ r) ^ k` into a power of `e x`, when `k r` is an integer or `e` is
positive. -/
private theorem _root_.OSR.FractionalPower.PowerCalc.scaled {I : Interp 𝕜} {P : PowerExt I}
    (K : PowerCalc I P) (L : PowerLaws I P) {e x m r : 𝕜} {k : ℤ}
    (hX : P.powDefined (e * x) m) (hR : P.powDefined x r)
    (hc : (∃ j : ℤ, (k : 𝕜) * r = j) ∨ I.lt 0 e) :
    P.powDefined e (k * r) ∧ P.pow e (k * r) ≠ 0 ∧ P.powDefined (e * x) (m + k * r) ∧
      P.pow (e * x) (m + k * r) = P.pow (e * x) m * (P.pow e (k * r) * P.pow x r ^ k) := by
  have hex := K.ne_zero _ _ hX
  have he : e ≠ 0 := left_ne_zero_of_mul hex
  have hxk : P.pow x r ^ k = P.pow x (k * r) := by rw [← L.pow_mul_int x r k hR, mul_comm]
  have hxd : P.powDefined x (k * r) := by
    have := L.defined_mul_int x r k hR
    rwa [mul_comm] at this
  rw [hxk]
  rcases hc with ⟨j, hj⟩ | hpos
  · rw [hj]
    refine ⟨K.int_defined e j he, ?_, K.shift_defined _ _ j hX, ?_⟩
    · rw [K.pow_int]; exact zpow_ne_zero j he
    · rw [K.pow_add_int _ _ j hex, K.pow_int, K.pow_int, mul_zpow]
  · have hd := L.pos_mul_defined e x _ hpos hxd
    refine ⟨L.pos_defined e _ hpos, L.pow_ne _ _ (L.pos_defined e _ hpos),
      L.defined_add _ _ _ hX hd, ?_⟩
    rw [L.pow_add _ _ _ hX hd, L.pos_mul_pow e x _ hpos hxd]

/-- The common power of `x` in 2 terms moves into the power of `e x`. -/
private theorem r1111c11_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (L : PowerLaws I P) :
    AntiderivRecHoldsF I P "x" r1111c11.conditions r1111c11.body r1111c11.result
      r1111c11.integrals := by
  intro env hcs t hF
  obtain ⟨-, k, hk⟩ := hcs (.int (.var "p")) (by simp [r1111c11])
  have hc := hcs (.or (.int (.app2 .mul (.var "p") (.var "r"))) (.gt (.var "e") (.int 0)))
    (by simp [r1111c11])
  replace hk := (I.toInt?_eq _ _).1 hk
  simp [CondF, DefinedF, evalF] at hc hk
  simp [r1111c11, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "u" = u, env "e" = e, env "m" = m, env "a" = a, env "r" = r, env "p" = p, env "b" = b, env "s" = s at *
  subst hk
  replace hc : (∃ j : ℤ, (k : 𝕜) * r = j) ∨ I.lt 0 e :=
    hc.imp (fun ⟨j, hj⟩ => ⟨j, (I.toInt?_eq _ _).1 hj⟩) id
  obtain ⟨hX, ⟨hR, hS0⟩, hB⟩ := hF
  obtain ⟨hD0, hE0⟩ : (∀ᶠ v in 𝓝 t, P.powDefined v (s + -r)) ∧
      ∀ᶠ v in 𝓝 t, P.pow v s = P.pow v r * P.pow v (s + -r) :=
    ⟨(hR.and hS0).mono fun v h => (K.lowered L h.1 h.2).1,
      (hR.and hS0).mono fun v h => (K.lowered L h.1 h.2).2⟩
  have hfac : ∀ᶠ v in 𝓝 t, a * P.pow v r + b * P.pow v s =
      P.pow v r * (a + b * P.pow v (s + -r)) := by
    filter_upwards [hE0] with v h0
    rw [h0]; ring
  have hI : ∀ᶠ v in 𝓝 t, P.powDefined (a + b * P.pow v (s + -r)) (k : 𝕜) := by
    filter_upwards [hB, hfac] with v hv h
    exact K.int_defined _ k (right_ne_zero_of_mul (h ▸ K.ne_zero _ _ hv))
  obtain ⟨he, hne, -, hval⟩ := K.scaled L hX.self_of_nhds hR.self_of_nhds hc
  refine ⟨⟨(hX.and hR).mono fun v h => (K.scaled L h.1 h.2 hc).2.2.1, hD0, hI⟩,
    fun Φ hΦ => ⟨⟨he, Or.inl hne⟩, ?_⟩⟩
  simp only [K.pow_neg_one]
  convert hΦ.const_mul ((P.pow e (k * r))⁻¹) using 1
  rw [hval, hfac.self_of_nhds, K.pow_int, K.pow_int, mul_zpow]
  generalize P.pow e (k * r) = E at hne ⊢
  field_simp

theorem r1111c11_holdsF_real : r1111c11.HoldsF .real :=
  r1111c11_holdsF Interp.real PowerExt.real PowerCalc.real PowerLaws.real

theorem r1111c11_holdsF_complex : r1111c11.HoldsF .complex :=
  r1111c11_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerLaws.complex

/-- The common power of `x` in 3 terms moves into the power of `e x`. -/
private theorem r1111c12_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (L : PowerLaws I P) :
    AntiderivRecHoldsF I P "x" r1111c12.conditions r1111c12.body r1111c12.result
      r1111c12.integrals := by
  intro env hcs t hF
  obtain ⟨-, k, hk⟩ := hcs (.int (.var "p")) (by simp [r1111c12])
  have hc := hcs (.or (.int (.app2 .mul (.var "p") (.var "r"))) (.gt (.var "e") (.int 0)))
    (by simp [r1111c12])
  replace hk := (I.toInt?_eq _ _).1 hk
  simp [CondF, DefinedF, evalF] at hc hk
  simp [r1111c12, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "u" = u, env "e" = e, env "m" = m, env "a" = a, env "r" = r, env "p" = p, env "b" = b, env "s" = s, env "c" = c, env "t" = t' at *
  subst hk
  replace hc : (∃ j : ℤ, (k : 𝕜) * r = j) ∨ I.lt 0 e :=
    hc.imp (fun ⟨j, hj⟩ => ⟨j, (I.toInt?_eq _ _).1 hj⟩) id
  obtain ⟨hX, ⟨⟨hR, hS0⟩, hS1⟩, hB⟩ := hF
  obtain ⟨hD0, hE0⟩ : (∀ᶠ v in 𝓝 t, P.powDefined v (s + -r)) ∧
      ∀ᶠ v in 𝓝 t, P.pow v s = P.pow v r * P.pow v (s + -r) :=
    ⟨(hR.and hS0).mono fun v h => (K.lowered L h.1 h.2).1,
      (hR.and hS0).mono fun v h => (K.lowered L h.1 h.2).2⟩
  obtain ⟨hD1, hE1⟩ : (∀ᶠ v in 𝓝 t, P.powDefined v (t' + -r)) ∧
      ∀ᶠ v in 𝓝 t, P.pow v t' = P.pow v r * P.pow v (t' + -r) :=
    ⟨(hR.and hS1).mono fun v h => (K.lowered L h.1 h.2).1,
      (hR.and hS1).mono fun v h => (K.lowered L h.1 h.2).2⟩
  have hfac : ∀ᶠ v in 𝓝 t, a * P.pow v r + b * P.pow v s + c * P.pow v t' =
      P.pow v r * (a + b * P.pow v (s + -r) + c * P.pow v (t' + -r)) := by
    filter_upwards [hE0, hE1] with v h0 h1
    rw [h0, h1]; ring
  have hI : ∀ᶠ v in 𝓝 t, P.powDefined (a + b * P.pow v (s + -r) + c * P.pow v (t' + -r)) (k : 𝕜) := by
    filter_upwards [hB, hfac] with v hv h
    exact K.int_defined _ k (right_ne_zero_of_mul (h ▸ K.ne_zero _ _ hv))
  obtain ⟨he, hne, -, hval⟩ := K.scaled L hX.self_of_nhds hR.self_of_nhds hc
  refine ⟨⟨(hX.and hR).mono fun v h => (K.scaled L h.1 h.2 hc).2.2.1, ⟨hD0, hD1⟩, hI⟩,
    fun Φ hΦ => ⟨⟨he, Or.inl hne⟩, ?_⟩⟩
  simp only [K.pow_neg_one]
  convert hΦ.const_mul ((P.pow e (k * r))⁻¹) using 1
  rw [hval, hfac.self_of_nhds, K.pow_int, K.pow_int, mul_zpow]
  generalize P.pow e (k * r) = E at hne ⊢
  field_simp

theorem r1111c12_holdsF_real : r1111c12.HoldsF .real :=
  r1111c12_holdsF Interp.real PowerExt.real PowerCalc.real PowerLaws.real

theorem r1111c12_holdsF_complex : r1111c12.HoldsF .complex :=
  r1111c12_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerLaws.complex

/-- The common power of `x` in 4 terms moves into the power of `e x`. -/
private theorem r1111c13_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (L : PowerLaws I P) :
    AntiderivRecHoldsF I P "x" r1111c13.conditions r1111c13.body r1111c13.result
      r1111c13.integrals := by
  intro env hcs t hF
  obtain ⟨-, k, hk⟩ := hcs (.int (.var "p")) (by simp [r1111c13])
  have hc := hcs (.or (.int (.app2 .mul (.var "p") (.var "r"))) (.gt (.var "e") (.int 0)))
    (by simp [r1111c13])
  replace hk := (I.toInt?_eq _ _).1 hk
  simp [CondF, DefinedF, evalF] at hc hk
  simp [r1111c13, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "u" = u, env "e" = e, env "m" = m, env "a" = a, env "r" = r, env "p" = p, env "b" = b, env "s" = s, env "c" = c, env "t" = t', env "d" = d, env "q" = q at *
  subst hk
  replace hc : (∃ j : ℤ, (k : 𝕜) * r = j) ∨ I.lt 0 e :=
    hc.imp (fun ⟨j, hj⟩ => ⟨j, (I.toInt?_eq _ _).1 hj⟩) id
  obtain ⟨hX, ⟨⟨⟨hR, hS0⟩, hS1⟩, hS2⟩, hB⟩ := hF
  obtain ⟨hD0, hE0⟩ : (∀ᶠ v in 𝓝 t, P.powDefined v (s + -r)) ∧
      ∀ᶠ v in 𝓝 t, P.pow v s = P.pow v r * P.pow v (s + -r) :=
    ⟨(hR.and hS0).mono fun v h => (K.lowered L h.1 h.2).1,
      (hR.and hS0).mono fun v h => (K.lowered L h.1 h.2).2⟩
  obtain ⟨hD1, hE1⟩ : (∀ᶠ v in 𝓝 t, P.powDefined v (t' + -r)) ∧
      ∀ᶠ v in 𝓝 t, P.pow v t' = P.pow v r * P.pow v (t' + -r) :=
    ⟨(hR.and hS1).mono fun v h => (K.lowered L h.1 h.2).1,
      (hR.and hS1).mono fun v h => (K.lowered L h.1 h.2).2⟩
  obtain ⟨hD2, hE2⟩ : (∀ᶠ v in 𝓝 t, P.powDefined v (q + -r)) ∧
      ∀ᶠ v in 𝓝 t, P.pow v q = P.pow v r * P.pow v (q + -r) :=
    ⟨(hR.and hS2).mono fun v h => (K.lowered L h.1 h.2).1,
      (hR.and hS2).mono fun v h => (K.lowered L h.1 h.2).2⟩
  have hfac : ∀ᶠ v in 𝓝 t, a * P.pow v r + b * P.pow v s + c * P.pow v t' + d * P.pow v q =
      P.pow v r * (a + b * P.pow v (s + -r) + c * P.pow v (t' + -r) + d * P.pow v (q + -r)) := by
    filter_upwards [hE0, hE1, hE2] with v h0 h1 h2
    rw [h0, h1, h2]; ring
  have hI : ∀ᶠ v in 𝓝 t, P.powDefined (a + b * P.pow v (s + -r) + c * P.pow v (t' + -r) + d * P.pow v (q + -r)) (k : 𝕜) := by
    filter_upwards [hB, hfac] with v hv h
    exact K.int_defined _ k (right_ne_zero_of_mul (h ▸ K.ne_zero _ _ hv))
  obtain ⟨he, hne, -, hval⟩ := K.scaled L hX.self_of_nhds hR.self_of_nhds hc
  refine ⟨⟨(hX.and hR).mono fun v h => (K.scaled L h.1 h.2 hc).2.2.1, ⟨⟨hD0, hD1⟩, hD2⟩, hI⟩,
    fun Φ hΦ => ⟨⟨he, Or.inl hne⟩, ?_⟩⟩
  simp only [K.pow_neg_one]
  convert hΦ.const_mul ((P.pow e (k * r))⁻¹) using 1
  rw [hval, hfac.self_of_nhds, K.pow_int, K.pow_int, mul_zpow]
  generalize P.pow e (k * r) = E at hne ⊢
  field_simp

theorem r1111c13_holdsF_real : r1111c13.HoldsF .real :=
  r1111c13_holdsF Interp.real PowerExt.real PowerCalc.real PowerLaws.real

theorem r1111c13_holdsF_complex : r1111c13.HoldsF .complex :=
  r1111c13_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerLaws.complex

/-! ## Counterexamples

At `x = 0` the integrand is the constant or linear function of the witness, but the result
divides by a power of `x`. -/

/-- With one residual integral, a result undefined at `0` refutes the rule. -/
private theorem undefinedAtZero (I : Interp 𝕜) (F G H : Expr) (cs : List Cond)
    (env : String → 𝕜) (hc : ∀ c ∈ cs, c.Holds I env)
    (src : ∀ z, Defined I (Function.update env "x" z) F)
    (bad : ∀ Φ, ¬ Defined I (recEnv env ["I1"] Φ "x" 0) G) :
    ¬ AntiderivRecHolds I "x" cs F G [("I1", H)] := by
  let k := eval I (Function.update env "x" 0) H
  apply not_antiderivRecHolds_result (ints := [("I1", H)]) env 0 hc
    (Eventually.of_forall src) (fun _ z => k * z) _ (bad _)
  intro i hi
  simp only [List.mem_singleton] at hi
  subst i
  simpa [k] using (hasDerivAt_id' (0:𝕜)).const_mul k

/-- The value `1` at the listed metavariables and `0` at the others. -/
private def ones (names : List String) : String → 𝕜 := fun s => if s ∈ names then 1 else 0

private theorem r1111c29_singular (I : Interp 𝕜) :
    ¬ AntiderivRecHolds I "x" r1111c29.conditions r1111c29.body r1111c29.result
      r1111c29.integrals := by
  have i0 : I.toInt? (0:𝕜) = some 0 := (I.toInt?_eq _ _).2 (by simp)
  have i1 : I.toInt? (1:𝕜) = some 1 := (I.toInt?_eq _ _).2 (by simp)
  have im : I.toInt? (-1:𝕜) = some (-1) := (I.toInt?_eq _ _).2 (by simp)
  apply undefinedAtZero I _ _ _ _ (ones ["n", "p", "a"])
  · simp [r1111c29]
  · intro z
    simp [r1111c29, Defined, eval, ones, i0, i1]
  · intro Φ
    simp [r1111c29, Defined, eval, recEnv, ones, i1, im]

theorem r1111c29_counterexample_real : ¬ r1111c29.Holds .real :=
  r1111c29_singular Interp.real

theorem r1111c29_counterexample_complex : ¬ r1111c29.Holds .complex :=
  r1111c29_singular Interp.complex

private theorem r1111c35_singular (I : Interp 𝕜) :
    ¬ AntiderivRecHolds I "x" r1111c35.conditions r1111c35.body r1111c35.result
      r1111c35.integrals := by
  have i0 : I.toInt? (0:𝕜) = some 0 := (I.toInt?_eq _ _).2 (by simp)
  have i1 : I.toInt? (1:𝕜) = some 1 := (I.toInt?_eq _ _).2 (by simp)
  have im : I.toInt? (-1:𝕜) = some (-1) := (I.toInt?_eq _ _).2 (by simp)
  apply undefinedAtZero I _ _ _ _ (ones ["u", "a", "b", "i", "p", "c"])
  · simp [r1111c35]
  · intro z
    simp [r1111c35, Defined, eval, ones, i0, i1]
  · intro Φ
    simp [r1111c35, Defined, eval, recEnv, ones, i0, i1, im]

theorem r1111c35_counterexample_real : ¬ r1111c35.Holds .real :=
  r1111c35_singular Interp.real

theorem r1111c35_counterexample_complex : ¬ r1111c35.Holds .complex :=
  r1111c35_singular Interp.complex

private theorem r1111c38_singular (I : Interp 𝕜) :
    ¬ AntiderivRecHolds I "x" r1111c38.conditions r1111c38.body r1111c38.result
      r1111c38.integrals := by
  have i0 : I.toInt? (0:𝕜) = some 0 := (I.toInt?_eq _ _).2 (by simp)
  have i1 : I.toInt? (1:𝕜) = some 1 := (I.toInt?_eq _ _).2 (by simp)
  have im : I.toInt? (-1:𝕜) = some (-1) := (I.toInt?_eq _ _).2 (by simp)
  apply undefinedAtZero I _ _ _ _ (ones ["u", "a", "m", "p", "b", "c"])
  · simp [r1111c38]
  · intro z
    simp [r1111c38, Defined, eval, ones, i0, i1]
  · intro Φ
    simp [r1111c38, Defined, eval, recEnv, ones, i0, i1, im]

theorem r1111c38_counterexample_real : ¬ r1111c38.Holds .real :=
  r1111c38_singular Interp.real

theorem r1111c38_counterexample_complex : ¬ r1111c38.Holds .complex :=
  r1111c38_singular Interp.complex

/-! ## Rule #14 with a nonzero constant term -/

/-- Rubi 4.17.3.0 1.1.1.1 #14 with `a ≠ 0`. -/
def r1111c14NonzeroConst : CRule :=
  { r1111c14Nondeg with
    id := "integration.release4173_1_1_1_1_r14_nonzero_constant"
    conditions := r1111c14Nondeg.conditions ++ [.ne (.var "a") (.int 0)] }

theorem r1111c14NonzeroConst_real : r1111c14NonzeroConst.Holds .real := fun env hcs =>
  OSR.Lp49AlgebraProofs.r1111c14Nondeg_real env fun c hc => hcs c (List.mem_append_left _ hc)

theorem r1111c14NonzeroConst_complex : r1111c14NonzeroConst.Holds .complex := fun env hcs =>
  OSR.Lp49AlgebraProofs.r1111c14Nondeg_complex env fun c hc => hcs c (List.mem_append_left _ hc)

/-- Cancelling `a + b y` between opposite integer powers, where `c + d y²` is a multiple of
`a² - b² y²`. -/
private theorem cancelConjugate {a b c d y : 𝕜} (k : ℤ) (ha : a ≠ 0)
    (h : b ^ 2 * c + a ^ 2 * d = 0) (hA : a + b * y ≠ 0) (hC : c + d * y ^ 2 ≠ 0) :
    c ≠ 0 ∧ a + -(b * y) ≠ 0 ∧
      (a + b * y) ^ (-k) * (c + d * y ^ 2) ^ k =
        c ^ k * ((a ^ (2 * k))⁻¹) * (a + -(b * y)) ^ k := by
  have e : c + d * y ^ 2 = c * (a ^ 2)⁻¹ * (a + -(b * y)) * (a + b * y) := by
    field_simp
    linear_combination y ^ 2 * h
  have hc : c ≠ 0 := by rintro rfl; exact hC (by rw [e]; simp)
  have hB : a + -(b * y) ≠ 0 := fun h0 => hC (by rw [e, h0]; simp)
  refine ⟨hc, hB, ?_⟩
  rw [e, mul_zpow, mul_zpow, mul_zpow, zpow_neg, inv_zpow, zpow_mul, zpow_ofNat]
  have := zpow_ne_zero k hA
  field_simp

private theorem r1111c14NonzeroConst_holdsF (I : Interp 𝕜) (P : PowerExt I)
    (K : PowerCalc I P) (L : PowerLaws I P) :
    AntiderivRecHoldsF I P "x" r1111c14NonzeroConst.conditions r1111c14NonzeroConst.body
      r1111c14NonzeroConst.result r1111c14NonzeroConst.integrals := by
  intro env hcs t hF
  obtain ⟨-, k, hk⟩ := hcs (.int (.var "m"))
    (by simp [r1111c14NonzeroConst, r1111c14Nondeg, r1111c14])
  replace hk := (I.toInt?_eq _ _).1 hk
  simp [r1111c14NonzeroConst, r1111c14Nondeg, r1111c14, CondF, DefinedF, evalF] at hcs hk
  simp [r1111c14NonzeroConst, r1111c14Nondeg, r1111c14, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "mm" = mm,
    env "n" = n, env "n2" = n2, env "p" = p, env "u" = u, env "v" = w at *
  subst hk
  obtain ⟨rfl, hq, -, -, hmm, -, ha⟩ := hcs
  obtain rfl : mm = ((-k : ℤ) : 𝕜) := by push_cast; linear_combination hmm
  simp only [K.pow_two] at hq
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, hE⟩ := hF
  have key : ∀ᶠ x in 𝓝 t, c ≠ 0 ∧ a + -(b * P.pow x n) ≠ 0 ∧
      P.pow (a + b * P.pow x n) ((-k : ℤ) : 𝕜) * P.pow (c + d * P.pow x (2 * n)) k =
        P.pow c k * (P.pow a (2 * k))⁻¹ * P.pow (a + -(b * P.pow x n)) k := by
    filter_upwards [hN, hA, hC] with x h1 h2 h3
    have hsq : P.pow x (2 * n) = P.pow x n ^ 2 := by
      have := L.pow_mul_int x n 2 h1
      rw [mul_comm]; exact_mod_cast this
    have h2' := K.ne_zero _ _ h2
    have h3' := K.ne_zero _ _ h3
    rw [hsq] at h3' ⊢
    rw [K.pow_int, K.pow_int, K.pow_int, K.pow_int,
      show (2 * (k : 𝕜)) = ((2 * k : ℤ) : 𝕜) by push_cast; ring, K.pow_int]
    exact cancelConjugate k ha hq h2' h3'
  have h2k : P.powDefined a (2 * (k : 𝕜)) := by
    have := K.int_defined a (2 * k) ha
    rwa [Int.cast_mul, Int.cast_ofNat] at this
  have hc := key.self_of_nhds.1
  simp only [K.pow_neg_one]
  have hres : ∀ᶠ x in 𝓝 t, w * P.pow c k * (P.pow a (2 * k))⁻¹ *
      P.pow (a + -(b * P.pow x n)) k =
        w * P.pow (a + b * P.pow x n) ((-k : ℤ) : 𝕜) * P.pow (c + d * P.pow x (2 * n)) k :=
    key.mono fun x h => by linear_combination (-w) * h.2.2
  refine ⟨⟨⟨⟨K.int_defined c k hc, h2k, Or.inl (L.pow_ne _ _ h2k)⟩, hN,
    key.mono fun x h => K.int_defined _ k h.2.1⟩, ?_⟩, fun Φ hΦ => ?_⟩
  · filter_upwards [hE, hres] with x h h'
    rwa [h']
  · rwa [hres.self_of_nhds] at hΦ

theorem r1111c14NonzeroConst_holdsF_real : r1111c14NonzeroConst.HoldsF .real :=
  r1111c14NonzeroConst_holdsF Interp.real PowerExt.real PowerCalc.real PowerLaws.real

theorem r1111c14NonzeroConst_holdsF_complex : r1111c14NonzeroConst.HoldsF .complex :=
  r1111c14NonzeroConst_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    PowerLaws.complex

/-- Catalogue entries of the variants. -/
def entries : List CEntry := [
  { rule := r1111c14NonzeroConst, ruleDecl := ``r1111c14NonzeroConst,
    proofs := [(.real, ``r1111c14NonzeroConst_real), (.complex, ``r1111c14NonzeroConst_complex)],
    findings := [
      "strengthened: the condition a ≠ 0 (relation1#neq) is appended to the conditions of integration.release4173_1_1_1_1_r14_nondegenerate, which remains in the catalogue and also allows a = 0 with m = 0. This excluded case is the one in which the residual's a^(2 m) is not defined under fractional_powers/1, so this variant is also proved for non-integer exponents (extension fractional_powers/1).",
      "independence: the rule declares u, v, m, mm and n2 independent of x, as its parent does; the source explicitly requires a, b, c, d, n, p free of x."] }]

theorem entries_wellFormed : ∀ e ∈ entries,
    (if e.rule.shape == .antiderivRec || e.rule.shape == .antiderivSubst then e.rule.recOk else e.rule.wellFormed) = true := by
  intro e he
  simp only [entries, List.mem_cons, List.mem_nil_iff, or_false] at he
  subst he
  decide

end OSR.Rubi.Section1_1_1_1
