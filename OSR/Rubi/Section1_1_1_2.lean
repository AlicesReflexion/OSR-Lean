module

public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationRec13
public import OSR.IntegrationRec38
public import OSR.SymDeriv
public import OSR.Handoff.Lp40Algebra
public import OSR.Handoff.Lp43Algebra

@[expose] public section

/-! # RUBI §1.1.1.2: (a+b x)^m (c+d x)^n

Proofs under `fractional_powers/1` of rules whose v1 proofs cover integer exponents only, and of
#31, which v1 leaves unproved over `ℂ`. Release numbers unless stated. -/

namespace OSR.Rubi.Section1_1_1_2

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

attribute [local simp] IntegrationRec13.rubi1112r1

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

private theorem real_root (u : ℝ) (hu : Interp.real.rootDefined u 2)
    (h0 : Interp.real.root u 2 ≠ 0) : Interp.real.root u 2 ^ 2 = u ∧
    HasDerivAt (fun w => Interp.real.root w 2) (1 / (2 * Interp.real.root u 2)) u := by
  simp only [Interp.real] at hu h0 ⊢
  exact ⟨Real.sq_sqrt hu.2, Real.hasDerivAt_sqrt fun h => h0 (by simp [h])⟩

private theorem complex_root (u : ℂ) (hu : Interp.complex.rootDefined u 2)
    (h0 : Interp.complex.root u 2 ≠ 0) : Interp.complex.root u 2 ^ 2 = u ∧
    HasDerivAt (fun w => Interp.complex.root w 2) (1 / (2 * Interp.complex.root u 2)) u := by
  simp only [Interp.complex] at hu h0 ⊢
  have hs : u ∈ Complex.slitPlane := hu.2.resolve_right fun h => h0 (by simp [h, FnC.sqrt])
  exact ⟨Complex.cpow_ofNat_inv_pow _ 2,
    (SymDeriv.FnC.hasStrictDerivAt_sqrt_comp (hasStrictDerivAt_id u) hs).hasDerivAt⟩

private theorem real_near (u : ℝ) (hu : Interp.real.rootDefined u 2)
  (h0 : Interp.real.root u 2 ≠ 0) :
    ∀ᶠ w in 𝓝 u, Interp.real.rootDefined w 2 ∧ Interp.real.root w 2 ≠ 0 := by
  simp only [Interp.real] at hu h0 ⊢
  have hp : 0 < u := lt_of_le_of_ne hu.2 fun h => h0 (by simp [← h])
  filter_upwards [lt_mem_nhds hp] with w hw
  exact ⟨⟨hu.1, hw.le⟩, (Real.sqrt_pos.2 hw).ne'⟩

private theorem complex_near (u : ℂ) (hu : Interp.complex.rootDefined u 2)
    (h0 : Interp.complex.root u 2 ≠ 0) :
    ∀ᶠ w in 𝓝 u, Interp.complex.rootDefined w 2 ∧ Interp.complex.root w 2 ≠ 0 := by
  simp only [Interp.complex] at hu h0 ⊢
  have hs : u ∈ Complex.slitPlane := hu.2.resolve_right fun h => h0 (by simp [h, FnC.sqrt])
  filter_upwards [Complex.isOpen_slitPlane.mem_nhds hs] with w hw
  exact ⟨⟨hu.1, Or.inl hw⟩, SymDeriv.FnC.sqrt_ne_zero hw⟩

private theorem real_product (e1 e2 f1 f2 y r : ℝ)
    (h1 : (∃ k, Interp.real.toInt? r = some k) ∨ Interp.real.lt 0 e1)
    (h2 : (∃ k, Interp.real.toInt? r = some k) ∨ Interp.real.lt 0 e2) (_ : e2 * f1 + e1 * f2 = 0)
    (d1 : PowerExt.real.powDefined (e1 + f1 * y) r) (d2 : PowerExt.real.powDefined (e2 + f2 * y) r)
      :
    PowerExt.real.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
      PowerExt.real.pow ((e1 + f1 * y) * (e2 + f2 * y)) r =
        PowerExt.real.pow (e1 + f1 * y) r * PowerExt.real.pow (e2 + f2 * y) r := by
  have n1 := PowerCalc.real.ne_zero _ _ d1
  have n2 := PowerCalc.real.ne_zero _ _ d2
  by_cases hr : ∃ k : ℤ, r = k
  · obtain ⟨k, rfl⟩ := hr
    simp only [PowerCalc.real.pow_int, mul_zpow, and_true]
    exact PowerCalc.real.int_defined _ k (mul_ne_zero n1 n2)
  · have p1 := d1.resolve_right fun h => hr h.2
    have p2 := d2.resolve_right fun h => hr h.2
    exact ⟨Or.inl (mul_pos p1 p2), Real.mul_rpow p1.le p2.le⟩

private theorem complex_product (e1 e2 f1 f2 y r : ℂ)
    (h1 : (∃ k, Interp.complex.toInt? r = some k) ∨ Interp.complex.lt 0 e1)
    (h2 : (∃ k, Interp.complex.toInt? r = some k) ∨ Interp.complex.lt 0 e2)
    (h : e2 * f1 + e1 * f2 = 0)
    (d1 : PowerExt.complex.powDefined (e1 + f1 * y) r)
    (d2 : PowerExt.complex.powDefined (e2 + f2 * y) r) :
    PowerExt.complex.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
      PowerExt.complex.pow ((e1 + f1 * y) * (e2 + f2 * y)) r =
        PowerExt.complex.pow (e1 + f1 * y) r * PowerExt.complex.pow (e2 + f2 * y) r := by
  have n1 := PowerCalc.complex.ne_zero _ _ d1
  have n2 := PowerCalc.complex.ne_zero _ _ d2
  by_cases hr : ∃ k : ℤ, r = k
  · obtain ⟨k, rfl⟩ := hr
    simp only [PowerCalc.complex.pow_int, mul_zpow, and_true]
    exact PowerCalc.complex.int_defined _ k (mul_ne_zero n1 n2)
  have nr : ¬∃ k, Interp.complex.toInt? r = some k := fun ⟨k, hk⟩ =>
    hr ⟨k, (Interp.complex.toInt?_eq _ _).1 hk⟩
  have p1 := d1.resolve_right fun h => hr h.2
  have p2 := d2.resolve_right fun h => hr h.2
  obtain ⟨-, i1, q1⟩ := h1.resolve_left nr
  obtain ⟨-, i2, q2⟩ := h2.resolve_left nr
  simp only [Complex.zero_re] at q1 q2
  generalize hz : e1 + f1 * y = z at *
  generalize hw : e2 + f2 * y = w at *
  -- A positive combination of the two factors is a positive real, so their arguments have
  -- opposite signs and add up without wrapping around.
  have hs : e2 * z + e1 * w = 2 * e1 * e2 := by rw [← hz, ← hw]; linear_combination y * h
  have him : e2.re * z.im + e1.re * w.im = 0 := by
    simpa [i1, i2] using congrArg Complex.im hs
  have a1 := Complex.mem_slitPlane_iff_arg.1 p1
  have a2 := Complex.mem_slitPlane_iff_arg.1 p2
  have hsum : z.arg + w.arg ∈ Set.Ioo (-Real.pi) Real.pi := by
    have b1 := Complex.neg_pi_lt_arg z
    have b2 := Complex.neg_pi_lt_arg w
    have c1 := lt_of_le_of_ne (Complex.arg_le_pi z) a1.1
    have c2 := lt_of_le_of_ne (Complex.arg_le_pi w) a2.1
    rcases le_or_gt 0 z.im with hzi | hzi
    · have hwi : w.im ≤ 0 := by nlinarith [mul_nonneg q2.le hzi]
      have := Complex.arg_nonneg_iff.2 hzi
      rcases hwi.lt_or_eq with hwi | hwi
      · have := Complex.arg_neg_iff.2 hwi
        constructor <;> linarith
      · have hw0 : w.arg = 0 := by
          rw [Complex.arg_eq_zero_iff]
          exact ⟨((Complex.mem_slitPlane_iff.1 p2).resolve_right (by simp [hwi])).le, hwi⟩
        constructor <;> linarith
    · have hwi : 0 ≤ w.im := by nlinarith [mul_neg_of_pos_of_neg q2 hzi]
      have := Complex.arg_neg_iff.2 hzi
      have := Complex.arg_nonneg_iff.2 hwi
      constructor <;> linarith
  have hmem : z.arg + w.arg ∈ Set.Ioc (-Real.pi) Real.pi := ⟨hsum.1, hsum.2.le⟩
  refine ⟨Or.inl (Complex.mem_slitPlane_iff_arg.2 ⟨?_, mul_ne_zero n1 n2⟩), ?_⟩
  · rw [Complex.arg_mul n1 n2 hmem]
    exact hsum.2.ne
  · simp only [PowerExt.complex]
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero n1 n2), Complex.cpow_def_of_ne_zero n1,
      Complex.cpow_def_of_ne_zero n2, Complex.log_mul n1 n2 hmem, ← Complex.exp_add]
    ring_nf

omit [CharZero 𝕜] in
/-- 4.16.1 #1: the integral has one term when `a d = b c (m + 2)`. -/
private theorem rubi1112r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" IntegrationRec38.rubi1112r1Nondeg.conditions
      IntegrationRec38.rubi1112r1Nondeg.body
      IntegrationRec38.rubi1112r1Nondeg.result := by
  intro env hcs t hF
  simp [IntegrationRec38.rubi1112r1Nondeg, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hrel, hb, hm⟩ := hcs
  have hA0 := K.ne_zero _ _ hF.self_of_nhds
  refine ⟨⟨hF.mono fun x h => K.defined_add_one h, Or.inl ⟨hb, hm⟩⟩, ?_⟩
  refine ((((hasDerivAt_id' t).const_mul d).mul (K.hasDerivAt_affine
    (K.defined_add_one hF.self_of_nhds))).mul_const _).congr_deriv ?_
  have hc : c = a * d * (b * (m + 2))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ (mul_ne_zero hb hm)]
    linear_combination -hrel
  rw [K.pow_add_one m hA0, hc]
  field_simp
  ring

theorem rubi1112r1Nondeg_holdsF_real : IntegrationRec38.rubi1112r1Nondeg.HoldsF .real :=
  rubi1112r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi1112r1Nondeg_holdsF_complex : IntegrationRec38.rubi1112r1Nondeg.HoldsF .complex :=
  rubi1112r1Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #5: `(a + b x)^m (c + d x)^m = (a c + b d x^2)^m` when `b c + a d = 0`. -/
private theorem r1112c5_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r) :
    AntiderivRecHoldsF I P "x" Lp40Algebra.r1112c5.conditions Lp40Algebra.r1112c5.body
      Lp40Algebra.r1112c5.result Lp40Algebra.r1112c5.integrals := by
  intro env hcs t hF
  simp [Lp40Algebra.r1112c5, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_two] at *
  obtain ⟨hrel, h1, h2⟩ := hcs
  obtain ⟨hA, hC⟩ := hF
  have hs (x : 𝕜) : a * c + b * d * x ^ 2 = (a + b * x) * (c + d * x) := by
    linear_combination -x * hrel
  have hp (x : 𝕜) := product a c b d x m h1 h2 (by linear_combination hrel)
  simp only [hs]
  refine ⟨(hA.and hC).mono fun x h => (hp x h.1 h.2).1, fun Φ h3 => ?_⟩
  rwa [(hp t hA.self_of_nhds hC.self_of_nhds).2] at h3

theorem r1112c5_holdsF_real : Lp40Algebra.r1112c5.HoldsF .real :=
  r1112c5_holdsF Interp.real PowerExt.real PowerCalc.real real_product

theorem r1112c5_holdsF_complex : Lp40Algebra.r1112c5.HoldsF .complex :=
  r1112c5_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_product

/-- #31: the substitution `u = sqrt (b x)`. -/
private theorem r1112c31_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 →
      I.root u 2 ^ 2 = u ∧ HasDerivAt (fun w => I.root w 2) (1 / (2 * I.root u 2)) u)
    (near : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 →
      ∀ᶠ w in 𝓝 u, I.rootDefined w 2 ∧ I.root w 2 ≠ 0) :
    AntiderivSubstHoldsF I P "x" Lp43Algebra.r1112c31.conditions Lp43Algebra.r1112c31.body
      Lp43Algebra.r1112c31.result Lp43Algebra.r1112c31.integrals Lp43Algebra.r1112c31.substs := by
  intro env _ t hF
  simp [Lp43Algebra.r1112c31, DefinedF, evalF, substEnvF, substAtF] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hR, hC⟩, hD⟩ := hF
  obtain ⟨hR0, hC0⟩ : I.root (b * t) 2 ≠ 0 ∧ I.root (c + d * t) 2 ≠ 0 :=
    hD.self_of_nhds.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨hr2, dr⟩ := root _ hR.self_of_nhds hR0
  have hb : b ≠ 0 := fun h => pow_ne_zero 2 hR0 (by rw [hr2, h, zero_mul])
  have h4 : c + d * I.root (b * t) 2 ^ 2 * b⁻¹ = c + d * t := by
    rw [hr2]
    field_simp
  have hc : ContinuousAt (fun u : 𝕜 => c + d * u ^ 2 * b⁻¹) (I.root (b * t) 2) := by fun_prop
  have hn := hc.eventually (h4.symm ▸ near _ hC.self_of_nhds hC0)
  refine ⟨⟨hR, ⟨Or.inl hb, hn.mono fun u h => h.1⟩, hn.mono fun u h => Or.inl h.2⟩,
    fun Φ hΦ => ⟨Or.inl hb, ?_⟩⟩
  have di : HasDerivAt (fun v => b * v) b t := by simpa using (hasDerivAt_id' t).const_mul b
  convert (hΦ.comp t (dr.comp t di)).const_mul (2 * b⁻¹) using 1
  · rfl
  rw [h4]
  field_simp

theorem r1112c31_holdsF_real : Lp43Algebra.r1112c31.HoldsF .real :=
  r1112c31_holdsF Interp.real PowerExt.real PowerCalc.real
    real_root real_near

theorem r1112c31_holdsF_complex : Lp43Algebra.r1112c31.HoldsF .complex :=
  r1112c31_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    complex_root complex_near

end OSR.Rubi.Section1_1_1_2
