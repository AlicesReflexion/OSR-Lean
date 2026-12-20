module

public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.EvenBinomial
public import OSR.Handoff.Lp43Algebra
public import OSR.Handoff.Lp45Algebra
public import OSR.Handoff.Lp46Algebra
public import OSR.Handoff.Lp51Algebra
public import OSR.Handoff.Lp52Algebra
public import OSR.Handoff.Lp55QuadraticRules

@[expose] public section

/-! # RUBI 4.17.3.0 §1.1.2.8: `(e x)^m (c + d x)^n (a + b x^2)^p`

Proofs under `fractional_powers/1` of rules whose v1 proofs cover integer exponents only, and
counterexamples to #43 and #48. -/

namespace OSR.Rubi.Section1_1_2_8

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

attribute [local simp] AffineTransfer.increment LinearParts.affine EvenBinomial.evenPower
  EvenBinomial.weight EvenBinomial.coeff Lp51Algebra.r1128c52 Lp51Algebra.r1128c72
  Lp46Algebra.r1128c94 Lp45Algebra.r1128c106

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

/-- A square root of `e x` that is defined near `t` is taken at `e t ≠ 0`. -/
private theorem real_inner (e t : ℝ) (he : e ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, Interp.real.rootDefined (e * v) 2) : e * t ≠ 0 := by
  intro h0
  obtain rfl := (mul_eq_zero.1 h0).resolve_left he
  have ht : Tendsto (fun s : ℝ => -s / e) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun s : ℝ => -s / e := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs, hp⟩ := ((ht.eventually h).and self_mem_nhdsWithin).exists
  rw [mul_div_cancel₀ _ he] at hs
  simp only [Interp.real] at hs
  linarith [hs.2, Set.mem_Ioi.1 hp]

private theorem complex_inner (e t : ℂ) (he : e ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, Interp.complex.rootDefined (e * v) 2) : e * t ≠ 0 := by
  intro h0
  obtain rfl := (mul_eq_zero.1 h0).resolve_left he
  have ht : Tendsto (fun s : ℝ => -(s : ℂ) / e) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun s : ℝ => -(s : ℂ) / e := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs, hp⟩ := ((ht.eventually h).and self_mem_nhdsWithin).exists
  have hp := Set.mem_Ioi.1 hp
  rw [mul_div_cancel₀ _ he] at hs
  simp only [Interp.complex] at hs
  rcases hs.2 with hs | hs
  · rw [Complex.mem_slitPlane_iff] at hs
    simp at hs
    linarith
  · simp at hs
    exact hp.ne' hs

/-- If `a z (2 c - z) / c^2` has a power, so have the factors `z` and `a (2 c - z) / c^2`. -/
private theorem real_factors (a c z p : ℝ) (ha : Interp.real.lt 0 a) (hc : Interp.real.lt 0 c)
    (h : PowerExt.real.powDefined (z * (a * (c ^ 2)⁻¹ * (2 * c - z))) p) :
    Interp.real.lt 0 (a * c⁻¹) ∧ PowerExt.real.powDefined z p ∧
      PowerExt.real.powDefined (a * (c ^ 2)⁻¹ * (2 * c - z)) p := by
  simp only [Interp.real] at ha hc ⊢
  refine ⟨by positivity, ?_⟩
  have hr : 0 < a * (c ^ 2)⁻¹ := by positivity
  rcases h with h | ⟨h0, k, hk⟩
  · have hz : 0 < z := by
      by_contra hz
      push Not at hz
      have : 0 ≤ a * (c ^ 2)⁻¹ * (2 * c - z) := mul_nonneg hr.le (by linarith)
      linarith [mul_nonpos_of_nonpos_of_nonneg hz this]
    exact ⟨Or.inl hz, Or.inl (pos_of_mul_pos_right h hz.le)⟩
  · exact ⟨Or.inr ⟨left_ne_zero_of_mul h0, k, hk⟩, Or.inr ⟨right_ne_zero_of_mul h0, k, hk⟩⟩

private theorem complex_factors (a c z p : ℂ) (ha : Interp.complex.lt 0 a)
    (hc : Interp.complex.lt 0 c)
    (h : PowerExt.complex.powDefined (z * (a * (c ^ 2)⁻¹ * (2 * c - z))) p) :
    Interp.complex.lt 0 (a * c⁻¹) ∧ PowerExt.complex.powDefined z p ∧
      PowerExt.complex.powDefined (a * (c ^ 2)⁻¹ * (2 * c - z)) p := by
  obtain ⟨a, ha', rfl⟩ : ∃ r : ℝ, 0 < r ∧ a = r := ⟨a.re, ha.2.2, Complex.ext rfl ha.2.1⟩
  obtain ⟨c, hc', rfl⟩ : ∃ r : ℝ, 0 < r ∧ c = r := ⟨c.re, hc.2.2, Complex.ext rfl hc.2.1⟩
  have hr : 0 < a * (c ^ 2)⁻¹ := by positivity
  have e1 : (a : ℂ) * ((c : ℂ) ^ 2)⁻¹ = ((a * (c ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; ring
  have e2 : (a : ℂ) * (c : ℂ)⁻¹ = ((a * c⁻¹ : ℝ) : ℂ) := by push_cast; ring
  rw [e1] at h ⊢
  rw [e2]
  generalize a * (c ^ 2)⁻¹ = r at *
  refine ⟨⟨rfl, rfl, Complex.zero_re ▸ mul_pos ha' (inv_pos.2 hc')⟩, ?_⟩
  rcases h with h | ⟨h0, k, hk⟩
  · have hw {w z : ℂ} (hs : z + w = 2 * c) (h : z * (r * w) ∈ Complex.slitPlane) :
        z ∈ Complex.slitPlane := by
      by_contra hz
      simp only [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hz
      have h1 := congrArg Complex.re hs
      have h2 := congrArg Complex.im hs
      simp [hz.2] at h1 h2
      rw [Complex.mem_slitPlane_iff] at h
      simp [hz.2, h2] at h
      have : 0 ≤ r * w.re := mul_nonneg hr.le (by linarith [hz.1])
      nlinarith [mul_nonneg (neg_nonneg.2 hz.1) this]
    have h1 := hw (w := 2 * c - z) (z := z) (by ring) h
    have h2 := hw (w := z) (z := 2 * c - z) (by ring) (by convert h using 1; ring)
    refine ⟨Or.inl h1, Or.inl ?_⟩
    rw [Complex.mem_slitPlane_iff] at h2 ⊢
    simpa [hr, hr.ne'] using h2
  · exact ⟨Or.inr ⟨left_ne_zero_of_mul h0, k, hk⟩, Or.inr ⟨right_ne_zero_of_mul h0, k, hk⟩⟩

private theorem real_square (u : ℝ) (hu : Interp.real.rootDefined u 2) :
    Interp.real.root u 2 ^ 2 = u := Real.sq_sqrt hu.2

private theorem complex_square (u : ℂ) (_ : Interp.complex.rootDefined u 2) :
    Interp.complex.root u 2 ^ 2 = u := Complex.cpow_ofNat_inv_pow _ 2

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

private theorem real_combine (u m n : ℝ) (k : ℤ) (hm : PowerExt.real.powDefined u m)
    (hn : PowerExt.real.powDefined u n) : PowerExt.real.powDefined u (m + n * k) ∧
    PowerExt.real.pow u (m + n * k) = PowerExt.real.pow u m * PowerExt.real.pow u n ^ k := by
  by_cases hu : 0 < u
  · exact ⟨Or.inl hu, (Real.rpow_add hu _ _).trans (by rw [Real.rpow_mul_intCast hu.le]; rfl)⟩
  obtain ⟨h0, i, rfl⟩ := hm.resolve_left hu
  obtain ⟨-, j, rfl⟩ := hn.resolve_left hu
  refine ⟨Or.inr ⟨h0, i + j * k, by push_cast; rfl⟩, ?_⟩
  rw [← Int.cast_mul, ← Int.cast_add]
  simp only [PowerCalc.real.pow_int]
  rw [zpow_add₀ h0, zpow_mul]

private theorem complex_combine (u m n : ℂ) (k : ℤ) (hm : PowerExt.complex.powDefined u m)
    (hn : PowerExt.complex.powDefined u n) : PowerExt.complex.powDefined u (m + n * k) ∧
    PowerExt.complex.pow u (m + n * k) =
      PowerExt.complex.pow u m * PowerExt.complex.pow u n ^ k := by
  refine ⟨?_, (Complex.cpow_add _ _ (PowerCalc.complex.ne_zero _ _ hm)).trans
    (by rw [mul_comm n, Complex.cpow_int_mul]; rfl)⟩
  by_cases hu : u ∈ Complex.slitPlane
  · exact Or.inl hu
  obtain ⟨h0, i, rfl⟩ := hm.resolve_left hu
  obtain ⟨-, j, rfl⟩ := hn.resolve_left hu
  exact Or.inr ⟨h0, i + j * k, by push_cast; rfl⟩

/-- Release #21: lowering the exponents of `x` and of `a + b x^2`. -/
private theorem pole_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (irrefl : ¬I.lt 0 0) :
    AntiderivRecHoldsF I P "x" Lp55Quadratic.pole.conditions Lp55Quadratic.pole.body
      Lp55Quadratic.pole.result Lp55Quadratic.pole.integrals := by
  intro env hcs t hF
  simp [Lp55Quadratic.pole, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hp, -⟩ := hcs
  have hp0 : p ≠ 0 := fun h => irrefl (h ▸ hp)
  obtain ⟨hA, hX⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hz : ∀ᶠ x in 𝓝 t, x ≠ 0 := hX.mono fun x h h0 => K.ne_of_closed_neg_one h (by simp [h0])
  have ht := hz.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_neg_one hx
  refine ⟨⟨hAi, hz.mono fun x h => Or.inl h⟩,
    fun Φ h1 => ⟨⟨hA, hz.mono fun x h => Or.inl ⟨hp0, h⟩⟩, ?_⟩⟩
  have dA : HasDerivAt (fun v => a + b * v ^ 2) (b * (2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul b).const_add a
  have dL : HasDerivAt (fun v => d * v + -(2 * c * p)) d t := by
    simpa using ((hasDerivAt_id' t).const_mul d).add_const (-(2 * c * p))
  have h := (((dL.mul (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hA.self_of_nhds dA)).mul
    (hasDerivAt_inv ht)).const_mul (2 * p)⁻¹).add h1
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply, mul_inv]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one p hA0]
  generalize P.pow (a + b * t ^ 2) p = U
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  field_simp
  rw [← hzA]
  ring

theorem pole_holdsF_real : Lp55Quadratic.pole.HoldsF .real :=
  pole_holdsF Interp.real PowerExt.real PowerCalc.real
    (by simp [Interp.real])

theorem pole_holdsF_complex : Lp55Quadratic.pole.HoldsF .complex :=
  pole_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    (by simp [Interp.complex])

omit [CharZero 𝕜] in
/-- Release #23: the numerator `c + d x` is distributed next to a square root. -/
private theorem r1128c23_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Lp43Algebra.r1128c23.conditions Lp43Algebra.r1128c23.body
      Lp43Algebra.r1128c23.result Lp43Algebra.r1128c23.integrals := by
  intro env _ t hF
  simp [Lp43Algebra.r1128c23, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hR, hD⟩ := hF
  have hz : ∀ᶠ x in 𝓝 t, x ≠ 0 ∧ I.root (a + b * x ^ 2) 2 ≠ 0 :=
    hD.mono fun x h => h.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨ht, hR0⟩ := hz.self_of_nhds
  refine ⟨⟨⟨hR, hD⟩, hR, hz.mono fun x h => Or.inl h.2⟩, fun Φ h1 h2 => ?_⟩
  convert (h1.const_mul c).add (h2.const_mul d) using 1
  field_simp

theorem r1128c23_holdsF_real : Lp43Algebra.r1128c23.HoldsF .real :=
  r1128c23_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1128c23_holdsF_complex : Lp43Algebra.r1128c23.HoldsF .complex :=
  r1128c23_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- Release #39: the substitution `u = sqrt (e x)`. -/
private theorem r1128c39_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 →
      I.root u 2 ^ 2 = u ∧ HasDerivAt (fun w => I.root w 2) (1 / (2 * I.root u 2)) u) :
    AntiderivSubstHoldsF I P "x" Lp43Algebra.r1128c39.conditions Lp43Algebra.r1128c39.body
      Lp43Algebra.r1128c39.result Lp43Algebra.r1128c39.integrals Lp43Algebra.r1128c39.substs := by
  intro env _ t hF
  simp [Lp43Algebra.r1128c39, DefinedF, evalF, substEnvF, substAtF] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hR, hD⟩ := hF
  obtain ⟨hR0, hA0⟩ : I.root (e * t) 2 ≠ 0 ∧ a + b * t ^ 2 ≠ 0 :=
    hD.self_of_nhds.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨hr2, dr⟩ := root _ hR.self_of_nhds hR0
  have he : e ≠ 0 := fun h => pow_ne_zero 2 hR0 (by rw [hr2, h, zero_mul])
  have h4 : a * e ^ 2 + b * I.root (e * t) 2 ^ 4 = e ^ 2 * (a + b * t ^ 2) := by
    rw [show I.root (e * t) 2 ^ 4 = (I.root (e * t) 2 ^ 2) ^ 2 by ring, hr2]; ring
  have hc : ContinuousAt (fun u : 𝕜 => a * e ^ 2 + b * u ^ 4) (I.root (e * t) 2) := by fun_prop
  have hne := hc.eventually_ne (h4 ▸ mul_ne_zero (pow_ne_zero 2 he) hA0)
  refine ⟨⟨hR, hne.mono fun u h => Or.inl h⟩, fun Φ hΦ => ?_⟩
  have di : HasDerivAt (fun v => e * v) e t := by simpa using (hasDerivAt_id' t).const_mul e
  convert (hΦ.comp t (dr.comp t di)).const_mul 2 using 1
  · rfl
  rw [h4, hr2]
  generalize I.root (e * t) 2 = R at *
  generalize a + b * t ^ 2 = A at *
  field_simp

theorem r1128c39_holdsF_real : Lp43Algebra.r1128c39.HoldsF .real :=
  r1128c39_holdsF Interp.real PowerExt.real PowerCalc.real real_root

theorem r1128c39_holdsF_complex : Lp43Algebra.r1128c39.HoldsF .complex :=
  r1128c39_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_root

/-- Release #41: the substitution `u = sqrt x`. -/
private theorem r1128c41_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 →
      I.root u 2 ^ 2 = u ∧ HasDerivAt (fun w => I.root w 2) (1 / (2 * I.root u 2)) u)
    (near : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 →
      ∀ᶠ w in 𝓝 u, I.rootDefined w 2 ∧ I.root w 2 ≠ 0) :
    AntiderivSubstHoldsF I P "x" Lp43Algebra.r1128c41.conditions Lp43Algebra.r1128c41.body
      Lp43Algebra.r1128c41.result Lp43Algebra.r1128c41.integrals Lp43Algebra.r1128c41.substs := by
  intro env _ t hF
  simp [Lp43Algebra.r1128c41, DefinedF, evalF, substEnvF, substAtF] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hR, hQ⟩, hD⟩ := hF
  obtain ⟨hR0, hQ0⟩ : I.root t 2 ≠ 0 ∧ I.root (a + b * t ^ 2) 2 ≠ 0 :=
    hD.self_of_nhds.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨hr2, dr⟩ := root _ hR.self_of_nhds hR0
  have h4 : a + b * I.root t 2 ^ 4 = a + b * t ^ 2 := by
    rw [show I.root t 2 ^ 4 = (I.root t 2 ^ 2) ^ 2 by ring, hr2]
  have hc : ContinuousAt (fun u : 𝕜 => a + b * u ^ 4) (I.root t 2) := by fun_prop
  have hn := hc.eventually (h4 ▸ near _ hQ.self_of_nhds hQ0)
  refine ⟨⟨hR, hn.mono fun u h => h.1, hn.mono fun u h => Or.inl h.2⟩, fun Φ hΦ => ?_⟩
  convert (hΦ.comp t dr).const_mul 2 using 1
  · rfl
  rw [h4, hr2]
  generalize I.root t 2 = R at *
  generalize I.root (a + b * t ^ 2) 2 = Q at *
  field_simp

theorem r1128c41_holdsF_real : Lp43Algebra.r1128c41.HoldsF .real :=
  r1128c41_holdsF Interp.real PowerExt.real PowerCalc.real real_root real_near

theorem r1128c41_holdsF_complex : Lp43Algebra.r1128c41.HoldsF .complex :=
  r1128c41_holdsF Interp.complex PowerExt.complex PowerCalc.complex complex_root complex_near

omit [CharZero 𝕜] in
/-- Release #52: `(a + b x^2) / (c + d x) = a / c + b x / d` when `b c^2 + a d^2 = 0`. -/
private theorem r1128c52Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Lp51Algebra.r1128c52Nondeg.conditions Lp51Algebra.r1128c52Nondeg.body
      Lp51Algebra.r1128c52Nondeg.result Lp51Algebra.r1128c52Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp51Algebra.r1128c52Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hrel, -, hc, hd⟩ := hcs
  obtain ⟨⟨hX, hA⟩, hL⟩ := hF
  have hL0 := K.ne_of_closed_neg_one hL.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_neg_one hx
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  convert h1 using 1
  rw [K.pow_add_neg_one p hA0]
  have factor : a + b * t ^ 2 = (c + d * t) * (a * c⁻¹ + b * t * d⁻¹) := by
    field_simp
    linear_combination -t * hrel
  generalize P.pow (a + b * t ^ 2) p = U
  have hB0 : a * c⁻¹ + b * t * d⁻¹ ≠ 0 := right_ne_zero_of_mul (factor ▸ hA0)
  rw [factor]
  generalize a * c⁻¹ + b * t * d⁻¹ = B at *
  generalize c + d * t = C at *
  field_simp

theorem r1128c52Nondeg_holdsF_real : Lp51Algebra.r1128c52Nondeg.HoldsF .real :=
  r1128c52Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1128c52Nondeg_holdsF_complex : Lp51Algebra.r1128c52Nondeg.HoldsF .complex :=
  r1128c52Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- Release #75: partial fractions. -/
private theorem r1128c75_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Lp43Algebra.r1128c75.conditions Lp43Algebra.r1128c75.body
      Lp43Algebra.r1128c75.result Lp43Algebra.r1128c75.integrals := by
  intro env hcs t hF
  simp [Lp43Algebra.r1128c75, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hz : ∀ᶠ x in 𝓝 t, c + d * x ≠ 0 ∧ a + b * x ^ 2 ≠ 0 :=
    hF.mono fun x h => h.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨hC0, hA0⟩ := hz.self_of_nhds
  refine ⟨⟨hz.mono fun x h => Or.inl h.1, hz.mono fun x h => Or.inl h.2⟩,
    fun Φ h1 h2 => ⟨Or.inl hcs, ?_⟩⟩
  convert (h1.const_mul (-(c * d * (b * c ^ 2 + a * d ^ 2)⁻¹))).add
    (h2.const_mul (b * c ^ 2 + a * d ^ 2)⁻¹) using 1
  · funext v; simp only [Pi.add_apply]; ring
  generalize hs : b * c ^ 2 + a * d ^ 2 = s at hcs ⊢
  generalize hzC : c + d * t = C at hC0 ⊢
  generalize hzA : a + b * t ^ 2 = A at hA0 ⊢
  field_simp
  rw [← hs, ← hzC, ← hzA]
  ring

theorem r1128c75_holdsF_real : Lp43Algebra.r1128c75.HoldsF .real :=
  r1128c75_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1128c75_holdsF_complex : Lp43Algebra.r1128c75.HoldsF .complex :=
  r1128c75_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- Release #94: raising the exponent of `c + d x` and lowering that of `a + b x^2`. -/
private theorem r1128c94Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" Lp46Algebra.r1128c94Nondeg.conditions Lp46Algebra.r1128c94Nondeg.body
      Lp46Algebra.r1128c94Nondeg.result Lp46Algebra.r1128c94Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp46Algebra.r1128c94Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, -, hc⟩ := hcs
  obtain ⟨⟨hL, hA⟩, hX⟩ := hF
  have ht := K.ne_of_closed_neg_one hX.self_of_nhds
  have hL0 := K.ne_zero _ _ hL.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hLi := hL.mono fun x hx => K.defined_add_one hx
  have hAi := hA.mono fun x hx => K.defined_add_neg_one hx
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (a * c⁻¹)).add (h2.const_mul (-c⁻¹)) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_add_neg_one p hA0, K.pow_add_one n hL0]
  generalize P.pow (c + d * t) n = V
  generalize P.pow (a + b * t ^ 2) p = U
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  field_simp
  rw [← hzA]
  ring

theorem r1128c94Nondeg_holdsF_real : Lp46Algebra.r1128c94Nondeg.HoldsF .real :=
  r1128c94Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem r1128c94Nondeg_holdsF_complex : Lp46Algebra.r1128c94Nondeg.HoldsF .complex :=
  r1128c94Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- Release #106: `x / (c + d x) = (1 - c / (c + d x)) / d` next to two square roots. -/
private theorem r1128c106Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (square : ∀ u, I.rootDefined u 2 → I.root u 2 ^ 2 = u)
    (inner : ∀ e t : 𝕜, e ≠ 0 → (∀ᶠ v in 𝓝 t, I.rootDefined (e * v) 2) → e * t ≠ 0) :
    AntiderivRecHoldsF I P "x" Lp45Algebra.r1128c106Nondeg.conditions
      Lp45Algebra.r1128c106Nondeg.body
      Lp45Algebra.r1128c106Nondeg.result Lp45Algebra.r1128c106Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp45Algebra.r1128c106Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨he, hd⟩ := hcs
  obtain ⟨hR, hQ, hD⟩ := hF
  have hz : ∀ᶠ x in 𝓝 t, c + d * x ≠ 0 ∧ I.root (a + b * x ^ 2) 2 ≠ 0 :=
    hD.mono fun x h => h.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  have het := inner e t he hR
  have hr (x : 𝕜) (h : I.rootDefined (e * x) 2) (h0 : x ≠ 0) : I.root (e * x) 2 ≠ 0 :=
    fun h' => mul_ne_zero he h0 (by rw [← square _ h, h']; ring)
  have hR1 : ∀ᶠ x in 𝓝 t, I.root (e * x) 2 ≠ 0 := by
    filter_upwards [hR, eventually_ne_nhds (right_ne_zero_of_mul het)] with x h h0 using hr x h h0
  obtain ⟨hC0, hQ0⟩ := hz.self_of_nhds
  have hR0 := hR1.self_of_nhds
  have hr2 := square _ hR.self_of_nhds
  refine ⟨⟨⟨⟨hR, hQ⟩, (hR1.and hz).mono fun x h => Or.inl ⟨h.1, h.2.2⟩⟩,
    ⟨hR, hQ⟩, (hR1.and hz).mono fun x h => Or.inl ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩,
    fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (e * d⁻¹)).add (h2.const_mul (-(c * e * d⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  generalize I.root (e * t) 2 = R at *
  generalize I.root (a + b * t ^ 2) 2 = Q at *
  generalize hzC : c + d * t = C at hC0 ⊢
  field_simp
  rw [← hzC]
  linear_combination d * hr2

theorem r1128c106Nondeg_holdsF_real : Lp45Algebra.r1128c106Nondeg.HoldsF .real :=
  r1128c106Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real
    real_square real_inner

theorem r1128c106Nondeg_holdsF_complex : Lp45Algebra.r1128c106Nondeg.HoldsF .complex :=
  r1128c106Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    complex_square complex_inner

omit [CharZero 𝕜] in
/-- Release #112 with `d = 0`: the constant factor `c^n`. -/
private theorem constantSlope_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" EvenBinomial.constantSlope.conditions EvenBinomial.constantSlope.body
      EvenBinomial.constantSlope.result EvenBinomial.constantSlope.integrals := by
  intro env hcs t hF
  simp [EvenBinomial.constantSlope, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨-, -, rfl⟩ := hcs
  simp only [zero_mul, add_zero] at *
  obtain ⟨⟨hX, hC⟩, hA⟩ := hF
  refine ⟨⟨hX, hA⟩, fun Φ h1 => ⟨hC.self_of_nhds, ?_⟩⟩
  convert h1.const_mul (P.pow c n) using 1
  ring

theorem constantSlope_holdsF_real : EvenBinomial.constantSlope.HoldsF .real :=
  constantSlope_holdsF Interp.real PowerExt.real PowerCalc.real

theorem constantSlope_holdsF_complex : EvenBinomial.constantSlope.HoldsF .complex :=
  constantSlope_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- Release #72: `a + b x^2 = (c + d x) (a / c + b x / d)` when `b c^2 + a d^2 = 0`, `a > 0` and
`c > 0`. -/
private theorem r1128c72Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (irrefl : ¬I.lt 0 0)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r)
    (factors : ∀ a c z p : 𝕜, I.lt 0 a → I.lt 0 c →
      P.powDefined (z * (a * (c ^ 2)⁻¹ * (2 * c - z))) p → I.lt 0 (a * c⁻¹) ∧
        P.powDefined z p ∧ P.powDefined (a * (c ^ 2)⁻¹ * (2 * c - z)) p) :
    AntiderivRecHoldsF I P "x" Lp51Algebra.r1128c72Nondeg.conditions Lp51Algebra.r1128c72Nondeg.body
      Lp51Algebra.r1128c72Nondeg.result Lp51Algebra.r1128c72Nondeg.integrals := by
  intro env hcs t hF
  simp [Lp51Algebra.r1128c72Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hrel, ha, hc, hd⟩ := hcs
  have hc0 : c ≠ 0 := fun h => irrefl (h ▸ hc)
  obtain ⟨⟨hX, hC⟩, hA⟩ := hF
  have hb : b = -(a * d ^ 2 * (c ^ 2)⁻¹) := by field_simp; linear_combination hrel
  have eA (x : 𝕜) : a + b * x ^ 2 =
      (c + d * x) * (a * (c ^ 2)⁻¹ * (2 * c - (c + d * x))) := by rw [hb]; field_simp; ring
  have eB (x : 𝕜) : a * c⁻¹ + b * d⁻¹ * x = a * (c ^ 2)⁻¹ * (2 * c - (c + d * x)) := by
    rw [hb]; field_simp; ring
  have eP (x : 𝕜) : a * c⁻¹ + -(a * (c ^ 2)⁻¹) * (d * x) =
      a * (c ^ 2)⁻¹ * (2 * c - (c + d * x)) := by field_simp; ring
  have hf (x : 𝕜) (h : P.powDefined (a + b * x ^ 2) p) := factors a c (c + d * x) p ha hc (eA x ▸ h)
  have hs (x : 𝕜) (h₁ : P.powDefined (c + d * x) n) (h₂ : P.powDefined (a + b * x ^ 2) p) := by
    simpa using combine _ n p 1 h₁ (hf x h₂).2.1
  simp only [eB] at *
  refine ⟨⟨⟨hX, (hC.and hA).mono fun x h => (hs x h.1 h.2).1⟩, ⟨Or.inl hc0, Or.inl hd⟩,
    hA.mono fun x h => (hf x h).2.2⟩, fun Φ h1 => ?_⟩
  convert h1 using 1
  obtain ⟨hac, d1, d2⟩ := hf t hA.self_of_nhds
  have h := (product c (a * c⁻¹) 1 (-(a * (c ^ 2)⁻¹)) (d * t) p (Or.inr hc) (Or.inr hac)
    (by field_simp; ring) (by rwa [one_mul]) (by rwa [eP])).2
  rw [one_mul, eP] at h
  rw [(hs t hC.self_of_nhds hA.self_of_nhds).2, eA, h]
  ring

theorem r1128c72Nondeg_holdsF_real : Lp51Algebra.r1128c72Nondeg.HoldsF .real :=
  r1128c72Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real
    (by simp [Interp.real]) real_combine real_product real_factors

theorem r1128c72Nondeg_holdsF_complex : Lp51Algebra.r1128c72Nondeg.HoldsF .complex :=
  r1128c72Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    (by simp [Interp.complex]) complex_combine complex_product complex_factors

private theorem not_int {x : 𝕜} (q d : ℤ) (hx : (d : 𝕜) * x = q) (hd : ¬d ∣ q) :
    ¬∃ k : ℤ, x = k := by
  rintro ⟨k, rfl⟩
  exact hd ⟨k, by exact_mod_cast hx.symm⟩

/-- Release #43 with the scale taken out: at `a = 1`, `e = -1`, `m = 1/2`, all other constants `0`
and `x = -1` the integrand is defined, but the integrals contain `x^(1/2)` and `x^(3/2)`. -/
theorem extractScale_counterexample_holdsF_real :
    ¬EvenBinomial.extractScale.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "e" then -1 else
    if s = "m" then 1 / 2 else 0
  have hcs : ∀ c ∈ EvenBinomial.extractScale.conditions, CondF Interp.real PowerExt.real env c := by
    simp [EvenBinomial.extractScale]
  have hF : ∀ᶠ v in 𝓝 (-1 : ℝ), DefinedF Interp.real PowerExt.real (Function.update env "x" v)
      EvenBinomial.extractScale.body := by
    simp [EvenBinomial.extractScale, DefinedF, evalF, env, PowerExt.real, Interp.real,
      Function.update]
    have h0 : ∀ᶠ x in 𝓝 (-1 : ℝ), x < 0 := gt_mem_nhds (by norm_num)
    exact ⟨h0.mono fun x h => Or.inl h, Eventually.of_forall fun x =>
      Or.inl ⟨2, (intValue?_eq _ _).2 (by norm_num), by norm_num⟩⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [EvenBinomial.extractScale, DefinedF, evalF, env, PowerExt.real, Interp.real,
    Function.update] at hI
  rcases hI.1 with h | h
  · linarith
  · exact not_int 1 2 (by norm_num) (by norm_num) h

/-- The same constants over `ℂ`, where the powers are principal. -/
theorem extractScale_counterexample_holdsF_complex :
    ¬EvenBinomial.extractScale.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "e" then -1 else
    if s = "m" then 1 / 2 else 0
  have hcs : ∀ c ∈ EvenBinomial.extractScale.conditions,
      CondF Interp.complex PowerExt.complex env c := by
    simp [EvenBinomial.extractScale]
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), DefinedF Interp.complex PowerExt.complex (Function.update env "x" v)
      EvenBinomial.extractScale.body := by
    simp [EvenBinomial.extractScale, DefinedF, evalF, env, PowerExt.complex, Interp.complex,
      Function.update]
    have h0 : ∀ᶠ x in 𝓝 (-1 : ℂ), -x ∈ Complex.slitPlane :=
      continuous_neg.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))
    exact ⟨h0.mono fun x h => Or.inl h, Eventually.of_forall fun x =>
      Or.inl ⟨2, (intValue?_eq _ _).2 (by norm_num), by norm_num⟩⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [EvenBinomial.extractScale, DefinedF, evalF, env, PowerExt.complex, Interp.complex,
    Function.update] at hI
  rcases hI.1 with h | h
  · simp [Complex.mem_slitPlane_iff] at h
    linarith
  · exact not_int 1 2 (by norm_num) (by norm_num) h

/-- Release #48: at `a = c = 0`, `b = d = m = 1`, `n = -1`, `p = 3/2` and `x = 1` the integrand
`x x^(-1) (x^2)^(3/2)` is defined, but the result contains `0^(-1)`. -/
theorem r1128c48_counterexample_holdsF_real : ¬Lp52Algebra.r1128c48.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "a" then 0 else if s = "c" then 0 else
    if s = "n" then -1 else if s = "p" then 3 / 2 else 1
  have hcs : ∀ c ∈ Lp52Algebra.r1128c48.conditions, CondF Interp.real PowerExt.real env c := by
    simp [Lp52Algebra.r1128c48, CondF, DefinedF, evalF, env, PowerExt.real, Interp.real]
    refine ⟨⟨2, (intValue?_eq _ _).2 (by norm_num), by norm_num⟩,
      ⟨1, (intValue?_eq _ _).2 (by norm_num)⟩, ⟨-1, (intValue?_eq _ _).2 (by norm_num)⟩,
      ⟨1, (intValue?_eq _ _).2 ?_⟩, ?_⟩ <;>
      norm_num [Real.rpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedF Interp.real PowerExt.real (Function.update env "x" v)
      Lp52Algebra.r1128c48.body := by
    simp [Lp52Algebra.r1128c48, DefinedF, evalF, env, PowerExt.real, Interp.real,
      Function.update]
    have h0 : ∀ᶠ x in 𝓝 (1 : ℝ), 0 < x := lt_mem_nhds (by norm_num)
    exact ⟨⟨h0.mono fun x h => Or.inl h, h0.mono fun x h => Or.inl h⟩,
      h0.mono fun x h => Or.inr (Or.inl h), h0.mono fun x h => Or.inl (pow_pos h 2)⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : String → ℝ → ℝ, ∀ i ∈ Lp52Algebra.r1128c48.integrals,
      HasDerivAt (Φ i.1) (evalF Interp.real PowerExt.real (Function.update env "x" 1) i.2) 1 := by
    refine ⟨fun _ v => evalF Interp.real PowerExt.real (Function.update env "x" 1)
      ((Lp52Algebra.r1128c48.integrals.map Prod.snd).headD (.int 0)) * v, fun i hi => ?_⟩
    obtain rfl := List.mem_singleton.1 hi
    exact ((hasDerivAt_id' _).const_mul _).congr_deriv (mul_one _)
  have hG := ((h env hcs 1 hF).2 Φ hΦ).1.self_of_nhds
  simp [Lp52Algebra.r1128c48, DefinedF, evalF, recEnv, env, PowerExt.real, Interp.real,
    Function.update] at hG

/-- The same constants over `ℂ`. -/
theorem r1128c48_counterexample_holdsF_complex : ¬Lp52Algebra.r1128c48.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 0 else if s = "c" then 0 else
    if s = "n" then -1 else if s = "p" then 3 / 2 else 1
  have hcs : ∀ c ∈ Lp52Algebra.r1128c48.conditions,
      CondF Interp.complex PowerExt.complex env c := by
    simp [Lp52Algebra.r1128c48, CondF, DefinedF, evalF, env, PowerExt.complex, Interp.complex]
    refine ⟨⟨2, (intValue?_eq _ _).2 (by norm_num), by norm_num⟩,
      ⟨1, (intValue?_eq _ _).2 (by norm_num)⟩, ⟨-1, (intValue?_eq _ _).2 (by norm_num)⟩,
      ⟨1, (intValue?_eq _ _).2 ?_⟩, ?_⟩ <;>
      norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedF Interp.complex PowerExt.complex (Function.update env "x" v)
      Lp52Algebra.r1128c48.body := by
    simp [Lp52Algebra.r1128c48, DefinedF, evalF, env, PowerExt.complex, Interp.complex,
      Function.update]
    have h0 : ∀ᶠ x in 𝓝 (1 : ℂ), x ∈ Complex.slitPlane :=
      Complex.isOpen_slitPlane.mem_nhds (by simp)
    have h1 : ∀ᶠ x in 𝓝 (1 : ℂ), x ^ 2 ∈ Complex.slitPlane :=
      (continuous_pow 2).continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))
    exact ⟨⟨h0.mono fun x h => Or.inl h, h0.mono fun x h => Or.inl h⟩,
      h0.mono fun x h => Or.inr (Or.inl h), h1.mono fun x h => Or.inl h⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : String → ℂ → ℂ, ∀ i ∈ Lp52Algebra.r1128c48.integrals,
      HasDerivAt (Φ i.1)
        (evalF Interp.complex PowerExt.complex (Function.update env "x" 1) i.2) 1 := by
    refine ⟨fun _ v => evalF Interp.complex PowerExt.complex (Function.update env "x" 1)
      ((Lp52Algebra.r1128c48.integrals.map Prod.snd).headD (.int 0)) * v, fun i hi => ?_⟩
    obtain rfl := List.mem_singleton.1 hi
    exact ((hasDerivAt_id' _).const_mul _).congr_deriv (mul_one _)
  have hG := ((h env hcs 1 hF).2 Φ hΦ).1.self_of_nhds
  simp [Lp52Algebra.r1128c48, DefinedF, evalF, recEnv, env, PowerExt.complex, Interp.complex,
    Function.update] at hG

end OSR.Rubi.Section1_1_2_8
