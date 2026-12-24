module

public import OSR.Rubi.C7.S7_3_6.Stated4
public import OSR.Toolkit.ConjugatePowers
public import OSR.Toolkit.ConjugateQuotient
public import OSR.Toolkit.ExponentialArctanh
public import OSR.Toolkit.ReciprocalPowers

@[expose] public section

/-! # Rubi section 7.3.6: the substitution `y = ((1 + w)/(1 - w))^(n/2)` for a linear function `w` of `x`, or its reciprocal

The integrand is `x^m exp(n arctanh(w))` with an integer `m`.  With `y = (1 + w)^(n/2)/(1 - w)^(n/2)` the integral needs
`y^(2/n) = (1 + w)/(1 - w)`.  Over ℝ this is true for every `n ≠ 0`, over ℂ for a real `n` from -2 to 2. -/

namespace OSR.Rubi.S7_3_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

set_option linter.unusedSimpArgs false

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The power `y = A^(n/2)/B^(n/2)` has a derivative, and `y^(2/n) = A/B`, for `A = 1 + w` and `B = 1 - w`. -/
def QuotientPower (I : Interp 𝕜) (P : PowerExt I) (n : 𝕜) : Prop :=
  ∀ (A B : 𝕜 → 𝕜) (A' B' t w : 𝕜), I.fnDefined .arctanh w → A t = 1 + w → B t = 1 + -w → HasStrictDerivAt A A' t →
    HasStrictDerivAt B B' t →
    HasStrictDerivAt (fun v => P.pow (A v) (n * 2⁻¹) * (P.pow (B v) (n * 2⁻¹))⁻¹)
      (P.pow (A t) (n * 2⁻¹) * (P.pow (B t) (n * 2⁻¹))⁻¹ * (n * 2⁻¹ * (A' * (A t)⁻¹ - B' * (B t)⁻¹))) t ∧
    (∀ s, P.powDefined (P.pow (A t) (n * 2⁻¹) * (P.pow (B t) (n * 2⁻¹))⁻¹) s) ∧
    P.pow (P.pow (A t) (n * 2⁻¹) * (P.pow (B t) (n * 2⁻¹))⁻¹) (2 * n⁻¹) = A t * (B t)⁻¹

theorem quotientPower_real (E : Ext ℝ) {n : ℝ} (n0 : n ≠ 0) :
    QuotientPower (Interp.real.withExt E) (PowerExt.realWith E) n := by
  intro A B A' B' t w hw eA eB dA dB
  have hw' : -1 < w ∧ w < 1 := hw
  have a0 : 0 < A t := by rw [eA]; linarith
  have b0 : 0 < B t := by rw [eB]; linarith
  have a1 := Real.rpow_pos_of_pos a0 (n * 2⁻¹)
  have b1 := Real.rpow_pos_of_pos b0 (n * 2⁻¹)
  have y0 : 0 < A t ^ (n * 2⁻¹) * (B t ^ (n * 2⁻¹))⁻¹ := mul_pos a1 (inv_pos.2 b1)
  refine ⟨?_, fun s => .inl y0, ?_⟩
  · refine (((Real.hasStrictDerivAt_rpow_const (p := n * 2⁻¹) (.inl a0.ne')).comp t dA).mul ((hasStrictDerivAt_inv b1.ne').comp t
      ((Real.hasStrictDerivAt_rpow_const (p := n * 2⁻¹) (.inl b0.ne')).comp t dB))).congr_deriv ?_
    change n * 2⁻¹ * A t ^ (n * 2⁻¹ - 1) * A' * (B t ^ (n * 2⁻¹))⁻¹ + A t ^ (n * 2⁻¹) *
      (-((B t ^ (n * 2⁻¹)) ^ 2)⁻¹ * (n * 2⁻¹ * B t ^ (n * 2⁻¹ - 1) * B')) =
        A t ^ (n * 2⁻¹) * (B t ^ (n * 2⁻¹))⁻¹ * (n * 2⁻¹ * (A' * (A t)⁻¹ - B' * (B t)⁻¹))
    rw [Real.rpow_sub_one a0.ne', Real.rpow_sub_one b0.ne']
    generalize A t ^ (n * 2⁻¹) = x at *
    generalize B t ^ (n * 2⁻¹) = z at *
    have := b1.ne'
    field_simp
    ring
  · change (A t ^ (n * 2⁻¹) * (B t ^ (n * 2⁻¹))⁻¹) ^ (2 * n⁻¹) = A t * (B t)⁻¹
    rw [Real.mul_rpow a1.le (inv_pos.2 b1).le, Real.inv_rpow b1.le, ← Real.rpow_mul a0.le, ← Real.rpow_mul b0.le,
      show n * 2⁻¹ * (2 * n⁻¹) = 1 by field_simp, Real.rpow_one, Real.rpow_one]

theorem quotientPower_complex (E : Ext ℂ) {n : ℂ} (n0 : n ≠ 0)
    (h1 : (Interp.complex.withExt E).lt (-2) n ∨ n = -2) (h2 : (Interp.complex.withExt E).lt n 2 ∨ 2 = n) :
    QuotientPower (Interp.complex.withExt E) (PowerExt.complexWith E) n := by
  intro A B A' B' t w hw eA eB dA dB
  have F := FunLaws.complexWith E
  obtain ⟨C, -⟩ := conjugatePowers_arctanh F (PowerIdentities.complexWith E) hw
  have hz : 1 + -w ^ 2 ∈ Complex.slitPlane := (half_complex _).1 (C.prod (1 / 2)).1
  obtain ⟨sA, sB, -, hd⟩ := slitPlane_conjugate (u := A t) (v := B t) (by rw [eA, eB]; ring) (by
    rwa [eA, eB, show (1 + w) * (1 + -w) = 1 + -w ^ 2 by ring])
  have q : (n * 2⁻¹).im = 0 ∧ |(n * 2⁻¹).re| ≤ 1 := by
    have a : (-2 : ℂ).re ≤ n.re ∧ (-2 : ℂ).im = n.im :=
      h1.elim (fun h => ⟨h.2.2.le, h.1.trans h.2.1.symm⟩) fun h => by simp [h]
    have b : n.re ≤ (2 : ℂ).re := h2.elim (fun h => h.2.2.le) fun h => by simp [← h]
    obtain ⟨a1, a2⟩ := a
    rw [show n * 2⁻¹ = ((2⁻¹ : ℝ) : ℂ) * n by push_cast; ring, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    replace a1 : -2 ≤ n.re := by simpa using a1
    replace b : n.re ≤ 2 := by simpa using b
    replace a2 : n.im = 0 := by simpa using a2.symm
    exact ⟨by rw [a2, mul_zero], abs_le.2 ⟨by linarith, by linarith⟩⟩
  obtain ⟨ys, ye⟩ := quotient_power_root (r := 2 * n⁻¹) (Complex.slitPlane_ne_zero sA) (Complex.slitPlane_ne_zero sB) hd
    (mul_ne_zero n0 (by norm_num)) q.1 q.2 (by field_simp)
  exact ⟨hasStrictDerivAt_quotient_power dA dB sA sB, fun s => .inl ys, ye⟩

/-- The equation of both substitutions: `A/B = y^(2/n)`, and `s = 1` or `s = -1`. -/
private theorem substitution_cancel {F : Type} [Field F] {A B T y t b c n s : F} (j : ℤ) (hs : s * s = 1) (h2 : (2 : F) ≠ 0)
    (A0 : A ≠ 0) (B0 : B ≠ 0) (T0 : T ≠ 0) (b0 : b ≠ 0) (c0 : c ≠ 0) (n0 : n ≠ 0) :
    t ^ j * y = s * 4 * (n * b ^ (j + 1) * c ^ (j + 1))⁻¹ * (A * B⁻¹ * (2 * b * c * t * T) ^ j * ((2 * T) ^ (j + 2))⁻¹ *
      (y * (n * 2⁻¹ * (s * (2 * b * c * T ^ 2 * B * A⁻¹))))) := by
  have e2 : (2 * T) ^ (j + 2) = 2 ^ j * T ^ j * (2 ^ 2 * T ^ 2) := by
    rw [zpow_add₀ (mul_ne_zero h2 T0), mul_zpow, zpow_ofNat, mul_pow]
  rw [e2, zpow_add_one₀ b0, zpow_add_one₀ c0]
  simp only [mul_zpow]
  have i2 := zpow_ne_zero j h2
  have i3 := zpow_ne_zero j T0
  have i4 := zpow_ne_zero j b0
  have i5 := zpow_ne_zero j c0
  generalize (2 : F) ^ j = x2, T ^ j = x3, b ^ j = x4, c ^ j = x5, t ^ j = x6 at *
  field_simp
  linear_combination -(4 * x6 * y) * hs

/-- `∫ x^m exp(n arctanh(c (a + b x))) dx`, for conditions that give `y^(2/n) = A/B`. -/
theorem rule42_holdsF_of [CharZero 𝕜] (F : FunLaws I P) (J : PowerIdentities I P) {cs : List Cond}
    (h : ∀ env, Conds I P env cs → (∃ j : ℤ, env "m" = j) ∧ env "n" ≠ 0 ∧ env "b" ≠ 0 ∧ env "c" ≠ 0 ∧ QuotientPower I P (env "n")) :
    AntiderivSubstHoldsF I P "x" cs rule42.body rule42.result rule42.integrals rule42.substs := by
  have L := F.toLaws
  refine L.subst_value fun env hc => ⟨4 * (env "n" * P.pow (env "b") (env "m" + 1) * P.pow (env "c") (env "m" + 1))⁻¹,
    fun v => P.pow (1 + env "c" * (env "a" + env "b" * v)) (env "n" * 2⁻¹) *
      (P.pow (1 + -1 * env "c" * (env "a" + env "b" * v)) (env "n" * 2⁻¹))⁻¹, fun v => ?_, fun t hF => ?_⟩
  · simp only [rule42]
    read_rule
  obtain ⟨⟨j, hj⟩, n0, b0, c0, Q⟩ := h env hc
  have ht := hF.self_of_nhds
  simp only [rule42] at ht ⊢
  read_rule at ht ⊢
  obtain ⟨hm, hs⟩ := ht
  have t0 := L.pow.ne_zero _ _ hm
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  have two : (2 : 𝕜) ≠ 0 := two_ne_zero
  have dw : HasStrictDerivAt (fun v => env "a" + env "b" * v) (env "b") t := hasStrictDerivAt_affine _ _ t
  have eB : 1 + -1 * env "c" * (env "a" + env "b" * t) = 1 + -(env "c" * (env "a" + env "b" * t)) := by ring
  obtain ⟨dy, yd, ye⟩ := Q _ _ _ _ t _ hs rfl eB ((dw.const_mul (env "c")).const_add 1) ((dw.const_mul (-1 * env "c")).const_add 1)
  have DA := C.left
  have DB := C.right
  rw [← eB] at DB
  have DB0 := fun q => L.pow_ne (DB q)
  have A0 := L.pow.ne_zero _ _ (DA 1)
  have B0 := L.pow.ne_zero _ _ (DB 1)
  replace X := X (env "n")
  rw [← eB] at X
  have y0 := L.pow.ne_zero _ _ (yd 1)
  have T0 := inv_ne_zero B0
  have iA := mul_inv_cancel₀ A0
  have iB := mul_inv_cancel₀ B0
  have eN : -1 + -1 * env "a" * env "c" + (1 + -1 * env "a" * env "c") * ((1 + env "c" * (env "a" + env "b" * t)) * (1 + -1 * env "c" * (env "a" + env "b" * t))⁻¹) =
      2 * env "b" * env "c" * t * (1 + -1 * env "c" * (env "a" + env "b" * t))⁻¹ := by
    linear_combination (1 + env "a" * env "c") * iB
  have eS : 1 + (1 + env "c" * (env "a" + env "b" * t)) * (1 + -1 * env "c" * (env "a" + env "b" * t))⁻¹ =
      2 * (1 + -1 * env "c" * (env "a" + env "b" * t))⁻¹ := by
    linear_combination -iB
  have eD : env "c" * env "b" * (1 + env "c" * (env "a" + env "b" * t))⁻¹ - -1 * env "c" * env "b" * (1 + -1 * env "c" * (env "a" + env "b" * t))⁻¹ =
      1 * (2 * env "b" * env "c" * (1 + -1 * env "c" * (env "a" + env "b" * t))⁻¹ ^ 2 * (1 + -1 * env "c" * (env "a" + env "b" * t)) *
        (1 + env "c" * (env "a" + env "b" * t))⁻¹) := by
    linear_combination -(env "c" * env "b" * (1 + env "c" * (env "a" + env "b" * t))⁻¹) *
      (1 + 2 * (1 + -1 * env "c" * (env "a" + env "b" * t))⁻¹) * iB - env "c" * env "b" * (1 + -1 * env "c" * (env "a" + env "b" * t))⁻¹ * iA
  rw [eD] at dy
  have N0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two b0) c0) t0) T0
  have S0 := mul_ne_zero two T0
  have j1 : (j : 𝕜) + 1 = ((j + 1 : ℤ) : 𝕜) := by push_cast; rfl
  have j2 : (j : 𝕜) + 2 = ((j + 2 : ℤ) : 𝕜) := by push_cast; rfl
  have db := fun k => L.pow.int_defined _ k b0
  have dc := fun k => L.pow.int_defined _ k c0
  refine ⟨_, ?_, dy, ?_, ?_, ?_, ?_⟩
  · simp only [DA, DB, DB0, ne_eq, and_true, true_and, or_true, not_false_eq_true, and_self]
  · refine mul_ne_zero y0 (mul_ne_zero (mul_ne_zero n0 (inv_ne_zero two)) (mul_ne_zero one_ne_zero ?_))
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two b0) c0) (pow_ne_zero 2 T0)) B0) (inv_ne_zero A0)
  · simp only [ye, eN, eS, hj, j2, yd, n0, N0, S0, L.pow.pow_int, L.pow.int_defined _ _ N0, L.pow.int_defined _ _ S0,
      zpow_ne_zero _ S0, true_and, or_true, not_false_eq_true, and_self]
  · simp only [ye, eN, eS, X, hj, j1, j2, L.pow.pow_int]
    have := substitution_cancel (y := P.pow (1 + env "c" * (env "a" + env "b" * t)) (env "n" * 2⁻¹) *
      (P.pow (1 + -1 * env "c" * (env "a" + env "b" * t)) (env "n" * 2⁻¹))⁻¹) (t := t) j (one_mul (1 : 𝕜)) two A0 B0 T0 b0 c0 n0
    rwa [one_mul] at this
  · simp only [hj, j1, db, dc, n0, L.pow.pow_int, zpow_ne_zero _ b0, zpow_ne_zero _ c0, true_and, or_true,
      not_false_eq_true, and_self, mul_ne_zero_iff, mul_eq_zero, or_self]

private theorem reciprocal_num {F : Type} [Field F] {a b c t Q : F} (h0 : Q ≠ 0) (h1 : 1 + -1 * 1 * Q⁻¹ ≠ 0) (h : Q = c * (a + b * t)) :
    1 + a * c + (1 + -1 * a * c) * ((1 + 1 * Q⁻¹) * (1 + -1 * 1 * Q⁻¹)⁻¹) = 2 * b * c * t * (Q * (1 + -1 * 1 * Q⁻¹))⁻¹ := by
  have e : Q * (1 + -1 * 1 * Q⁻¹) = Q - 1 := by field_simp; ring
  have e1 : (1 + 1 * Q⁻¹) * (1 + -1 * 1 * Q⁻¹)⁻¹ = (Q + 1) * (Q - 1)⁻¹ := by rw [← e, mul_inv]; field_simp
  have h2 : Q - 1 ≠ 0 := e ▸ mul_ne_zero h0 h1
  rw [e, e1]
  field_simp
  linear_combination 2 * h

private theorem reciprocal_one {F : Type} [Field F] {Q : F} (h0 : Q ≠ 0) (h1 : 1 + -1 * 1 * Q⁻¹ ≠ 0) :
    -1 + (1 + 1 * Q⁻¹) * (1 + -1 * 1 * Q⁻¹)⁻¹ = 2 * (Q * (1 + -1 * 1 * Q⁻¹))⁻¹ := by
  have e : Q * (1 + -1 * 1 * Q⁻¹) = Q - 1 := by field_simp; ring
  have e1 : (1 + 1 * Q⁻¹) * (1 + -1 * 1 * Q⁻¹)⁻¹ = (Q + 1) * (Q - 1)⁻¹ := by rw [← e, mul_inv]; field_simp
  have h2 : Q - 1 ≠ 0 := e ▸ mul_ne_zero h0 h1
  rw [e, e1]
  field_simp
  ring

private theorem reciprocal_slope {F : Type} [Field F] {b c Q : F} (h0 : Q ≠ 0) (ha : 1 + 1 * Q⁻¹ ≠ 0) (h1 : 1 + -1 * 1 * Q⁻¹ ≠ 0) :
    -(c * b * Q⁻¹ ^ 2) * (1 + 1 * Q⁻¹)⁻¹ - c * b * Q⁻¹ ^ 2 * (1 + -1 * 1 * Q⁻¹)⁻¹ =
      -1 * (2 * b * c * (Q * (1 + -1 * 1 * Q⁻¹))⁻¹ ^ 2 * (1 + -1 * 1 * Q⁻¹) * (1 + 1 * Q⁻¹)⁻¹) := by
  have s : (1 + 1 * Q⁻¹) + (1 + -1 * 1 * Q⁻¹) = 2 := by ring
  generalize 1 + 1 * Q⁻¹ = A at *
  generalize 1 + -1 * 1 * Q⁻¹ = B at *
  field_simp
  linear_combination -(c * b) * s

/-- `∫ x^m exp(n arctanh(1/(c (a + b x)))) dx`, for conditions that give `y^(2/n) = A/B`. -/
theorem rule84_holdsF_of [CharZero 𝕜] (F : FunLaws I P) (J : PowerIdentities I P) {cs : List Cond}
    (h : ∀ env, Conds I P env cs → (∃ j : ℤ, env "m" = j) ∧ env "n" ≠ 0 ∧ env "b" ≠ 0 ∧ env "c" ≠ 0 ∧ QuotientPower I P (env "n")) :
    AntiderivSubstHoldsF I P "x" cs rule84.body rule84.result rule84.integrals rule84.substs := by
  have L := F.toLaws
  refine L.subst_value fun env hc => ⟨-4 * (env "n" * P.pow (env "b") (env "m" + 1) * P.pow (env "c") (env "m" + 1))⁻¹,
    fun v => P.pow (1 + 1 * (env "c" * (env "a" + env "b" * v))⁻¹) (env "n" * 2⁻¹) *
      (P.pow (1 + -1 * 1 * (env "c" * (env "a" + env "b" * v))⁻¹) (env "n" * 2⁻¹))⁻¹, fun v => ?_, fun t hF => ?_⟩
  · simp only [rule84]
    read_rule
  obtain ⟨⟨j, hj⟩, n0, b0, c0, Q⟩ := h env hc
  have ht := hF.self_of_nhds
  simp only [rule84] at ht ⊢
  read_rule at ht ⊢
  obtain ⟨hm, w0, hs⟩ := ht
  have t0 := L.pow.ne_zero _ _ hm
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  have two : (2 : 𝕜) ≠ 0 := two_ne_zero
  have dq : HasStrictDerivAt (fun v => env "c" * (env "a" + env "b" * v)) (env "c" * env "b") t :=
    (hasStrictDerivAt_affine _ _ t).const_mul _
  have eA : 1 + 1 * (env "c" * (env "a" + env "b" * t))⁻¹ = 1 + (env "c" * (env "a" + env "b" * t))⁻¹ := by ring
  have eB : 1 + -1 * 1 * (env "c" * (env "a" + env "b" * t))⁻¹ = 1 + -(env "c" * (env "a" + env "b" * t))⁻¹ := by ring
  have dA : HasStrictDerivAt (fun v => 1 + 1 * (env "c" * (env "a" + env "b" * v))⁻¹)
      (-(env "c" * env "b" * (env "c" * (env "a" + env "b" * t))⁻¹ ^ 2)) t := by
    refine ((((hasStrictDerivAt_inv w0).comp t dq).const_mul 1).const_add 1).congr_deriv ?_
    rw [inv_pow]
    ring
  have dB : HasStrictDerivAt (fun v => 1 + -1 * 1 * (env "c" * (env "a" + env "b" * v))⁻¹)
      (env "c" * env "b" * (env "c" * (env "a" + env "b" * t))⁻¹ ^ 2) t := by
    refine ((((hasStrictDerivAt_inv w0).comp t dq).const_mul (-1 * 1)).const_add 1).congr_deriv ?_
    rw [inv_pow]
    ring
  obtain ⟨dy, yd, ye⟩ := Q _ _ _ _ t _ hs eA eB dA dB
  have DA := C.left
  have DB := C.right
  rw [← eA] at DA
  rw [← eB] at DB
  have DB0 := fun q => L.pow_ne (DB q)
  have A0 := L.pow.ne_zero _ _ (DA 1)
  have B0 := L.pow.ne_zero _ _ (DB 1)
  replace X := X (env "n")
  rw [← eB, ← eA] at X
  have y0 := L.pow.ne_zero _ _ (yd 1)
  have T0 := inv_ne_zero (mul_ne_zero w0 B0)
  have eN := reciprocal_num (a := env "a") (b := env "b") (c := env "c") (t := t) w0 B0 rfl
  have eS := reciprocal_one w0 B0
  rw [reciprocal_slope w0 A0 B0] at dy
  have N0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two b0) c0) t0) T0
  have S0 := mul_ne_zero two T0
  have j1 : (j : 𝕜) + 1 = ((j + 1 : ℤ) : 𝕜) := by push_cast; rfl
  have j2 : (j : 𝕜) + 2 = ((j + 2 : ℤ) : 𝕜) := by push_cast; rfl
  have db := fun k => L.pow.int_defined _ k b0
  have dc := fun k => L.pow.int_defined _ k c0
  refine ⟨_, ?_, dy, ?_, ?_, ?_, ?_⟩
  · simp only [DA, DB, DB0, w0, ne_eq, and_true, true_and, or_true, not_false_eq_true, and_self]
  · refine mul_ne_zero y0 (mul_ne_zero (mul_ne_zero n0 (inv_ne_zero two)) (mul_ne_zero (neg_ne_zero.2 one_ne_zero) ?_))
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two b0) c0) (pow_ne_zero 2 T0)) B0) (inv_ne_zero A0)
  · simp only [ye, eN, eS, hj, j2, yd, n0, N0, S0, L.pow.pow_int, L.pow.int_defined _ _ N0, L.pow.int_defined _ _ S0,
      zpow_ne_zero _ S0, true_and, or_true, not_false_eq_true, and_self]
  · simp only [ye, eN, eS, X, hj, j1, j2, L.pow.pow_int]
    have := substitution_cancel (y := P.pow (1 + 1 * (env "c" * (env "a" + env "b" * t))⁻¹) (env "n" * 2⁻¹) *
      (P.pow (1 + -1 * 1 * (env "c" * (env "a" + env "b" * t))⁻¹) (env "n" * 2⁻¹))⁻¹) (t := t) j (by ring : (-1 : 𝕜) * -1 = 1) two A0 B0 T0 b0 c0 n0
    rwa [show (-1 : 𝕜) * 4 = -4 by ring] at this
  · simp only [hj, j1, db, dc, n0, L.pow.pow_int, zpow_ne_zero _ b0, zpow_ne_zero _ c0, true_and, or_true,
      not_false_eq_true, and_self, mul_ne_zero_iff, mul_eq_zero, or_self]

theorem rule42_v2fractional_real : CRule.HoldsFX rule42.heads rule42 .real :=
  ⟨by simp [Supported, rule42.heads], fun E _ => rule42_holdsF_of (FunLaws.realWith E) (PowerIdentities.realWith E) fun env hc => by
    simp only [rule42] at hc
    read_rule at hc
    exact ⟨hc.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2, quotientPower_real E hc.2.2.2.1⟩⟩

theorem rule42_v2fractional_complex : CRule.HoldsFX rule42.heads rule42 .complex :=
  ⟨by simp [Supported, rule42.heads], fun E _ => rule42_holdsF_of (FunLaws.complexWith E) (PowerIdentities.complexWith E) fun env hc => by
    simp only [rule42] at hc
    read_rule at hc
    exact ⟨hc.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2, quotientPower_complex E hc.2.2.2.1 hc.2.1 hc.2.2.1⟩⟩

theorem rule42_every_exponent_v2fractional_real : CRule.HoldsFX rule42_every_exponent.heads rule42_every_exponent .real :=
  ⟨by simp [Supported, rule42_every_exponent.heads], fun E _ => rule42_holdsF_of (FunLaws.realWith E) (PowerIdentities.realWith E) fun env hc => by
    simp only [rule42_every_exponent] at hc
    read_rule at hc
    exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, quotientPower_real E hc.2.1⟩⟩

theorem rule42_exponential_v2fractional_real : CRule.HoldsFX rule42_exponential.heads rule42_exponential .real := rule42_v2fractional_real

theorem rule42_exponential_v2fractional_complex : CRule.HoldsFX rule42_exponential.heads rule42_exponential .complex := rule42_v2fractional_complex

theorem rule84_v2fractional_real : CRule.HoldsFX rule84.heads rule84 .real :=
  ⟨by simp [Supported, rule84.heads], fun E _ => rule84_holdsF_of (FunLaws.realWith E) (PowerIdentities.realWith E) fun env hc => by
    simp only [rule84] at hc
    read_rule at hc
    exact ⟨hc.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2, quotientPower_real E hc.2.2.2.1⟩⟩

theorem rule84_v2fractional_complex : CRule.HoldsFX rule84.heads rule84 .complex :=
  ⟨by simp [Supported, rule84.heads], fun E _ => rule84_holdsF_of (FunLaws.complexWith E) (PowerIdentities.complexWith E) fun env hc => by
    simp only [rule84] at hc
    read_rule at hc
    exact ⟨hc.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2, quotientPower_complex E hc.2.2.2.1 hc.2.1 hc.2.2.1⟩⟩

theorem rule84_every_exponent_v2fractional_real : CRule.HoldsFX rule84_every_exponent.heads rule84_every_exponent .real :=
  ⟨by simp [Supported, rule84_every_exponent.heads], fun E _ => rule84_holdsF_of (FunLaws.realWith E) (PowerIdentities.realWith E) fun env hc => by
    simp only [rule84_every_exponent] at hc
    read_rule at hc
    exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, quotientPower_real E hc.2.1⟩⟩

theorem rule84_exponential_v2fractional_real : CRule.HoldsFX rule84_exponential.heads rule84_exponential .real := rule84_v2fractional_real

theorem rule84_exponential_v2fractional_complex : CRule.HoldsFX rule84_exponential.heads rule84_exponential .complex := rule84_v2fractional_complex

end OSR.Rubi.S7_3_6
