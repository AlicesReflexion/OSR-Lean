module

public import OSR.Toolkit.CutResultLaws
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.PowerIdentities

@[expose] public section

/-! # Exponentials of `arctan(w)` and `arctanh(w)` as powers of two conjugate factors

`exp(n arctanh(w)) = (1 + w)^(n/2) (1 - w)^(-n/2)`, and `exp(n arctan(w)) = (1 - i w)^(i n/2) (1 + i w)^(-i n/2)` off the cut of
`1 + w²`.  `ConjugatePowers` holds for both pairs of factors (`conjugatePowers_arctanh`, `conjugatePowers_arctan`), so the
identities below serve the rules of both functions. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- All powers of `A` and `B` have values, and a power of the product `Z = A B` is the product of the powers. -/
structure ConjugatePowers (P : PowerExt I) (A B Z : 𝕜) : Prop where
  base : Z = A * B
  left : ∀ p, P.powDefined A p
  right : ∀ p, P.powDefined B p
  prod : ∀ p, P.powDefined Z p ∧ P.pow Z p = P.pow A p * P.pow B p

/-- `(c V)^p = c^p V^p` for an integer `p` or `c > 0`. -/
theorem Laws.split_constant (L : Laws I P) (J : PowerIdentities I P) {c p U V : 𝕜} (hc : (∃ k : ℤ, p = k) ∨ I.lt 0 c)
    (c0 : c ≠ 0) (hU : U = c * V) (hd : P.powDefined U p) :
    P.powDefined c p ∧ P.powDefined V p ∧ P.pow U p = P.pow c p * P.pow V p := by
  have hV : P.powDefined V p := by
    rcases hc with ⟨k, rfl⟩ | hc
    · exact L.pow.int_defined _ _ fun h => L.pow.ne_zero _ _ hd (by rw [hU, h, mul_zero])
    · have := J.mul_pos _ _ _ (J.pos_inv _ hc) hd
      rwa [hU, inv_mul_cancel_left₀ c0] at this
  subst hU
  obtain ⟨h1, h2⟩ := L.alg.mul_base c V p hc hd hV
  exact ⟨h1, hV, h2⟩

theorem PowerIdentities.offLog (E : Ext ℂ) : PowerIdentities (offLog E) (offLogPower E) :=
  let J := PowerIdentities.complexWith E
  ⟨J.one, J.pos, J.pos_inv, J.mul_pos, J.inv, J.conj, J.shift, J.quot⟩

/-- `1 + w` and `1 - w`, with `exp(n arctanh(w))`. -/
theorem conjugatePowers_arctanh (L : FunLaws I P) (J : PowerIdentities I P) {w : 𝕜} (h : I.fnDefined .arctanh w) :
    ConjugatePowers P (1 + w) (1 + -w) (1 + -w ^ 2) ∧ ∀ n, I.exp (n * I.fn .arctanh w) =
      P.pow (1 + w) (n * 2⁻¹) * (P.pow (1 + -w) (n * 2⁻¹))⁻¹ := by
  have e : 1 + -w ^ 2 = (1 + w) * (1 - w) := by ring
  refine ⟨⟨by ring, fun p => (L.arctanh_pow w p h).1, fun p => (L.arctanh_pow w p h).2, fun p => ?_⟩, fun n =>
    (L.exp_arctanh_half n h).2.2.2⟩
  have := J.conj 1 w p J.one (L.arctanh_pow w p h).1 (by simpa [sub_eq_add_neg] using (L.arctanh_pow w p h).2)
  rwa [← e, sub_eq_add_neg] at this

/-- Two numbers with the sum 2, the first one in the upper half plane. -/
theorem arg_conjugate {u v : ℂ} (h : u + v = 2) (hu : 0 < u.im) :
    0 < Complex.arg u ∧ Complex.arg u < Real.pi ∧ -Real.pi < Complex.arg v ∧ Complex.arg v < 0 ∧
      Complex.arg u - Complex.arg v < Real.pi := by
  have hv : v.im = -u.im := by have := congrArg Complex.im h; simp at this; linarith
  have hr : v.re = 2 - u.re := by have := congrArg Complex.re h; simp at this; linarith
  have u0 : u ≠ 0 := fun h => by simp [h] at hu
  have v0 : v ≠ 0 := fun h => by simp [h] at hv; linarith
  have a1 : 0 < Complex.arg u := (Complex.arg_nonneg_iff.2 hu.le).lt_of_ne fun h => by
    have := (Complex.arg_eq_zero_iff.1 h.symm).2
    linarith
  have a2 : Complex.arg u < Real.pi := Complex.arg_lt_pi_iff.2 (.inr hu.ne')
  have a3 : Complex.arg v < 0 := Complex.arg_neg_iff.2 (by linarith)
  have a4 := Complex.neg_pi_lt_arg v
  refine ⟨a1, a2, a4, a3, not_le.1 fun hd => ?_⟩
  have s1 : Real.sin (Complex.arg u - Complex.arg v) = 2 * u.im / (‖u‖ * ‖v‖) := by
    rw [Real.sin_sub, Complex.sin_arg, Complex.sin_arg, Complex.cos_arg u0, Complex.cos_arg v0, hv, hr]
    have := norm_ne_zero_iff.2 u0
    have := norm_ne_zero_iff.2 v0
    field_simp
    ring
  have s2 : 0 < Real.sin (Complex.arg u - Complex.arg v) := by
    rw [s1]
    have := norm_pos_iff.2 u0
    have := norm_pos_iff.2 v0
    positivity
  have s3 := Real.sin_nonneg_of_nonneg_of_le_pi (x := Complex.arg u - Complex.arg v - Real.pi) (by linarith) (by linarith)
  rw [Real.sin_sub_pi] at s3
  linarith

/-- The two factors of `1 + w²` off its cut. -/
theorem slitPlane_conjugate {u v : ℂ} (hs : u + v = 2) (h : u * v ∈ Complex.slitPlane) :
    u ∈ Complex.slitPlane ∧ v ∈ Complex.slitPlane ∧
      Complex.arg u + Complex.arg v ∈ Set.Ioo (-Real.pi) Real.pi ∧
      Complex.arg u - Complex.arg v ∈ Set.Ioo (-Real.pi) Real.pi := by
  have hv : v.im = -u.im := by have := congrArg Complex.im hs; simp at this; linarith
  have hr : v.re = 2 - u.re := by have := congrArg Complex.re hs; simp at this; linarith
  rcases lt_trichotomy u.im 0 with h0 | h0 | h0
  · obtain ⟨h1, h2, h3, h4, h5⟩ := arg_conjugate (add_comm v u ▸ hs) (by linarith : 0 < v.im)
    exact ⟨.inr h0.ne, .inr (by linarith), ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · have h1 : 0 < u.re * v.re := by
      rcases h with h | h
      · simpa [h0] using h
      · simp [h0, hv] at h
    have h2 : 0 < u.re ∧ 0 < v.re := by
      rcases mul_pos_iff.1 h1 with h | h
      · exact h
      · linarith
    have e1 := Complex.arg_eq_zero_iff.2 ⟨h2.1.le, h0⟩
    have e2 := Complex.arg_eq_zero_iff.2 ⟨h2.2.le, by rw [hv, h0, neg_zero]⟩
    have := Real.pi_pos
    rw [e1, e2]
    exact ⟨.inl h2.1, .inl h2.2, by simpa using this, by simpa using this⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := arg_conjugate hs h0
    exact ⟨.inr h0.ne', .inr (by linarith), ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- `1 - i w` and `1 + i w`, with `exp(n arctan(w))`, off the cut of `1 + w²`. -/
theorem conjugatePowers_arctan (E : Ext ℂ) {w : ℂ} (h : 1 + w ^ 2 ∈ Complex.slitPlane) :
    ConjugatePowers (offLogPower E) (1 + -(Complex.I * w)) (1 + Complex.I * w) (1 + w ^ 2) ∧
      ∀ n k, k = Complex.I * n * 2⁻¹ → (offLog E).exp (n * (offLog E).arctan w) =
        (offLogPower E).pow (1 + -(Complex.I * w)) k * ((offLogPower E).pow (1 + Complex.I * w) k)⁻¹ := by
  have e : 1 + w ^ 2 = (1 + -(Complex.I * w)) * (1 + Complex.I * w) := by linear_combination w ^ 2 * Complex.I_sq
  obtain ⟨h1, h2, h3, h4⟩ := slitPlane_conjugate (u := 1 + -(Complex.I * w)) (v := 1 + Complex.I * w) (by ring) (e ▸ h)
  have n1 := Complex.slitPlane_ne_zero h1
  have n2 := Complex.slitPlane_ne_zero h2
  refine ⟨⟨e, fun _ => .inl h1, fun _ => .inl h2, fun p => ⟨.inl h, ?_⟩⟩, fun n k hk => ?_⟩
  · change (1 + w ^ 2) ^ p = (1 + -(Complex.I * w)) ^ p * (1 + Complex.I * w) ^ p
    rw [Complex.cpow_def_of_ne_zero n1, Complex.cpow_def_of_ne_zero n2, ← Complex.exp_add, e,
      Complex.cpow_def_of_ne_zero (mul_ne_zero n1 n2), Complex.log_mul n1 n2 ⟨h3.1, h3.2.le⟩]
    congr 1
    ring
  · change Complex.exp (n * Complex.arctan w) = (1 + -(Complex.I * w)) ^ k * ((1 + Complex.I * w) ^ k)⁻¹
    rw [Complex.cpow_def_of_ne_zero n1, Complex.cpow_def_of_ne_zero n2, ← Complex.exp_neg, ← Complex.exp_add,
      Complex.arctan, show 1 + w * Complex.I = 1 + Complex.I * w by ring,
      show 1 - w * Complex.I = 1 + -(Complex.I * w) by ring, div_eq_mul_inv (1 + Complex.I * w), Complex.log_mul n2 (inv_ne_zero n1) (by
        rw [Complex.arg_inv, ite_eq_right (fun h => absurd (Complex.mem_slitPlane_iff_arg.1 h1).1 (by simpa using h))]
        exact ⟨by linarith [h4.2], by linarith [h4.1]⟩),
      Complex.log_inv _ (Complex.mem_slitPlane_iff_arg.1 h1).1, hk]
    congr 1
    ring

/-- For an integer `k = i n/2` the exponential of `n arctan(w)` is a rational function of `w`, on the cut too. -/
theorem exp_arctan_int (E : Ext ℂ) {w n : ℂ} (h : w ≠ Complex.I ∧ w ≠ -Complex.I) (k : ℤ) (hk : Complex.I * n * 2⁻¹ = k) :
    1 + -(Complex.I * w) ≠ 0 ∧ 1 + Complex.I * w ≠ 0 ∧ (Interp.complex.withExt E).exp (n * (Interp.complex.withExt E).arctan w) =
      (1 + -(Complex.I * w)) ^ k * ((1 + Complex.I * w) ^ k)⁻¹ := by
  have n1 : 1 + -(Complex.I * w) ≠ 0 := fun e => h.2 (by linear_combination Complex.I * e + w * Complex.I_sq)
  have n2 : 1 + Complex.I * w ≠ 0 := fun e => h.1 (by linear_combination Complex.I * e * (-1) + w * Complex.I_sq)
  refine ⟨n1, n2, ?_⟩
  change Complex.exp (n * Complex.arctan w) = _
  rw [Complex.arctan, show n * (-Complex.I / 2 * Complex.log ((1 + w * Complex.I) / (1 - w * Complex.I))) =
    ((-k : ℤ) : ℂ) * Complex.log ((1 + w * Complex.I) / (1 - w * Complex.I)) by push_cast; rw [← hk]; ring,
    Complex.exp_int_mul, Complex.exp_log (div_ne_zero (by rwa [mul_comm]) (by rwa [mul_comm, sub_eq_add_neg])),
    show 1 + w * Complex.I = 1 + Complex.I * w by ring, show 1 - w * Complex.I = 1 + -(Complex.I * w) by ring,
    zpow_neg, div_zpow, inv_div, div_eq_mul_inv]

namespace ConjugatePowers

variable {A B Z : 𝕜}

/-- `Z^p A^k/B^k = A^(p + k) B^(p - k)`. -/
theorem both (h : ConjugatePowers P A B Z) (L : Laws I P) {p k r s : 𝕜} (hr : r = p + k) (hs : s = p + -k) :
    P.pow Z p * (P.pow A k * (P.pow B k)⁻¹) = P.pow A r * P.pow B s := by
  subst hr hs
  rw [(h.prod p).2, (L.alg.add _ _ _ (h.left p) (h.left k)).2,
    (L.alg.add _ _ _ (h.right p) (L.dom_neg (h.right k))).2, L.pow_neg (h.right k)]
  ring

/-- `Z^p A^k/B^k = Z^(p - k) A^(2 k)`. -/
theorem left_only (h : ConjugatePowers P A B Z) (L : Laws I P) {p k r s : 𝕜} (hr : r = p + -k) (hs : s = k + k) :
    P.pow Z p * (P.pow A k * (P.pow B k)⁻¹) = P.pow Z r * P.pow A s := by
  rw [h.both L rfl rfl, (h.prod r).2, hs, (L.alg.add _ _ _ (h.left k) (h.left k)).2,
    (L.alg.add _ _ _ (h.left p) (h.left k)).2, hr, (L.alg.add _ _ _ (h.left p) (L.dom_neg (h.left k))).2,
    L.pow_neg (h.left k)]
  have := L.pow_ne (h.left k)
  field_simp

/-- `Z^p A^k/B^k = Z^(p + k)/B^(2 k)`. -/
theorem right_only (h : ConjugatePowers P A B Z) (L : Laws I P) {p k r s : 𝕜} (hr : r = p + k) (hs : s = k + k) :
    P.pow Z p * (P.pow A k * (P.pow B k)⁻¹) = P.pow Z r * (P.pow B s)⁻¹ := by
  rw [h.both L rfl rfl, (h.prod r).2, hs, (L.alg.add _ _ _ (h.right k) (h.right k)).2,
    (L.alg.add _ _ _ (h.right p) (L.dom_neg (h.right k))).2, hr, (L.alg.add _ _ _ (h.right p) (h.right k)).2,
    L.pow_neg (h.right k)]
  have := L.pow_ne (h.right k)
  field_simp

/-- `A^k/B^k = A^(k + 1/2)/(B^(k - 1/2) √Z)`. -/
theorem root (h : ConjugatePowers P A B Z) (L : Laws I P) {k r s : 𝕜} (hr : r = k + 2⁻¹) (hs : s = k + -2⁻¹) :
    P.pow A k * (P.pow B k)⁻¹ = P.pow A r * (P.pow B s * I.root Z 2)⁻¹ := by
  have Z0 := L.pow.ne_zero _ _ (h.prod 1).1
  rw [← L.pow_half _ Z0, (h.prod _).2, hr, hs, (L.alg.add _ _ _ (h.left k) (h.left _)).2,
    (L.alg.add _ _ _ (h.right k) (L.dom_neg (h.right _))).2, L.pow_neg (h.right _)]
  have a0 := L.pow_ne (h.left 2⁻¹)
  have b0 := L.pow_ne (h.right 2⁻¹)
  have b1 := L.pow_ne (h.right k)
  generalize P.pow A 2⁻¹ = x, P.pow B 2⁻¹ = y, P.pow B k = z at *
  field_simp

/-- `√Z` has a value and is not 0. -/
theorem root_defined (h : ConjugatePowers P A B Z) (L : Laws I P) : I.rootDefined Z 2 ∧ I.root Z 2 ≠ 0 := by
  have Z0 := L.pow.ne_zero _ _ (h.prod 1).1
  exact ⟨L.root_of_half _ 2⁻¹ 1 (h.prod _).1 (by norm_num), L.pow_half _ Z0 ▸ L.pow_ne (h.prod _).1⟩

end ConjugatePowers

end OSR.Toolkit
