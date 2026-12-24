module

public import OSR.Toolkit.CarriedIntegrand
public import OSR.Toolkit.LinearCombination

@[expose] public section

/-!
# The substitution `y = x ^ n` where `1/n` is an integer

Then `y ^ (w/n) = x ^ w` for every exponent `w`, over ℝ and over ℂ, since `x ^ n` is a principal root of `x` or of
`1/x`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

/-- `(v ^ n) ^ (w/n) = v ^ w` where `1/n` is an integer. -/
structure ReciprocalPower {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} (P : PowerExt I) : Prop where
  pow : ∀ (v n w : 𝕜) (z : ℤ), n ≠ 0 → n⁻¹ = z → P.powDefined v n → P.powDefined v w →
    P.powDefined (P.pow v n) (w * n⁻¹) ∧ P.pow (P.pow v n) (w * n⁻¹) = P.pow v w

private theorem int_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    (K : PowerCalc I P) (A : PowerAlg I P) {v n w : 𝕜} {j z : ℤ} (hn : n ≠ 0) (hz : n⁻¹ = z) (hw : w = j)
    (h : P.powDefined v n) :
    P.powDefined (P.pow v n) (w * n⁻¹) ∧ P.pow (P.pow v n) (w * n⁻¹) = P.pow v w := by
  have h1 := A.mul_int v n (j * z) h
  have h2 : w * n⁻¹ = ((j * z : ℤ) : 𝕜) := by rw [hw, hz]; push_cast; ring
  have h3 : n * ((j * z : ℤ) : 𝕜) = w := by rw [← h2]; field_simp
  rw [h3] at h1
  rw [h2, K.pow_int]
  exact ⟨K.int_defined _ _ (A.ne_zero _ _ h), h1.2.symm⟩

theorem ReciprocalPower.real : ReciprocalPower PowerExt.real where
  pow v n w z hn hz h hw := by
    rcases hw with hv | ⟨-, j, hj⟩
    · refine ⟨.inl (Real.rpow_pos_of_pos hv n), ?_⟩
      change (v ^ n) ^ (w * n⁻¹) = v ^ w
      rw [← Real.rpow_mul hv.le]
      congr 1
      field_simp
    · exact int_exponents PowerCalc.real PowerAlg.real hn hz hj h

theorem ReciprocalPower.complex : ReciprocalPower PowerExt.complex where
  pow v n w z hn hz h hw := by
    rcases hw with hv | ⟨-, j, hj⟩
    · have h0 := Complex.slitPlane_ne_zero hv
      have hz0 : z ≠ 0 := by
        rintro rfl
        exact inv_ne_zero hn (by simpa using hz)
      have h1 : (Complex.log v * n).im = v.arg * (z : ℝ)⁻¹ := by
        have : n = (((z : ℝ)⁻¹ : ℝ) : ℂ) := by rw [← inv_inv n, hz]; push_cast; rfl
        rw [this, Complex.im_mul_ofReal, Complex.log_im]
      have h2 : |(z : ℝ)⁻¹| ≤ 1 := by
        rw [abs_inv]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_abs hz0)
      have h3 : |v.arg| < Real.pi := by
        refine lt_of_le_of_ne (Complex.abs_arg_le_pi v) fun h => ?_
        rcases abs_eq Real.pi_pos.le |>.1 h with h | h
        · exact (Complex.mem_slitPlane_iff_arg.1 hv).1 h
        · exact (Complex.neg_pi_lt_arg v).ne' h
      have h4 : |(Complex.log v * n).im| < Real.pi := by
        rw [h1, abs_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) h2) h3
      have h5 := abs_lt.1 h4
      have h6 : v ^ n ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff_arg, Complex.cpow_def_of_ne_zero h0]
        refine ⟨?_, Complex.exp_ne_zero _⟩
        rw [← Complex.log_im, Complex.log_exp h5.1 h5.2.le]
        exact h5.2.ne
      refine ⟨.inl h6, ?_⟩
      change (v ^ n) ^ (w * n⁻¹) = v ^ w
      rw [← Complex.cpow_mul _ h5.1 h5.2.le]
      congr 1
      field_simp
    · exact int_exponents PowerCalc.complex PowerAlg.complex hn hz hj h

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} {env : String → 𝕜} {v : 𝕜}
  {x n m j : String}

/-- `1/n` is an integer. -/
theorem reciprocal_int (K : PowerCalc I P)
    (hk : CondF I P env (.int (.app2 .mul (.int 1) (.pow (.var n) (.int (-1)))))) : ∃ z : ℤ, (env n)⁻¹ = z := by
  obtain ⟨-, k, hk⟩ := hk
  have hk := (I.toInt?_eq _ _).1 hk
  simp only [evalF, Int.cast_one, Int.cast_neg, K.pow_neg_one, one_mul] at hk
  exact ⟨k, hk⟩

/-- `x ^ j = y ^ (j/n)`. -/
theorem Agree.power_reciprocal (K : PowerCalc I P) (R : ReciprocalPower P) (hv : P.powDefined v (env n))
    (hk : ∃ z : ℤ, (env n)⁻¹ = z) (hn : env n ≠ 0) (hjx : j ≠ x := by decide) (hnx : n ≠ x := by decide) :
    Agree I P (Function.update env x v) (Function.update env x (P.pow v (env n)))
      (.pow (.var x) (.var j)) (.pow (.var x) (.app2 .mul (.var j) (.pow (.var n) (.int (-1))))) := by
  obtain ⟨z, hz⟩ := hk
  intro h
  have hj : P.powDefined v (env j) := by simpa [DefinedF, evalF, hjx] using h
  have h1 := R.pow v (env n) (env j) z hn hz hv hj
  simp [DefinedF, evalF, hjx, hnx, hn, K.pow_neg_one, h1]

/-- `x ^ m = y ^ ((m + 1)/n - 1) x ^ (n - 1)`. -/
theorem Carry.power_reciprocal (K : PowerCalc I P) (A : PowerAlg I P) (R : ReciprocalPower P)
    (hv : P.powDefined v (env n)) (hk : ∃ z : ℤ, (env n)⁻¹ = z) (hn : env n ≠ 0) (hmx : m ≠ x := by decide)
    (hnx : n ≠ x := by decide) :
    Carry I P (P.pow v (env n - 1)) (Function.update env x v)
      (Function.update env x (P.pow v (env n))) (.pow (.var x) (.var m))
      (.pow (.var x) (.app2 .add
        (.app2 .mul (.app2 .add (.var m) (.int 1)) (.pow (.var n) (.int (-1))))
        (.app2 .mul (.int (-1)) (.int 1)))) := by
  obtain ⟨z, hz⟩ := hk
  intro h
  have hj : P.powDefined v (env m) := by simpa [DefinedF, evalF, hmx] using h
  have hv0 := K.ne_zero _ _ hv
  have hy := A.ne_zero _ _ hv
  have h1 := R.pow v (env n) (env m + 1) z hn hz hv (by simpa using K.shift_defined _ _ 1 hj)
  have h2 : P.pow v (env m) =
      P.pow (P.pow v (env n)) ((env m + 1) * (env n)⁻¹ + -1) * P.pow v (env n - 1) := by
    rw [← sub_eq_add_neg, K.pow_sub_one _ hy, h1.2, K.pow_sub_one _ hv0,
      K.pow_eq (q := env m + 1) 1 hv0 (by push_cast; rfl), zpow_one]
    field_simp
  have h3 : P.powDefined (P.pow v (env n)) ((env m + 1) * (env n)⁻¹ + -1) := by
    simpa using K.shift_defined _ _ (-1) h1.1
  simp [DefinedF, evalF, hmx, hnx, hn, K.pow_neg_one, h2, h3]

end OSR.Toolkit
