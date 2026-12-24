module

public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Toolkit.LawsWithHeads

@[expose] public section

/-! # `arctan(z) + arctan(1/z)` is `π/2` or `-π/2` -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Where both arctangents have a value, off their cuts over ℂ, their sum is `π/2` or `-π/2`. -/
def ArctanSum {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) : Prop :=
  ∀ z, z ≠ 0 → I.arctanDefined z → I.arctanDefined z⁻¹ →
    2 * (I.arctan z + I.arctan z⁻¹) = I.pi ∨ 2 * (I.arctan z + I.arctan z⁻¹) = -I.pi

theorem ArctanSum.realWith (E : Ext ℝ) : ArctanSum (Interp.real.withExt E) := fun z h0 _ _ => by
  change 2 * (Real.arctan z + Real.arctan z⁻¹) = Real.pi ∨ 2 * (Real.arctan z + Real.arctan z⁻¹) = -Real.pi
  rcases lt_or_gt_of_ne h0 with h | h
  · right
    rw [Real.arctan_inv_of_neg h]
    ring
  · left
    rw [Real.arctan_inv_of_pos h]
    ring

theorem ArctanSum.offLog (E : Ext ℂ) : ArctanSum (offLog E) := fun z h0 h1 h2 => by
  obtain ⟨a1, a2⟩ := arctan_argument_mem h1
  obtain ⟨b1, b2⟩ := arctan_argument_mem h2
  change 2 * (Complex.arctan z + Complex.arctan z⁻¹) = (Real.pi : ℂ) ∨
    2 * (Complex.arctan z + Complex.arctan z⁻¹) = -(Real.pi : ℂ)
  simp only [Complex.arctan]
  generalize hA : (1 + z * Complex.I) / (1 - z * Complex.I) = A at *
  generalize hB : (1 + z⁻¹ * Complex.I) / (1 - z⁻¹ * Complex.I) = B at *
  have hAB : A * B = -1 := by
    have b3 : z - Complex.I ≠ 0 := fun h => b1 (by
      rw [sub_eq_zero.1 h, inv_mul_cancel₀ Complex.I_ne_zero, sub_self])
    have e1 : 1 + z⁻¹ * Complex.I = z⁻¹ * (z + Complex.I) := by field_simp
    have e2 : 1 - z⁻¹ * Complex.I = z⁻¹ * (z - Complex.I) := by field_simp
    rw [← hA, ← hB, e1, e2, mul_div_mul_left _ _ (inv_ne_zero h0), div_mul_div_comm,
      div_eq_iff (mul_ne_zero a1 b3)]
    linear_combination (2 * z) * Complex.I_sq
  have hexp : Complex.exp (Complex.log A + Complex.log B) = Complex.exp (Real.pi * Complex.I) := by
    rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero a2),
      Complex.exp_log (Complex.slitPlane_ne_zero b2), hAB, Complex.exp_pi_mul_I]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
  have him := congrArg Complex.im hn
  simp only [Complex.add_im, Complex.log_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
    Complex.I_re, Complex.intCast_re, Complex.intCast_im, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat] at him
  have p := Real.pi_pos
  have k1 : -Real.pi < A.arg := Complex.neg_pi_lt_arg A
  have k2 : A.arg < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi A) (Complex.mem_slitPlane_iff_arg.1 a2).1
  have k3 : -Real.pi < B.arg := Complex.neg_pi_lt_arg B
  have k4 : B.arg < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi B) (Complex.mem_slitPlane_iff_arg.1 b2).1
  have him : A.arg + B.arg = Real.pi * (1 + 2 * n) := by linarith
  have n1 : (n : ℝ) < 1 := by
    by_contra h
    nlinarith
  have n2 : (-2 : ℝ) < n := by
    by_contra h
    nlinarith
  have n1 : n < 1 := by exact_mod_cast n1
  have n2 : -2 < n := by exact_mod_cast n2
  obtain rfl | rfl : n = 0 ∨ n = -1 := by omega
  · left
    push_cast at hn
    linear_combination (-Complex.I) * hn - (Real.pi : ℂ) * Complex.I_sq
  · right
    push_cast at hn
    linear_combination (-Complex.I) * hn + (Real.pi : ℂ) * Complex.I_sq

end OSR.Toolkit
