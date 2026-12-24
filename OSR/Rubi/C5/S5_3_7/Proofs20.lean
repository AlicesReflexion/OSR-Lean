module

public import OSR.Rubi.C5.S5_3_7.Proofs1
public import OSR.Rubi.C5.S5_3_7.Proofs2
public import OSR.Toolkit.ArctanHalf
public import OSR.Toolkit.LinearCombination

@[expose] public section

/-!
# Rubi section 5.3.7: `arctan (v ± √(v² + 1))` and `arctan (1/(v ± √(v² + 1)))`, over ℂ

Both hold wherever the integrand has a value: nothing has to be left out.
-/

namespace OSR.Rubi.S5_3_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Where the square root has a value, and `v² + 1` is not zero. -/
theorem half_arctan_complex {v s : ℂ} (hs : s ^ 2 = 1) (hr : Interp.complex.rootDefined (v ^ 2 + 1) 2) (h0 : v ^ 2 + 1 ≠ 0) :
    Interp.complex.arctanDefined v ∧
      Interp.complex.arctan (v + s * Interp.complex.root (v ^ 2 + 1) 2) =
        Interp.complex.pi * s * 4⁻¹ + 2⁻¹ * Interp.complex.arctan v ∧
      Interp.complex.arctan (v + s * Interp.complex.root (v ^ 2 + 1) 2)⁻¹ =
        Interp.complex.pi * s * 4⁻¹ - 2⁻¹ * Interp.complex.arctan v := by
  obtain ⟨h1, h2, h3, h4⟩ := arctan_add_root hs (hr.2.resolve_right h0)
  exact ⟨⟨h1, h2⟩, h3, h4⟩

theorem rule25_fractional_complex : rule25.HoldsF .complex := by
  have L := Laws.complex
  change AntiderivRecHoldsF Interp.complex PowerExt.complex "x" rule25.conditions rule25.body rule25.result rule25.integrals
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule25, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, ite_true, ite_false, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "u" = u, env "v" = v, env "s" = s, env "w" = w at *
  obtain ⟨hs, rfl⟩ := hc
  obtain ⟨hr, hA⟩ := hF
  obtain ⟨h1, h2, -⟩ := half_arctan_complex hs hr fun h0 => by
    have h3 := L.root_sq _ hr
    rw [h0] at h3
    have h4 : Interp.complex.root 0 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 h3
    rw [h0, h4, mul_zero, add_zero] at hA
    exact mul_ne_zero (sub_ne_zero.2 hA.1) (sub_ne_zero.2 hA.2) (by linear_combination h0 - Complex.I_sq)
  exact ⟨h1, by rw [h2]; ring⟩

theorem rule26_fractional_complex : rule26.HoldsF .complex := by
  have L := Laws.complex
  change AntiderivRecHoldsF Interp.complex PowerExt.complex "x" rule26.conditions rule26.body rule26.result rule26.integrals
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule26, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, ite_true, ite_false, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "u" = u, env "v" = v, env "s" = s, env "w" = w at *
  obtain ⟨hs, rfl⟩ := hc
  obtain ⟨⟨hr, hz⟩, hA⟩ := hF
  obtain ⟨h1, -, h2⟩ := half_arctan_complex hs hr fun h0 => by
    have h3 := L.root_sq _ hr
    rw [h0] at h3
    have h4 : Interp.complex.root 0 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 h3
    rw [h0, h4, mul_zero, add_zero] at hA hz
    have h5 : v⁻¹ ^ 2 = -1 := by
      rw [inv_pow, show v ^ 2 = -1 by linear_combination h0, inv_neg, inv_one]
    exact mul_ne_zero (sub_ne_zero.2 hA.1) (sub_ne_zero.2 hA.2) (by linear_combination h5 - Complex.I_sq)
  exact ⟨h1, by rw [h2]; ring⟩

end OSR.Rubi.S5_3_7
