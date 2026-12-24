module

public import OSR.Rubi.C1.S1_2_3_2.Proofs1
public import OSR.Toolkit.PowerWeight

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.2: proofs for every exponent -/

namespace OSR.Rubi.S1_2_3_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule27_subst {𝕂 : Type} [RCLike 𝕂] {I : Interp 𝕂} {P : PowerExt I} (L : Laws I P) :
    AntiderivSubstHoldsF I P rule27.x rule27.conditions rule27.body rule27.result rule27.integrals
        rule27.substs := by
  refine antiderivSubstHoldsF_deriv (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have hn₂ := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  have hn := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 2) rfl))
  have hm := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 4) rfl))
  simp [Dom, val, CondVal] at hn₂ hn hm
  refine ⟨fun _ => -1, fun v => v⁻¹, fun v hF => ?_⟩
  simp only [rule27, L.read] at hF ⊢
  simp [Dom, val, Expr.closed] at hF ⊢
  obtain ⟨k, hm⟩ := hm
  obtain ⟨j, hn⟩ := hn
  have i1 : (2 : 𝕂) * j = ((2 * j : ℤ) : 𝕂) := by push_cast; rfl
  have i2 : -(j : 𝕂) = ((-j : ℤ) : 𝕂) := by push_cast; rfl
  have i3 : -((2 * j : ℤ) : 𝕂) = ((-(2 * j) : ℤ) : 𝕂) := by push_cast; rfl
  have i4 : (k : 𝕂) + 2 = ((k + 2 : ℤ) : 𝕂) := by push_cast; rfl
  simp only [hn₂, hn, hm] at hF ⊢
  simp only [i1, i2, i3, i4, L.pow.pow_int] at hF ⊢
  obtain ⟨k₁, -, k₄⟩ := hF
  have hv := L.pow.ne_zero _ _ k₁
  have hi := inv_ne_zero hv
  simp only [inv_zpow, zpow_neg, inv_inv]
  refine ⟨hasDerivAt_const _ _, hv, ⟨⟨⟨L.pow.int_defined _ _ hi, L.pow.int_defined _ _ hi⟩, k₄⟩,
    L.pow.int_defined _ _ hi, inv_ne_zero (zpow_ne_zero _ hv)⟩, _, hasStrictDerivAt_inv hv,
    neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 hv)), ?_⟩
  rw [zpow_add₀ hv, zpow_ofNat]
  field_simp

theorem rule27_fractional_real : rule27.HoldsF .real := rule27_subst Laws.real

theorem rule27_fractional_complex : rule27.HoldsF .complex := rule27_subst Laws.complex

end OSR.Rubi.S1_2_3_2
