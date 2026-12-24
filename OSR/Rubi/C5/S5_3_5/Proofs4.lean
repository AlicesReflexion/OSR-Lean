module

public import OSR.Rubi.C5.S5_3_5.Proofs
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.PowerWeight

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.5: proofs for every exponent -/

namespace OSR.Rubi.S5_3_5

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule5_nondegenerate_subst {𝕂 : Type} [RCLike 𝕂] {I : Interp 𝕂} {P : PowerExt I}
    (L : Laws I P) :
    AntiderivSubstHoldsF I P rule5_nondegenerate.x rule5_nondegenerate.conditions
        rule5_nondegenerate.body rule5_nondegenerate.result rule5_nondegenerate.integrals
        rule5_nondegenerate.substs := by
  refine antiderivSubstHoldsF_deriv (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have hq := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  have h0 := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 3) rfl))
  simp [Dom, val, CondVal] at hq h0
  refine ⟨fun _ => ((env "d"))⁻¹, fun v => (env "c") + (env "d") * v, fun v hF => ?_⟩
  simp only [rule5_nondegenerate, L.read] at hF ⊢
  simp [Dom, val, Expr.closed] at hF ⊢
  have e1 : (env "f") * ((env "c") + (env "d") * v) * ((env "d"))⁻¹ = (env "e") + (env "f") * v :=
      by
    rw [mul_inv_eq_iff_eq_mul₀ h0]; linear_combination -hq
  rw [e1]
  refine ⟨hasDerivAt_const _ _, fun E hE _ => ⟨by rw [hE "d" (by decide) (by decide)]; exact h0,
    hE "d" (by decide) (by decide)⟩, by
        tauto, (env "d"), by simpa using (hasStrictDerivAt_id v).const_mul (env "d"), h0, ?_⟩
  field_simp

theorem rule5_nondegenerate_fractional_complex : rule5_nondegenerate.HoldsF .complex :=
    rule5_nondegenerate_subst Laws.complex

theorem rule6_nondegenerate_subst {𝕂 : Type} [RCLike 𝕂] {I : Interp 𝕂} {P : PowerExt I}
    (L : Laws I P) :
    AntiderivSubstHoldsF I P rule6_nondegenerate.x rule6_nondegenerate.conditions
        rule6_nondegenerate.body rule6_nondegenerate.result rule6_nondegenerate.integrals
        rule6_nondegenerate.substs := by
  refine antiderivSubstHoldsF_deriv (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have hq := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  have h0 := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 3) rfl))
  simp [Dom, val, CondVal] at hq h0
  refine ⟨fun _ => ((env "d"))⁻¹, fun v => (env "c") + (env "d") * v, fun v hF => ?_⟩
  simp only [rule6_nondegenerate, L.read] at hF ⊢
  simp [Dom, val, Expr.closed] at hF ⊢
  have e1 : (env "f") * ((env "c") + (env "d") * v) * ((env "d"))⁻¹ = (env "e") + (env "f") * v :=
      by
    rw [mul_inv_eq_iff_eq_mul₀ h0]; linear_combination -hq
  rw [e1]
  refine ⟨hasDerivAt_const _ _, fun E hE _ => ⟨by rw [hE "d" (by decide) (by decide)]; exact h0,
    hE "d" (by decide) (by decide)⟩, by
        tauto, (env "d"), by simpa using (hasStrictDerivAt_id v).const_mul (env "d"), h0, ?_⟩
  field_simp

theorem rule6_nondegenerate_fractional_complex : rule6_nondegenerate.HoldsF .complex :=
    rule6_nondegenerate_subst Laws.complex

theorem rule10_nondegenerate_subst {𝕂 : Type} [RCLike 𝕂] {I : Interp 𝕂} {P : PowerExt I}
    (L : Laws I P) :
    AntiderivSubstHoldsF I P rule10_nondegenerate.x rule10_nondegenerate.conditions
        rule10_nondegenerate.body rule10_nondegenerate.result rule10_nondegenerate.integrals
        rule10_nondegenerate.substs := by
  refine antiderivSubstHoldsF_deriv (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have h0 := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 2) rfl))
  simp [Dom, val, CondVal] at h0
  refine ⟨fun _ => ((env "d"))⁻¹, fun v => (env "c") + (env "d") * v, fun v hF => ?_⟩
  simp only [rule10_nondegenerate, L.read] at hF ⊢
  simp [Dom, val, Expr.closed] at hF ⊢
  have e1 : ((env "d") * (env "e") + -((env "c") * (env "f"))) * ((env "d"))⁻¹ + (env "f") *
      ((env "c") + (env "d") * v) * ((env "d"))⁻¹ = (env "e") + (env "f") * v := by
    field_simp; ring
  rw [e1]
  refine ⟨hasDerivAt_const _ _, fun E hE _ => ⟨by rw [hE "d" (by decide) (by decide)]; exact h0,
    hE "d" (by decide) (by decide)⟩, by
        tauto, (env "d"), by simpa using (hasStrictDerivAt_id v).const_mul (env "d"), h0, ?_⟩
  field_simp

theorem rule10_nondegenerate_fractional_complex : rule10_nondegenerate.HoldsF .complex :=
    rule10_nondegenerate_subst Laws.complex

end OSR.Rubi.S5_3_5
