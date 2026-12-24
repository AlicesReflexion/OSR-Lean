module

public import OSR.Rubi.C3.S3_4.Proofs2
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.PowerWeight

@[expose] public section
noncomputable section

/-! # Rubi section 3.4: proofs for every exponent -/

namespace OSR.Rubi.S3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule39_nondegenerate_subst {𝕂 : Type} [RCLike 𝕂] {I : Interp 𝕂} {P : PowerExt I}
    (L : Laws I P) :
    AntiderivSubstHoldsF I P rule39_nondegenerate.x rule39_nondegenerate.conditions
        rule39_nondegenerate.body rule39_nondegenerate.result rule39_nondegenerate.integrals
        rule39_nondegenerate.substs := by
  refine antiderivSubstHoldsF_deriv (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have h0 := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 3) rfl))
  simp [Dom, val, CondVal] at h0
  refine ⟨fun _ => ((env "g"))⁻¹, fun v => (env "f") + (env "g") * v, fun v hF => ?_⟩
  simp only [rule39_nondegenerate, L.read] at hF ⊢
  simp [Dom, val, Expr.closed] at hF ⊢
  refine ⟨hasDerivAt_const _ _, fun E hE _ => ⟨by rw [hE "g" (by decide) (by decide)]; exact h0,
    hE "g" (by decide) (by decide)⟩, by
        tauto, (env "g"), by simpa using (hasStrictDerivAt_id v).const_mul (env "g"), h0, ?_⟩
  field_simp

theorem rule39_nondegenerate_fractional_complex : rule39_nondegenerate.HoldsF .complex :=
    rule39_nondegenerate_subst Laws.complex

end OSR.Rubi.S3_4
