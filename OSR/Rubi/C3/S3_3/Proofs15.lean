module

public import OSR.Rubi.C3.S3_3.Proofs1
public import OSR.Rubi.C3.S3_3.Proofs2
public import OSR.Rubi.C3.S3_3.Proofs3
public import OSR.Toolkit.PowerWeight

@[expose] public section
noncomputable section

/-! # Rubi section 3.3: proofs for every exponent -/

namespace OSR.Rubi.S3_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule24_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule24.conditions rule24.body rule24.result rule24.integrals := by
  refine L.reduction (derivative% rule24) rfl (by decide) fun env hc x hF => ?_
  simp only [rule24, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, Smooth] at hc hF ⊢
  generalize env "m" = m, env "f" = f, env "g" = g, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "p" = p at *
  obtain ⟨rfl, k1, hi1⟩ := hc
  obtain rfl : m = (k1 : 𝕜) := by linear_combination hi1
  obtain ⟨⟨H1, H2, H3⟩, ⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H1)
      (by ring) (rfl)
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H1)
  have hn1 : f * x + g ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by
    rw [show f + g * x⁻¹ = (f * x + g) * (1 / x) by field_simp, h, zero_mul])
  have hz1 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H1) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.int_pow (v := f + g * x⁻¹) (e := (k1 : 𝕜)) (r := (f * x + g) ^ k1 * (x ^ k1)⁻¹) k1
      (L.pow.ne_zero _ _ H3)
      (by ring) (by
      rw [show f + g * x⁻¹ = (f * x + g) * x ^ (-1 : ℤ) by
          field_simp, mul_zpow, ← zpow_mul x, show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hn2 : g + f * x ≠ 0 := fun h => hn1 (by linear_combination h)
  have hp3 := L.int_pow (v := g + f * x) (e := (k1 : 𝕜)) (r := (f * x + g) ^ k1) k1 (hn2)
      (by ring) (by
      rw [show g + f * x = (f * x + g) by ring, ])
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨hp3.1, ⟨H4, H5⟩, H6⟩, ?_⟩
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H1))
  generalize P.pow (d + e * x) n = X1 at *
  generalize x ^ k1 = X2 at *
  generalize (f * x + g) ^ k1 = X3 at *
  generalize I.ln (c * X1) = X4 at *
  generalize P.pow (a + b * X4) p = X5 at *
  field_simp

theorem rule24_fractional_real : rule24.HoldsF .real := rule24_reduction Laws.real

theorem rule24_fractional_complex : rule24.HoldsF .complex := rule24_reduction Laws.complex

theorem rule1_nondegenerate_subst {𝕂 : Type} [RCLike 𝕂] {I : Interp 𝕂} {P : PowerExt I}
    (L : Laws I P) :
    AntiderivSubstHoldsF I P rule1_nondegenerate.x rule1_nondegenerate.conditions
        rule1_nondegenerate.body rule1_nondegenerate.result rule1_nondegenerate.integrals
        rule1_nondegenerate.substs := by
  refine antiderivSubstHoldsF_deriv (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have h0 := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  simp [Dom, val, CondVal] at h0
  refine ⟨fun _ => ((env "e"))⁻¹, fun v => (env "d") + (env "e") * v, fun v hF => ?_⟩
  simp only [rule1_nondegenerate, L.read] at hF ⊢
  simp [Dom, val, Expr.closed] at hF ⊢
  refine ⟨hasDerivAt_const _ _, fun E hE _ => ⟨by rw [hE "e" (by decide) (by decide)]; exact h0,
    hE "e" (by decide) (by decide)⟩, by
        tauto, (env "e"), by simpa using (hasStrictDerivAt_id v).const_mul (env "e"), h0, ?_⟩
  field_simp

theorem rule1_nondegenerate_fractional_complex : rule1_nondegenerate.HoldsF .complex :=
    rule1_nondegenerate_subst Laws.complex

theorem rule2_nondegenerate_subst {𝕂 : Type} [RCLike 𝕂] {I : Interp 𝕂} {P : PowerExt I}
    (L : Laws I P) :
    AntiderivSubstHoldsF I P rule2_nondegenerate.x rule2_nondegenerate.conditions
        rule2_nondegenerate.body rule2_nondegenerate.result rule2_nondegenerate.integrals
        rule2_nondegenerate.substs := by
  refine antiderivSubstHoldsF_deriv (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have hq := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  have h0 := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 1) rfl))
  have h1 := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 2) rfl))
  simp [Dom, val, CondVal] at hq h0 h1
  refine ⟨fun _ => ((env "e"))⁻¹, fun v => (env "d") + (env "e") * v, fun v hF => ?_⟩
  simp only [rule2_nondegenerate, L.read] at hF ⊢
  simp [Dom, val, Expr.closed] at hF ⊢
  have e1 : (env "f") * ((env "d") + (env "e") * v) * ((env "d"))⁻¹ = (env "f") + (env "g") * v :=
      by
    rw [mul_inv_eq_iff_eq_mul₀ h1]; linear_combination v * hq
  rw [e1]
  refine ⟨hasDerivAt_const _ _, fun E hE _ => ⟨by rw [hE "e" (by decide) (by decide)]; exact h0,
    hE "e" (by decide) (by decide)⟩, by
        tauto, (env "e"), by simpa using (hasStrictDerivAt_id v).const_mul (env "e"), h0, ?_⟩
  field_simp

theorem rule2_nondegenerate_fractional_complex : rule2_nondegenerate.HoldsF .complex :=
    rule2_nondegenerate_subst Laws.complex

theorem rule23_nondegenerate_subst {𝕂 : Type} [RCLike 𝕂] {I : Interp 𝕂} {P : PowerExt I}
    (L : Laws I P) :
    AntiderivSubstHoldsF I P rule23_nondegenerate.x rule23_nondegenerate.conditions
        rule23_nondegenerate.body rule23_nondegenerate.result rule23_nondegenerate.integrals
        rule23_nondegenerate.substs := by
  refine antiderivSubstHoldsF_deriv (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have hq := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  have h0 := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 6) rfl))
  simp [Dom, val, CondVal] at hq h0
  refine ⟨fun _ => ((env "e"))⁻¹, fun v => (env "d") + (env "e") * v, fun v hF => ?_⟩
  simp only [rule23_nondegenerate, L.read] at hF ⊢
  simp [Dom, val, Expr.closed] at hF ⊢
  have e1 : (env "g") * ((env "d") + (env "e") * v) * ((env "e"))⁻¹ = (env "f") + (env "g") * v :=
      by
    rw [mul_inv_eq_iff_eq_mul₀ h0]; linear_combination -hq
  have e2 : ((env "e") * (env "h") + -((env "d") * (env "i"))) * ((env "e"))⁻¹ + (env "i") *
      ((env "d") + (env "e") * v) * ((env "e"))⁻¹ = (env "h") + (env "i") * v := by
    field_simp; ring
  rw [e1, e2]
  refine ⟨hasDerivAt_const _ _, fun E hE _ => ⟨by rw [hE "e" (by decide) (by decide)]; exact h0,
    hE "e" (by decide) (by decide)⟩, by
        tauto, (env "e"), by simpa using (hasStrictDerivAt_id v).const_mul (env "e"), h0, ?_⟩
  field_simp

theorem rule23_nondegenerate_fractional_complex : rule23_nondegenerate.HoldsF .complex :=
    rule23_nondegenerate_subst Laws.complex

theorem rule47_nondegenerate_subst {𝕂 : Type} [RCLike 𝕂] {I : Interp 𝕂} {P : PowerExt I}
    (L : Laws I P) :
    AntiderivSubstHoldsF I P rule47_nondegenerate.x rule47_nondegenerate.conditions
        rule47_nondegenerate.body rule47_nondegenerate.result rule47_nondegenerate.integrals
        rule47_nondegenerate.substs := by
  refine antiderivSubstHoldsF_deriv (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have hq := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  have h0 := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 2) rfl))
  have h1 := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 1) rfl))
  simp [Dom, val, CondVal] at hq h0 h1
  refine ⟨fun _ => ((env "e"))⁻¹, fun v => (env "d") + (env "e") * v, fun v hF => ?_⟩
  simp only [rule47_nondegenerate, L.read] at hF ⊢
  simp [Dom, val, Expr.closed] at hF ⊢
  have e1 : (env "k") * ((env "d") + (env "e") * v) * ((env "d"))⁻¹ = (env "k") + (env "l") * v :=
      by
    rw [mul_inv_eq_iff_eq_mul₀ h1]; linear_combination v * hq
  have e2 : ((env "e") * (env "i") + -((env "d") * (env "j"))) * ((env "e"))⁻¹ + (env "j") *
      ((env "d") + (env "e") * v) * ((env "e"))⁻¹ = (env "i") + (env "j") * v := by
    field_simp; ring
  rw [e1, e2]
  refine ⟨hasDerivAt_const _ _, fun E hE _ => ⟨by rw [hE "e" (by decide) (by decide)]; exact h0,
    hE "e" (by decide) (by decide)⟩, by
        tauto, (env "e"), by simpa using (hasStrictDerivAt_id v).const_mul (env "e"), h0, ?_⟩
  field_simp

theorem rule47_nondegenerate_fractional_complex : rule47_nondegenerate.HoldsF .complex :=
    rule47_nondegenerate_subst Laws.complex

theorem rule56_nondegenerate_subst {𝕂 : Type} [RCLike 𝕂] {I : Interp 𝕂} {P : PowerExt I}
    (L : Laws I P) :
    AntiderivSubstHoldsF I P rule56_nondegenerate.x rule56_nondegenerate.conditions
        rule56_nondegenerate.body rule56_nondegenerate.result rule56_nondegenerate.integrals
        rule56_nondegenerate.substs := by
  refine antiderivSubstHoldsF_deriv (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have h0 := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 1) rfl))
  simp [Dom, val, CondVal] at h0
  refine ⟨fun _ => ((env "l"))⁻¹, fun v => (env "k") + (env "l") * v, fun v hF => ?_⟩
  simp only [rule56_nondegenerate, L.read] at hF ⊢
  simp [Dom, val, Expr.closed] at hF ⊢
  have e1 : ((env "d") * (env "l") + -((env "e") * (env "k"))) * ((env "l"))⁻¹ + (env "e") *
      ((env "k") + (env "l") * v) * ((env "l"))⁻¹ = (env "d") + (env "e") * v := by
    field_simp; ring
  have e2 : ((env "i") * (env "l") + -((env "j") * (env "k"))) * ((env "l"))⁻¹ + (env "j") *
      ((env "k") + (env "l") * v) * ((env "l"))⁻¹ = (env "i") + (env "j") * v := by
    field_simp; ring
  rw [e1, e2]
  refine ⟨hasDerivAt_const _ _, fun E hE _ => ⟨by rw [hE "l" (by decide) (by decide)]; exact h0,
    hE "l" (by decide) (by decide)⟩, by
        tauto, (env "l"), by simpa using (hasStrictDerivAt_id v).const_mul (env "l"), h0, ?_⟩
  field_simp

theorem rule56_nondegenerate_fractional_complex : rule56_nondegenerate.HoldsF .complex :=
    rule56_nondegenerate_subst Laws.complex

end OSR.Rubi.S3_3
