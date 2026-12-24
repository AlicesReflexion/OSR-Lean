module

public import OSR.Rubi.C3.S3_1_2.Proofs
public import OSR.Toolkit.FactorReduction
public import OSR.Toolkit.InverseFunctionPowers
public import OSR.Toolkit.WeightedIntegral

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.2: proofs for every exponent -/

namespace OSR.Rubi.S3_1_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- 3.1.2 #11 where `x ^ (m q)` has a value: `m q` is an integer, or `q` or `n` is not one, or
`d (-1) ^ q` is negative. -/
def rule11_nondegenerate : CRule := {rule11 with
  id := rule11.id ++ "_nondegenerate"
  conditions := [.or (.int (.app2 .mul (.var "m") (.var "q"))) (.or (.nint (.var "n")) (.or (.nint
      (.var "q"))
    (.gt (.int 0) (.app2 .mul (.var "d") (.pow (.int (-1)) (.var "q"))))))]}

theorem rule11_nondegenerate_weight (L : Laws I P) (C : OffCutPowers I P) :
    AntiderivRecHoldsF I P "x" rule11_nondegenerate.conditions rule11_nondegenerate.body
      rule11_nondegenerate.result rule11_nondegenerate.integrals := by
  refine antiderivRecHoldsF_weight (by decide) (by decide) fun env hc x hF => ?_
  have hb := (L.cond env _).1 (hc _ (by simp only [rule11_nondegenerate, List.mem_singleton]; rfl))
  simp only [rule11_nondegenerate, rule11, L.read] at hF ⊢
  simp [Dom, val, CondVal, Expr.closed] at hb hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n,
    env "p" = p, env "q" = q at *
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hF
  have h6 : P.powDefined x (m * q) := by
    rcases hb with h | h | h | h
    · exact C.product L h1 h2 (.inl h)
    · rcases C.all_or _ _ h3 with h7 | ⟨⟨k, h7⟩, -⟩
      · exact h7 _
      · exact absurd h7 (h k)
    · exact C.product L h1 h2 (.inr (.inl (by simpa using h)))
    · exact C.product L h1 h2 (.inr (.inr h.2))
  have h7 := L.alg.ne_zero _ _ h6
  refine ⟨⟨⟨h1, h2⟩, h6, h7⟩, ⟨h6, ⟨h3, h4⟩, h5⟩, by field_simp, nested_weight L h1 h2 h6⟩

theorem rule11_nondegenerate_fractional_real : rule11_nondegenerate.HoldsF .real :=
    rule11_nondegenerate_weight Laws.real OffCutPowers.real

theorem rule11_nondegenerate_fractional_complex : rule11_nondegenerate.HoldsF .complex :=
    rule11_nondegenerate_weight Laws.complex OffCutPowers.complex

theorem rule8_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule8.conditions rule8.body rule8.result rule8.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule8)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule8, Conds, CondVal, Doms, Dom, val, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Smooth] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "c" = c, env "n" = n at *
  obtain rfl := hc
  obtain ⟨H1, ⟨H2, H3⟩, H4⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1 * 1) (r := P.pow x n * x⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d * x) (e := n + -1 * 1 + -1) (r := P.pow (d * x) (n + -1 * 1) *
      (d * x)⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1 * 1 + -1) (r := P.pow x n * (x ^ 2)⁻¹) 1 (-2) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨hp1.1, ⟨H2, H3⟩, H4⟩, ⟨H1, hp1.1, mul_ne_zero ((L.pow_ne H2)) (inv_ne_zero
      ((L.pow.ne_zero _ _ H2)))⟩, fun ψ => ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H2)
  have hn1 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination x * h)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow x n = X1 at *
  generalize P.pow (d * x) (n + -1 * 1) = X2 at *
  generalize I.ln (c * X1) = X3 at *
  field_simp
  ring

theorem rule8_fractional_real : rule8.HoldsF .real := rule8_reduction Laws.real

theorem rule8_fractional_complex : rule8.HoldsF .complex := rule8_reduction Laws.complex

theorem rule7_nondegenerate_subst {𝕂 : Type} [RCLike 𝕂] {I : Interp 𝕂} {P : PowerExt I}
    (L : Laws I P) :
    AntiderivSubstHoldsF I P rule7_nondegenerate.x rule7_nondegenerate.conditions
        rule7_nondegenerate.body rule7_nondegenerate.result rule7_nondegenerate.integrals
        rule7_nondegenerate.substs := by
  refine antiderivSubstHoldsF_deriv (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have hq := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  have h0 := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 1) rfl))
  simp [Dom, val, CondVal] at hq h0
  refine ⟨fun _ => ((env "n"))⁻¹, fun v => P.pow v (env "n"), fun v hF => ?_⟩
  simp only [rule7_nondegenerate, L.read] at hF ⊢
  simp [Dom, val, Expr.closed] at hF ⊢
  obtain ⟨k₁, ⟨k₂, k₃⟩, k₄⟩ := hF
  have hv := L.pow.ne_zero _ _ k₂
  have hN := L.alg.ne_zero _ _ k₂
  have hd : HasStrictDerivAt (fun w => P.pow w (env "n")) ((env "n") * P.pow v
      (env "n") * v⁻¹) v := by
    simpa using hasStrictDerivAt_mul_pow L.pow k₂ 1
  refine ⟨hasDerivAt_const _ _, k₂, fun E hE _ => ⟨by rw [hE "n" (by decide) (by decide)]; exact h0,
    hE "n" (by decide) (by decide)⟩, ⟨k₃, k₄⟩, _,
    hd, mul_ne_zero (mul_ne_zero h0 hN) (inv_ne_zero hv), ?_⟩
  rw [hq, L.pow.pow_eq (p := (env "n")) (q := (env "n") + -1) (-1) hv (by push_cast; rfl),
      zpow_neg_one]
  field_simp

theorem rule7_nondegenerate_fractional_complex : rule7_nondegenerate.HoldsF .complex :=
    rule7_nondegenerate_subst Laws.complex

theorem rule9_fractional_real : CRule.HoldsF rule9 .real :=
  antiderivSubstHoldsF_near (by decide) fun env H₀ => by
    have hm : ∃ k : ℤ, (env "m") = k := RealRule.int (H₀ _ (List.mem_of_getElem? (i := 0) rfl))
    refine ⟨((env "c") ^ ((env "m") + 1))⁻¹, fun v => Real.log ((env "c") * v), fun v hF => ?_⟩
    dsimp only [rule9] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv,
      RealRule.def_funs, RealRule.def_ln, RealRule.def_pow, evalF, RealRule.casts, RealRule.pow_eq,
          RealRule.evals,
      Function.update_self, Function.update_of_ne, true_and, and_true, one_mul, ne_eq
      ] at hF ⊢
    have hF₀ := hF.self_of_nhds
    rw [show Interp.real.ln = Real.log from rfl] at hF₀ ⊢
    obtain ⟨k₁, k₂, k₃⟩ := hF₀
    have hc : (env "c") ≠ 0 := left_ne_zero_of_mul k₂.ne'
    have hv : v ≠ 0 := right_ne_zero_of_mul k₂.ne'
    have h1 : ∃ k : ℤ, (env "m") + 1 = k := hm.imp' (· + 1) fun k h => by push_cast; rw [h]
    have r := RealRule.rpow_ne (.inl h1) hc
    have e : Real.exp (((env "m") + 1) * Real.log ((env "c") * v)) = (env "c") ^ ((env "m") + 1) *
        (v ^ (env "m") * v) := by
      rw [mul_comm, ← Real.rpow_def_of_pos k₂, RealRule.mul_int h1, Real.rpow_add_one hv]
    refine ⟨⟨k₂, rfl⟩, fun E hE hx => ?_, k₃, _,
      (Real.hasStrictDerivAt_log k₂.ne').comp v ((hasStrictDerivAt_id v).const_mul (env "c")), ?_,
          ?_⟩
    · rw [hE "c" (by decide) (by decide), hE "m" (by decide) (by decide)]
      exact ⟨⟨.inr ⟨hc, h1⟩, r⟩, rfl⟩
    · simp [hc, hv]
    · rw [e]
      generalize (env "c") ^ ((env "m") + 1) = C at r ⊢
      generalize ((env "a") + (env "b") * Real.log ((env "c") * v)) ^ (env "p") = T
      field_simp

end OSR.Rubi.S3_1_2
