module

public import OSR.Rubi.C6.S6_7_8.Proofs1
public import OSR.Toolkit.WeightedIntegral

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.8: proofs for every exponent -/

namespace OSR.Rubi.S6_7_8

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `t (c x ^ n) ^ k / (2 x ^ (n k))` is a constant for an integer `k`. -/
theorem log_weight (L : Laws I P) {c n x : 𝕜} (k : ℤ) (t : 𝕜) (h : P.powDefined x n) (hc : c ≠ 0) :
    P.powDefined (c * P.pow x n) k ∧ P.powDefined x (k * n) ∧ P.pow x (k * n) ≠ 0 ∧
      HasDerivAt (fun w => t * P.pow (c * P.pow w n) k * ((P.pow w (k * n))⁻¹ * 2⁻¹)) 0 x := by
  have h0 := L.alg.ne_zero _ _ h
  have h1 := L.alg.mul_int x n k h
  rw [mul_comm] at h1
  refine ⟨L.pow.int_defined _ k (mul_ne_zero hc h0), h1.1, L.alg.ne_zero _ _ h1.1, ?_⟩
  refine (hasDerivAt_const x (t * c ^ k * 2⁻¹)).congr_of_eventuallyEq ?_
  filter_upwards [L.pow.defined_nhds _ _ h] with w hw
  have h2 := (L.alg.mul_int w n k hw).2
  rw [mul_comm] at h2
  rw [h2, L.pow.pow_int, mul_zpow]
  have := zpow_ne_zero k (L.alg.ne_zero _ _ hw)
  field_simp

theorem rule27_nondegenerate_weight [CharZero 𝕜] (L : Laws I P) (X : PowExp I P)
    (H : ∀ u, I.lnDefined u → u ≠ 0) : AntiderivRecHoldsF I P "x" rule27_nondegenerate.conditions
        rule27_nondegenerate.body rule27_nondegenerate.result rule27_nondegenerate.integrals := by
  refine antiderivRecHoldsF_weight₂ (by decide) (by decide) (by decide)
      (by decide) fun env hc x hF => ?_
  have hb := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  simp only [rule27_nondegenerate, Lp52LogWeights.sinhFixed, Lp52LogWeights.fixRule,
      Lp52LogWeights.mkRule, Lp52LogWeights.body, Lp52LogWeights.result, Lp52LogWeights.ints,
      Lp52LogWeights.residual, Lp52LogWeights.coeff, Lp52LogWeights.zpowE, Lp52LogWeights.bd,
      Lp52LogWeights.signed, Lp52LogWeights.weight, Lp52LogWeights.angle, Lp52LogWeights.y,
      Lp52LogWeights.yp, Lp52LogWeights.guard, Lp52LogWeights.mul, Lp52LogWeights.add,
      Lp52LogWeights.pow, Lp52LogWeights.ln, Lp52LogWeights.exp, Lp52LogWeights.v,
      Lp52LogWeights.neg1, L.read] at hb hF ⊢
  simp [Dom, val, CondVal, Expr.closed] at hb hF ⊢
  clear hc
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "g" = g, env "h" = h, env "m" = m, env "n" = n, env "q" = q at *
  obtain ⟨k, hk⟩ := hb
  obtain ⟨⟨hm, hq⟩, ⟨hn, hl⟩, -⟩ := hF
  have hW := H _ hl
  have hc := left_ne_zero_of_mul hW
  have ea : d * (a + b * I.ln (c * P.pow x n)) = a * d + k * I.ln (c * P.pow x n) := by
    rw [← hk]; ring
  have e1 := X _ (k : 𝕜) hl
  have w1 := log_weight L k (I.exp (a * d)) hn hc
  have w2 := log_weight L (-k) (I.exp (-(a * d))) hn hc
  have z1 := zpow_ne_zero k hW
  push_cast at w2
  rw [hk]
  simp only [← neg_mul] at w2 ⊢
  refine ⟨⟨⟨⟨hn, w2.1⟩, w2.2.1, w2.2.2.1⟩, ⟨⟨hn, w1.1⟩, w1.2.1, w1.2.2.1⟩, ⟨w2.2.1, hm, hq⟩,
      w1.2.1, hm, hq⟩, ?_,
    by simpa using w2.2.2.2.fun_neg, w1.2.2.2⟩
  have r1 := w1.2.2.1
  have r2 := w2.2.2.1
  have e2 : P.pow (c * P.pow x n) (-(k : 𝕜)) = (P.pow (c * P.pow x n) k)⁻¹ := by
    have := L.pow.pow_int (c * P.pow x n) (-k)
    push_cast at this
    rw [this, L.pow.pow_int, zpow_neg]
  rw [ea, L.fn.sinh_exp, L.fn.exp_add, ← e1, neg_mul a d, L.fn.exp_neg, e2]
  have r3 := L.fn.exp_ne (a * d)
  rw [L.pow.pow_int]
  rw [neg_mul (k : 𝕜) n] at r2 ⊢
  field_simp
  ring

theorem rule27_nondegenerate_fractional_real : rule27_nondegenerate.HoldsF .real :=
    rule27_nondegenerate_weight Laws.real PowExp.real fun _ h => ne_of_gt h

theorem rule27_nondegenerate_fractional_complex : rule27_nondegenerate.HoldsF .complex :=
    rule27_nondegenerate_weight Laws.complex PowExp.complex fun _ h => h

theorem rule28_nondegenerate_weight [CharZero 𝕜] (L : Laws I P) (X : PowExp I P)
    (H : ∀ u, I.lnDefined u → u ≠ 0) : AntiderivRecHoldsF I P "x" rule28_nondegenerate.conditions
        rule28_nondegenerate.body rule28_nondegenerate.result rule28_nondegenerate.integrals := by
  refine antiderivRecHoldsF_weight₂ (by decide) (by decide) (by decide)
      (by decide) fun env hc x hF => ?_
  have hb := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  simp only [rule28_nondegenerate, Lp52LogWeights.coshFixed, Lp52LogWeights.fixRule,
      Lp52LogWeights.mkRule, Lp52LogWeights.body, Lp52LogWeights.result, Lp52LogWeights.ints,
      Lp52LogWeights.residual, Lp52LogWeights.coeff, Lp52LogWeights.zpowE, Lp52LogWeights.bd,
      Lp52LogWeights.signed, Lp52LogWeights.weight, Lp52LogWeights.angle, Lp52LogWeights.y,
      Lp52LogWeights.yp, Lp52LogWeights.guard, Lp52LogWeights.mul, Lp52LogWeights.add,
      Lp52LogWeights.pow, Lp52LogWeights.ln, Lp52LogWeights.exp, Lp52LogWeights.v,
      Lp52LogWeights.neg1, L.read] at hb hF ⊢
  simp [Dom, val, CondVal, Expr.closed] at hb hF ⊢
  clear hc
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "g" = g, env "h" = h, env "m" = m, env "n" = n, env "q" = q at *
  obtain ⟨k, hk⟩ := hb
  obtain ⟨⟨hm, hq⟩, ⟨hn, hl⟩, -⟩ := hF
  have hW := H _ hl
  have hc := left_ne_zero_of_mul hW
  have ea : d * (a + b * I.ln (c * P.pow x n)) = a * d + k * I.ln (c * P.pow x n) := by
    rw [← hk]; ring
  have e1 := X _ (k : 𝕜) hl
  have w1 := log_weight L k (I.exp (a * d)) hn hc
  have w2 := log_weight L (-k) (I.exp (-(a * d))) hn hc
  have z1 := zpow_ne_zero k hW
  push_cast at w2
  rw [hk]
  simp only [← neg_mul] at w2 ⊢
  refine ⟨⟨⟨⟨hn, w2.1⟩, w2.2.1, w2.2.2.1⟩, ⟨⟨hn, w1.1⟩, w1.2.1, w1.2.2.1⟩, ⟨w2.2.1, hm, hq⟩,
      w1.2.1, hm, hq⟩, ?_,
    w2.2.2.2, w1.2.2.2⟩
  have r1 := w1.2.2.1
  have r2 := w2.2.2.1
  have e2 : P.pow (c * P.pow x n) (-(k : 𝕜)) = (P.pow (c * P.pow x n) k)⁻¹ := by
    have := L.pow.pow_int (c * P.pow x n) (-k)
    push_cast at this
    rw [this, L.pow.pow_int, zpow_neg]
  rw [ea, L.fn.cosh_exp, L.fn.exp_add, ← e1, neg_mul a d, L.fn.exp_neg, e2]
  have r3 := L.fn.exp_ne (a * d)
  rw [L.pow.pow_int]
  rw [neg_mul (k : 𝕜) n] at r2 ⊢
  field_simp
  ring

theorem rule28_nondegenerate_fractional_real : rule28_nondegenerate.HoldsF .real :=
    rule28_nondegenerate_weight Laws.real PowExp.real fun _ h => ne_of_gt h

theorem rule28_nondegenerate_fractional_complex : rule28_nondegenerate.HoldsF .complex :=
    rule28_nondegenerate_weight Laws.complex PowExp.complex fun _ h => h

end OSR.Rubi.S6_7_8
