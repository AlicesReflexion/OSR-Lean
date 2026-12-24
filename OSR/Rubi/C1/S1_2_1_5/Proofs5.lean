module

public import OSR.Rubi.C1.S1_2_1_5.Proofs1
public import OSR.Toolkit.WeightedIntegral

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.5: proofs for every exponent -/

namespace OSR.Rubi.S1_2_1_5

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule3_weight [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule3.conditions rule3.body rule3.result rule3.integrals := by
  refine antiderivRecHoldsF_weight (by decide) (by decide) fun env hc x hF => ?_
  have hq := (L.cond env _).1 (hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul
      (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by
      simp [rule3]))
  have hp := (L.cond env _).1 (hc (.int (.var "p")) (by simp [rule3]))
  have h0 := (L.cond env _).1 (hc (.ne (.var "c") (.int 0)) (by simp [rule3]))
  simp only [rule3, L.read] at hF ⊢
  simp [Dom, val, CondVal, Expr.closed] at hq hp h0 hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
      env "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  obtain ⟨k, rfl⟩ := hp
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have e : a + b * x + c * x ^ 2 = c⁻¹ * (b * 2⁻¹ + c * x) ^ 2 := by
    field_simp; linear_combination -hq
  have h4 := L.pow.ne_zero _ _ h2
  rw [e] at h4
  have h5 : b * 2⁻¹ + c * x ≠ 0 := fun h => h4 (by rw [h]; simp)
  have h6 : P.pow (b * 2⁻¹ + c * x) (2 * k) = ((b * 2⁻¹ + c * x) ^ 2) ^ k := by
    rw [show (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) by push_cast; rfl, L.pow.pow_int, zpow_mul]; norm_cast
  have h7 : P.powDefined (b * 2⁻¹ + c * x) (2 * k) :=
    L.pow.defined_of_eq k (L.pow.int_defined _ k h5) (by ring)
  have h8 := zpow_ne_zero k h0
  refine ⟨⟨L.pow.int_defined _ k h0, by rwa [L.pow.pow_int]⟩, ⟨⟨h1, h7⟩, h3⟩, ?_,
      hasDerivAt_const _ _⟩
  rw [e, h6, L.pow.pow_int, L.pow.pow_int, mul_zpow, inv_zpow]
  field_simp

theorem rule3_fractional_real : rule3.HoldsF .real := rule3_weight Laws.real

theorem rule3_fractional_complex : rule3.HoldsF .complex := rule3_weight Laws.complex

theorem rule4_weight [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals := by
  refine antiderivRecHoldsF_weight (by decide) (by decide) fun env hc x hF => ?_
  have hq := (L.cond env _).1 (hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul
      (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by
      simp [rule4]))
  have hp := (L.cond env _).1 (hc (.int (.var "p")) (by simp [rule4]))
  have h0 := (L.cond env _).1 (hc (.ne (.var "c") (.int 0)) (by simp [rule4]))
  simp only [rule4, L.read] at hF ⊢
  simp [Dom, val, CondVal, Expr.closed] at hq hp h0 hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "g" = g,
      env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  obtain ⟨k, rfl⟩ := hp
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have e : a + b * x + c * x ^ 2 = c⁻¹ * (b * 2⁻¹ + c * x) ^ 2 := by
    field_simp; linear_combination -hq
  have h4 := L.pow.ne_zero _ _ h2
  rw [e] at h4
  have h5 : b * 2⁻¹ + c * x ≠ 0 := fun h => h4 (by rw [h]; simp)
  have h6 : P.pow (b * 2⁻¹ + c * x) (2 * k) = ((b * 2⁻¹ + c * x) ^ 2) ^ k := by
    rw [show (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) by push_cast; rfl, L.pow.pow_int, zpow_mul]; norm_cast
  have h7 : P.powDefined (b * 2⁻¹ + c * x) (2 * k) :=
    L.pow.defined_of_eq k (L.pow.int_defined _ k h5) (by ring)
  have h8 := zpow_ne_zero k h0
  refine ⟨⟨L.pow.int_defined _ k h0, by rwa [L.pow.pow_int]⟩, ⟨⟨h1, h7⟩, h3⟩, ?_,
      hasDerivAt_const _ _⟩
  rw [e, h6, L.pow.pow_int, L.pow.pow_int, mul_zpow, inv_zpow]
  field_simp

theorem rule4_fractional_real : rule4.HoldsF .real := rule4_weight Laws.real

theorem rule4_fractional_complex : rule4.HoldsF .complex := rule4_weight Laws.complex

end OSR.Rubi.S1_2_1_5
