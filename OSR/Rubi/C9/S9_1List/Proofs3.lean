module

public import OSR.Rubi.C9.S9_1List.Proofs
public import OSR.Toolkit.WeightedIntegral

@[expose] public section
noncomputable section

/-! # Rubi section 9.1List: proofs for every exponent -/

namespace OSR.Rubi.S9_1List

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule27_weight [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule27.conditions listRule27.body listRule27.result
        listRule27.integrals := by
  refine antiderivRecHoldsF_weight (by decide) (by decide) fun env hc x hF => ?_
  have hq := (L.cond env _).1 (hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul
      (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by
      simp [listRule27]))
  have hp := (L.cond env _).1 (hc (.int (.var "p")) (by simp [listRule27]))
  have h0 := (L.cond env _).1 (hc (.ne (.var "c") (.int 0)) (by simp [listRule27]))
  have hn := (L.cond env _).1 (hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by
      simp [listRule27]))
  simp only [listRule27, L.read] at hF ⊢
  simp [Dom, val, CondVal, Expr.closed] at hq hp h0 hn hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "n2" = n2, env "p" = p,
      env "u" = u at *
  obtain ⟨k, rfl⟩ := hp
  subst hn
  obtain ⟨⟨h1, h3⟩, h2⟩ := hF
  have hz := (L.alg.mul_int _ _ 2 h1).2
  rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at hz
  rw [hz] at h2 ⊢
  generalize P.pow x n = y at *
  have e : a + b * y + c * y ^ (2 : ℤ) = c⁻¹ * (b * 2⁻¹ + c * y) ^ 2 := by
    field_simp; norm_cast; linear_combination -hq
  have h4 := L.pow.ne_zero _ _ h2
  rw [e] at h4
  have h5 : b * 2⁻¹ + c * y ≠ 0 := fun h => h4 (by rw [h]; simp)
  have h6 : P.pow (b * 2⁻¹ + c * y) (2 * k) = ((b * 2⁻¹ + c * y) ^ 2) ^ k := by
    rw [show (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) by push_cast; rfl, L.pow.pow_int, zpow_mul]; norm_cast
  have h7 : P.powDefined (b * 2⁻¹ + c * y) (2 * k) :=
    L.pow.defined_of_eq k (L.pow.int_defined _ k h5) (by ring)
  have h8 := zpow_ne_zero k h0
  refine ⟨⟨L.pow.int_defined _ k h0, by rwa [L.pow.pow_int]⟩, ⟨h1, h7⟩, ?_, hasDerivAt_const _ _⟩
  rw [e, h6, L.pow.pow_int, L.pow.pow_int, mul_zpow, inv_zpow]
  field_simp

theorem listRule27_fractional_real : listRule27.HoldsF .real := listRule27_weight Laws.real

theorem listRule27_fractional_complex : listRule27.HoldsF .complex := listRule27_weight Laws.complex

end OSR.Rubi.S9_1List
