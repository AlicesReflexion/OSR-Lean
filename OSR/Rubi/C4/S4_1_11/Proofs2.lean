module

public import OSR.Rubi.C4.S4_1_11.Proofs

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.11: proofs for every exponent -/

namespace OSR.Rubi.S4_1_11

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule19_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule19.conditions rule19.body rule19.result rule19.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp [rule19, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n,
      env "p" = p at *
  obtain ⟨⟨k, rfl⟩, -, ⟨j, rfl⟩, -⟩ := hc
  obtain ⟨h1, -, h2⟩ := hF
  have hx := L.pow.ne_zero _ _ h1
  have h3 := L.pow.ne_zero _ _ h2
  have e1 : (-(j : 𝕜)) = ((-j : ℤ) : 𝕜) := by push_cast; rfl
  have e2 : m + (j : 𝕜) * k = m + ((j * k : ℤ) : 𝕜) := by push_cast; rfl
  simp only [e1, e2, L.pow.pow_int, L.pow.pow_add_int _ _ _ hx] at h3 ⊢
  have hj := zpow_ne_zero j hx
  have e3 : a + b * x ^ j = x ^ j * (b + a * x ^ (-j)) := by rw [zpow_neg]; field_simp; ring
  rw [e3] at h3 ⊢
  refine ⟨⟨L.pow.shift_defined _ _ _ h1, L.pow.int_defined _ _ hx, L.pow.int_defined _ _
      (right_ne_zero_of_mul h3)⟩, ?_⟩
  rw [mul_zpow, zpow_mul]
  exact .inl (by ring)

theorem rule19_fractional_real : rule19.HoldsF .real := rule19_linear Laws.real

theorem rule19_fractional_complex : rule19.HoldsF .complex := rule19_linear Laws.complex

theorem rule20_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule20.conditions rule20.body rule20.result rule20.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp [rule20, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n,
      env "p" = p at *
  obtain ⟨⟨k, rfl⟩, -, ⟨j, rfl⟩, -⟩ := hc
  obtain ⟨h1, -, h2⟩ := hF
  have hx := L.pow.ne_zero _ _ h1
  have h3 := L.pow.ne_zero _ _ h2
  have e1 : (-(j : 𝕜)) = ((-j : ℤ) : 𝕜) := by push_cast; rfl
  have e2 : m + (j : 𝕜) * k = m + ((j * k : ℤ) : 𝕜) := by push_cast; rfl
  simp only [e1, e2, L.pow.pow_int, L.pow.pow_add_int _ _ _ hx] at h3 ⊢
  have hj := zpow_ne_zero j hx
  have e3 : a + b * x ^ j = x ^ j * (b + a * x ^ (-j)) := by rw [zpow_neg]; field_simp; ring
  rw [e3] at h3 ⊢
  refine ⟨⟨L.pow.shift_defined _ _ _ h1, L.pow.int_defined _ _ hx, L.pow.int_defined _ _
      (right_ne_zero_of_mul h3)⟩, ?_⟩
  rw [mul_zpow, zpow_mul]
  exact .inl (by ring)

theorem rule20_fractional_real : rule20.HoldsF .real := rule20_linear Laws.real

theorem rule20_fractional_complex : rule20.HoldsF .complex := rule20_linear Laws.complex

end OSR.Rubi.S4_1_11
