module

public import OSR.Rubi.C1.S1_3_1.Stated3
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.3.1: proofs of the rules with wider conditions -/

namespace OSR.Rubi.S1_3_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule4_u_complexCoefficients_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule4_u_complexCoefficients.conditions rule4_u_complexCoefficients.body rule4_u_complexCoefficients.result rule4_u_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule4_u_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  obtain ⟨-, ⟨k, rfl⟩, hb, hd, -, hWd, hW0⟩ := hc
  have dW : P.powDefined (-9 * a * d ^ 2 + I.root 3 2 * d * I.root (4 * b ^ 3 * d + 27 * a ^ 2 * d ^ 2) 2) 3⁻¹ := by
    rcases hWd.2 with ⟨n, hn, -⟩ | h
    · exfalso
      have h1 : ((3 * n : ℤ) : 𝕜) = (1 : ℤ) := by push_cast; rw [← hn]; norm_num
      have h2 : 3 * n = 1 := by exact_mod_cast h1
      omega
    · exact h
  have hs : I.rootDefined 3 2 := by tauto
  have hR : I.rootDefined (4 * b ^ 3 * d + 27 * a ^ 2 * d ^ 2) 2 := by tauto
  have hs2 := L.root_sq _ hs
  have hR2 := L.root_sq _ hR
  have hq := L.pow_root dW 3 (by norm_num)
  have q0 := L.pow_ne dW
  have d2 := L.pow_of_pos (p := 1 * 3⁻¹) (L.lt_ofNat 2)
  have d3 := L.pow_of_pos (p := 1 * 3⁻¹) (L.lt_ofNat 3)
  have d9 := L.pow_of_pos (p := 1 * 3⁻¹) (L.lt_ofNat 9)
  have d6 := L.pow_of_pos (p := 1 * 3⁻¹) (L.lt_ofNat 6)
  have d18 := L.pow_of_pos (p := 1 * 3⁻¹) (L.lt_ofNat 18)
  have d12 := L.pow_of_pos (p := 1 * 3⁻¹) (L.lt_ofNat 12)
  have hα := L.pow_root d2 3 (by norm_num)
  have hβ := L.pow_root d3 3 (by norm_num)
  have a0 := L.pow_ne d2
  have b0 := L.pow_ne d3
  have e9 := (L.scale 3 3 (1 * 3⁻¹) (.inr (L.lt_ofNat 3))
    (by rw [show (3 : 𝕜) * 3 = 9 by norm_num]; exact d9)).2.2
  have e6 := (L.scale 2 3 (1 * 3⁻¹) (.inr (L.lt_ofNat 2))
    (by rw [show (2 : 𝕜) * 3 = 6 by norm_num]; exact d6)).2.2
  have e18 := (L.scale 2 9 (1 * 3⁻¹) (.inr (L.lt_ofNat 2))
    (by rw [show (2 : 𝕜) * 9 = 18 by norm_num]; exact d18)).2.2
  have e12 := (L.scale 2 6 (1 * 3⁻¹) (.inr (L.lt_ofNat 2))
    (by rw [show (2 : 𝕜) * 6 = 12 by norm_num]; exact d12)).2.2
  rw [show (3 : 𝕜) * 3 = 9 by norm_num] at e9
  rw [show (2 : 𝕜) * 3 = 6 by norm_num] at e6
  rw [show (2 : 𝕜) * 9 = 18 by norm_num, e9] at e18
  rw [show (2 : 𝕜) * 6 = 12 by norm_num, e6] at e12
  have h30 : (3 : 𝕜) ≠ 0 := by norm_num
  have n1 := mul_ne_zero h30 q0
  have n2 := L.pow_ne d18
  have n3 := mul_ne_zero h30 (pow_ne_zero 2 q0)
  have n4 := mul_ne_zero h30 (L.pow_ne d12)
  have n5 := mul_ne_zero b0 q0
  simp only [hs, hR, dW, d2, d3, d18, d12, n1, n2, n3, n4, n5, or_true, true_and, and_true,
    not_false_eq_true]
  rw [e18, e12]
  generalize P.pow 2 (1 * 3⁻¹) = α at *
  generalize P.pow 3 (1 * 3⁻¹) = β at *
  have hW2 : (-9 * a * d ^ 2 + I.root 3 2 * d * I.root (4 * b ^ 3 * d + 27 * a ^ 2 * d ^ 2) 2) ^ 2 +
      18 * a * d ^ 2 * (-9 * a * d ^ 2 + I.root 3 2 * d *
        I.root (4 * b ^ 3 * d + 27 * a ^ 2 * d ^ 2) 2) = 12 * b ^ 3 * d ^ 3 := by
    linear_combination d ^ 2 * I.root (4 * b ^ 3 * d + 27 * a ^ 2 * d ^ 2) 2 ^ 2 * hs2 +
      3 * d ^ 2 * hR2
  generalize -9 * a * d ^ 2 + I.root 3 2 * d * I.root (4 * b ^ 3 * d + 27 * a ^ 2
      * d ^ 2) 2 = W at *
  generalize P.pow W 3⁻¹ = q at *
  obtain ⟨S, hS⟩ : ∃ S, S = α * (β * β) * b * d * (3 * q)⁻¹ := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = q * (α * (β * β))⁻¹ := ⟨_, rfl⟩
  have e1 : S * T = b * d * 3⁻¹ := by rw [hS, hT]; field_simp
  have e2 : S ^ 3 = 2 * b ^ 3 * d ^ 3 * (3 * W)⁻¹ := by
    rw [show S ^ 3 = α ^ 3 * β ^ 3 * β ^ 3 * b ^ 3 * d ^ 3 * (27 * q ^ 3)⁻¹ by
      rw [hS]; field_simp; ring, hα, hβ, hq]
    field_simp
    ring
  have e3 : T ^ 3 = W * 18⁻¹ := by
    rw [show T ^ 3 = q ^ 3 * (α ^ 3 * β ^ 3 * β ^ 3)⁻¹ by rw [hT]; field_simp, hα, hβ, hq]
    norm_num
  have W0 : W ≠ 0 := hq ▸ pow_ne_zero 3 q0
  have e4 : S ^ 3 - T ^ 3 = a * d ^ 2 := by
    rw [e2, e3]
    field_simp
    linear_combination -3 * hW2
  have e5 : α * (α * β) * b ^ 2 * d ^ 2 * (3 * q ^ 2)⁻¹ = S ^ 2 := by
    rw [hS]
    field_simp
    linear_combination -hβ
  have e6 : q ^ 2 * (3 * (α * (α * β)))⁻¹ = T ^ 2 := by
    rw [hT]
    field_simp
    linear_combination hβ
  have e7 : α * b * d * (β * q)⁻¹ = S := by
    rw [hS]
    field_simp
    linear_combination -hβ
  have e8 : (S + -T + d * x) * (b * d * 3⁻¹ + S ^ 2 + T ^ 2 + -1 * d * (S + -T) * x +
      d ^ 2 * x ^ 2) = d ^ 2 * (a + b * x + d * x ^ 3) := by
    linear_combination e4 + (2 * d * x - (S - T)) * e1
  have e9 : -1 * q * (α * (β * β))⁻¹ = -T := by rw [hT]; ring
  have h1 := L.pow.ne_zero _ _ hF
  obtain ⟨h2, h3⟩ := mul_ne_zero_iff.1 (e8 ▸ mul_ne_zero (pow_ne_zero 2 hd) h1)
  rw [← hS, e9, e5, e6, e7]
  have p1 := L.int_pow (e := (k : 𝕜)) k h2 rfl rfl
  have p2 := L.int_pow (e := (k : 𝕜)) k h3 rfl rfl
  have p3 := L.int_pow (e := (k : 𝕜)) k h1 rfl rfl
  have p4 := L.int_pow (v := d) (e := 2 * (k : 𝕜)) (2 * k) hd (by push_cast; ring) rfl
  have h4 := zpow_ne_zero (2 * k) hd
  have h5 := congrArg (· ^ k) e8
  simp only [mul_zpow] at h5
  have e10 : (d ^ 2) ^ k = d ^ (2 * k) := by rw [zpow_mul, zpow_ofNat]
  rw [e10] at h5
  rw [p1.2, p2.2, p3.2, p4.2]
  refine ⟨⟨p1.1, p2.1⟩, ⟨p4.1, h4⟩, ?_⟩
  generalize (S + -T + d * x) ^ k = A at *
  generalize (b * d * 3⁻¹ + S ^ 2 + T ^ 2 + -1 * d * (S + -T) * x + d ^ 2 * x ^ 2) ^ k = B at *
  generalize d ^ (2 * k) = D at *
  rw [one_mul, inv_mul_eq_div, div_eq_iff h4]
  linear_combination h5

theorem rule4_u_complexCoefficients_fractional_real : rule4_u_complexCoefficients.HoldsF .real := rule4_u_complexCoefficients_linear NearLaws.real

theorem rule4_u_complexCoefficients_fractional_complex : rule4_u_complexCoefficients.HoldsF .complex := rule4_u_complexCoefficients_linear NearLaws.complex

theorem rule15_complexCoefficients_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule15_complexCoefficients.conditions rule15_complexCoefficients.body rule15_complexCoefficients.result rule15_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule15_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "d" = d,
      env "p" = p at *
  obtain ⟨-, ⟨k, rfl⟩, -, -, -, -, hb, hd, hWd, hW0⟩ := hc
  have dW : P.powDefined (-9 * a * d ^ 2 + I.root 3 2 * d * I.root (4 * b ^ 3 * d + 27 * a ^ 2 * d ^ 2) 2) 3⁻¹ := by
    rcases hWd.2 with ⟨n, hn, -⟩ | h
    · exfalso
      have h1 : ((3 * n : ℤ) : 𝕜) = (1 : ℤ) := by push_cast; rw [← hn]; norm_num
      have h2 : 3 * n = 1 := by exact_mod_cast h1
      omega
    · exact h
  have hs : I.rootDefined 3 2 := by tauto
  have hR : I.rootDefined (4 * b ^ 3 * d + 27 * a ^ 2 * d ^ 2) 2 := by tauto
  obtain ⟨h0, hF⟩ := hF
  have hs2 := L.root_sq _ hs
  have hR2 := L.root_sq _ hR
  have hq := L.pow_root dW 3 (by norm_num)
  have q0 := L.pow_ne dW
  have d2 := L.pow_of_pos (p := 1 * 3⁻¹) (L.lt_ofNat 2)
  have d3 := L.pow_of_pos (p := 1 * 3⁻¹) (L.lt_ofNat 3)
  have d9 := L.pow_of_pos (p := 1 * 3⁻¹) (L.lt_ofNat 9)
  have d6 := L.pow_of_pos (p := 1 * 3⁻¹) (L.lt_ofNat 6)
  have d18 := L.pow_of_pos (p := 1 * 3⁻¹) (L.lt_ofNat 18)
  have d12 := L.pow_of_pos (p := 1 * 3⁻¹) (L.lt_ofNat 12)
  have hα := L.pow_root d2 3 (by norm_num)
  have hβ := L.pow_root d3 3 (by norm_num)
  have a0 := L.pow_ne d2
  have b0 := L.pow_ne d3
  have e9 := (L.scale 3 3 (1 * 3⁻¹) (.inr (L.lt_ofNat 3))
    (by rw [show (3 : 𝕜) * 3 = 9 by norm_num]; exact d9)).2.2
  have e6 := (L.scale 2 3 (1 * 3⁻¹) (.inr (L.lt_ofNat 2))
    (by rw [show (2 : 𝕜) * 3 = 6 by norm_num]; exact d6)).2.2
  have e18 := (L.scale 2 9 (1 * 3⁻¹) (.inr (L.lt_ofNat 2))
    (by rw [show (2 : 𝕜) * 9 = 18 by norm_num]; exact d18)).2.2
  have e12 := (L.scale 2 6 (1 * 3⁻¹) (.inr (L.lt_ofNat 2))
    (by rw [show (2 : 𝕜) * 6 = 12 by norm_num]; exact d12)).2.2
  rw [show (3 : 𝕜) * 3 = 9 by norm_num] at e9
  rw [show (2 : 𝕜) * 3 = 6 by norm_num] at e6
  rw [show (2 : 𝕜) * 9 = 18 by norm_num, e9] at e18
  rw [show (2 : 𝕜) * 6 = 12 by norm_num, e6] at e12
  have h30 : (3 : 𝕜) ≠ 0 := by norm_num
  have n1 := mul_ne_zero h30 q0
  have n2 := L.pow_ne d18
  have n3 := mul_ne_zero h30 (pow_ne_zero 2 q0)
  have n4 := mul_ne_zero h30 (L.pow_ne d12)
  have n5 := mul_ne_zero b0 q0
  simp only [hs, hR, dW, d2, d3, d18, d12, n1, n2, n3, n4, n5, or_true, true_and, and_true,
    not_false_eq_true]
  rw [e18, e12]
  generalize P.pow 2 (1 * 3⁻¹) = α at *
  generalize P.pow 3 (1 * 3⁻¹) = β at *
  have hW2 : (-9 * a * d ^ 2 + I.root 3 2 * d * I.root (4 * b ^ 3 * d + 27 * a ^ 2 * d ^ 2) 2) ^ 2 +
      18 * a * d ^ 2 * (-9 * a * d ^ 2 + I.root 3 2 * d *
        I.root (4 * b ^ 3 * d + 27 * a ^ 2 * d ^ 2) 2) = 12 * b ^ 3 * d ^ 3 := by
    linear_combination d ^ 2 * I.root (4 * b ^ 3 * d + 27 * a ^ 2 * d ^ 2) 2 ^ 2 * hs2 +
      3 * d ^ 2 * hR2
  generalize -9 * a * d ^ 2 + I.root 3 2 * d * I.root (4 * b ^ 3 * d + 27 * a ^ 2
      * d ^ 2) 2 = W at *
  generalize P.pow W 3⁻¹ = q at *
  obtain ⟨S, hS⟩ : ∃ S, S = α * (β * β) * b * d * (3 * q)⁻¹ := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = q * (α * (β * β))⁻¹ := ⟨_, rfl⟩
  have e1 : S * T = b * d * 3⁻¹ := by rw [hS, hT]; field_simp
  have e2 : S ^ 3 = 2 * b ^ 3 * d ^ 3 * (3 * W)⁻¹ := by
    rw [show S ^ 3 = α ^ 3 * β ^ 3 * β ^ 3 * b ^ 3 * d ^ 3 * (27 * q ^ 3)⁻¹ by
      rw [hS]; field_simp; ring, hα, hβ, hq]
    field_simp
    ring
  have e3 : T ^ 3 = W * 18⁻¹ := by
    rw [show T ^ 3 = q ^ 3 * (α ^ 3 * β ^ 3 * β ^ 3)⁻¹ by rw [hT]; field_simp, hα, hβ, hq]
    norm_num
  have W0 : W ≠ 0 := hq ▸ pow_ne_zero 3 q0
  have e4 : S ^ 3 - T ^ 3 = a * d ^ 2 := by
    rw [e2, e3]
    field_simp
    linear_combination -3 * hW2
  have e5 : α * (α * β) * b ^ 2 * d ^ 2 * (3 * q ^ 2)⁻¹ = S ^ 2 := by
    rw [hS]
    field_simp
    linear_combination -hβ
  have e6 : q ^ 2 * (3 * (α * (α * β)))⁻¹ = T ^ 2 := by
    rw [hT]
    field_simp
    linear_combination hβ
  have e7 : α * b * d * (β * q)⁻¹ = S := by
    rw [hS]
    field_simp
    linear_combination -hβ
  have e8 : (S + -T + d * x) * (b * d * 3⁻¹ + S ^ 2 + T ^ 2 + -1 * d * (S + -T) * x +
      d ^ 2 * x ^ 2) = d ^ 2 * (a + b * x + d * x ^ 3) := by
    linear_combination e4 + (2 * d * x - (S - T)) * e1
  have e9 : -1 * q * (α * (β * β))⁻¹ = -T := by rw [hT]; ring
  have h1 := L.pow.ne_zero _ _ hF
  obtain ⟨h2, h3⟩ := mul_ne_zero_iff.1 (e8 ▸ mul_ne_zero (pow_ne_zero 2 hd) h1)
  rw [← hS, e9, e5, e6, e7]
  have p1 := L.int_pow (e := (k : 𝕜)) k h2 rfl rfl
  have p2 := L.int_pow (e := (k : 𝕜)) k h3 rfl rfl
  have p3 := L.int_pow (e := (k : 𝕜)) k h1 rfl rfl
  have p4 := L.int_pow (v := d) (e := 2 * (k : 𝕜)) (2 * k) hd (by push_cast; ring) rfl
  have h4 := zpow_ne_zero (2 * k) hd
  have h5 := congrArg (· ^ k) e8
  simp only [mul_zpow] at h5
  have e10 : (d ^ 2) ^ k = d ^ (2 * k) := by rw [zpow_mul, zpow_ofNat]
  rw [e10] at h5
  rw [p1.2, p2.2, p3.2, p4.2]
  refine ⟨⟨⟨h0, p1.1⟩, p2.1⟩, ⟨p4.1, h4⟩, ?_⟩
  generalize (S + -T + d * x) ^ k = A at *
  generalize (b * d * 3⁻¹ + S ^ 2 + T ^ 2 + -1 * d * (S + -T) * x + d ^ 2 * x ^ 2) ^ k = B at *
  generalize d ^ (2 * k) = D at *
  rw [one_mul, inv_mul_eq_div, div_eq_iff h4]
  linear_combination P.pow (e + f * x) m * h5

theorem rule15_complexCoefficients_fractional_real : rule15_complexCoefficients.HoldsF .real := rule15_complexCoefficients_linear NearLaws.real

theorem rule15_complexCoefficients_fractional_complex : rule15_complexCoefficients.HoldsF .complex := rule15_complexCoefficients_linear NearLaws.complex

end OSR.Rubi.S1_3_1
