module

public import OSR.Rubi.C9.S9_4.Stated
public import OSR.Toolkit.DefinedCondition
public import OSR.Toolkit.ErrorIntegrals
public import OSR.Toolkit.SubstitutionPowers
public import OSR.Toolkit.LinearCombinationSums
public import OSR.Toolkit.RootOfUnitySums

@[expose] public section
noncomputable section

/-! # Rubi section 9.4: `∫ 1/(a + b v^n) dx` as a sum over the roots of unity -/

namespace OSR.Rubi.S9_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Filter Topology

theorem listRule19_v2fractional_complex : CRule.HoldsFX listRule19.heads listRule19 .complex :=
  ⟨by simp [Supported, listRule19.heads, imaginaryUnit, finiteSum], fun E hE => by
    have L := Laws.complexWith E
    have hS := hE finiteSum (by simp [listRule19.heads]) _ rfl
    obtain ⟨i1, i2⟩ := imaginaryUnit_complex (by simp [listRule19.heads]) hE
    refine L.linear (by decide) fun env hc x hF => ?_
    simp only [listRule19] at hc hF ⊢
    read_powers at hc hF ⊢
    simp only [withHoles, String.reduceEq, ite_true, ite_false]
    read_rule
    have h2 : (Interp.complex.withExt E).toInt? 2 = some 2 := toInt_nat _ 2 (by norm_num)
    simp only [toInt?_neg_one, h2, Option.some.injEq, exists_eq_left', Int.reduceNeg, Int.reduceLT, forall_const,
      IsEmpty.forall_iff, true_and, and_true, zpow_neg, true_or, zpow_ofNat, pow_one, L.pow.pow_neg_one] at hc hF ⊢
    obtain ⟨⟨m, hm⟩, n0, ⟨r1, pr⟩, b0, hr⟩ := hc
    obtain ⟨⟨v1, pv⟩, hu⟩ := hF
    obtain ⟨K, K0, hK⟩ := (PolyLaws.complexWith E).pos_nat (2 * m) (by push_cast; linear_combination 2 * hm) n0
    have hKm : (K : ℤ) = 2 * m := by exact_mod_cast (by linear_combination 2 * hm - hK : (K : ℂ) = 2 * m)
    obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
    have N0 : N ≠ 0 := by omega
    have hN : env "n" * 2⁻¹ = N := by exact_mod_cast hm
    have hn : env "n" = 2 * N := by linear_combination 2 * hN
    have NC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N0
    have r0 := L.pow.ne_zero _ _ pr
    have a0 : env "a" ≠ 0 := fun h => L.alg.ne_zero _ _ pr (by rw [hr, h, mul_zero, zero_mul])
    have hv : (PowerExt.complexWith E).pow ((Interp.complex.withExt E).ext.fn "v" [x]) (env "n") = ((Interp.complex.withExt E).ext.fn "v" [x] ^ 2) ^ N := by
      rw [hn]; exact by
        have := L.pow.pow_int ((Interp.complex.withExt E).ext.fn "v" [x]) (2 * N : ℤ)
        push_cast at this
        rw [this, zpow_mul]; norm_cast
    have hr' : ((Interp.complex.withExt E).ext.fn "r" [env "a", env "b", env "n"]) ^ N = -1 * env "a" * (env "b")⁻¹ := by
      rw [← hr, hN]; exact_mod_cast (L.pow.pow_int _ (N : ℤ)).symm
    rw [hv] at hu ⊢
    generalize (Interp.complex.withExt E).ext.fn "r" [env "a", env "b", env "n"] = r at *
    have hy : ((Interp.complex.withExt E).ext.fn "v" [x] ^ 2 * r⁻¹) ^ N ≠ 1 := fun h => hu (by
      rw [mul_pow, inv_pow, hr'] at h
      field_simp at h
      linear_combination -h)
    obtain ⟨s1, s2⟩ := sum_root_fractions N0 (Complex.isPrimitiveRoot_exp N N0) hy
    have e : ∀ k : ℕ, (Interp.complex.withExt E).exp ((Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] *
        (Interp.complex.withExt E).pi * (4 * ((k : ℂ) + 1) * (env "n")⁻¹)) =
        Complex.exp (2 * Real.pi * Complex.I / N) ^ (k + 1) := fun k => by
      change Complex.exp (E.head _ _ * Real.pi * _) = _
      rw [i1]
      exact exp_root (k + 1) (by rw [hn]; push_cast; field_simp; try ring)
    have n1 : env "n" ≠ 0 := by simpa [hn] using NC
    have z0 : ∀ k : ℕ, Complex.exp (2 * Real.pi * Complex.I / N) ^ k ≠ 0 := fun k => pow_ne_zero _ (Complex.exp_ne_zero _)
    refine (fun fs => ⟨fs.1, by simpa using ⟨a0, n1⟩, (congrArg (fun S => 2 * (env "a" * env "n")⁻¹ * S) fs.2).trans ?_⟩)
      (finiteSum_one hS N hN (g := ⟨fun k => 1 * (1 + -1 * (Interp.complex.withExt E).ext.fn "v" [x] ^ 2 * ((Interp.complex.withExt E).exp
        ((Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] * (Interp.complex.withExt E).pi *
          (4 * k * (env "n")⁻¹)) * r)⁻¹)⁻¹, fun k =>
        ((Interp.complex.withExt E).ext.fnDefined "v" [x] ∧ (((Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] ∧ ¬env "n" = 0) ∧
          (Interp.complex.withExt E).ext.fnDefined "r" [env "a", env "b", env "n"]) ∧ ¬(Interp.complex.withExt E).exp ((Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] * (Interp.complex.withExt E).pi *
          (4 * k * (env "n")⁻¹)) * r = 0) ∧
        ¬1 + -1 * (Interp.complex.withExt E).ext.fn "v" [x] ^ 2 * ((Interp.complex.withExt E).exp ((Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] * (Interp.complex.withExt E).pi *
          (4 * k * (env "n")⁻¹)) * r)⁻¹ = 0⟩) (c := fun k => (1 - (Interp.complex.withExt E).ext.fn "v" [x] ^ 2 * r⁻¹ *
        (Complex.exp (2 * Real.pi * Complex.I / N) ^ (k + 1))⁻¹)⁻¹) fun k => ?_)
    · dsimp only
      rw [e k]
      have w : ∀ z : ℂ, 1 + -1 * z * (Complex.exp (2 * Real.pi * Complex.I / N) ^ (k + 1) * r)⁻¹ =
          1 - z * r⁻¹ * (Complex.exp (2 * Real.pi * Complex.I / N) ^ (k + 1))⁻¹ := fun z => by
        rw [mul_inv]
        ring
      rw [w, one_mul]
      exact ⟨⟨⟨v1, ⟨⟨i2, n1⟩, r1⟩, mul_ne_zero (z0 _) r0⟩, s1 _⟩, rfl⟩
    · beta_reduce
      rw [s2, mul_pow, inv_pow, hr', hn]
      generalize ((Interp.complex.withExt E).ext.fn "v" [x] ^ 2) ^ N = W at *
      have hu' : env "a" + W * env "b" ≠ 0 := by rwa [mul_comm W]
      have h3 : 1 - W * (-1 * env "a" * (env "b")⁻¹)⁻¹ = (env "a" + env "b" * W) * (env "a")⁻¹ := by
        field_simp
        ring
      rw [h3]
      field_simp⟩

theorem listRule20_v2fractional_complex : CRule.HoldsFX listRule20.heads listRule20 .complex :=
  ⟨by simp [Supported, listRule20.heads, imaginaryUnit, finiteSum], fun E hE => by
    have L := Laws.complexWith E
    have hS := hE finiteSum (by simp [listRule20.heads]) _ rfl
    obtain ⟨i1, i2⟩ := imaginaryUnit_complex (by simp [listRule20.heads]) hE
    refine L.linear (by decide) fun env hc x hF => ?_
    simp only [listRule20] at hc hF ⊢
    read_powers at hc hF ⊢
    simp only [withHoles, String.reduceEq, ite_true, ite_false]
    read_rule
    simp only [toInt?_neg_one, Option.some.injEq, exists_eq_left', Int.reduceNeg, Int.reduceLT, forall_const,
      zpow_neg, zpow_ofNat, pow_one] at hc hF ⊢
    obtain ⟨⟨m, hm⟩, n0, ⟨r1, pr⟩, b0, hr⟩ := hc
    obtain ⟨⟨v1, pv⟩, hu⟩ := hF
    obtain ⟨N, NP, hN⟩ := (PolyLaws.complexWith E).pos_nat m hm n0
    have hn : env "n" = N := by linear_combination hN
    have N0 : N ≠ 0 := NP.ne'
    have NC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N0
    have r0 := L.pow.ne_zero _ _ pr
    have a0 : env "a" ≠ 0 := fun h => L.alg.ne_zero _ _ pr (by rw [hr, h, mul_zero, zero_mul])
    have hv : (PowerExt.complexWith E).pow ((Interp.complex.withExt E).ext.fn "v" [x]) (env "n") = ((Interp.complex.withExt E).ext.fn "v" [x]) ^ N := by
      rw [hn]; exact by exact_mod_cast L.pow.pow_int _ (N : ℤ)
    have hr' : ((Interp.complex.withExt E).ext.fn "r" [env "a", env "b", env "n"]) ^ N = -1 * env "a" * (env "b")⁻¹ := by
      rw [← hr, hn]; exact_mod_cast (L.pow.pow_int _ (N : ℤ)).symm
    rw [hv] at hu ⊢
    generalize (Interp.complex.withExt E).ext.fn "r" [env "a", env "b", env "n"] = r at *
    have hy : ((Interp.complex.withExt E).ext.fn "v" [x] * r⁻¹) ^ N ≠ 1 := fun h => hu (by
      rw [mul_pow, inv_pow, hr'] at h
      field_simp at h
      linear_combination -h)
    obtain ⟨s1, s2⟩ := sum_root_fractions N0 (Complex.isPrimitiveRoot_exp N N0) hy
    have e : ∀ k : ℕ, (Interp.complex.withExt E).exp ((Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] *
        (Interp.complex.withExt E).pi * (2 * ((k : ℂ) + 1) * (env "n")⁻¹)) =
        Complex.exp (2 * Real.pi * Complex.I / N) ^ (k + 1) := fun k => by
      change Complex.exp (E.head _ _ * Real.pi * _) = _
      rw [i1]
      exact exp_root (k + 1) (by rw [hn]; push_cast; field_simp; try ring)
    have n1 : env "n" ≠ 0 := by simpa [hn] using NC
    have z0 : ∀ k : ℕ, Complex.exp (2 * Real.pi * Complex.I / N) ^ k ≠ 0 := fun k => pow_ne_zero _ (Complex.exp_ne_zero _)
    refine (fun fs => ⟨fs.1, by simpa using ⟨a0, n1⟩, (congrArg (fun S => 1 * (env "a" * env "n")⁻¹ * S) fs.2).trans ?_⟩)
      (finiteSum_one hS N hn (g := ⟨fun k => 1 * (1 + -1 * (Interp.complex.withExt E).ext.fn "v" [x] * ((Interp.complex.withExt E).exp
        ((Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] * (Interp.complex.withExt E).pi *
          (2 * k * (env "n")⁻¹)) * r)⁻¹)⁻¹, fun k =>
        ((Interp.complex.withExt E).ext.fnDefined "v" [x] ∧ (((Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] ∧ ¬env "n" = 0) ∧
          (Interp.complex.withExt E).ext.fnDefined "r" [env "a", env "b", env "n"]) ∧ ¬(Interp.complex.withExt E).exp ((Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] * (Interp.complex.withExt E).pi *
          (2 * k * (env "n")⁻¹)) * r = 0) ∧
        ¬1 + -1 * (Interp.complex.withExt E).ext.fn "v" [x] * ((Interp.complex.withExt E).exp ((Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] * (Interp.complex.withExt E).pi *
          (2 * k * (env "n")⁻¹)) * r)⁻¹ = 0⟩) (c := fun k => (1 - (Interp.complex.withExt E).ext.fn "v" [x] * r⁻¹ *
        (Complex.exp (2 * Real.pi * Complex.I / N) ^ (k + 1))⁻¹)⁻¹) fun k => ?_)
    · dsimp only
      rw [e k]
      have w : ∀ z : ℂ, 1 + -1 * z * (Complex.exp (2 * Real.pi * Complex.I / N) ^ (k + 1) * r)⁻¹ =
          1 - z * r⁻¹ * (Complex.exp (2 * Real.pi * Complex.I / N) ^ (k + 1))⁻¹ := fun z => by
        rw [mul_inv]
        ring
      rw [w, one_mul]
      exact ⟨⟨⟨v1, ⟨⟨i2, n1⟩, r1⟩, mul_ne_zero (z0 _) r0⟩, s1 _⟩, rfl⟩
    · beta_reduce
      rw [s2, mul_pow, inv_pow, hr', hn]
      generalize ((Interp.complex.withExt E).ext.fn "v" [x]) ^ N = W at *
      have hu' : env "a" + W * env "b" ≠ 0 := by rwa [mul_comm W]
      have h3 : 1 - W * (-1 * env "a" * (env "b")⁻¹)⁻¹ = (env "a" + env "b" * W) * (env "a")⁻¹ := by
        field_simp
        ring
      rw [h3]
      field_simp⟩

end

end OSR.Rubi.S9_4
