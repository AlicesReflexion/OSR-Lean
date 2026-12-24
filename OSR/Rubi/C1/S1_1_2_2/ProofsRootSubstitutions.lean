module

public import OSR.Rubi.C1.S1_1_2_2.Stated
public import OSR.Toolkit.DerivedSubstitution
public import OSR.Toolkit.SubstitutionPowers
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.FractionalRoots
public import OSR.Toolkit.AbsoluteFactors
public import OSR.Toolkit.RealRootSigns
public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.ReductionScale
public import OSR.Rubi.Stated.Common
public import OSR.HeadSemantics

@[expose] public section

/-! # Section 1.1.2.2: substitutions with cube and fourth roots -/

namespace OSR.Rubi.S1_1_2_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.IntegrationNum1 OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule20_subst [CharZero 𝕜] (L : Laws I P) (O : NearLaws I P) :
    AntiderivSubstHoldsF I P "x" rule20.conditions rule20.body rule20.result rule20.integrals
      rule20.substs := by
  refine L.subst_derived (derivative% (inner rule20)) (derivative% (transformed rule20)) rfl rfl
    (by decide) fun env hc t hF hN => ?_
  simp only [rule20] at hc hF ⊢
  have t0 : t ≠ 0 := O.radicand_linear (f := fun v => v) (a := 0) (b := 1) (hN.mono fun v hv => by
    simp only [rule20] at hv
    read_derived at hv
    tauto) (fun v => by ring) one_ne_zero
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b at hc hF ⊢
  obtain ⟨⟨a0, h1⟩, h2⟩ := hc
  obtain ⟨r1, r2, h3⟩ := hF
  obtain ⟨e1, e0⟩ := L.root_of_pos _ h1
  obtain ⟨A1, -⟩ := L.root_of_pos _ h2
  have hq := O.root_lt _ h1
  have h4 := L.root_sq _ e1
  have hA := (L.root_of_pos _ (O.root_lt _ h2)).2
  have o1 : I.lt 0 (1 : 𝕜) := by simpa using O.lt_nat 1 one_ne_zero
  have o2 : I.lt 0 (2 : 𝕜) := by simpa using O.lt_nat 2 two_ne_zero
  obtain ⟨t1, t2⟩ := L.root_of_pos _ (O.root_lt _ o2)
  have q0 := (L.root_of_pos _ hq).2
  have qr := (L.root_of_pos _ hq).1
  have Q0 := (L.root_of_pos _ (O.root_lt _ hq)).2
  -- the power 3/4 of `q ^ 2` is `q √q`
  have pq : P.pow (-1 * b * a⁻¹) (3 * 4⁻¹) = I.root (-1 * b * a⁻¹) 2 * I.root (I.root (-1 * b * a⁻¹) 2) 2 ∧
      P.powDefined (-1 * b * a⁻¹) (3 * 4⁻¹) := by
    refine ⟨?_, L.root_pow _ _ e1 e0⟩
    have h5 := L.root_pow (I.root (-1 * b * a⁻¹) 2) (3 * 4⁻¹) qr q0
    have h6 := (O.scale _ _ _ (.inr hq) (O.scale_mul _ _ _ (.inr hq) q0 h5)).2.2
    rw [← pow_two, h4, ← pow_two] at h6
    have h7 := (L.alg.mul_int _ _ 2 h5).2
    rw [zpow_ofNat] at h7
    rw [h6, ← h7, (L.shift 1 1 (L.root_pow _ 2⁻¹ qr q0) rfl (by push_cast; norm_num) rfl).2, L.pow_half _ q0, zpow_one,
      zpow_one, mul_comm]
  generalize I.root (-1 * b * a⁻¹) 2 = q at *
  have hb : b = -a * q ^ 2 := by rw [h4]; field_simp
  subst hb
  have f1 : a + -a * q ^ 2 * t ^ 2 = a * ((1 + -1 * q * t) * (1 + q * t)) := by ring
  rw [f1] at r2 h3 ⊢
  obtain ⟨r3, h8⟩ := O.root_scale a _ h2 r2
  obtain ⟨c1, c2⟩ := O.root_conj (1 + -1 * q * t) (1 + q * t) 1 1 o1 o1 (by ring)
  rw [h8, c2 r3] at h3 ⊢
  obtain ⟨r4, r5⟩ := c1.1 r3
  have n3 := mul_ne_zero_iff.1 (right_ne_zero_of_mul h3)
  have r6 : I.rootDefined (q * t) 2 := L.root_of_half _ _ 1
    (O.scale_mul q t 2⁻¹ (.inr hq) q0 (L.root_pow _ _ r1 t0)) (by norm_num [← two_mul])
  have h9 := (O.root_scale q t hq r6).2
  have h10 := L.root_sq _ r1
  have h11 := L.root_sq _ r4
  have h12 := L.root_sq _ r5
  have h13 := L.root_sq _ (L.root_of_pos _ o2).1
  have T0 : I.root t 2 ≠ 0 := fun h => t0 (by rw [← h10, h]; ring)
  have g1 : 1 + -1 * 2 * (I.root (1 + -1 * q * t) 2 * (I.root 2 2)⁻¹) ^ 2 = q * t := by
    rw [mul_pow, inv_pow, h11, h13]; field_simp; ring
  have g2 : 1 + -1 * (I.root (1 + -1 * q * t) 2 * (I.root 2 2)⁻¹) ^ 2 = 2⁻¹ * (1 + q * t) := by
    rw [mul_pow, inv_pow, h11, h13]; field_simp; ring
  have g3 : (2 : 𝕜) * (2⁻¹ * (1 + q * t)) = 1 + q * t := by field_simp
  obtain ⟨r7, g4⟩ := O.root_scale 2 (2⁻¹ * (1 + q * t)) o2 (by rw [g3]; exact r5)
  rw [g3] at g4
  have n4 : 1 + q * t ≠ 0 := by rw [← h12]; exact pow_ne_zero 2 n3.2
  have n5 : 1 + -1 * q * t ≠ 0 := by rw [← h11]; exact pow_ne_zero 2 n3.1
  have n6 : I.root (2⁻¹ * (1 + q * t)) 2 ≠ 0 := fun h => n3.2 (by rw [g4, h, mul_zero])
  rw [g1, g2, h9, g4, pq.1]
  refine ⟨⟨⟨⟨⟨a0, e1⟩, r4⟩, ⟨(L.root_of_pos _ o2).1, t2⟩⟩, n5⟩, ⟨⟨r6, r7, n6⟩, mul_ne_zero q0 t0,
    mul_ne_zero (inv_ne_zero two_ne_zero) n4⟩, ⟨⟨A1, a0, .inr pq.2⟩, mul_ne_zero hA (mul_ne_zero q0 Q0)⟩, ?_⟩
  have n7 := n3.1
  rw [show (1 + -1 * q * t)⁻¹ = (I.root (1 + -1 * q * t) 2 ^ 2)⁻¹ by rw [h11]]
  generalize I.root (1 + -1 * q * t) 2 = u at *
  generalize I.root (2⁻¹ * (1 + q * t)) 2 = v at *
  generalize I.root (2 : 𝕜) 2 = z at *
  field_simp

theorem rule20_fractional_real : rule20.HoldsF .real := rule20_subst Laws.real .real

theorem rule20_fractional_complex : rule20.HoldsF .complex := rule20_subst Laws.complex .complex

end OSR.Rubi.S1_1_2_2
