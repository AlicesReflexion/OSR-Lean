module

public import OSR.Rubi.C1.S1_2_2_3.Proofs10
public import OSR.Rubi.C1.S1_2_2_3.Stated4
public import OSR.Toolkit.EllipticPiComplex
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.WeakerConditions
@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.3: proofs (core v2 layout, docs/core-v2.md)

Results in `EllipticPi`, over ℂ, off the cuts of the result. -/

namespace OSR.Rubi.S1_2_2_3
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule85_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule85.conditions rule85.body rule85.offCutComplex := by
  refine cutThin_mixed fun env hcs t hF e he => ?_
  have K := PowerCalc.complexWith E
  have d0 : env "d" ≠ 0 := by
    have := hcs (.ne (.var "d") (.int 0)) (by simp [rule85])
    simpa [CondF, DefinedF, evalF] using this
  simp only [rule85, List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  refine ⟨.of_forall fun v => by
    simp [DefinedF, evalF, d0, Interp.withExt, Interp.complex, intValue?_two_complex], ?_⟩
  by_cases e0 : env "e" = 0
  · refine .inr (.of_forall fun v => ?_)
    simp [evalF, e0, d0, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex]
  · exact .inl (quadratic_varies (A := 1) (B := env "e" * (env "d")⁻¹)
      (mul_ne_zero e0 (inv_ne_zero d0)) fun v => by
        simp [evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex]; field_simp)

/-- RUBI 1.2.2.3 #98, over ℂ. -/
theorem rule85_v2fractional_complex : CRule.HoldsFX rule85.heads rule85 .complex := by
  refine holdsFX_offCut_plain rfl rfl (by simp [rule85]) ellipticPi_supported_complex
    (fun E _ => rule85_thin E) fun E hE env hcs t hF hC => ?_
  have K := PowerCalc.complexWith E
  have R := EllipticRoot.complex E
  have T := SlitCalc.complex E
  have hv : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).1
  have hd : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).2
  have p4 : ∀ u : ℂ, (PowerExt.complexWith E).pow u 4 = u ^ 4 := fun u => by
    simpa using K.pow_int u 4
  simp [rule85, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hv, hd, K.pow_two, p4,
    K.pow_neg_one, Interp.withExt, Interp.complex, intValue?_two_complex,
    intValue?_neg_one_complex] at hcs hF hC ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨⟨⟨-, h1⟩, h2⟩, ⟨h3, h4⟩, d0⟩ := hcs
  obtain ⟨k, hk⟩ : ∃ k, -(c * a⁻¹) = k := ⟨_, rfl⟩
  have k0 : k ∈ Complex.slitPlane := hk ▸ slit_of_sqrt_ne
    (h1.imp_right fun h => by rcases h with rfl | rfl <;> simp) h2
  have k1 : k ≠ 0 := Complex.slitPlane_ne_zero k0
  obtain ⟨A, A0, rfl⟩ := exists_pos_of_lt h3 h4
  have A1 : (A : ℂ) ≠ 0 := by exact_mod_cast A0.ne'
  have hr : (Interp.complex.withExt E).rootDefined (k : ℂ) 2 :=
    ⟨intValue?_two_complex, .inl k0⟩
  obtain ⟨s, s0, -, -, -, s4, hs⟩ := R.quarters (OSR.Toolkit.PowerAlg.complexWith E) hr k1
  have h5 := hs 1
  have h6 := R.defined (k : ℂ) 4⁻¹ hr k1
  simp only [Int.cast_one, one_mul, zpow_one] at h5
  have hk' := hk
  rw [hk, h5]
  have hc : c = -(s ^ 4 * A) := by rw [← s4, ← hk']; field_simp
  subst hc
  have q := complexSqrt_ne_zero (ofReal_slit A0)
  have e1 : ∀ v : ℂ, A + -(s ^ 4 * A) * v ^ 4 =
      A * ((1 - 1 * (s * v) ^ 2) * (1 + 1 * (s * v) ^ 2)) := fun v => by ring
  have h : ∀ᶠ v : ℂ in 𝓝 t, A + -(s ^ 4 * A) * v ^ 4 ∈ Complex.slitPlane := by
    filter_upwards [hF.1.2, hF.2] with v l1 l2
    exact slit_of_sqrt_ne l1 (right_ne_zero_of_mul
      (K.ne_of_closed_neg_one (l2.imp_left fun h => mul_ne_zero h.1 h.2)))
  have hm : ∀ v : ℂ, A + -(s ^ 4 * A) * v ^ 4 ∈ Complex.slitPlane →
      1 - 1 * (s * v) ^ 2 ∈ Complex.slitPlane ∧ 1 + 1 * (s * v) ^ 2 ∈ Complex.slitPlane ∧
        FnC.sqrt (A + -(s ^ 4 * A) * v ^ 4) =
          FnC.sqrt A * (FnC.sqrt (1 - 1 * (s * v) ^ 2) * FnC.sqrt (1 + 1 * (s * v) ^ 2)) := by
    intro v hv
    obtain ⟨l1, l2⟩ := slit_scale A0 (e1 v) hv
    obtain ⟨m1, m2, m3⟩ := T.mul 1 1 ((s * v) ^ 2) R.one_pos R.one_pos
      ⟨⟨intValue?_two_complex, .inl l1⟩, Complex.slitPlane_ne_zero l1⟩
    exact ⟨m1.1.2.resolve_right m1.2, m2.1.2.resolve_right m2.2, by rw [l2]; congr 1⟩
  have hw : HasDerivAt (fun v => s * v) s t := by
    simpa using (hasDerivAt_id t).const_mul s
  have e3 : ∀ v : ℂ, 1 - -(e * ((s ^ 2)⁻¹ * d⁻¹)) * (s * v) ^ 2 = (d + e * v ^ 2) * d⁻¹ := fun v => by
    field_simp; ring
  have hs' : ∀ᶠ v : ℂ in 𝓝 t, 1 - (s * v) ^ 2 ∈ Complex.slitPlane ∧
      1 - -1 * (s * v) ^ 2 ∈ Complex.slitPlane ∧
      1 - -(e * ((s ^ 2)⁻¹ * d⁻¹)) * (s * v) ^ 2 ∈ Complex.slitPlane := by
    filter_upwards [h, hC] with v l1 l2
    obtain ⟨m1, m2, -⟩ := hm v l1
    exact ⟨by simpa using m1, by simpa using m2, by rw [e3]; exact l2⟩
  obtain ⟨p1, p2⟩ := arcsinPi_complex hs' hw
  have hd : ((∃ n, intValue? (4⁻¹ : ℂ) = some n ∧ (n < 0 → ¬-(s ^ 4 * (A : ℂ)) = 0 ∧ ¬(A : ℂ) = 0)) ∨
      (PowerExt.complexWith E).powDefined (k : ℂ) 4⁻¹) := .inr h6
  refine ⟨⟨⟨⟨.inl (ofReal_slit A0), .inl A1, by simpa using hd⟩, .inl ⟨⟨d0, q⟩, s0⟩⟩,
    ⟨⟨⟨.inl A1, by simpa using hd⟩, .inl ⟨d0, s0⟩⟩, ⟨.inl A1, by simpa using hd⟩, hs'.mono fun v h => h.1⟩, p1⟩,
    (p2.const_mul _).congr_deriv ?_⟩
  obtain ⟨m1, m2, m3⟩ := hm t h.self_of_nhds
  rw [m3, e3]
  have r1 := complexSqrt_ne_zero m1
  have r2 := complexSqrt_ne_zero m2
  have r3 : d + e * t ^ 2 ≠ 0 := left_ne_zero_of_mul (Complex.slitPlane_ne_zero hC.self_of_nhds)
  simp only [neg_mul, one_mul, sub_neg_eq_add] at r1 r2 ⊢
  field_simp

end
end OSR.Rubi.S1_2_2_3
