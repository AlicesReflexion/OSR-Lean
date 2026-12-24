module

public import OSR.Rubi.C1.S1_1_2_1.Stated3
public import OSR.Toolkit.Elliptic
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.1: proofs (core v2 layout, docs/core-v2.md)

`∫ (a + b x²)^(-n/4) dx` for `n = 1, 3, 5` and `a > 0`.  With `y = √(±b/a) x` the integrand is
`a^(-n/4) (1 ± y²)^(-n/4)`, and the results are `EllipticE` and `EllipticF` at half the angle
`arctan y` or `arcsin y`, with the parameter `2` (`EllipticCalc.half_arctan_deriv`,
`half_arcsin_deriv`). -/

namespace OSR.Rubi.S1_1_2_1

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {F E : 𝕜 → 𝕜 → 𝕜} {DF DE : 𝕜 → 𝕜 → Prop}

theorem rule6_holdsF (K : PowerCalc I P) (R : EllipticRoot I P) (C : EllipticCalc I F E DF DE)
    (rdE : ReadsE I E DE)
    (A : PowerAlg I P) :
    AntiderivHoldsUnderF I P "x" rule6.conditions rule6.body rule6.result := by
  intro env hcs t hF
  simp [rule6, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rdE.val, rdE.dom,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨ha, ⟨-, hba⟩, -⟩ := hcs
  have hc := hba
  obtain ⟨hc1, hc0⟩ := R.pos _ hc
  have hq0 := R.root_ne hc1 hc0
  have hq2 := R.sq _ hc1
  generalize I.root (b * a⁻¹) 2 = q at *
  have ha0 := (R.pos _ ha).2
  have h2 : (2 : 𝕜) ≠ 0 := R.two_ne
  have h4 : (4 : 𝕜) ≠ 0 := by rw [show (4 : 𝕜) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have hr : ∀ v, a + b * v ^ 2 = a * (1 + (q * v) ^ 2) := fun v => by
    rw [mul_pow, hq2]; field_simp
  simp only [hr] at hF ⊢
  obtain ⟨⟨-, hF⟩, -⟩ := hF
  have hs : ∀ᶠ v in 𝓝 t, I.rootDefined (1 + (q * v) ^ 2) 2 ∧ 1 + (q * v) ^ 2 ≠ 0 ∧
      P.powDefined a (5 * 4⁻¹) ∧ P.pow a (5 * 4⁻¹) ≠ 0 ∧
      P.pow (a * (1 + (q * v) ^ 2)) (5 * 4⁻¹) = P.pow a (5 * 4⁻¹) * P.pow (1 + (q * v) ^ 2) (5 * 4⁻¹) :=
    hF.mono fun v hv => by
      have hv := hv.resolve_left fun ⟨k, hk, _⟩ =>
        R.not_quarter 5 k (by decide) (by simpa using hk)
      simpa using R.split_quarter K A (n := 5) (by decide) ha (by simpa using hv)
  obtain ⟨hu, hu0, ha1, ha2, he⟩ := hs.self_of_nhds
  obtain ⟨s, hs0, e3, eF, eE⟩ := C.half_arctan_deriv R A hu hu0
  have e3 := e3 5
  simp only [Int.cast_ofNat] at e3
  refine ⟨⟨⟨⟨⟨Or.inl h4, Or.inr ha1⟩, Or.inl ha0, hc1⟩, Or.inl ⟨ha2, hq0⟩⟩,
    ⟨Or.inl h2, ⟨Or.inl ha0, hc1⟩, hs.mono fun v h => (C.arctan _ h.1 h.2.1).1⟩,
    hs.mono fun v h => C.toE _ _ (C.dom_half_arctan _ h.1 h.2.1)⟩,
    (eE.const_mul (2 * (q⁻¹ * (P.pow a (5 * 4⁻¹))⁻¹))).congr_deriv ?_⟩
  rw [he, e3]
  field_simp

theorem rule6_v2fractional_real : CRule.HoldsFX rule6.heads rule6 .real :=
  ⟨ellipticE_supported_real, fun E hE => rule6_holdsF (PowerCalc.realWith E) (EllipticRoot.real E) (EllipticCalc.real E)
    (ReadsE.real hE) (PowerAlg.realWith E)⟩

theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex :=
  ⟨ellipticE_supported_complex, fun E hE => rule6_holdsF (PowerCalc.complexWith E) (EllipticRoot.complex E) (EllipticCalc.complex E)
    (ReadsE.complex hE) (PowerAlg.complexWith E)⟩

theorem rule20_holdsF (K : PowerCalc I P) (R : EllipticRoot I P) (C : EllipticCalc I F E DF DE)
    (rdE : ReadsE I E DE)
    (A : PowerAlg I P) :
    AntiderivHoldsUnderF I P "x" rule20.conditions rule20.body rule20.result := by
  intro env hcs t hF
  simp [rule20, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rdE.val, rdE.dom,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨ha, ⟨-, hba⟩, -⟩ := hcs
  have hc := R.neg_pos _ hba
  obtain ⟨hc1, hc0⟩ := R.pos _ hc
  have hq0 := R.root_ne hc1 hc0
  have hq2 := R.sq _ hc1
  generalize I.root (-(b * a⁻¹)) 2 = q at *
  have ha0 := (R.pos _ ha).2
  have h2 : (2 : 𝕜) ≠ 0 := R.two_ne
  have h4 : (4 : 𝕜) ≠ 0 := by rw [show (4 : 𝕜) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have hr : ∀ v, a + b * v ^ 2 = a * (1 - (q * v) ^ 2) := fun v => by
    rw [mul_pow, hq2]; field_simp; ring
  simp only [hr] at hF ⊢
  obtain ⟨⟨-, hF⟩, -⟩ := hF
  have hs : ∀ᶠ v in 𝓝 t, I.rootDefined (1 - (q * v) ^ 2) 2 ∧ 1 - (q * v) ^ 2 ≠ 0 ∧
      P.powDefined a (4⁻¹) ∧ P.pow a (4⁻¹) ≠ 0 ∧
      P.pow (a * (1 - (q * v) ^ 2)) (4⁻¹) = P.pow a (4⁻¹) * P.pow (1 - (q * v) ^ 2) (4⁻¹) :=
    hF.mono fun v hv => by
      have hv := hv.resolve_left fun ⟨k, hk, _⟩ =>
        R.not_quarter 1 k (by decide) (by simpa using hk)
      simpa using R.split_quarter K A (n := 1) (by decide) ha (by simpa using hv)
  obtain ⟨hu, hu0, ha1, ha2, he⟩ := hs.self_of_nhds
  obtain ⟨s, hs0, e3, eF, eE⟩ := C.half_arcsin_deriv R A hu hu0
  have e3 := e3 1
  simp only [Int.cast_one, one_mul] at e3
  refine ⟨⟨⟨⟨⟨Or.inl h4, Or.inr ha1⟩, Or.inl ha0, hc1⟩, Or.inl ⟨ha2, hq0⟩⟩,
    ⟨Or.inl h2, ⟨Or.inl ha0, hc1⟩, hs.mono fun v h => (C.arcsin _ h.1 h.2.1).1⟩,
    hs.mono fun v h => C.toE _ _ (C.dom_half_arcsin _ h.1 h.2.1)⟩,
    (eE.const_mul (2 * (q⁻¹ * (P.pow a (4⁻¹))⁻¹))).congr_deriv ?_⟩
  rw [he, e3]
  field_simp

theorem rule20_v2fractional_real : CRule.HoldsFX rule20.heads rule20 .real :=
  ⟨ellipticE_supported_real, fun E hE => rule20_holdsF (PowerCalc.realWith E) (EllipticRoot.real E) (EllipticCalc.real E)
    (ReadsE.real hE) (PowerAlg.realWith E)⟩

theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  ⟨ellipticE_supported_complex, fun E hE => rule20_holdsF (PowerCalc.complexWith E) (EllipticRoot.complex E) (EllipticCalc.complex E)
    (ReadsE.complex hE) (PowerAlg.complexWith E)⟩

theorem rule23_holdsF (K : PowerCalc I P) (R : EllipticRoot I P) (C : EllipticCalc I F E DF DE)
    (rdF : ReadsF I F DF)
    (A : PowerAlg I P) :
    AntiderivHoldsUnderF I P "x" rule23.conditions rule23.body rule23.result := by
  intro env hcs t hF
  simp [rule23, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rdF.val, rdF.dom,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨ha, ⟨-, hba⟩, -⟩ := hcs
  have hc := hba
  obtain ⟨hc1, hc0⟩ := R.pos _ hc
  have hq0 := R.root_ne hc1 hc0
  have hq2 := R.sq _ hc1
  generalize I.root (b * a⁻¹) 2 = q at *
  have ha0 := (R.pos _ ha).2
  have h2 : (2 : 𝕜) ≠ 0 := R.two_ne
  have h4 : (4 : 𝕜) ≠ 0 := by rw [show (4 : 𝕜) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have hr : ∀ v, a + b * v ^ 2 = a * (1 + (q * v) ^ 2) := fun v => by
    rw [mul_pow, hq2]; field_simp
  simp only [hr] at hF ⊢
  obtain ⟨⟨-, hF⟩, -⟩ := hF
  have hs : ∀ᶠ v in 𝓝 t, I.rootDefined (1 + (q * v) ^ 2) 2 ∧ 1 + (q * v) ^ 2 ≠ 0 ∧
      P.powDefined a (3 * 4⁻¹) ∧ P.pow a (3 * 4⁻¹) ≠ 0 ∧
      P.pow (a * (1 + (q * v) ^ 2)) (3 * 4⁻¹) = P.pow a (3 * 4⁻¹) * P.pow (1 + (q * v) ^ 2) (3 * 4⁻¹) :=
    hF.mono fun v hv => by
      have hv := hv.resolve_left fun ⟨k, hk, _⟩ =>
        R.not_quarter 3 k (by decide) (by simpa using hk)
      simpa using R.split_quarter K A (n := 3) (by decide) ha (by simpa using hv)
  obtain ⟨hu, hu0, ha1, ha2, he⟩ := hs.self_of_nhds
  obtain ⟨s, hs0, e3, eF, eE⟩ := C.half_arctan_deriv R A hu hu0
  have e3 := e3 3
  simp only [Int.cast_ofNat] at e3
  refine ⟨⟨⟨⟨⟨Or.inl h4, Or.inr ha1⟩, Or.inl ha0, hc1⟩, Or.inl ⟨ha2, hq0⟩⟩,
    ⟨Or.inl h2, ⟨Or.inl ha0, hc1⟩, hs.mono fun v h => (C.arctan _ h.1 h.2.1).1⟩,
    hs.mono fun v h => C.dom_half_arctan _ h.1 h.2.1⟩,
    (eF.const_mul (2 * (q⁻¹ * (P.pow a (3 * 4⁻¹))⁻¹))).congr_deriv ?_⟩
  rw [he, e3]
  field_simp

theorem rule23_v2fractional_real : CRule.HoldsFX rule23.heads rule23 .real :=
  ⟨ellipticF_supported_real, fun E hE => rule23_holdsF (PowerCalc.realWith E) (EllipticRoot.real E) (EllipticCalc.real E)
    (ReadsF.real hE) (PowerAlg.realWith E)⟩

theorem rule23_v2fractional_complex : CRule.HoldsFX rule23.heads rule23 .complex :=
  ⟨ellipticF_supported_complex, fun E hE => rule23_holdsF (PowerCalc.complexWith E) (EllipticRoot.complex E) (EllipticCalc.complex E)
    (ReadsF.complex hE) (PowerAlg.complexWith E)⟩

theorem rule24_holdsF (K : PowerCalc I P) (R : EllipticRoot I P) (C : EllipticCalc I F E DF DE)
    (rdF : ReadsF I F DF)
    (A : PowerAlg I P) :
    AntiderivHoldsUnderF I P "x" rule24.conditions rule24.body rule24.result := by
  intro env hcs t hF
  simp [rule24, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rdF.val, rdF.dom,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨ha, ⟨-, hba⟩, -⟩ := hcs
  have hc := R.neg_pos _ hba
  obtain ⟨hc1, hc0⟩ := R.pos _ hc
  have hq0 := R.root_ne hc1 hc0
  have hq2 := R.sq _ hc1
  generalize I.root (-(b * a⁻¹)) 2 = q at *
  have ha0 := (R.pos _ ha).2
  have h2 : (2 : 𝕜) ≠ 0 := R.two_ne
  have h4 : (4 : 𝕜) ≠ 0 := by rw [show (4 : 𝕜) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have hr : ∀ v, a + b * v ^ 2 = a * (1 - (q * v) ^ 2) := fun v => by
    rw [mul_pow, hq2]; field_simp; ring
  simp only [hr] at hF ⊢
  obtain ⟨⟨-, hF⟩, -⟩ := hF
  have hs : ∀ᶠ v in 𝓝 t, I.rootDefined (1 - (q * v) ^ 2) 2 ∧ 1 - (q * v) ^ 2 ≠ 0 ∧
      P.powDefined a (3 * 4⁻¹) ∧ P.pow a (3 * 4⁻¹) ≠ 0 ∧
      P.pow (a * (1 - (q * v) ^ 2)) (3 * 4⁻¹) = P.pow a (3 * 4⁻¹) * P.pow (1 - (q * v) ^ 2) (3 * 4⁻¹) :=
    hF.mono fun v hv => by
      have hv := hv.resolve_left fun ⟨k, hk, _⟩ =>
        R.not_quarter 3 k (by decide) (by simpa using hk)
      simpa using R.split_quarter K A (n := 3) (by decide) ha (by simpa using hv)
  obtain ⟨hu, hu0, ha1, ha2, he⟩ := hs.self_of_nhds
  obtain ⟨s, hs0, e3, eF, eE⟩ := C.half_arcsin_deriv R A hu hu0
  have e3 := e3 3
  simp only [Int.cast_ofNat] at e3
  refine ⟨⟨⟨⟨⟨Or.inl h4, Or.inr ha1⟩, Or.inl ha0, hc1⟩, Or.inl ⟨ha2, hq0⟩⟩,
    ⟨Or.inl h2, ⟨Or.inl ha0, hc1⟩, hs.mono fun v h => (C.arcsin _ h.1 h.2.1).1⟩,
    hs.mono fun v h => C.dom_half_arcsin _ h.1 h.2.1⟩,
    (eF.const_mul (2 * (q⁻¹ * (P.pow a (3 * 4⁻¹))⁻¹))).congr_deriv ?_⟩
  rw [he, e3]
  field_simp

theorem rule24_v2fractional_real : CRule.HoldsFX rule24.heads rule24 .real :=
  ⟨ellipticF_supported_real, fun E hE => rule24_holdsF (PowerCalc.realWith E) (EllipticRoot.real E) (EllipticCalc.real E)
    (ReadsF.real hE) (PowerAlg.realWith E)⟩

theorem rule24_v2fractional_complex : CRule.HoldsFX rule24.heads rule24 .complex :=
  ⟨ellipticF_supported_complex, fun E hE => rule24_holdsF (PowerCalc.complexWith E) (EllipticRoot.complex E) (EllipticCalc.complex E)
    (ReadsF.complex hE) (PowerAlg.complexWith E)⟩

end

end OSR.Rubi.S1_1_2_1
