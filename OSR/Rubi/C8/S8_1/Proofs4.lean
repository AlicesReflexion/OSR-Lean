module

public import OSR.Rubi.C8.S8_1.Stated2
public import OSR.FractionalPower.WithExt
public import OSR.Toolkit.ErrorFunctions
public import OSR.Toolkit.HypergeometricIntegrals
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 8.1: proofs (core v2 layout, docs/core-v2.md)

Each `…_holdsF` proves a rule in any interpretation with the power laws (`PowerCalc`), the error
functions (`ErrorCalc`) and `HypergeometricPFQ` (`PFQCalc`); the statements over ℝ and over ℂ are its
instances. -/

namespace OSR.Rubi.S8_1

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {F : Multiset 𝕜 → Multiset 𝕜 → 𝕜 → 𝕜} {G : 𝕜 → 𝕜}

/-- `I` reads the head `s` as `G`, with `G' = 2/√π e^(c z²)` and `G 0 = 0`. -/
structure ErrorCalc (I : Interp 𝕜) (s : OMSymbol) (G : 𝕜 → 𝕜) (c : 𝕜) : Prop where
  head : ∀ z, I.ext.head s [z] = G z
  dom : ∀ z, I.ext.headDefined s [z]
  zero : G 0 = 0
  deriv : ∀ z, HasDerivAt G (2 / I.root I.pi 2 * I.exp (c * z ^ 2)) z

theorem pfq_three_half : (3 : 𝕜) * 2⁻¹ = 3 / 2 := by norm_num

/-- `G(b x)/x = (2 b x/√π ₂F₂(1/2, 1/2; 3/2, 3/2; c b² x²))'`. -/
theorem erf_over_x {s : OMSymbol} {c : 𝕜} (ec : ErrorCalc I s G c) (hc : PFQCalc I F) (b t : 𝕜)
    (ht : t ≠ 0) :
    HasDerivAt (fun v => 2 * b * v * (I.root I.pi 2)⁻¹ *
      F {2⁻¹, 2⁻¹} {3 / 2, 3 / 2} (c * b ^ 2 * v ^ 2)) (G (b * t) * t⁻¹) t := by
  have h := (hc.odd (a := {2⁻¹}) (b := {3 / 2}) (by simp) (c * b ^ 2) t).const_mul
    (2 * b * (I.root I.pi 2)⁻¹)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    simp only [Multiset.insert_eq_cons]; ring)
  rw [hc.erf ec.zero ec.deriv, show c * (b * t) ^ 2 = c * b ^ 2 * t ^ 2 by ring]
  field_simp

/-- `e^(k + d x²) G(b x) = (b eᵏ x²/√π ₂F₂(1, 1; 3/2, 2; d x²))'` if `d = -c b²`. -/
theorem exp_erf {s : OMSymbol} {c k d : 𝕜} (ec : ErrorCalc I s G c) (hc : PFQCalc I F)
    (he : ∀ z, HasDerivAt I.exp (I.exp z) z) (hadd : ∀ y z, I.exp (y + z) = I.exp y * I.exp z)
    (h0 : I.exp 0 = 1) {b : 𝕜} (hd : d = -c * b ^ 2) (t : 𝕜) :
    HasDerivAt (fun v => b * I.exp k * v ^ 2 * (I.root I.pi 2)⁻¹ *
      F {1, 1} {3 / 2, 2} (d * v ^ 2)) (I.exp (k + d * t ^ 2) * G (b * t)) t := by
  have h := (hc.even (a := {1}) (b := {3 / 2}) (by simp) d t).const_mul
    (b * I.exp k * (I.root I.pi 2)⁻¹)
  have hs : ({3 / 2, 2} : Multiset 𝕜) = 2 ::ₘ {3 / 2} := Multiset.pair_comm _ _
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    simp only [hs, Multiset.insert_eq_cons]; ring)
  have h1 := hc.erf_mul_exp he (fun z => by rw [← hadd, neg_add_cancel, h0]) (c' := -c) rfl
    ec.zero ec.deriv (b * t)
  rw [show -c * (b * t) ^ 2 = d * t ^ 2 by rw [hd]; ring] at h1
  rw [hadd]
  linear_combination (-I.exp k) * h1

/-- `e^(k + d x²) G(b x)/x = (2 b eᵏ x/√π ₂F₂(1/2, 1; 3/2, 3/2; d x²))'` if `d = -c b²`. -/
theorem exp_erf_over_x {s : OMSymbol} {c k d : 𝕜} (ec : ErrorCalc I s G c) (hc : PFQCalc I F)
    (he : ∀ z, HasDerivAt I.exp (I.exp z) z) (hadd : ∀ y z, I.exp (y + z) = I.exp y * I.exp z)
    (h0 : I.exp 0 = 1) {b : 𝕜} (hd : d = -c * b ^ 2) {t : 𝕜} (ht : t ≠ 0) :
    HasDerivAt (fun v => 2 * b * I.exp k * v * (I.root I.pi 2)⁻¹ *
      F {2⁻¹, 1} {3 / 2, 3 / 2} (d * v ^ 2)) (I.exp (k + d * t ^ 2) * G (b * t) * t⁻¹) t := by
  have h := (hc.odd (a := {1}) (b := {3 / 2}) (by simp) d t).const_mul
    (2 * b * I.exp k * (I.root I.pi 2)⁻¹)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    simp only [Multiset.insert_eq_cons]; ring)
  have h1 := hc.erf_mul_exp he (fun z => by rw [← hadd, neg_add_cancel, h0]) (c' := -c) rfl
    ec.zero ec.deriv (b * t)
  rw [show -c * (b * t) ^ 2 = d * t ^ 2 by rw [hd]; ring] at h1
  rw [hadd]
  field_simp at h1 ⊢
  linear_combination (-I.exp k) * h1

theorem supported_real : Supported HeadSem.real [Heads.erf, Heads.hypergeometricPFQ] ∧
    Supported HeadSem.real [Heads.erfi, Heads.hypergeometricPFQ] := by
  simp [Supported, Heads.erf, Heads.erfi, Heads.hypergeometricPFQ]

theorem supported_complex : Supported HeadSem.complex [Heads.erf, Heads.hypergeometricPFQ] ∧
    Supported HeadSem.complex [Heads.erfi, Heads.hypergeometricPFQ] := by
  simp [Supported, Heads.erf, Heads.erfi, Heads.hypergeometricPFQ]

theorem ErrorCalc.erf_real {E : Ext ℝ}
    (hE : E.Admits HeadSem.real [Heads.erf, Heads.hypergeometricPFQ]) :
    ErrorCalc (Interp.real.withExt E) ⟨"rubi1", "Erf"⟩ Heads.realErf (-1) := by
  have h := hE Heads.erf (.head _) _ rfl
  simp only [Ext.Gives, Heads.erf] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2.2 trivial, by simp [Heads.realErf], fun z => by
    simpa using (ErfCalc.real E).erf_deriv z⟩

theorem ErrorCalc.erfi_real {E : Ext ℝ}
    (hE : E.Admits HeadSem.real [Heads.erfi, Heads.hypergeometricPFQ]) :
    ErrorCalc (Interp.real.withExt E) ⟨"rubi1", "Erfi"⟩ Heads.realErfi 1 := by
  have h := hE Heads.erfi (.head _) _ rfl
  simp only [Ext.Gives, Heads.erfi] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2.2 trivial, by simp [Heads.realErfi], fun z => by
    simpa using (ErfCalc.real E).erfi_deriv z⟩

theorem ErrorCalc.erf_complex {E : Ext ℂ}
    (hE : E.Admits HeadSem.complex [Heads.erf, Heads.hypergeometricPFQ]) :
    ErrorCalc (Interp.complex.withExt E) ⟨"rubi1", "Erf"⟩ Heads.complexErf (-1) := by
  have h := hE Heads.erf (.head _) _ rfl
  simp only [Ext.Gives, Heads.erf] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2.2 trivial,
    by simp [Heads.complexErf, ThirdParty.LeanDLMF.primitive], fun z => by
      simpa using (ErfCalc.complex E).erf_deriv z⟩

theorem ErrorCalc.erfi_complex {E : Ext ℂ}
    (hE : E.Admits HeadSem.complex [Heads.erfi, Heads.hypergeometricPFQ]) :
    ErrorCalc (Interp.complex.withExt E) ⟨"rubi1", "Erfi"⟩ Heads.complexErfi 1 := by
  have h := hE Heads.erfi (.head _) _ rfl
  simp only [Ext.Gives, Heads.erfi] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2.2 trivial,
    by simp [Heads.complexErfi, ThirdParty.LeanDLMF.primitive], fun z => by
      simpa using (ErfCalc.complex E).erfi_deriv z⟩

theorem rootDefined_pi_real (E : Ext ℝ) :
    (Interp.real.withExt E).rootDefined (Interp.real.withExt E).pi 2 :=
  ((RootCalc.real E).pos _ Real.pi_pos).1

theorem rootDefined_pi_complex (E : Ext ℂ) :
    (Interp.complex.withExt E).rootDefined (Interp.complex.withExt E).pi 2 :=
  ((RootCalc.complex E).pos (Real.pi : ℂ) ⟨by simp, by simp, by simpa using Real.pi_pos⟩).1

theorem rule10_holdsF (K : PowerCalc I P) (R : RootCalc I) (hR : I.rootDefined I.pi 2)
    (ec : ErrorCalc I ⟨"rubi1", "Erf"⟩ G (-1)) (hc : PFQCalc I F) :
    AntiderivHoldsUnderF I P "x" rule10.conditions rule10.body rule10.result := by
  intro env hcs t hF
  simp [rule10, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, ec.head, ec.dom, hc.head2, hc.dom2,
    K.pow_neg_one, K.pow_two, R.pi_ne, hR, pfq_three_half, three_half_ne, two_ne] at hcs hF ⊢
  have ht : t ≠ 0 := K.ne_of_closed_neg_one hF.self_of_nhds
  simpa using erf_over_x ec hc (env "b") t ht

theorem rule12_holdsF (K : PowerCalc I P) (R : RootCalc I) (hR : I.rootDefined I.pi 2)
    (ec : ErrorCalc I ⟨"rubi1", "Erfi"⟩ G 1) (hc : PFQCalc I F) :
    AntiderivHoldsUnderF I P "x" rule12.conditions rule12.body rule12.result := by
  intro env hcs t hF
  simp [rule12, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, ec.head, ec.dom, hc.head2, hc.dom2,
    K.pow_neg_one, K.pow_two, R.pi_ne, hR, pfq_three_half, three_half_ne, two_ne] at hcs hF ⊢
  have ht : t ≠ 0 := K.ne_of_closed_neg_one hF.self_of_nhds
  simpa using erf_over_x ec hc (env "b") t ht

theorem rule28_holdsF (K : PowerCalc I P) (R : RootCalc I) (hR : I.rootDefined I.pi 2)
    (ec : ErrorCalc I ⟨"rubi1", "Erf"⟩ G (-1)) (hc : PFQCalc I F)
    (he : ∀ z, HasDerivAt I.exp (I.exp z) z) (hadd : ∀ y z, I.exp (y + z) = I.exp y * I.exp z)
    (h0 : I.exp 0 = 1) :
    AntiderivHoldsUnderF I P "x" rule28.conditions rule28.body rule28.result := by
  intro env hcs t hF
  simp [rule28, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, ec.head, ec.dom, hc.head2, hc.dom2,
    K.pow_neg_one, K.pow_two, R.pi_ne, hR, pfq_three_half, three_half_ne, two_ne] at hcs hF ⊢
  obtain ⟨hd, -, -⟩ := hcs
  have h := exp_erf (k := env "c") ec hc he hadd h0 (b := env "b") (d := env "d")
    (by rw [hd]; ring) t
  rw [hd] at h ⊢
  simpa using h

theorem rule30_holdsF (K : PowerCalc I P) (R : RootCalc I) (hR : I.rootDefined I.pi 2)
    (ec : ErrorCalc I ⟨"rubi1", "Erfi"⟩ G 1) (hc : PFQCalc I F)
    (he : ∀ z, HasDerivAt I.exp (I.exp z) z) (hadd : ∀ y z, I.exp (y + z) = I.exp y * I.exp z)
    (h0 : I.exp 0 = 1) :
    AntiderivHoldsUnderF I P "x" rule30.conditions rule30.body rule30.result := by
  intro env hcs t hF
  simp [rule30, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, ec.head, ec.dom, hc.head2, hc.dom2,
    K.pow_neg_one, K.pow_two, R.pi_ne, hR, pfq_three_half, three_half_ne, two_ne] at hcs hF ⊢
  obtain ⟨hd, -, -⟩ := hcs
  have h := exp_erf (k := env "c") ec hc he hadd h0 (b := env "b") (d := env "d")
    (by rw [hd]; ring) t
  rw [hd] at h ⊢
  simpa using h

theorem rule40_holdsF (K : PowerCalc I P) (R : RootCalc I) (hR : I.rootDefined I.pi 2)
    (ec : ErrorCalc I ⟨"rubi1", "Erf"⟩ G (-1)) (hc : PFQCalc I F)
    (he : ∀ z, HasDerivAt I.exp (I.exp z) z) (hadd : ∀ y z, I.exp (y + z) = I.exp y * I.exp z)
    (h0 : I.exp 0 = 1) :
    AntiderivHoldsUnderF I P "x" rule40.conditions rule40.body rule40.result := by
  intro env hcs t hF
  simp [rule40, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, ec.head, ec.dom, hc.head2, hc.dom2,
    K.pow_neg_one, K.pow_two, R.pi_ne, hR, pfq_three_half, three_half_ne, two_ne] at hcs hF ⊢
  have ht : t ≠ 0 := K.ne_of_closed_neg_one hF.self_of_nhds
  obtain ⟨hd, -, -⟩ := hcs
  have h := exp_erf_over_x (k := env "c") ec hc he hadd h0 (b := env "b") (d := env "d")
    (by rw [hd]; ring) ht
  rw [hd] at h ⊢
  simpa using h

theorem rule42_holdsF (K : PowerCalc I P) (R : RootCalc I) (hR : I.rootDefined I.pi 2)
    (ec : ErrorCalc I ⟨"rubi1", "Erfi"⟩ G 1) (hc : PFQCalc I F)
    (he : ∀ z, HasDerivAt I.exp (I.exp z) z) (hadd : ∀ y z, I.exp (y + z) = I.exp y * I.exp z)
    (h0 : I.exp 0 = 1) :
    AntiderivHoldsUnderF I P "x" rule42.conditions rule42.body rule42.result := by
  intro env hcs t hF
  simp [rule42, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, ec.head, ec.dom, hc.head2, hc.dom2,
    K.pow_neg_one, K.pow_two, R.pi_ne, hR, pfq_three_half, three_half_ne, two_ne] at hcs hF ⊢
  have ht : t ≠ 0 := K.ne_of_closed_neg_one hF.self_of_nhds
  obtain ⟨hd, -, -⟩ := hcs
  have h := exp_erf_over_x (k := env "c") ec hc he hadd h0 (b := env "b") (d := env "d")
    (by rw [hd]; ring) ht
  rw [hd] at h ⊢
  simpa using h

theorem rule10_v2fractional_real : CRule.HoldsFX rule10.heads rule10 .real :=
  ⟨supported_real.1, fun E hE => rule10_holdsF (PowerCalc.realWith E) (RootCalc.real E)
    (rootDefined_pi_real E) (.erf_real hE) (.real (.tail _ (.head _)) hE)⟩

theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex :=
  ⟨supported_complex.1, fun E hE => rule10_holdsF (PowerCalc.complexWith E) (RootCalc.complex E)
    (rootDefined_pi_complex E) (.erf_complex hE) (.complex (.tail _ (.head _)) hE)⟩

theorem rule12_v2fractional_real : CRule.HoldsFX rule12.heads rule12 .real :=
  ⟨supported_real.2, fun E hE => rule12_holdsF (PowerCalc.realWith E) (RootCalc.real E)
    (rootDefined_pi_real E) (.erfi_real hE) (.real (.tail _ (.head _)) hE)⟩

theorem rule12_v2fractional_complex : CRule.HoldsFX rule12.heads rule12 .complex :=
  ⟨supported_complex.2, fun E hE => rule12_holdsF (PowerCalc.complexWith E) (RootCalc.complex E)
    (rootDefined_pi_complex E) (.erfi_complex hE) (.complex (.tail _ (.head _)) hE)⟩

theorem rule28_v2fractional_real : CRule.HoldsFX rule28.heads rule28 .real :=
  ⟨supported_real.1, fun E hE => rule28_holdsF (PowerCalc.realWith E) (RootCalc.real E)
    (rootDefined_pi_real E) (.erf_real hE) (.real (.tail _ (.head _)) hE) Real.hasDerivAt_exp
    Real.exp_add Real.exp_zero⟩

theorem rule28_v2fractional_complex : CRule.HoldsFX rule28.heads rule28 .complex :=
  ⟨supported_complex.1, fun E hE => rule28_holdsF (PowerCalc.complexWith E) (RootCalc.complex E)
    (rootDefined_pi_complex E) (.erf_complex hE) (.complex (.tail _ (.head _)) hE) Complex.hasDerivAt_exp
    Complex.exp_add Complex.exp_zero⟩

theorem rule30_v2fractional_real : CRule.HoldsFX rule30.heads rule30 .real :=
  ⟨supported_real.2, fun E hE => rule30_holdsF (PowerCalc.realWith E) (RootCalc.real E)
    (rootDefined_pi_real E) (.erfi_real hE) (.real (.tail _ (.head _)) hE) Real.hasDerivAt_exp
    Real.exp_add Real.exp_zero⟩

theorem rule30_v2fractional_complex : CRule.HoldsFX rule30.heads rule30 .complex :=
  ⟨supported_complex.2, fun E hE => rule30_holdsF (PowerCalc.complexWith E) (RootCalc.complex E)
    (rootDefined_pi_complex E) (.erfi_complex hE) (.complex (.tail _ (.head _)) hE) Complex.hasDerivAt_exp
    Complex.exp_add Complex.exp_zero⟩

theorem rule40_v2fractional_real : CRule.HoldsFX rule40.heads rule40 .real :=
  ⟨supported_real.1, fun E hE => rule40_holdsF (PowerCalc.realWith E) (RootCalc.real E)
    (rootDefined_pi_real E) (.erf_real hE) (.real (.tail _ (.head _)) hE) Real.hasDerivAt_exp
    Real.exp_add Real.exp_zero⟩

theorem rule40_v2fractional_complex : CRule.HoldsFX rule40.heads rule40 .complex :=
  ⟨supported_complex.1, fun E hE => rule40_holdsF (PowerCalc.complexWith E) (RootCalc.complex E)
    (rootDefined_pi_complex E) (.erf_complex hE) (.complex (.tail _ (.head _)) hE) Complex.hasDerivAt_exp
    Complex.exp_add Complex.exp_zero⟩

theorem rule42_v2fractional_real : CRule.HoldsFX rule42.heads rule42 .real :=
  ⟨supported_real.2, fun E hE => rule42_holdsF (PowerCalc.realWith E) (RootCalc.real E)
    (rootDefined_pi_real E) (.erfi_real hE) (.real (.tail _ (.head _)) hE) Real.hasDerivAt_exp
    Real.exp_add Real.exp_zero⟩

theorem rule42_v2fractional_complex : CRule.HoldsFX rule42.heads rule42 .complex :=
  ⟨supported_complex.2, fun E hE => rule42_holdsF (PowerCalc.complexWith E) (RootCalc.complex E)
    (rootDefined_pi_complex E) (.erfi_complex hE) (.complex (.tail _ (.head _)) hE) Complex.hasDerivAt_exp
    Complex.exp_add Complex.exp_zero⟩

end

end OSR.Rubi.S8_1
