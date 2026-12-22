module

public import OSR.Rubi.C8.S8_2.Stated2
public import OSR.FractionalPower.WithExt
public import OSR.Toolkit.HypergeometricIntegrals
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 8.2: proofs (core v2 layout, docs/core-v2.md)

Each `…_holdsF` proves a rule in any interpretation over ℂ with the power laws (`PowerCalc`),
the Fresnel integrals and `HypergeometricPFQ` (`PFQCalc`). -/

namespace OSR.Rubi.S8_2

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {I : Interp ℂ} {P : PowerExt I}

theorem pfq_three_half' : (3 : ℂ) * 2⁻¹ = 3 / 2 := by norm_num

theorem pow_four (K : PowerCalc I P) (u : ℂ) : P.pow u 4 = u ^ 4 := by
  have := K.pow_int u 4
  simpa using this

/-- `(b x² ₂F₂(1, 1; 3/2, 2; ∓i π b² x²/2))'` in Fresnel integrals. -/
theorem hasDerivAt_pfq_fresnel {s b c : ℂ} (hs : s ^ 2 = 1)
    (hc : c = -(s * Complex.I * Real.pi / 2) * b ^ 2) (t : ℂ) :
    HasDerivAt (fun v => b * v ^ 2 * hypergeometricPFQ {1, 1} {3 / 2, 2} (c * v ^ 2))
      (2 * ((Complex.cos (Real.pi * (b * t) ^ 2 / 2) * Heads.complexFresnelC (b * t) +
        Complex.sin (Real.pi * (b * t) ^ 2 / 2) * Heads.complexFresnelS (b * t)) +
        s * Complex.I * (Complex.cos (Real.pi * (b * t) ^ 2 / 2) * Heads.complexFresnelS (b * t) -
          Complex.sin (Real.pi * (b * t) ^ 2 / 2) * Heads.complexFresnelC (b * t)))) t := by
  have h := (hypergeometricPFQ_laws.even (a := {1}) (b := {3 / 2}) (by simp) c t).const_mul b
  have e : ({3 / 2, 2} : Multiset ℂ) = 2 ::ₘ {3 / 2} := Multiset.pair_comm _ _
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    simp only [e, Multiset.insert_eq_cons]; ring)
  rw [fresnel_dawson hs (b * t), show -(s * Complex.I * Real.pi / 2) * (b * t) ^ 2 = c * t ^ 2 by
    rw [hc]; ring]
  ring

/-- `(C(b x) S(b x))'`. -/
theorem hasDerivAt_fresnel_mul (b t : ℂ) :
    HasDerivAt (fun v => Heads.complexFresnelC (b * v) * Heads.complexFresnelS (b * v))
      (b * (Complex.cos (Real.pi * (b * t) ^ 2 / 2) * Heads.complexFresnelS (b * t) +
        Complex.sin (Real.pi * (b * t) ^ 2 / 2) * Heads.complexFresnelC (b * t))) t := by
  have hl := (hasDerivAt_id' t).const_mul b
  exact (((Heads.hasDerivAt_complexFresnelC _).comp t hl).fun_mul
    ((Heads.hasDerivAt_complexFresnelS _).comp t hl)).congr_deriv (by
      simp only [Function.comp]; ring)

/-- `d² = π² b⁴/4` is `d = ±π b²/2`. -/
theorem eq_or_eq_neg_of_sq {b d : ℂ} (h : d ^ 2 = Real.pi ^ 2 * 4⁻¹ * b ^ 4) :
    d = Real.pi * b ^ 2 / 2 ∨ d = -(Real.pi * b ^ 2 / 2) :=
  sq_eq_sq_iff_eq_or_eq_neg.1 (h.trans (by ring))

theorem rule29_holdsF (K : PowerCalc I P) (hc : PFQCalc I hypergeometricPFQ)
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = Complex.I) (hi' : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (hC : ∀ z, I.ext.head ⟨"rubi1", "FresnelC"⟩ [z] = Heads.complexFresnelC z)
    (hC' : ∀ z, I.ext.headDefined ⟨"rubi1", "FresnelC"⟩ [z])
    (hS : ∀ z, I.ext.head ⟨"rubi1", "FresnelS"⟩ [z] = Heads.complexFresnelS z)
    (hS' : ∀ z, I.ext.headDefined ⟨"rubi1", "FresnelS"⟩ [z])
    (hcos : I.cos = Complex.cos) (hpi : I.pi = Real.pi) :
    AntiderivHoldsUnderF I P "x" rule29.conditions rule29.body rule29.result := by
  intro env hcs t hF
  simp [rule29, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hi, hi', hC, hC', hS, hS', hcos, hpi, hc.head2,
    hc.dom2, three_half_ne,
    K.pow_neg_one, K.pow_two, pow_four K, two_ne] at hcs hF ⊢
  generalize env "b" = b, env "d" = d at *
  obtain ⟨hd, hd0, hb⟩ := hcs
  refine ⟨⟨.inl hb, fun m => by simpa [pfq_three_half'] using three_half_ne (𝕜 := ℂ) m⟩, ?_⟩
  have hP := hasDerivAt_fresnel_mul b t
  rw [pfq_three_half']
  have h1 := hasDerivAt_pfq_fresnel (s := 1) (b := b) (by norm_num) rfl t
  have h2 := hasDerivAt_pfq_fresnel (s := -1) (b := b) (by norm_num) rfl t
  have H := ((hP.mul_const (b⁻¹ * 2⁻¹)).fun_sub (h1.const_mul (8⁻¹ * Complex.I))).fun_add
    (h2.const_mul (8⁻¹ * Complex.I))
  have ec : Complex.cos (d * t ^ 2) = Complex.cos (Real.pi * (b * t) ^ 2 / 2) := by
    rcases eq_or_eq_neg_of_sq hd with rfl | rfl
    · congr 1; ring
    · rw [← Complex.cos_neg]; congr 1; ring
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
  · rw [ec]
    generalize Complex.cos (Real.pi * (b * t) ^ 2 / 2) = x
    generalize Complex.sin (Real.pi * (b * t) ^ 2 / 2) = y
    generalize Heads.complexFresnelC (b * t) = z
    generalize Heads.complexFresnelS (b * t) = w
    have hb' : b * (b⁻¹ * 2⁻¹) = 2⁻¹ := by field_simp
    linear_combination (x * w + y * z) * hb' - 2⁻¹ * (x * w - y * z) * Complex.I_sq
  · have e1 : -(2⁻¹ * Complex.I * b ^ 2 * Real.pi * v ^ 2) =
        -(1 * Complex.I * Real.pi / 2) * b ^ 2 * v ^ 2 := by ring
    have e2 : 2⁻¹ * Complex.I * b ^ 2 * Real.pi * v ^ 2 =
        -(-1 * Complex.I * Real.pi / 2) * b ^ 2 * v ^ 2 := by ring
    simp only [e1, e2, Multiset.insert_eq_cons]
    ring

theorem rule30_holdsF (K : PowerCalc I P) (hc : PFQCalc I hypergeometricPFQ)
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = Complex.I) (hi' : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (hC : ∀ z, I.ext.head ⟨"rubi1", "FresnelC"⟩ [z] = Heads.complexFresnelC z)
    (hC' : ∀ z, I.ext.headDefined ⟨"rubi1", "FresnelC"⟩ [z])
    (hS : ∀ z, I.ext.head ⟨"rubi1", "FresnelS"⟩ [z] = Heads.complexFresnelS z)
    (hS' : ∀ z, I.ext.headDefined ⟨"rubi1", "FresnelS"⟩ [z])
    (hsin : I.sin = Complex.sin) (hpi : I.pi = Real.pi) :
    AntiderivHoldsUnderF I P "x" rule30.conditions rule30.body rule30.result := by
  intro env hcs t hF
  simp [rule30, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hi, hi', hC, hC', hS, hS', hsin, hpi, hc.head2,
    hc.dom2, three_half_ne,
    K.pow_neg_one, K.pow_two, pow_four K, two_ne] at hcs hF ⊢
  generalize env "b" = b, env "d" = d at *
  obtain ⟨hd, hd0, hb⟩ := hcs
  refine ⟨⟨.inl hd0, fun m => by simpa [pfq_three_half'] using three_half_ne (𝕜 := ℂ) m⟩, ?_⟩
  have hP := hasDerivAt_fresnel_mul b t
  rw [pfq_three_half']
  have key : ∀ s : ℂ, s ^ 2 = 1 → d = s * (Real.pi * b ^ 2 / 2) → HasDerivAt (fun v =>
      b * Real.pi * Heads.complexFresnelC (b * v) * Heads.complexFresnelS (b * v) * (d⁻¹ * 4⁻¹) +
        8⁻¹ * Complex.I * b * v ^ 2 * hypergeometricPFQ {1, 1} {3 / 2, 2}
          (-(Complex.I * d * v ^ 2)) +
        -(8⁻¹ * Complex.I * b * v ^ 2 * hypergeometricPFQ {1, 1} {3 / 2, 2}
          (Complex.I * d * v ^ 2)))
      (s * Complex.sin (Real.pi * (b * t) ^ 2 / 2) * Heads.complexFresnelC (b * t)) t := by
    intro s hs hds
    have hs0 : s ≠ 0 := fun h => by simp [h] at hs
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have h1 := hasDerivAt_pfq_fresnel (s := s) (b := b) hs rfl t
    have h2 := hasDerivAt_pfq_fresnel (s := -s) (b := b) (by rw [neg_sq, hs]) rfl t
    have H := ((hP.mul_const (b * Real.pi * (d⁻¹ * 4⁻¹))).fun_add
      (h1.const_mul (8⁻¹ * Complex.I))).fun_sub (h2.const_mul (8⁻¹ * Complex.I))
    refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
    · have hd' : b * (b * Real.pi * (d⁻¹ * 4⁻¹)) = s / 2 := by
        rw [hds]
        field_simp
        linear_combination (-4 : ℂ) * hs
      generalize Complex.cos (Real.pi * (b * t) ^ 2 / 2) = x
      generalize Complex.sin (Real.pi * (b * t) ^ 2 / 2) = y
      generalize Heads.complexFresnelC (b * t) = z
      generalize Heads.complexFresnelS (b * t) = w
      linear_combination (x * w + y * z) * hd' + 2⁻¹ * s * (x * w - y * z) * Complex.I_sq
    · have e1 : -(Complex.I * d * v ^ 2) =
          -(s * Complex.I * Real.pi / 2) * b ^ 2 * v ^ 2 := by rw [hds]; ring
      have e2 : Complex.I * d * v ^ 2 =
          -(-s * Complex.I * Real.pi / 2) * b ^ 2 * v ^ 2 := by rw [hds]; ring
      simp only [e1, e2]
      ring
  rcases eq_or_eq_neg_of_sq hd with hd | hd
  · refine (key 1 (by norm_num) (by rw [hd]; ring)).congr_deriv ?_
    rw [hd, one_mul]
    congr 2
    ring
  · refine (key (-1) (by norm_num) (by rw [hd]; ring)).congr_deriv ?_
    rw [hd, show -(Real.pi * b ^ 2 / 2) * t ^ 2 = -(Real.pi * (b * t) ^ 2 / 2) by ring,
      Complex.sin_neg]
    ring

theorem supported_complex : Supported HeadSem.complex rule29.heads := by
  simp [Supported, rule29.heads, Heads.imaginaryUnit, Heads.fresnelS, Heads.fresnelC,
    Heads.hypergeometricPFQ]

theorem rule29_v2fractional_complex : CRule.HoldsFX rule29.heads rule29 .complex := by
  refine ⟨supported_complex, fun E hE => ?_⟩
  have hi := hE Heads.imaginaryUnit (.head _) _ rfl
  have hS := hE Heads.fresnelS (.tail _ (.head _)) _ rfl
  have hC := hE Heads.fresnelC (.tail _ (.tail _ (.head _))) _ rfl
  simp only [Ext.Gives, Heads.imaginaryUnit, Heads.fresnelS, Heads.fresnelC] at hi hS hC
  exact rule29_holdsF (PowerCalc.complexWith E) (.complex (.tail _ (.tail _ (.tail _ (.head _)))) hE) (hi []).1
    ((hi []).2.2 rfl) (fun z => (hC [z]).1) (fun z => (hC [z]).2.2 trivial) (fun z => (hS [z]).1)
    (fun z => (hS [z]).2.2 trivial) rfl rfl

theorem rule30_v2fractional_complex : CRule.HoldsFX rule30.heads rule30 .complex := by
  refine ⟨supported_complex, fun E hE => ?_⟩
  have hi := hE Heads.imaginaryUnit (.head _) _ rfl
  have hS := hE Heads.fresnelS (.tail _ (.head _)) _ rfl
  have hC := hE Heads.fresnelC (.tail _ (.tail _ (.head _))) _ rfl
  simp only [Ext.Gives, Heads.imaginaryUnit, Heads.fresnelS, Heads.fresnelC] at hi hS hC
  exact rule30_holdsF (PowerCalc.complexWith E) (.complex (.tail _ (.tail _ (.tail _ (.head _)))) hE) (hi []).1
    ((hi []).2.2 rfl) (fun z => (hC [z]).1) (fun z => (hC [z]).2.2 trivial) (fun z => (hS [z]).1)
    (fun z => (hS [z]).2.2 trivial) rfl rfl

end

end OSR.Rubi.S8_2
