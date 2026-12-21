module

public import OSR.Calculus
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C4.S4_5_4_1.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.4.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_5_4_1

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.5.4.1 #26: lowering `m` by 2. -/
theorem rubi4541r26_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule26.conditions
      rule26.body rule26.result
      rule26.integrals := by
  intro env hcs t hF
  simp [rule26, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb⟩ := hF
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sec_ne _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.cos (e + f * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hp1 : P.pow (b * I.cos (e + f * t)) (m + (-2)) = P.pow (b * I.cos (e + f * t)) m /
    (b * I.cos (e + f * t)) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  simp only [fc.sec_eq] at *
  generalize P.pow (b * I.cos (e + f * t)) (m + (-2)) = W1 at *
  generalize P.pow (b * I.cos (e + f * t)) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_b : b ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  field_simp
  grind

theorem rule26_fractional_real : rule26.HoldsF .real :=
  rubi4541r26_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule26_fractional_complex : rule26.HoldsF .complex :=
  rubi4541r26_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

omit [CharZero 𝕜] in
/-- 4.5.4.1 #27: lowering `m` by 2. -/
theorem rubi4541r27_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule27.conditions
      rule27.body rule27.result
      rule27.integrals := by
  intro env hcs t hF
  simp [rule27, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb⟩ := hF
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.csc_ne _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.sin (e + f * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hp1 : P.pow (b * I.sin (e + f * t)) (m + (-2)) = P.pow (b * I.sin (e + f * t)) m /
    (b * I.sin (e + f * t)) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  simp only [fc.csc_eq] at *
  generalize P.pow (b * I.sin (e + f * t)) (m + (-2)) = W1 at *
  generalize P.pow (b * I.sin (e + f * t)) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_b : b ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  field_simp
  grind

theorem rule27_fractional_real : rule27.HoldsF .real :=
  rubi4541r27_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule27_fractional_complex : rule27.HoldsF .complex :=
  rubi4541r27_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

end

end OSR.Rubi.S4_5_4_1
