module

public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C7.S7_3.Lemmas
public import OSR.Rubi.C7.S7_3_6.Lemmas
public import OSR.Rubi.C7.S7_3_6.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.InverseHyperbolic
public import OSR.Toolkit.InverseHyperbolicTangent
public import OSR.Toolkit.Statements
public import OSR.Toolkit.RealRule

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_3_6

section
attribute [local simp] _root_.OSR.Toolkit.notNegHalf _root_.OSR.Toolkit.intValue_real_neg_half_eq_none _root_.OSR.Toolkit.notHalf _root_.OSR.Toolkit.intValue_real_half_eq_none _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.3 #63: raising `p` by 1. -/
theorem rubi733r63_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule69.conditions
      rule69.body rule69.result
      rule69.integrals := by
  intro env hcs t hF
  simp [rule69, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, -, hl1, hn1, hn2, -⟩ := hcs
  have hv1 : d = -(a ^ 2 * c) := by linear_combination he1
  subst hv1
  clear he1
  have hl1 := ord.2 _ hl1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(a * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(a * x)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + (-(a ^ 2 * c)) * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => c + (-(a ^ 2 * c)) * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (chain (f := fun v => n * I.fn Op1.arctanh ((a * v)⁻¹)) (fc.exp _)
    ((chain (f := fun v => (a * v)⁻¹) (ic.arctanh_at _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (c + (-(a ^ 2 * c)) * t ^ 2) (p + 1) = P.pow (c + (-(a ^ 2 * c)) * t ^ 2) p *
    (c + (-(a ^ 2 * c)) * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbci hd1 h1 hp1
  generalize P.pow (c + (-(a ^ 2 * c)) * t ^ 2) (p + 1) = W1 at *
  have hex1 := fc.exp_ne (n * I.fn Op1.arctanh ((a * t)⁻¹))
  generalize I.exp (n * I.fn Op1.arctanh ((a * t)⁻¹)) = ex1 at *
  generalize P.pow (c + (-(a ^ 2 * c)) * t ^ 2) p = W2 at *
  generalize I.fn Op1.arctanh ((a * t)⁻¹) = z1 at *
  have hfa1 : 1 + (-(a * t)⁻¹ ^ 2) = (1 + (-(a ^ 2 * t ^ 2))) * (-((a * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  have hfa2 : c + (-(a ^ 2 * c)) * t ^ 2 = c * (1 + (-(a ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + (-(a ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(a ^ 2 * t ^ 2)) = zW at *
  generalize hw1 : n ^ 2 + -(4 * (p + 1) ^ 2) = w1 at *
  field_simp
  subst hw1
  grind

theorem rule69_fractional_real : rule69.HoldsF .real :=
  rubi733r63_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule69_fractional_complex : rule69.HoldsF .complex :=
  rubi733r63_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    FunCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

/-- 7.3.3 #65: raising `p` by 1. -/
theorem rubi733r65_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule71.conditions
      rule71.body rule71.result
      rule71.integrals := by
  intro env hcs t hF
  simp [rule71, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, -, -, hn1, hn2, -⟩ := hcs
  have hv1 : d = -(a ^ 2 * c) := by linear_combination he1
  subst hv1
  clear he1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(a * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(a * x)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + (-(a ^ 2 * c)) * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬a ^ 2 = 0 := by grind
  have hg2 : ¬c = 0 := by grind
  have hg3 : ¬a = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => c + (-(a ^ 2 * c)) * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (chain (f := fun v => n * I.fn Op1.arctanh ((a * v)⁻¹)) (fc.exp _)
    ((chain (f := fun v => (a * v)⁻¹) (ic.arctanh_at _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (c + (-(a ^ 2 * c)) * t ^ 2) (p + 1) = P.pow (c + (-(a ^ 2 * c)) * t ^ 2) p *
    (c + (-(a ^ 2 * c)) * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbci hd1 h1 hp1
  generalize P.pow (c + (-(a ^ 2 * c)) * t ^ 2) (p + 1) = W1 at *
  have hex1 := fc.exp_ne (n * I.fn Op1.arctanh ((a * t)⁻¹))
  generalize I.exp (n * I.fn Op1.arctanh ((a * t)⁻¹)) = ex1 at *
  generalize P.pow (c + (-(a ^ 2 * c)) * t ^ 2) p = W2 at *
  generalize I.fn Op1.arctanh ((a * t)⁻¹) = z1 at *
  have hfa1 : 1 + (-(a * t)⁻¹ ^ 2) = (1 + (-(a ^ 2 * t ^ 2))) * (-((a * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  have hfa2 : c + (-(a ^ 2 * c)) * t ^ 2 = c * (1 + (-(a ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + (-(a ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(a ^ 2 * t ^ 2)) = zW at *
  generalize hw1 : n ^ 2 + -(4 * (p + 1) ^ 2) = w1 at *
  field_simp
  subst hw1
  grind

theorem rule71_fractional_real : rule71.HoldsF .real :=
  rubi733r65_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real FunCalc.real

theorem rule71_fractional_complex : rule71.HoldsF .complex :=
  rubi733r65_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    FunCalc.complex

/-- 7.3.3 #67: raising `p` by 1. -/
theorem rubi733r67_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule73.conditions
      rule73.body rule73.result
      rule73.integrals := by
  intro env hcs t hF
  simp [rule73, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, -, -, hn1, hn2, -⟩ := hcs
  have hv1 : d = -(a ^ 2 * c) := by linear_combination he1
  subst hv1
  clear he1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(a * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(a * x)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + (-(a ^ 2 * c)) * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬(a) ^ 3 = 0 := by grind
  have hg2 : ¬c = 0 := by grind
  have hg3 : ¬a ^ 2 = 0 := by grind
  have hg4 : ¬a = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => c + (-(a ^ 2 * c)) * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (chain (f := fun v => n * I.fn Op1.arctanh ((a * v)⁻¹)) (fc.exp _)
    ((chain (f := fun v => (a * v)⁻¹) (ic.arctanh_at _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (c + (-(a ^ 2 * c)) * t ^ 2) (p + 1) = P.pow (c + (-(a ^ 2 * c)) * t ^ 2) p *
    (c + (-(a ^ 2 * c)) * t ^ 2) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbci hd1 h1 hp1
  generalize P.pow (c + (-(a ^ 2 * c)) * t ^ 2) (p + 1) = W1 at *
  have hex1 := fc.exp_ne (n * I.fn Op1.arctanh ((a * t)⁻¹))
  generalize I.exp (n * I.fn Op1.arctanh ((a * t)⁻¹)) = ex1 at *
  generalize P.pow (c + (-(a ^ 2 * c)) * t ^ 2) p = W2 at *
  generalize I.fn Op1.arctanh ((a * t)⁻¹) = z1 at *
  have hfa1 : 1 + (-(a * t)⁻¹ ^ 2) = (1 + (-(a ^ 2 * t ^ 2))) * (-((a * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  have hfa2 : c + (-(a ^ 2 * c)) * t ^ 2 = c * (1 + (-(a ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + (-(a ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(a ^ 2 * t ^ 2)) = zW at *
  generalize hw1 : n ^ 2 + 2 * (p + 1) = w1 at *
  generalize hw2 : n ^ 2 + -(4 * (p + 1) ^ 2) = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rule73_fractional_real : rule73.HoldsF .real :=
  rubi733r67_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real FunCalc.real

theorem rule73_fractional_complex : rule73.HoldsF .complex :=
  rubi733r67_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    FunCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem three_half {y : ℝ} (h : 0 ≤ y) : y ^ (3 * 2⁻¹ : ℝ) = Real.sqrt y ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h]
  norm_num

end

/-! Substitutions with a factor that is constant over ℝ -/

section

open OSR OSR.Calculus OSR.FractionalPower

end

end OSR.Rubi.S7_3_6
