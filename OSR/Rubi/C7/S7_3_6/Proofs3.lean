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

/-- 7.3.6 #56: `exp (n artanh (1/(a x))) (c + d x)^(n/2)` with `d = -a c`. -/
theorem rule56_fractional_real : rule56.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivHoldsUnderF Interp.real PowerExt.real "x" rule56.conditions
    rule56.body rule56.result
  intro env hcs t hF
  simp [rule56, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_exp_eq, Toolkit.real_arctanh_eq, Toolkit.real_arctanh_defined_iff] at *
  obtain ⟨h1, h2, hu⟩ := hF
  obtain ⟨hcd, hn, hpn⟩ := hcs
  have hw := S7_3.ne_of_inv h2.self_of_nhds
  have a0 : a ≠ 0 := left_ne_zero_of_mul hw
  have p1 : p + 1 ≠ 0 := by
    intro h0
    refine S7_3.not_int hn (-1) ?_
    push_cast
    linarith
  have hq := Toolkit.inv_sq hw hu.self_of_nhds
  have b0 : c + d * t ≠ 0 := K.ne_zero _ _ h1.self_of_nhds
  refine ⟨⟨⟨h1, h2, hu⟩, Or.inl ⟨a0, p1⟩⟩, ?_⟩
  have e1 := K.hasDerivAt_comp' (f := fun v => c + d * v) h1.self_of_nhds
    (((hasDerivAt_id' t).const_mul d).const_add c)
  simp only [Toolkit.real_pow_eq] at e1
  refine (((((((hasDerivAt_id' t).const_mul a).const_add 1).fun_mul e1).fun_mul
    (S7_3.exp_inv_d n hw hu.self_of_nhds))).mul_const _).congr_deriv ?_
  generalize Real.exp (n * Real.artanh (a * t)⁻¹) = X
  generalize (c + d * t) ^ p = W
  have hd : d = -(a * c) := by linarith
  have hn2 : n = 2 * p := by linarith
  subst hd hn2
  have c0 : c ≠ 0 := by
    rintro rfl
    simp at b0
  have q1 : a * t - 1 ≠ 0 := by
    intro h
    apply b0
    linear_combination -c * h
  have q2 : a * t + 1 ≠ 0 := by
    intro h
    have : (a * t) ^ 2 - 1 = 0 := by linear_combination (a * t - 1) * h
    exact hq.ne' this
  have q3 : (a * t) ^ 2 - 1 = (a * t - 1) * (a * t + 1) := by ring
  have q4 : c + -(a * c) * t = -c * (a * t - 1) := by ring
  rw [q3, q4]
  field_simp
  ring

/-- 7.3.6 #61: `exp (n artanh (1/(a x))) / (c + d x²)` with `d = -a² c`. -/
theorem rule67_fractional_real : rule67.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivHoldsUnderF Interp.real PowerExt.real "x" rule67.conditions
    rule67.body rule67.result
  intro env hcs t hF
  simp [rule67, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_powDefined_iff, Toolkit.real_exp_eq, Toolkit.real_arctanh_eq, Toolkit.real_arctanh_defined_iff] at *
  obtain ⟨⟨h2, hu⟩, h3⟩ := hF
  obtain ⟨hcd, hn⟩ := hcs
  have hw := S7_3.ne_of_inv h2.self_of_nhds
  have a0 : a ≠ 0 := left_ne_zero_of_mul hw
  have hq := Toolkit.inv_sq hw hu.self_of_nhds
  have hd : d = -(a ^ 2 * c) := by linarith
  have n0 : n ≠ 0 := by
    rintro rfl
    exact S7_3.not_int hn 0 (by simp)
  have b0 : c + d * t ^ 2 ≠ 0 := h3.self_of_nhds.elim id (K.ne_zero _ _)
  have c0 : c ≠ 0 := by
    rintro rfl
    simp [hd] at b0
  refine ⟨⟨⟨h2, hu⟩, Or.inl ⟨⟨a0, c0⟩, n0⟩⟩, ?_⟩
  refine ((S7_3.exp_inv_d n hw hu.self_of_nhds).mul_const _).congr_deriv ?_
  generalize Real.exp (n * Real.artanh (a * t)⁻¹) = X
  have q : c + d * t ^ 2 = -c * ((a * t) ^ 2 - 1) := by
    rw [hd]
    ring
  rw [q]
  have q0 := hq.ne'
  generalize (a * t) ^ 2 - 1 = Q at *
  field_simp

/-- 7.3.6 #62: `exp (n artanh (1/(a x))) / (c + d x²)^(3/2)` with `d = -a² c`. -/
theorem rule68_fractional_real : rule68.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivHoldsUnderF Interp.real PowerExt.real "x" rule68.conditions
    rule68.body rule68.result
  intro env hcs t hF
  simp [rule68, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_exp_eq, Toolkit.real_arctanh_eq, Toolkit.real_arctanh_defined_iff] at *
  obtain ⟨⟨h2, hu⟩, h3, h4⟩ := hF
  obtain ⟨hcd, hn⟩ := hcs
  have hw := S7_3.ne_of_inv h2.self_of_nhds
  have a0 : a ≠ 0 := left_ne_zero_of_mul hw
  have hq := Toolkit.inv_sq hw hu.self_of_nhds
  have hd : d = -(a ^ 2 * c) := by linarith
  have n1 : n ^ 2 + -1 ≠ 0 := by
    intro h
    have h' : (n - 1) * (n + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h' with h | h
    · exact S7_3.not_int hn 1 (by push_cast; linarith)
    · exact S7_3.not_int hn (-1) (by push_cast; linarith)
  have hni : ∀ k : ℤ, (3 * 2⁻¹ : ℝ) ≠ k := by
    intro k h
    have h' : (3 : ℝ) = ((2 * k : ℤ) : ℝ) := by
      push_cast
      linarith
    have h'' : (3 : ℤ) = 2 * k := by exact_mod_cast h'
    omega
  have hpos : ∀ᶠ x in 𝓝 t, 0 < c + d * x ^ 2 := by
    filter_upwards [h3] with x h
    rcases h with ⟨k, hk, -⟩ | h | ⟨-, k, hk⟩
    · exact absurd ((Interp.real.toInt?_eq _ _).1 hk) (hni k)
    · exact h
    · exact absurd hk (hni k)
  have b0 := hpos.self_of_nhds
  have c0 : c ≠ 0 := by
    rintro rfl
    simp [hd] at b0
  have two : Interp.real.toInt? 2 = some 2 := (Interp.real.toInt?_eq _ _).2 (by norm_num)
  refine ⟨⟨⟨h2, hu⟩, hpos.mono fun x h => ⟨two, h.le⟩,
    hpos.mono fun x h => Or.inl ⟨⟨⟨a0, c0⟩, n1⟩, (Real.sqrt_pos.2 h).ne'⟩⟩, ?_⟩
  change HasDerivAt (fun v => (n + -(a * v)) * Real.exp (n * Real.artanh (a * v)⁻¹) *
    (a * c * (n ^ 2 + -1) * Real.sqrt (c + d * v ^ 2))⁻¹) _ t
  have r0 := Real.sqrt_pos.2 b0
  have r2 := Real.sq_sqrt b0.le
  have hs := (((((hasDerivAt_id' t).fun_pow 2).const_mul d).const_add c)).sqrt b0.ne'
  have hb : HasDerivAt (fun v : ℝ => (n + -(a * v))) (-a) t := by
    simpa using (((hasDerivAt_id' t).const_mul a).fun_neg).const_add n
  refine ((hb.fun_mul (S7_3.exp_inv_d n hw hu.self_of_nhds)).fun_mul
    ((hs.const_mul (a * c * (n ^ 2 + -1))).fun_inv
      (mul_ne_zero (mul_ne_zero (mul_ne_zero a0 c0) n1) r0.ne'))).congr_deriv ?_
  have e3 := three_half b0.le
  rw [e3]
  generalize Real.exp (n * Real.artanh (a * t)⁻¹) = X
  have q : c + d * t ^ 2 = -c * ((a * t) ^ 2 - 1) := by
    rw [hd]
    ring
  have q0 := hq.ne'
  have r1 := r0.ne'
  generalize Real.sqrt (c + d * t ^ 2) = R at *
  have q5 : (a * t) ^ 2 - 1 = -(R ^ 2 * c⁻¹) := by
    rw [r2, q]
    field_simp
  rw [q5]
  subst hd
  field_simp
  first
    | grind

/-- 7.3.6 #64: `x exp (n artanh (1/(a x))) / (c + d x²)^(3/2)` with `d = -a² c`. -/
theorem rule70_fractional_real : rule70.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivHoldsUnderF Interp.real PowerExt.real "x" rule70.conditions
    rule70.body rule70.result
  intro env hcs t hF
  simp [rule70, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_exp_eq, Toolkit.real_arctanh_eq, Toolkit.real_arctanh_defined_iff] at *
  obtain ⟨⟨h2, hu⟩, h3, h4⟩ := hF
  obtain ⟨hcd, hn⟩ := hcs
  have hw := S7_3.ne_of_inv h2.self_of_nhds
  have a0 : a ≠ 0 := left_ne_zero_of_mul hw
  have hq := Toolkit.inv_sq hw hu.self_of_nhds
  have hd : d = -(a ^ 2 * c) := by linarith
  have n1 : n ^ 2 + -1 ≠ 0 := by
    intro h
    have h' : (n - 1) * (n + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h' with h | h
    · exact S7_3.not_int hn 1 (by push_cast; linarith)
    · exact S7_3.not_int hn (-1) (by push_cast; linarith)
  have hni : ∀ k : ℤ, (3 * 2⁻¹ : ℝ) ≠ k := by
    intro k h
    have h' : (3 : ℝ) = ((2 * k : ℤ) : ℝ) := by
      push_cast
      linarith
    have h'' : (3 : ℤ) = 2 * k := by exact_mod_cast h'
    omega
  have hpos : ∀ᶠ x in 𝓝 t, 0 < c + d * x ^ 2 := by
    filter_upwards [h3] with x h
    rcases h with ⟨k, hk, -⟩ | h | ⟨-, k, hk⟩
    · exact absurd ((Interp.real.toInt?_eq _ _).1 hk) (hni k)
    · exact h
    · exact absurd hk (hni k)
  have b0 := hpos.self_of_nhds
  have c0 : c ≠ 0 := by
    rintro rfl
    simp [hd] at b0
  have two : Interp.real.toInt? 2 = some 2 := (Interp.real.toInt?_eq _ _).2 (by norm_num)
  refine ⟨⟨⟨h2, hu⟩, hpos.mono fun x h => ⟨two, h.le⟩,
    hpos.mono fun x h => Or.inl ⟨⟨⟨pow_ne_zero 2 a0, c0⟩, n1⟩, (Real.sqrt_pos.2 h).ne'⟩⟩, ?_⟩
  change HasDerivAt (fun v => (a * n * v + -1) * Real.exp (n * Real.artanh (a * v)⁻¹) *
    (a ^ 2 * c * (n ^ 2 + -1) * Real.sqrt (c + d * v ^ 2))⁻¹) _ t
  have r0 := Real.sqrt_pos.2 b0
  have r2 := Real.sq_sqrt b0.le
  have hs := (((((hasDerivAt_id' t).fun_pow 2).const_mul d).const_add c)).sqrt b0.ne'
  have hb : HasDerivAt (fun v : ℝ => (a * n * v + -1)) (a * n) t := by
    simpa using ((hasDerivAt_id' t).const_mul (a * n)).add_const (-1)
  refine ((hb.fun_mul (S7_3.exp_inv_d n hw hu.self_of_nhds)).fun_mul
    ((hs.const_mul (a ^ 2 * c * (n ^ 2 + -1))).fun_inv
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 a0) c0) n1) r0.ne'))).congr_deriv ?_
  have e3 := three_half b0.le
  rw [e3]
  generalize Real.exp (n * Real.artanh (a * t)⁻¹) = X
  have q : c + d * t ^ 2 = -c * ((a * t) ^ 2 - 1) := by
    rw [hd]
    ring
  have q0 := hq.ne'
  have r1 := r0.ne'
  generalize Real.sqrt (c + d * t ^ 2) = R at *
  have q5 : (a * t) ^ 2 - 1 = -(R ^ 2 * c⁻¹) := by
    rw [r2, q]
    field_simp
  rw [q5]
  subst hd
  field_simp
  first
    | grind

/-- 7.3.6 #69: `c + d x²` is `d x² (1 - 1/(a x)²)`, with `p` an integer. -/
theorem rule75_fractional_real : rule75.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule75.conditions
    rule75.body rule75.result
      rule75.integrals
  intro env hcs t hF
  simp [rule75, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "u" = u at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_exp_eq, Toolkit.real_arctanh_eq, Toolkit.real_arctanh_defined_iff] at *
  obtain ⟨h1, h2, hu⟩ := hF
  obtain ⟨hcd, -, k, hk⟩ := hcs
  have hk := (Interp.real.toInt?_eq _ _).1 hk
  subst hk
  have hw := h2.mono fun x h => S7_3.ne_of_inv h
  have a0 : a ≠ 0 := left_ne_zero_of_mul hw.self_of_nhds
  have hx : ∀ᶠ x in 𝓝 t, x ≠ 0 := hw.mono fun x h => right_ne_zero_of_mul h
  have hb : ∀ᶠ x in 𝓝 t, c + d * x ^ 2 ≠ 0 := h1.mono fun x h => K.ne_zero _ _ h
  have hd : d = -(a ^ 2 * c) := by linarith
  have d0 : d ≠ 0 := by
    intro h0
    have hc : c = 0 := by simpa [a0, h0] using hd
    exact hb.self_of_nhds (by rw [hc, h0]; ring)
  have e0 : ∀ x, x ≠ 0 → c + d * x ^ 2 = d * (x ^ 2 * (1 + -(a ^ 2 * x ^ 2)⁻¹)) := by
    intro x h
    rw [hd]
    field_simp
    ring
  have i1 : 2 * (k : ℝ) = ((2 * k : ℤ) : ℝ) := by
    push_cast
    ring
  refine ⟨⟨⟨hx.mono fun x h => Or.inr ⟨h, 2 * k, i1⟩,
    hx.mono fun x h => Or.inl ⟨pow_ne_zero 2 a0, pow_ne_zero 2 h⟩, ?_⟩, h2, hu⟩,
    fun Φ h => ⟨Or.inr ⟨d0, k, rfl⟩, ?_⟩⟩
  · filter_upwards [hx, hb] with x h h'
    rw [e0 x h] at h'
    exact Or.inr ⟨right_ne_zero_of_mul (right_ne_zero_of_mul h'), k, rfl⟩
  refine (h.const_mul _).congr_deriv ?_
  rw [e0 t hx.self_of_nhds, i1]
  simp only [Real.rpow_intCast, mul_zpow, zpow_mul]
  norm_cast
  ring

/-- 7.3.6 #71: powers of `1 + 1/(a x)` and `1 - 1/(a x)` collected into integer powers. -/
theorem rule77_fractional_real : rule77.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule77.conditions
    rule77.body rule77.result
      rule77.integrals
  intro env hcs t hF
  simp [rule77, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "u" = u at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_exp_eq, Toolkit.real_arctanh_eq, Toolkit.real_arctanh_defined_iff, Toolkit.real_lt_iff] at *
  obtain ⟨⟨h0, h1⟩, h2, hu⟩ := hF
  obtain ⟨hcd, -, hc, ⟨k, hk⟩, j, hj⟩ := hcs
  have hk := (Interp.real.toInt?_eq _ _).1 hk
  have hj := (Interp.real.toInt?_eq _ _).1 hj
  have hc' : (∃ k : ℤ, p = k) ∨ 0 < c :=
    hc.imp (fun h => h.imp fun k h => (Interp.real.toInt?_eq _ _).1 h) id
  have hw := h2.mono fun x h => S7_3.ne_of_inv h
  have a0 : a ≠ 0 := left_ne_zero_of_mul hw.self_of_nhds
  have hx : ∀ᶠ x in 𝓝 t, x ≠ 0 := hw.mono fun x h => right_ne_zero_of_mul h
  have hi : p + -(n * 2⁻¹) = ((k - j : ℤ) : ℝ) := by
    push_cast
    linarith
  have hp := hu.mono fun x h => S7_3.pos_of h
  have e0 : ∀ x, x ≠ 0 → c + d * (x ^ 2)⁻¹ = c * ((1 + (a * x)⁻¹) * (1 + -(a * x)⁻¹)) := by
    intro x h
    have hc : c = -(a ^ 2 * d) := by linarith
    rw [hc]
    field_simp
    ring
  have es : ∀ x, x ≠ 0 → 1 + a * x = a * x * (1 + (a * x)⁻¹) := by
    intro x h
    field_simp
    ring
  have er : ∀ x, x ≠ 0 → -1 + a * x = a * x * (1 + -(a * x)⁻¹) := by
    intro x h
    field_simp
    ring
  have c0 : c ≠ 0 := by
    have h := K.ne_zero _ _ h1.self_of_nhds
    rw [e0 t hx.self_of_nhds] at h
    exact left_ne_zero_of_mul h
  refine ⟨⟨⟨⟨hx.mono fun x h => Or.inr ⟨h, k, hk⟩, hx.mono fun x h => Or.inl ?_⟩, ?_⟩, ?_⟩,
    fun Φ h => ⟨⟨hc'.elim (fun h => Or.inr ⟨c0, h⟩) Or.inl, Or.inr ⟨a0, k, hk⟩, Or.inl ?_⟩, ?_⟩⟩
  · rw [hk, Real.rpow_intCast]
    exact zpow_ne_zero _ h
  · filter_upwards [hx, hp] with x h h'
    rw [er x h]
    exact Or.inr ⟨mul_ne_zero (mul_ne_zero a0 h) h'.2.ne', k - j, hi⟩
  · filter_upwards [hx, hp] with x h h'
    rw [es x h]
    exact Or.inr ⟨mul_ne_zero (mul_ne_zero a0 h) h'.1.ne', j, hj⟩
  · rw [hk, Real.rpow_intCast]
    exact zpow_ne_zero _ a0
  obtain ⟨s, r⟩ := hp.self_of_nhds
  have t0 := hx.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  have b1 : (1 + (a * t)⁻¹) ^ p * (1 + (a * t)⁻¹) ^ (n * 2⁻¹) = (1 + (a * t)⁻¹) ^ j := by
    rw [← Real.rpow_add s, hj, Real.rpow_intCast]
  have b2 : (1 + -(a * t)⁻¹) ^ p * ((1 + -(a * t)⁻¹) ^ (n * 2⁻¹))⁻¹ =
      (1 + -(a * t)⁻¹) ^ (k - j) := by
    rw [← Real.rpow_neg r.le, ← Real.rpow_add r, hi, Real.rpow_intCast]
  rw [S7_3.exp_artanh n s r, e0 t t0, mul_pw hc' (mul_pos s r), Real.mul_rpow s.le r.le, es t t0,
    er t t0, hk, hi, hj]
  simp only [Real.rpow_intCast, mul_zpow]
  rw [← b1, ← b2]
  have a1 := zpow_ne_zero k a0
  have t1 := zpow_ne_zero k t0
  have a2 := zpow_ne_zero j a0
  have t2 := zpow_ne_zero j t0
  rw [zpow_sub₀ a0, zpow_sub₀ t0]
  field_simp

/-- 7.3.6 #66: `x² (c + d x²)^p exp (n artanh (1/(a x)))` with `n² + 2 (p + 1) = 0`. -/
theorem rule72_fractional_real : rule72.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivHoldsUnderF Interp.real PowerExt.real "x" rule72.conditions
    rule72.body rule72.result
  intro env hcs t hF
  simp [rule72, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_exp_eq, Toolkit.real_arctanh_eq, Toolkit.real_arctanh_defined_iff] at *
  obtain ⟨h1, h2, hu⟩ := hF
  obtain ⟨hcd, hn, hnp, hn1⟩ := hcs
  have hw := S7_3.ne_of_inv h2.self_of_nhds
  have a0 : a ≠ 0 := left_ne_zero_of_mul hw
  have hq := Toolkit.inv_sq hw hu.self_of_nhds
  have hd : d = -(a ^ 2 * c) := by linarith
  have n0 : n ≠ 0 := by
    rintro rfl
    exact S7_3.not_int hn 0 (by simp)
  have n1 : n ^ 2 + -1 ≠ 0 := fun h => hn1 (by linarith)
  have b0 : c + d * t ^ 2 ≠ 0 := K.ne_zero _ _ h1.self_of_nhds
  have c0 : c ≠ 0 := by
    rintro rfl
    simp [hd] at b0
  have a3 : a ^ (3 : ℝ) = a ^ 3 := by exact_mod_cast Real.rpow_natCast a 3
  rw [a3]
  have h1' : ∀ᶠ x in 𝓝 t, PowerExt.real.powDefined (c + d * x ^ 2) (p + 1) :=
    h1.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨h1', h2, hu⟩, Or.inl ⟨⟨⟨pow_ne_zero 3 a0, c0⟩, pow_ne_zero 2 n0⟩, n1⟩⟩, ?_⟩
  have e1 := K.hasDerivAt_comp' (f := fun v => c + d * v ^ 2) h1'.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul d).const_add c)
  have e2 := K.pow_add_one p b0
  simp only [Toolkit.real_pow_eq] at e1 e2
  refine ((((((hasDerivAt_id' t).const_mul (2 * (p + 1) * a)).fun_neg).add_const (-n)).fun_mul
    e1).fun_mul (S7_3.exp_inv_d n hw hu.self_of_nhds)).mul_const _ |>.congr_deriv ?_
  rw [e2]
  generalize Real.exp (n * Real.artanh (a * t)⁻¹) = X
  generalize (c + d * t ^ 2) ^ p = W
  have q : c + d * t ^ 2 = -c * ((a * t) ^ 2 - 1) := by
    rw [hd]
    ring
  have q0 := hq.ne'
  have hp : p = -(n ^ 2 * 2⁻¹) - 1 := by linarith
  rw [q]
  have q1 : a ^ 2 * t ^ 2 - 1 ≠ 0 := by rwa [mul_pow] at q0
  rw [mul_pow]
  subst hd hp
  generalize hQ : a ^ 2 * t ^ 2 - 1 = Q at *
  have hQ' : a ^ 2 * t ^ 2 = Q + 1 := by linarith
  field_simp
  grind

end

/-! Substitutions with a factor that is constant over ℝ -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule65_fractional_real : CRule.HoldsF rule65 .real :=
  antiderivSubstHoldsF_const (by decide) fun env hc => by
    have hq : env "c" ^ 2 + -(env "a" ^ 2 * env "d" ^ 2) = 0 := by
      simpa [CondF, evalF, DefinedF, RealRule.pow_eq] using (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hm := RealRule.not_int (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hc₀ : env "c" ≠ 0 := value_ne_zero (e := .var "c") (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have ha : env "a" ≠ 0 := value_ne_zero (e := .var "a") (hc _ (List.mem_of_getElem? (i := 8) rfl))
    have hp : (∃ k : ℤ, env "p" = k) ∨ 0 < env "c" := (hc _ (List.mem_of_getElem? (i := 2) rfl)).imp RealRule.int fun h => by
      simpa [CondF, evalF, DefinedF, Interp.real] using h
    refine ⟨-env "c" ^ env "p", fun v => v⁻¹, fun v hF => ?_⟩
    dsimp only [rule65] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin, RealRule.def_inv, RealRule.def_sq, RealRule.def_root, RealRule.def_funs, RealRule.def_pow, evalF, RealRule.casts, RealRule.pow_eq, RealRule.evals, Function.update_self, Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at hF ⊢
    obtain ⟨⟨h₁, h₂, h₅⟩, h₀, h₃, h₄⟩ := hF
    have hv := RealRule.pos_of_not_int hm h₁
    have e : v⁻¹ * (env "a")⁻¹ = (env "a" * v)⁻¹ := by rw [mul_inv, mul_comm]
    have e₁ : -1 * v⁻¹ * (env "a")⁻¹ = -(env "a" * v)⁻¹ := by rw [← e]; ring
    have p₀ : 0 < 1 + env "d" * v⁻¹ * (env "c")⁻¹ := by
      have : env "d" * v⁻¹ * (env "c")⁻¹ = (env "a" * v)⁻¹ ∨
          env "d" * v⁻¹ * (env "c")⁻¹ = -(env "a" * v)⁻¹ := by
        rw [← sq_eq_sq_iff_eq_or_eq_neg]
        field_simp
        linarith
      rcases this with h | h <;> rw [h] <;> linarith
    have e₂ : env "c" + env "d" * v⁻¹ = env "c" * (1 + env "d" * v⁻¹ * (env "c")⁻¹) := by
      field_simp
    simp only [e, e₁, e₂, RealRule.mul_base hp p₀, RealRule.exp_artanh h₃ h₄,
      RealRule.inv_rpow_add_two hv]
    generalize (env "a" * v)⁻¹ = w at h₃ h₄ ⊢
    have p₁ : 0 < 1 + w := by linarith
    have p₂ : 0 < 1 - w := by linarith
    have hy : 0 < v⁻¹ := inv_pos.2 hv
    have q₁ := Real.rpow_pos_of_pos hv (env "m")
    have q₂ := Real.rpow_pos_of_pos p₂ (env "n" * 2⁻¹)
    have q₃ := RealRule.rpow_ne hp hc₀
    rw [← sub_eq_add_neg]
    refine ⟨hv.ne', fun E hE hx => ?_, ⟨⟨⟨hc₀, .inl p₀⟩, ha, .inl p₁⟩, ⟨.inl hy, ha, .inl p₂⟩,
      by positivity⟩, _, RealRule.hasStrictDerivAt_inv hv.ne', by simp [hv.ne'], ?_⟩
    · rw [hx, hE "c" (by decide) (by decide), hE "p" (by decide) (by decide), mul_assoc,
        RealRule.rpow_mul_inv_rpow hv]
      exact ⟨⟨⟨RealRule.defined_of hp hc₀, .inl hv⟩, hv.ne', .inl hy⟩, by ring⟩
    · field_simp

end

end OSR.Rubi.S7_3_6
