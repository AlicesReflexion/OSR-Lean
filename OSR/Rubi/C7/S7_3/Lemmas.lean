module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rubi.Stated.Common
public import OSR.SymDeriv
public import OSR.Toolkit.IntegrationRec131
public import OSR.Toolkit.LocalSimp.Lp42HyperLogs
public import OSR.Toolkit.Lp40HyperBase
public import OSR.Toolkit.Lp40HyperReciprocal
public import OSR.Toolkit.Lp64Cx1
public import OSR.Toolkit.Lp64Cx17
public import OSR.Toolkit.Lp64Cx18
public import OSR.Toolkit.Lp64Cx19
public import OSR.Toolkit.Lp64Cx20
public import OSR.Toolkit.Lp64Cx26
public import OSR.Toolkit.Lp64Cx27
public import OSR.Toolkit.Lp64Cx28
public import OSR.Toolkit.Lp64Cx3
public import OSR.Toolkit.Lp64Cx8
public import OSR.Toolkit.Lp64Cx9
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Section7_3StatedExpArctanh
public import OSR.Toolkit.Statements.Lp40HyperRules

@[expose] public section
noncomputable section

/-! # Rubi section 7.3: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_3

section
open OSR OSR.Calculus Filter Topology
variable {K:Type} [NontriviallyNormedField K] (I:Interp K) (E:String → K)

theorem atanhRel : Toolkit.Rel I E (Toolkit.Statements.lp40HyperRules_atanh Toolkit.leftArg) (Toolkit.Statements.lp40HyperRules_atanh Toolkit.rightArg) := by
  rintro ⟨hl,hd⟩
  obtain ⟨hr,eq⟩ := Toolkit.inverseRel I E hl
  exact ⟨⟨hr,eq ▸ hd⟩,congrArg (I.fn .arctanh) eq⟩

end

section
attribute [local simp] _root_.OSR.Toolkit.lp42HyperLogs_readMinus
open OSR OSR.Calculus Filter Topology

theorem halfLogDifference (x : ℝ) (lo : -1 < x) (hi : x < 1) :
    Real.artanh x = (Real.log (1+x)-Real.log (1+-x))/2 := by
  rw [Real.artanh_eq_half_log ⟨lo.le,hi.le⟩,
    Real.log_div (by linarith : 1 + x ≠ 0) (by linarith : 1 - x ≠ 0),sub_eq_add_neg 1 x]
  ring

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem lp64Cx1_cx_sqrt_eq_zero (z : ℂ) : FnC.sqrt z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h2 := Complex.cpow_ofNat_inv_pow z 2
    simp only [FnC.sqrt] at h
    rw [h] at h2
    simpa using h2.symm
  · intro h
    subst h
    exact Complex.zero_cpow (by norm_num)

theorem lp64Cx1_cx_sqrt_one : FnC.sqrt 1 = 1 := by simp [FnC.sqrt]

theorem lp64Cx1_cx_sin_one : Complex.sin 1 = ((Real.sin 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 1).symm

theorem lp64Cx1_cx_cos_one : Complex.cos 1 = ((Real.cos 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 1).symm

theorem lp64Cx1_cx_sqrt_2 : FnC.sqrt (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx1_cx_sqrt_ofReal (r := 2) (by norm_num)

theorem lp64Cx1_cx_sqrt_inv_2 : FnC.sqrt ((2 : ℂ)⁻¹) = ((Real.sqrt (2 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx1_cx_sqrt_ofReal (r := (2 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx1_cx_sin_2 : Complex.sin (2 : ℂ) = ((Real.sin 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 2).symm

theorem lp64Cx1_cx_cos_2 : Complex.cos (2 : ℂ) = ((Real.cos 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 2).symm

theorem lp64Cx1_cx_sqrt_3 : FnC.sqrt (3 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx1_cx_sqrt_ofReal (r := 3) (by norm_num)

theorem lp64Cx1_cx_sqrt_inv_3 : FnC.sqrt ((3 : ℂ)⁻¹) = ((Real.sqrt (3 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx1_cx_sqrt_ofReal (r := (3 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx1_cx_sin_3 : Complex.sin (3 : ℂ) = ((Real.sin 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 3).symm

theorem lp64Cx1_cx_cos_3 : Complex.cos (3 : ℂ) = ((Real.cos 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 3).symm

theorem lp64Cx1_cx_sqrt_4 : FnC.sqrt (4 : ℂ) = ((Real.sqrt 4 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx1_cx_sqrt_ofReal (r := 4) (by norm_num)

theorem lp64Cx1_cx_sqrt_inv_4 : FnC.sqrt ((4 : ℂ)⁻¹) = ((Real.sqrt (4 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx1_cx_sqrt_ofReal (r := (4 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx1_cx_sin_4 : Complex.sin (4 : ℂ) = ((Real.sin 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 4).symm

theorem lp64Cx1_cx_cos_4 : Complex.cos (4 : ℂ) = ((Real.cos 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 4).symm

theorem lp64Cx1_cx_sqrt_5 : FnC.sqrt (5 : ℂ) = ((Real.sqrt 5 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx1_cx_sqrt_ofReal (r := 5) (by norm_num)

theorem lp64Cx1_cx_sqrt_inv_5 : FnC.sqrt ((5 : ℂ)⁻¹) = ((Real.sqrt (5 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx1_cx_sqrt_ofReal (r := (5 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx1_cx_sin_5 : Complex.sin (5 : ℂ) = ((Real.sin 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 5).symm

theorem lp64Cx1_cx_cos_5 : Complex.cos (5 : ℂ) = ((Real.cos 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 5).symm

theorem lp64Cx1_cx_sqrt_6 : FnC.sqrt (6 : ℂ) = ((Real.sqrt 6 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx1_cx_sqrt_ofReal (r := 6) (by norm_num)

theorem lp64Cx1_cx_sqrt_inv_6 : FnC.sqrt ((6 : ℂ)⁻¹) = ((Real.sqrt (6 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx1_cx_sqrt_ofReal (r := (6 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx1_cx_sin_6 : Complex.sin (6 : ℂ) = ((Real.sin 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 6).symm

theorem lp64Cx1_cx_cos_6 : Complex.cos (6 : ℂ) = ((Real.cos 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 6).symm

theorem lp64Cx1_cx_sqrt_7 : FnC.sqrt (7 : ℂ) = ((Real.sqrt 7 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx1_cx_sqrt_ofReal (r := 7) (by norm_num)

theorem lp64Cx1_cx_sqrt_inv_7 : FnC.sqrt ((7 : ℂ)⁻¹) = ((Real.sqrt (7 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx1_cx_sqrt_ofReal (r := (7 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx1_cx_sin_7 : Complex.sin (7 : ℂ) = ((Real.sin 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 7).symm

theorem lp64Cx1_cx_cos_7 : Complex.cos (7 : ℂ) = ((Real.cos 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 7).symm

theorem lp64Cx1_cx_sqrt_8 : FnC.sqrt (8 : ℂ) = ((Real.sqrt 8 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx1_cx_sqrt_ofReal (r := 8) (by norm_num)

theorem lp64Cx1_cx_sqrt_inv_8 : FnC.sqrt ((8 : ℂ)⁻¹) = ((Real.sqrt (8 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx1_cx_sqrt_ofReal (r := (8 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx1_cx_sin_8 : Complex.sin (8 : ℂ) = ((Real.sin 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 8).symm

theorem lp64Cx1_cx_cos_8 : Complex.cos (8 : ℂ) = ((Real.cos 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 8).symm

theorem lp64Cx1_cx_sqrt_9 : FnC.sqrt (9 : ℂ) = ((Real.sqrt 9 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx1_cx_sqrt_ofReal (r := 9) (by norm_num)

theorem lp64Cx1_cx_sqrt_inv_9 : FnC.sqrt ((9 : ℂ)⁻¹) = ((Real.sqrt (9 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx1_cx_sqrt_ofReal (r := (9 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx1_cx_sin_9 : Complex.sin (9 : ℂ) = ((Real.sin 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 9).symm

theorem lp64Cx1_cx_cos_9 : Complex.cos (9 : ℂ) = ((Real.cos 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 9).symm

theorem lp64Cx1_cx_sqrt_10 : FnC.sqrt (10 : ℂ) = ((Real.sqrt 10 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx1_cx_sqrt_ofReal (r := 10) (by norm_num)

theorem lp64Cx1_cx_sqrt_inv_10 : FnC.sqrt ((10 : ℂ)⁻¹) = ((Real.sqrt (10 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx1_cx_sqrt_ofReal (r := (10 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx1_cx_sin_10 : Complex.sin (10 : ℂ) = ((Real.sin 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 10).symm

theorem lp64Cx1_cx_cos_10 : Complex.cos (10 : ℂ) = ((Real.cos 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 10).symm

theorem lp64Cx1_cx_sqrt_11 : FnC.sqrt (11 : ℂ) = ((Real.sqrt 11 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx1_cx_sqrt_ofReal (r := 11) (by norm_num)

theorem lp64Cx1_cx_sqrt_inv_11 : FnC.sqrt ((11 : ℂ)⁻¹) = ((Real.sqrt (11 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx1_cx_sqrt_ofReal (r := (11 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx1_cx_sin_11 : Complex.sin (11 : ℂ) = ((Real.sin 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 11).symm

theorem lp64Cx1_cx_cos_11 : Complex.cos (11 : ℂ) = ((Real.cos 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 11).symm

theorem lp64Cx1_cx_sqrt_12 : FnC.sqrt (12 : ℂ) = ((Real.sqrt 12 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx1_cx_sqrt_ofReal (r := 12) (by norm_num)

theorem lp64Cx1_cx_sqrt_inv_12 : FnC.sqrt ((12 : ℂ)⁻¹) = ((Real.sqrt (12 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx1_cx_sqrt_ofReal (r := (12 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx1_cx_sin_12 : Complex.sin (12 : ℂ) = ((Real.sin 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 12).symm

theorem lp64Cx1_cx_cos_12 : Complex.cos (12 : ℂ) = ((Real.cos 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 12).symm

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem lp64Cx17_cx_sqrt_eq_zero (z : ℂ) : FnC.sqrt z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h2 := Complex.cpow_ofNat_inv_pow z 2
    simp only [FnC.sqrt] at h
    rw [h] at h2
    simpa using h2.symm
  · intro h
    subst h
    exact Complex.zero_cpow (by norm_num)

theorem lp64Cx17_cx_sqrt_one : FnC.sqrt 1 = 1 := by simp [FnC.sqrt]

theorem lp64Cx17_cx_sin_one : Complex.sin 1 = ((Real.sin 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 1).symm

theorem lp64Cx17_cx_cos_one : Complex.cos 1 = ((Real.cos 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 1).symm

theorem lp64Cx17_cx_sqrt_2 : FnC.sqrt (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx17_cx_sqrt_ofReal (r := 2) (by norm_num)

theorem lp64Cx17_cx_sqrt_inv_2 : FnC.sqrt ((2 : ℂ)⁻¹) = ((Real.sqrt (2 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx17_cx_sqrt_ofReal (r := (2 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx17_cx_sin_2 : Complex.sin (2 : ℂ) = ((Real.sin 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 2).symm

theorem lp64Cx17_cx_cos_2 : Complex.cos (2 : ℂ) = ((Real.cos 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 2).symm

theorem lp64Cx17_cx_sqrt_3 : FnC.sqrt (3 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx17_cx_sqrt_ofReal (r := 3) (by norm_num)

theorem lp64Cx17_cx_sqrt_inv_3 : FnC.sqrt ((3 : ℂ)⁻¹) = ((Real.sqrt (3 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx17_cx_sqrt_ofReal (r := (3 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx17_cx_sin_3 : Complex.sin (3 : ℂ) = ((Real.sin 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 3).symm

theorem lp64Cx17_cx_cos_3 : Complex.cos (3 : ℂ) = ((Real.cos 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 3).symm

theorem lp64Cx17_cx_sqrt_4 : FnC.sqrt (4 : ℂ) = ((Real.sqrt 4 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx17_cx_sqrt_ofReal (r := 4) (by norm_num)

theorem lp64Cx17_cx_sqrt_inv_4 : FnC.sqrt ((4 : ℂ)⁻¹) = ((Real.sqrt (4 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx17_cx_sqrt_ofReal (r := (4 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx17_cx_sin_4 : Complex.sin (4 : ℂ) = ((Real.sin 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 4).symm

theorem lp64Cx17_cx_cos_4 : Complex.cos (4 : ℂ) = ((Real.cos 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 4).symm

theorem lp64Cx17_cx_sqrt_5 : FnC.sqrt (5 : ℂ) = ((Real.sqrt 5 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx17_cx_sqrt_ofReal (r := 5) (by norm_num)

theorem lp64Cx17_cx_sqrt_inv_5 : FnC.sqrt ((5 : ℂ)⁻¹) = ((Real.sqrt (5 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx17_cx_sqrt_ofReal (r := (5 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx17_cx_sin_5 : Complex.sin (5 : ℂ) = ((Real.sin 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 5).symm

theorem lp64Cx17_cx_cos_5 : Complex.cos (5 : ℂ) = ((Real.cos 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 5).symm

theorem lp64Cx17_cx_sqrt_6 : FnC.sqrt (6 : ℂ) = ((Real.sqrt 6 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx17_cx_sqrt_ofReal (r := 6) (by norm_num)

theorem lp64Cx17_cx_sqrt_inv_6 : FnC.sqrt ((6 : ℂ)⁻¹) = ((Real.sqrt (6 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx17_cx_sqrt_ofReal (r := (6 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx17_cx_sin_6 : Complex.sin (6 : ℂ) = ((Real.sin 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 6).symm

theorem lp64Cx17_cx_cos_6 : Complex.cos (6 : ℂ) = ((Real.cos 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 6).symm

theorem lp64Cx17_cx_sqrt_7 : FnC.sqrt (7 : ℂ) = ((Real.sqrt 7 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx17_cx_sqrt_ofReal (r := 7) (by norm_num)

theorem lp64Cx17_cx_sqrt_inv_7 : FnC.sqrt ((7 : ℂ)⁻¹) = ((Real.sqrt (7 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx17_cx_sqrt_ofReal (r := (7 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx17_cx_sin_7 : Complex.sin (7 : ℂ) = ((Real.sin 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 7).symm

theorem lp64Cx17_cx_cos_7 : Complex.cos (7 : ℂ) = ((Real.cos 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 7).symm

theorem lp64Cx17_cx_sqrt_8 : FnC.sqrt (8 : ℂ) = ((Real.sqrt 8 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx17_cx_sqrt_ofReal (r := 8) (by norm_num)

theorem lp64Cx17_cx_sqrt_inv_8 : FnC.sqrt ((8 : ℂ)⁻¹) = ((Real.sqrt (8 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx17_cx_sqrt_ofReal (r := (8 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx17_cx_sin_8 : Complex.sin (8 : ℂ) = ((Real.sin 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 8).symm

theorem lp64Cx17_cx_cos_8 : Complex.cos (8 : ℂ) = ((Real.cos 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 8).symm

theorem lp64Cx17_cx_sqrt_9 : FnC.sqrt (9 : ℂ) = ((Real.sqrt 9 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx17_cx_sqrt_ofReal (r := 9) (by norm_num)

theorem lp64Cx17_cx_sqrt_inv_9 : FnC.sqrt ((9 : ℂ)⁻¹) = ((Real.sqrt (9 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx17_cx_sqrt_ofReal (r := (9 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx17_cx_sin_9 : Complex.sin (9 : ℂ) = ((Real.sin 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 9).symm

theorem lp64Cx17_cx_cos_9 : Complex.cos (9 : ℂ) = ((Real.cos 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 9).symm

theorem lp64Cx17_cx_sqrt_10 : FnC.sqrt (10 : ℂ) = ((Real.sqrt 10 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx17_cx_sqrt_ofReal (r := 10) (by norm_num)

theorem lp64Cx17_cx_sqrt_inv_10 : FnC.sqrt ((10 : ℂ)⁻¹) = ((Real.sqrt (10 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx17_cx_sqrt_ofReal (r := (10 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx17_cx_sin_10 : Complex.sin (10 : ℂ) = ((Real.sin 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 10).symm

theorem lp64Cx17_cx_cos_10 : Complex.cos (10 : ℂ) = ((Real.cos 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 10).symm

theorem lp64Cx17_cx_sqrt_11 : FnC.sqrt (11 : ℂ) = ((Real.sqrt 11 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx17_cx_sqrt_ofReal (r := 11) (by norm_num)

theorem lp64Cx17_cx_sqrt_inv_11 : FnC.sqrt ((11 : ℂ)⁻¹) = ((Real.sqrt (11 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx17_cx_sqrt_ofReal (r := (11 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx17_cx_sin_11 : Complex.sin (11 : ℂ) = ((Real.sin 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 11).symm

theorem lp64Cx17_cx_cos_11 : Complex.cos (11 : ℂ) = ((Real.cos 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 11).symm

theorem lp64Cx17_cx_sqrt_12 : FnC.sqrt (12 : ℂ) = ((Real.sqrt 12 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx17_cx_sqrt_ofReal (r := 12) (by norm_num)

theorem lp64Cx17_cx_sqrt_inv_12 : FnC.sqrt ((12 : ℂ)⁻¹) = ((Real.sqrt (12 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx17_cx_sqrt_ofReal (r := (12 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx17_cx_sin_12 : Complex.sin (12 : ℂ) = ((Real.sin 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 12).symm

theorem lp64Cx17_cx_cos_12 : Complex.cos (12 : ℂ) = ((Real.cos 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 12).symm

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem lp64Cx18_cx_sqrt_eq_zero (z : ℂ) : FnC.sqrt z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h2 := Complex.cpow_ofNat_inv_pow z 2
    simp only [FnC.sqrt] at h
    rw [h] at h2
    simpa using h2.symm
  · intro h
    subst h
    exact Complex.zero_cpow (by norm_num)

theorem lp64Cx18_cx_sqrt_one : FnC.sqrt 1 = 1 := by simp [FnC.sqrt]

theorem lp64Cx18_cx_sin_one : Complex.sin 1 = ((Real.sin 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 1).symm

theorem lp64Cx18_cx_cos_one : Complex.cos 1 = ((Real.cos 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 1).symm

theorem lp64Cx18_cx_sqrt_2 : FnC.sqrt (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx18_cx_sqrt_ofReal (r := 2) (by norm_num)

theorem lp64Cx18_cx_sqrt_inv_2 : FnC.sqrt ((2 : ℂ)⁻¹) = ((Real.sqrt (2 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx18_cx_sqrt_ofReal (r := (2 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx18_cx_sin_2 : Complex.sin (2 : ℂ) = ((Real.sin 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 2).symm

theorem lp64Cx18_cx_cos_2 : Complex.cos (2 : ℂ) = ((Real.cos 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 2).symm

theorem lp64Cx18_cx_sqrt_3 : FnC.sqrt (3 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx18_cx_sqrt_ofReal (r := 3) (by norm_num)

theorem lp64Cx18_cx_sqrt_inv_3 : FnC.sqrt ((3 : ℂ)⁻¹) = ((Real.sqrt (3 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx18_cx_sqrt_ofReal (r := (3 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx18_cx_sin_3 : Complex.sin (3 : ℂ) = ((Real.sin 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 3).symm

theorem lp64Cx18_cx_cos_3 : Complex.cos (3 : ℂ) = ((Real.cos 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 3).symm

theorem lp64Cx18_cx_sqrt_4 : FnC.sqrt (4 : ℂ) = ((Real.sqrt 4 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx18_cx_sqrt_ofReal (r := 4) (by norm_num)

theorem lp64Cx18_cx_sqrt_inv_4 : FnC.sqrt ((4 : ℂ)⁻¹) = ((Real.sqrt (4 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx18_cx_sqrt_ofReal (r := (4 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx18_cx_sin_4 : Complex.sin (4 : ℂ) = ((Real.sin 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 4).symm

theorem lp64Cx18_cx_cos_4 : Complex.cos (4 : ℂ) = ((Real.cos 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 4).symm

theorem lp64Cx18_cx_sqrt_5 : FnC.sqrt (5 : ℂ) = ((Real.sqrt 5 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx18_cx_sqrt_ofReal (r := 5) (by norm_num)

theorem lp64Cx18_cx_sqrt_inv_5 : FnC.sqrt ((5 : ℂ)⁻¹) = ((Real.sqrt (5 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx18_cx_sqrt_ofReal (r := (5 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx18_cx_sin_5 : Complex.sin (5 : ℂ) = ((Real.sin 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 5).symm

theorem lp64Cx18_cx_cos_5 : Complex.cos (5 : ℂ) = ((Real.cos 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 5).symm

theorem lp64Cx18_cx_sqrt_6 : FnC.sqrt (6 : ℂ) = ((Real.sqrt 6 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx18_cx_sqrt_ofReal (r := 6) (by norm_num)

theorem lp64Cx18_cx_sqrt_inv_6 : FnC.sqrt ((6 : ℂ)⁻¹) = ((Real.sqrt (6 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx18_cx_sqrt_ofReal (r := (6 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx18_cx_sin_6 : Complex.sin (6 : ℂ) = ((Real.sin 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 6).symm

theorem lp64Cx18_cx_cos_6 : Complex.cos (6 : ℂ) = ((Real.cos 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 6).symm

theorem lp64Cx18_cx_sqrt_7 : FnC.sqrt (7 : ℂ) = ((Real.sqrt 7 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx18_cx_sqrt_ofReal (r := 7) (by norm_num)

theorem lp64Cx18_cx_sqrt_inv_7 : FnC.sqrt ((7 : ℂ)⁻¹) = ((Real.sqrt (7 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx18_cx_sqrt_ofReal (r := (7 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx18_cx_sin_7 : Complex.sin (7 : ℂ) = ((Real.sin 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 7).symm

theorem lp64Cx18_cx_cos_7 : Complex.cos (7 : ℂ) = ((Real.cos 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 7).symm

theorem lp64Cx18_cx_sqrt_8 : FnC.sqrt (8 : ℂ) = ((Real.sqrt 8 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx18_cx_sqrt_ofReal (r := 8) (by norm_num)

theorem lp64Cx18_cx_sqrt_inv_8 : FnC.sqrt ((8 : ℂ)⁻¹) = ((Real.sqrt (8 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx18_cx_sqrt_ofReal (r := (8 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx18_cx_sin_8 : Complex.sin (8 : ℂ) = ((Real.sin 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 8).symm

theorem lp64Cx18_cx_cos_8 : Complex.cos (8 : ℂ) = ((Real.cos 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 8).symm

theorem lp64Cx18_cx_sqrt_9 : FnC.sqrt (9 : ℂ) = ((Real.sqrt 9 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx18_cx_sqrt_ofReal (r := 9) (by norm_num)

theorem lp64Cx18_cx_sqrt_inv_9 : FnC.sqrt ((9 : ℂ)⁻¹) = ((Real.sqrt (9 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx18_cx_sqrt_ofReal (r := (9 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx18_cx_sin_9 : Complex.sin (9 : ℂ) = ((Real.sin 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 9).symm

theorem lp64Cx18_cx_cos_9 : Complex.cos (9 : ℂ) = ((Real.cos 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 9).symm

theorem lp64Cx18_cx_sqrt_10 : FnC.sqrt (10 : ℂ) = ((Real.sqrt 10 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx18_cx_sqrt_ofReal (r := 10) (by norm_num)

theorem lp64Cx18_cx_sqrt_inv_10 : FnC.sqrt ((10 : ℂ)⁻¹) = ((Real.sqrt (10 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx18_cx_sqrt_ofReal (r := (10 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx18_cx_sin_10 : Complex.sin (10 : ℂ) = ((Real.sin 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 10).symm

theorem lp64Cx18_cx_cos_10 : Complex.cos (10 : ℂ) = ((Real.cos 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 10).symm

theorem lp64Cx18_cx_sqrt_11 : FnC.sqrt (11 : ℂ) = ((Real.sqrt 11 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx18_cx_sqrt_ofReal (r := 11) (by norm_num)

theorem lp64Cx18_cx_sqrt_inv_11 : FnC.sqrt ((11 : ℂ)⁻¹) = ((Real.sqrt (11 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx18_cx_sqrt_ofReal (r := (11 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx18_cx_sin_11 : Complex.sin (11 : ℂ) = ((Real.sin 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 11).symm

theorem lp64Cx18_cx_cos_11 : Complex.cos (11 : ℂ) = ((Real.cos 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 11).symm

theorem lp64Cx18_cx_sqrt_12 : FnC.sqrt (12 : ℂ) = ((Real.sqrt 12 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx18_cx_sqrt_ofReal (r := 12) (by norm_num)

theorem lp64Cx18_cx_sqrt_inv_12 : FnC.sqrt ((12 : ℂ)⁻¹) = ((Real.sqrt (12 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx18_cx_sqrt_ofReal (r := (12 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx18_cx_sin_12 : Complex.sin (12 : ℂ) = ((Real.sin 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 12).symm

theorem lp64Cx18_cx_cos_12 : Complex.cos (12 : ℂ) = ((Real.cos 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 12).symm

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem lp64Cx19_cx_sqrt_eq_zero (z : ℂ) : FnC.sqrt z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h2 := Complex.cpow_ofNat_inv_pow z 2
    simp only [FnC.sqrt] at h
    rw [h] at h2
    simpa using h2.symm
  · intro h
    subst h
    exact Complex.zero_cpow (by norm_num)

theorem lp64Cx19_cx_sqrt_one : FnC.sqrt 1 = 1 := by simp [FnC.sqrt]

theorem lp64Cx19_cx_sin_one : Complex.sin 1 = ((Real.sin 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 1).symm

theorem lp64Cx19_cx_cos_one : Complex.cos 1 = ((Real.cos 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 1).symm

theorem lp64Cx19_cx_sqrt_2 : FnC.sqrt (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx19_cx_sqrt_ofReal (r := 2) (by norm_num)

theorem lp64Cx19_cx_sqrt_inv_2 : FnC.sqrt ((2 : ℂ)⁻¹) = ((Real.sqrt (2 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx19_cx_sqrt_ofReal (r := (2 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx19_cx_sin_2 : Complex.sin (2 : ℂ) = ((Real.sin 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 2).symm

theorem lp64Cx19_cx_cos_2 : Complex.cos (2 : ℂ) = ((Real.cos 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 2).symm

theorem lp64Cx19_cx_sqrt_3 : FnC.sqrt (3 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx19_cx_sqrt_ofReal (r := 3) (by norm_num)

theorem lp64Cx19_cx_sqrt_inv_3 : FnC.sqrt ((3 : ℂ)⁻¹) = ((Real.sqrt (3 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx19_cx_sqrt_ofReal (r := (3 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx19_cx_sin_3 : Complex.sin (3 : ℂ) = ((Real.sin 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 3).symm

theorem lp64Cx19_cx_cos_3 : Complex.cos (3 : ℂ) = ((Real.cos 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 3).symm

theorem lp64Cx19_cx_sqrt_4 : FnC.sqrt (4 : ℂ) = ((Real.sqrt 4 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx19_cx_sqrt_ofReal (r := 4) (by norm_num)

theorem lp64Cx19_cx_sqrt_inv_4 : FnC.sqrt ((4 : ℂ)⁻¹) = ((Real.sqrt (4 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx19_cx_sqrt_ofReal (r := (4 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx19_cx_sin_4 : Complex.sin (4 : ℂ) = ((Real.sin 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 4).symm

theorem lp64Cx19_cx_cos_4 : Complex.cos (4 : ℂ) = ((Real.cos 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 4).symm

theorem lp64Cx19_cx_sqrt_5 : FnC.sqrt (5 : ℂ) = ((Real.sqrt 5 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx19_cx_sqrt_ofReal (r := 5) (by norm_num)

theorem lp64Cx19_cx_sqrt_inv_5 : FnC.sqrt ((5 : ℂ)⁻¹) = ((Real.sqrt (5 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx19_cx_sqrt_ofReal (r := (5 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx19_cx_sin_5 : Complex.sin (5 : ℂ) = ((Real.sin 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 5).symm

theorem lp64Cx19_cx_cos_5 : Complex.cos (5 : ℂ) = ((Real.cos 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 5).symm

theorem lp64Cx19_cx_sqrt_6 : FnC.sqrt (6 : ℂ) = ((Real.sqrt 6 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx19_cx_sqrt_ofReal (r := 6) (by norm_num)

theorem lp64Cx19_cx_sqrt_inv_6 : FnC.sqrt ((6 : ℂ)⁻¹) = ((Real.sqrt (6 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx19_cx_sqrt_ofReal (r := (6 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx19_cx_sin_6 : Complex.sin (6 : ℂ) = ((Real.sin 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 6).symm

theorem lp64Cx19_cx_cos_6 : Complex.cos (6 : ℂ) = ((Real.cos 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 6).symm

theorem lp64Cx19_cx_sqrt_7 : FnC.sqrt (7 : ℂ) = ((Real.sqrt 7 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx19_cx_sqrt_ofReal (r := 7) (by norm_num)

theorem lp64Cx19_cx_sqrt_inv_7 : FnC.sqrt ((7 : ℂ)⁻¹) = ((Real.sqrt (7 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx19_cx_sqrt_ofReal (r := (7 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx19_cx_sin_7 : Complex.sin (7 : ℂ) = ((Real.sin 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 7).symm

theorem lp64Cx19_cx_cos_7 : Complex.cos (7 : ℂ) = ((Real.cos 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 7).symm

theorem lp64Cx19_cx_sqrt_8 : FnC.sqrt (8 : ℂ) = ((Real.sqrt 8 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx19_cx_sqrt_ofReal (r := 8) (by norm_num)

theorem lp64Cx19_cx_sqrt_inv_8 : FnC.sqrt ((8 : ℂ)⁻¹) = ((Real.sqrt (8 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx19_cx_sqrt_ofReal (r := (8 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx19_cx_sin_8 : Complex.sin (8 : ℂ) = ((Real.sin 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 8).symm

theorem lp64Cx19_cx_cos_8 : Complex.cos (8 : ℂ) = ((Real.cos 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 8).symm

theorem lp64Cx19_cx_sqrt_9 : FnC.sqrt (9 : ℂ) = ((Real.sqrt 9 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx19_cx_sqrt_ofReal (r := 9) (by norm_num)

theorem lp64Cx19_cx_sqrt_inv_9 : FnC.sqrt ((9 : ℂ)⁻¹) = ((Real.sqrt (9 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx19_cx_sqrt_ofReal (r := (9 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx19_cx_sin_9 : Complex.sin (9 : ℂ) = ((Real.sin 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 9).symm

theorem lp64Cx19_cx_cos_9 : Complex.cos (9 : ℂ) = ((Real.cos 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 9).symm

theorem lp64Cx19_cx_sqrt_10 : FnC.sqrt (10 : ℂ) = ((Real.sqrt 10 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx19_cx_sqrt_ofReal (r := 10) (by norm_num)

theorem lp64Cx19_cx_sqrt_inv_10 : FnC.sqrt ((10 : ℂ)⁻¹) = ((Real.sqrt (10 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx19_cx_sqrt_ofReal (r := (10 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx19_cx_sin_10 : Complex.sin (10 : ℂ) = ((Real.sin 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 10).symm

theorem lp64Cx19_cx_cos_10 : Complex.cos (10 : ℂ) = ((Real.cos 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 10).symm

theorem lp64Cx19_cx_sqrt_11 : FnC.sqrt (11 : ℂ) = ((Real.sqrt 11 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx19_cx_sqrt_ofReal (r := 11) (by norm_num)

theorem lp64Cx19_cx_sqrt_inv_11 : FnC.sqrt ((11 : ℂ)⁻¹) = ((Real.sqrt (11 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx19_cx_sqrt_ofReal (r := (11 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx19_cx_sin_11 : Complex.sin (11 : ℂ) = ((Real.sin 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 11).symm

theorem lp64Cx19_cx_cos_11 : Complex.cos (11 : ℂ) = ((Real.cos 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 11).symm

theorem lp64Cx19_cx_sqrt_12 : FnC.sqrt (12 : ℂ) = ((Real.sqrt 12 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx19_cx_sqrt_ofReal (r := 12) (by norm_num)

theorem lp64Cx19_cx_sqrt_inv_12 : FnC.sqrt ((12 : ℂ)⁻¹) = ((Real.sqrt (12 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx19_cx_sqrt_ofReal (r := (12 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx19_cx_sin_12 : Complex.sin (12 : ℂ) = ((Real.sin 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 12).symm

theorem lp64Cx19_cx_cos_12 : Complex.cos (12 : ℂ) = ((Real.cos 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 12).symm

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem lp64Cx20_cx_sqrt_eq_zero (z : ℂ) : FnC.sqrt z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h2 := Complex.cpow_ofNat_inv_pow z 2
    simp only [FnC.sqrt] at h
    rw [h] at h2
    simpa using h2.symm
  · intro h
    subst h
    exact Complex.zero_cpow (by norm_num)

theorem lp64Cx20_cx_sqrt_one : FnC.sqrt 1 = 1 := by simp [FnC.sqrt]

theorem lp64Cx20_cx_sin_one : Complex.sin 1 = ((Real.sin 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 1).symm

theorem lp64Cx20_cx_cos_one : Complex.cos 1 = ((Real.cos 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 1).symm

theorem lp64Cx20_cx_sqrt_2 : FnC.sqrt (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx20_cx_sqrt_ofReal (r := 2) (by norm_num)

theorem lp64Cx20_cx_sqrt_inv_2 : FnC.sqrt ((2 : ℂ)⁻¹) = ((Real.sqrt (2 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx20_cx_sqrt_ofReal (r := (2 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx20_cx_sin_2 : Complex.sin (2 : ℂ) = ((Real.sin 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 2).symm

theorem lp64Cx20_cx_cos_2 : Complex.cos (2 : ℂ) = ((Real.cos 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 2).symm

theorem lp64Cx20_cx_sqrt_3 : FnC.sqrt (3 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx20_cx_sqrt_ofReal (r := 3) (by norm_num)

theorem lp64Cx20_cx_sqrt_inv_3 : FnC.sqrt ((3 : ℂ)⁻¹) = ((Real.sqrt (3 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx20_cx_sqrt_ofReal (r := (3 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx20_cx_sin_3 : Complex.sin (3 : ℂ) = ((Real.sin 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 3).symm

theorem lp64Cx20_cx_cos_3 : Complex.cos (3 : ℂ) = ((Real.cos 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 3).symm

theorem lp64Cx20_cx_sqrt_4 : FnC.sqrt (4 : ℂ) = ((Real.sqrt 4 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx20_cx_sqrt_ofReal (r := 4) (by norm_num)

theorem lp64Cx20_cx_sqrt_inv_4 : FnC.sqrt ((4 : ℂ)⁻¹) = ((Real.sqrt (4 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx20_cx_sqrt_ofReal (r := (4 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx20_cx_sin_4 : Complex.sin (4 : ℂ) = ((Real.sin 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 4).symm

theorem lp64Cx20_cx_cos_4 : Complex.cos (4 : ℂ) = ((Real.cos 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 4).symm

theorem lp64Cx20_cx_sqrt_5 : FnC.sqrt (5 : ℂ) = ((Real.sqrt 5 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx20_cx_sqrt_ofReal (r := 5) (by norm_num)

theorem lp64Cx20_cx_sqrt_inv_5 : FnC.sqrt ((5 : ℂ)⁻¹) = ((Real.sqrt (5 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx20_cx_sqrt_ofReal (r := (5 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx20_cx_sin_5 : Complex.sin (5 : ℂ) = ((Real.sin 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 5).symm

theorem lp64Cx20_cx_cos_5 : Complex.cos (5 : ℂ) = ((Real.cos 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 5).symm

theorem lp64Cx20_cx_sqrt_6 : FnC.sqrt (6 : ℂ) = ((Real.sqrt 6 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx20_cx_sqrt_ofReal (r := 6) (by norm_num)

theorem lp64Cx20_cx_sqrt_inv_6 : FnC.sqrt ((6 : ℂ)⁻¹) = ((Real.sqrt (6 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx20_cx_sqrt_ofReal (r := (6 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx20_cx_sin_6 : Complex.sin (6 : ℂ) = ((Real.sin 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 6).symm

theorem lp64Cx20_cx_cos_6 : Complex.cos (6 : ℂ) = ((Real.cos 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 6).symm

theorem lp64Cx20_cx_sqrt_7 : FnC.sqrt (7 : ℂ) = ((Real.sqrt 7 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx20_cx_sqrt_ofReal (r := 7) (by norm_num)

theorem lp64Cx20_cx_sqrt_inv_7 : FnC.sqrt ((7 : ℂ)⁻¹) = ((Real.sqrt (7 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx20_cx_sqrt_ofReal (r := (7 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx20_cx_sin_7 : Complex.sin (7 : ℂ) = ((Real.sin 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 7).symm

theorem lp64Cx20_cx_cos_7 : Complex.cos (7 : ℂ) = ((Real.cos 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 7).symm

theorem lp64Cx20_cx_sqrt_8 : FnC.sqrt (8 : ℂ) = ((Real.sqrt 8 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx20_cx_sqrt_ofReal (r := 8) (by norm_num)

theorem lp64Cx20_cx_sqrt_inv_8 : FnC.sqrt ((8 : ℂ)⁻¹) = ((Real.sqrt (8 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx20_cx_sqrt_ofReal (r := (8 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx20_cx_sin_8 : Complex.sin (8 : ℂ) = ((Real.sin 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 8).symm

theorem lp64Cx20_cx_cos_8 : Complex.cos (8 : ℂ) = ((Real.cos 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 8).symm

theorem lp64Cx20_cx_sqrt_9 : FnC.sqrt (9 : ℂ) = ((Real.sqrt 9 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx20_cx_sqrt_ofReal (r := 9) (by norm_num)

theorem lp64Cx20_cx_sqrt_inv_9 : FnC.sqrt ((9 : ℂ)⁻¹) = ((Real.sqrt (9 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx20_cx_sqrt_ofReal (r := (9 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx20_cx_sin_9 : Complex.sin (9 : ℂ) = ((Real.sin 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 9).symm

theorem lp64Cx20_cx_cos_9 : Complex.cos (9 : ℂ) = ((Real.cos 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 9).symm

theorem lp64Cx20_cx_sqrt_10 : FnC.sqrt (10 : ℂ) = ((Real.sqrt 10 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx20_cx_sqrt_ofReal (r := 10) (by norm_num)

theorem lp64Cx20_cx_sqrt_inv_10 : FnC.sqrt ((10 : ℂ)⁻¹) = ((Real.sqrt (10 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx20_cx_sqrt_ofReal (r := (10 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx20_cx_sin_10 : Complex.sin (10 : ℂ) = ((Real.sin 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 10).symm

theorem lp64Cx20_cx_cos_10 : Complex.cos (10 : ℂ) = ((Real.cos 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 10).symm

theorem lp64Cx20_cx_sqrt_11 : FnC.sqrt (11 : ℂ) = ((Real.sqrt 11 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx20_cx_sqrt_ofReal (r := 11) (by norm_num)

theorem lp64Cx20_cx_sqrt_inv_11 : FnC.sqrt ((11 : ℂ)⁻¹) = ((Real.sqrt (11 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx20_cx_sqrt_ofReal (r := (11 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx20_cx_sin_11 : Complex.sin (11 : ℂ) = ((Real.sin 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 11).symm

theorem lp64Cx20_cx_cos_11 : Complex.cos (11 : ℂ) = ((Real.cos 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 11).symm

theorem lp64Cx20_cx_sqrt_12 : FnC.sqrt (12 : ℂ) = ((Real.sqrt 12 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx20_cx_sqrt_ofReal (r := 12) (by norm_num)

theorem lp64Cx20_cx_sqrt_inv_12 : FnC.sqrt ((12 : ℂ)⁻¹) = ((Real.sqrt (12 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx20_cx_sqrt_ofReal (r := (12 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx20_cx_sin_12 : Complex.sin (12 : ℂ) = ((Real.sin 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 12).symm

theorem lp64Cx20_cx_cos_12 : Complex.cos (12 : ℂ) = ((Real.cos 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 12).symm

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem lp64Cx26_cx_sqrt_eq_zero (z : ℂ) : FnC.sqrt z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h2 := Complex.cpow_ofNat_inv_pow z 2
    simp only [FnC.sqrt] at h
    rw [h] at h2
    simpa using h2.symm
  · intro h
    subst h
    exact Complex.zero_cpow (by norm_num)

theorem lp64Cx26_cx_sqrt_one : FnC.sqrt 1 = 1 := by simp [FnC.sqrt]

theorem lp64Cx26_cx_sin_one : Complex.sin 1 = ((Real.sin 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 1).symm

theorem lp64Cx26_cx_cos_one : Complex.cos 1 = ((Real.cos 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 1).symm

theorem lp64Cx26_cx_sqrt_2 : FnC.sqrt (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx26_cx_sqrt_ofReal (r := 2) (by norm_num)

theorem lp64Cx26_cx_sqrt_inv_2 : FnC.sqrt ((2 : ℂ)⁻¹) = ((Real.sqrt (2 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx26_cx_sqrt_ofReal (r := (2 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx26_cx_sin_2 : Complex.sin (2 : ℂ) = ((Real.sin 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 2).symm

theorem lp64Cx26_cx_cos_2 : Complex.cos (2 : ℂ) = ((Real.cos 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 2).symm

theorem lp64Cx26_cx_sqrt_3 : FnC.sqrt (3 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx26_cx_sqrt_ofReal (r := 3) (by norm_num)

theorem lp64Cx26_cx_sqrt_inv_3 : FnC.sqrt ((3 : ℂ)⁻¹) = ((Real.sqrt (3 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx26_cx_sqrt_ofReal (r := (3 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx26_cx_sin_3 : Complex.sin (3 : ℂ) = ((Real.sin 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 3).symm

theorem lp64Cx26_cx_cos_3 : Complex.cos (3 : ℂ) = ((Real.cos 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 3).symm

theorem lp64Cx26_cx_sqrt_4 : FnC.sqrt (4 : ℂ) = ((Real.sqrt 4 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx26_cx_sqrt_ofReal (r := 4) (by norm_num)

theorem lp64Cx26_cx_sqrt_inv_4 : FnC.sqrt ((4 : ℂ)⁻¹) = ((Real.sqrt (4 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx26_cx_sqrt_ofReal (r := (4 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx26_cx_sin_4 : Complex.sin (4 : ℂ) = ((Real.sin 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 4).symm

theorem lp64Cx26_cx_cos_4 : Complex.cos (4 : ℂ) = ((Real.cos 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 4).symm

theorem lp64Cx26_cx_sqrt_5 : FnC.sqrt (5 : ℂ) = ((Real.sqrt 5 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx26_cx_sqrt_ofReal (r := 5) (by norm_num)

theorem lp64Cx26_cx_sqrt_inv_5 : FnC.sqrt ((5 : ℂ)⁻¹) = ((Real.sqrt (5 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx26_cx_sqrt_ofReal (r := (5 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx26_cx_sin_5 : Complex.sin (5 : ℂ) = ((Real.sin 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 5).symm

theorem lp64Cx26_cx_cos_5 : Complex.cos (5 : ℂ) = ((Real.cos 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 5).symm

theorem lp64Cx26_cx_sqrt_6 : FnC.sqrt (6 : ℂ) = ((Real.sqrt 6 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx26_cx_sqrt_ofReal (r := 6) (by norm_num)

theorem lp64Cx26_cx_sqrt_inv_6 : FnC.sqrt ((6 : ℂ)⁻¹) = ((Real.sqrt (6 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx26_cx_sqrt_ofReal (r := (6 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx26_cx_sin_6 : Complex.sin (6 : ℂ) = ((Real.sin 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 6).symm

theorem lp64Cx26_cx_cos_6 : Complex.cos (6 : ℂ) = ((Real.cos 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 6).symm

theorem lp64Cx26_cx_sqrt_7 : FnC.sqrt (7 : ℂ) = ((Real.sqrt 7 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx26_cx_sqrt_ofReal (r := 7) (by norm_num)

theorem lp64Cx26_cx_sqrt_inv_7 : FnC.sqrt ((7 : ℂ)⁻¹) = ((Real.sqrt (7 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx26_cx_sqrt_ofReal (r := (7 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx26_cx_sin_7 : Complex.sin (7 : ℂ) = ((Real.sin 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 7).symm

theorem lp64Cx26_cx_cos_7 : Complex.cos (7 : ℂ) = ((Real.cos 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 7).symm

theorem lp64Cx26_cx_sqrt_8 : FnC.sqrt (8 : ℂ) = ((Real.sqrt 8 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx26_cx_sqrt_ofReal (r := 8) (by norm_num)

theorem lp64Cx26_cx_sqrt_inv_8 : FnC.sqrt ((8 : ℂ)⁻¹) = ((Real.sqrt (8 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx26_cx_sqrt_ofReal (r := (8 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx26_cx_sin_8 : Complex.sin (8 : ℂ) = ((Real.sin 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 8).symm

theorem lp64Cx26_cx_cos_8 : Complex.cos (8 : ℂ) = ((Real.cos 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 8).symm

theorem lp64Cx26_cx_sqrt_9 : FnC.sqrt (9 : ℂ) = ((Real.sqrt 9 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx26_cx_sqrt_ofReal (r := 9) (by norm_num)

theorem lp64Cx26_cx_sqrt_inv_9 : FnC.sqrt ((9 : ℂ)⁻¹) = ((Real.sqrt (9 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx26_cx_sqrt_ofReal (r := (9 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx26_cx_sin_9 : Complex.sin (9 : ℂ) = ((Real.sin 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 9).symm

theorem lp64Cx26_cx_cos_9 : Complex.cos (9 : ℂ) = ((Real.cos 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 9).symm

theorem lp64Cx26_cx_sqrt_10 : FnC.sqrt (10 : ℂ) = ((Real.sqrt 10 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx26_cx_sqrt_ofReal (r := 10) (by norm_num)

theorem lp64Cx26_cx_sqrt_inv_10 : FnC.sqrt ((10 : ℂ)⁻¹) = ((Real.sqrt (10 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx26_cx_sqrt_ofReal (r := (10 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx26_cx_sin_10 : Complex.sin (10 : ℂ) = ((Real.sin 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 10).symm

theorem lp64Cx26_cx_cos_10 : Complex.cos (10 : ℂ) = ((Real.cos 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 10).symm

theorem lp64Cx26_cx_sqrt_11 : FnC.sqrt (11 : ℂ) = ((Real.sqrt 11 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx26_cx_sqrt_ofReal (r := 11) (by norm_num)

theorem lp64Cx26_cx_sqrt_inv_11 : FnC.sqrt ((11 : ℂ)⁻¹) = ((Real.sqrt (11 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx26_cx_sqrt_ofReal (r := (11 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx26_cx_sin_11 : Complex.sin (11 : ℂ) = ((Real.sin 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 11).symm

theorem lp64Cx26_cx_cos_11 : Complex.cos (11 : ℂ) = ((Real.cos 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 11).symm

theorem lp64Cx26_cx_sqrt_12 : FnC.sqrt (12 : ℂ) = ((Real.sqrt 12 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx26_cx_sqrt_ofReal (r := 12) (by norm_num)

theorem lp64Cx26_cx_sqrt_inv_12 : FnC.sqrt ((12 : ℂ)⁻¹) = ((Real.sqrt (12 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx26_cx_sqrt_ofReal (r := (12 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx26_cx_sin_12 : Complex.sin (12 : ℂ) = ((Real.sin 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 12).symm

theorem lp64Cx26_cx_cos_12 : Complex.cos (12 : ℂ) = ((Real.cos 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 12).symm

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem lp64Cx27_cx_sqrt_eq_zero (z : ℂ) : FnC.sqrt z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h2 := Complex.cpow_ofNat_inv_pow z 2
    simp only [FnC.sqrt] at h
    rw [h] at h2
    simpa using h2.symm
  · intro h
    subst h
    exact Complex.zero_cpow (by norm_num)

theorem lp64Cx27_cx_sqrt_one : FnC.sqrt 1 = 1 := by simp [FnC.sqrt]

theorem lp64Cx27_cx_sin_one : Complex.sin 1 = ((Real.sin 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 1).symm

theorem lp64Cx27_cx_cos_one : Complex.cos 1 = ((Real.cos 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 1).symm

theorem lp64Cx27_cx_sqrt_2 : FnC.sqrt (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx27_cx_sqrt_ofReal (r := 2) (by norm_num)

theorem lp64Cx27_cx_sqrt_inv_2 : FnC.sqrt ((2 : ℂ)⁻¹) = ((Real.sqrt (2 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx27_cx_sqrt_ofReal (r := (2 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx27_cx_sin_2 : Complex.sin (2 : ℂ) = ((Real.sin 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 2).symm

theorem lp64Cx27_cx_cos_2 : Complex.cos (2 : ℂ) = ((Real.cos 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 2).symm

theorem lp64Cx27_cx_sqrt_3 : FnC.sqrt (3 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx27_cx_sqrt_ofReal (r := 3) (by norm_num)

theorem lp64Cx27_cx_sqrt_inv_3 : FnC.sqrt ((3 : ℂ)⁻¹) = ((Real.sqrt (3 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx27_cx_sqrt_ofReal (r := (3 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx27_cx_sin_3 : Complex.sin (3 : ℂ) = ((Real.sin 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 3).symm

theorem lp64Cx27_cx_cos_3 : Complex.cos (3 : ℂ) = ((Real.cos 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 3).symm

theorem lp64Cx27_cx_sqrt_4 : FnC.sqrt (4 : ℂ) = ((Real.sqrt 4 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx27_cx_sqrt_ofReal (r := 4) (by norm_num)

theorem lp64Cx27_cx_sqrt_inv_4 : FnC.sqrt ((4 : ℂ)⁻¹) = ((Real.sqrt (4 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx27_cx_sqrt_ofReal (r := (4 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx27_cx_sin_4 : Complex.sin (4 : ℂ) = ((Real.sin 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 4).symm

theorem lp64Cx27_cx_cos_4 : Complex.cos (4 : ℂ) = ((Real.cos 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 4).symm

theorem lp64Cx27_cx_sqrt_5 : FnC.sqrt (5 : ℂ) = ((Real.sqrt 5 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx27_cx_sqrt_ofReal (r := 5) (by norm_num)

theorem lp64Cx27_cx_sqrt_inv_5 : FnC.sqrt ((5 : ℂ)⁻¹) = ((Real.sqrt (5 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx27_cx_sqrt_ofReal (r := (5 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx27_cx_sin_5 : Complex.sin (5 : ℂ) = ((Real.sin 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 5).symm

theorem lp64Cx27_cx_cos_5 : Complex.cos (5 : ℂ) = ((Real.cos 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 5).symm

theorem lp64Cx27_cx_sqrt_6 : FnC.sqrt (6 : ℂ) = ((Real.sqrt 6 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx27_cx_sqrt_ofReal (r := 6) (by norm_num)

theorem lp64Cx27_cx_sqrt_inv_6 : FnC.sqrt ((6 : ℂ)⁻¹) = ((Real.sqrt (6 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx27_cx_sqrt_ofReal (r := (6 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx27_cx_sin_6 : Complex.sin (6 : ℂ) = ((Real.sin 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 6).symm

theorem lp64Cx27_cx_cos_6 : Complex.cos (6 : ℂ) = ((Real.cos 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 6).symm

theorem lp64Cx27_cx_sqrt_7 : FnC.sqrt (7 : ℂ) = ((Real.sqrt 7 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx27_cx_sqrt_ofReal (r := 7) (by norm_num)

theorem lp64Cx27_cx_sqrt_inv_7 : FnC.sqrt ((7 : ℂ)⁻¹) = ((Real.sqrt (7 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx27_cx_sqrt_ofReal (r := (7 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx27_cx_sin_7 : Complex.sin (7 : ℂ) = ((Real.sin 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 7).symm

theorem lp64Cx27_cx_cos_7 : Complex.cos (7 : ℂ) = ((Real.cos 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 7).symm

theorem lp64Cx27_cx_sqrt_8 : FnC.sqrt (8 : ℂ) = ((Real.sqrt 8 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx27_cx_sqrt_ofReal (r := 8) (by norm_num)

theorem lp64Cx27_cx_sqrt_inv_8 : FnC.sqrt ((8 : ℂ)⁻¹) = ((Real.sqrt (8 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx27_cx_sqrt_ofReal (r := (8 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx27_cx_sin_8 : Complex.sin (8 : ℂ) = ((Real.sin 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 8).symm

theorem lp64Cx27_cx_cos_8 : Complex.cos (8 : ℂ) = ((Real.cos 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 8).symm

theorem lp64Cx27_cx_sqrt_9 : FnC.sqrt (9 : ℂ) = ((Real.sqrt 9 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx27_cx_sqrt_ofReal (r := 9) (by norm_num)

theorem lp64Cx27_cx_sqrt_inv_9 : FnC.sqrt ((9 : ℂ)⁻¹) = ((Real.sqrt (9 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx27_cx_sqrt_ofReal (r := (9 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx27_cx_sin_9 : Complex.sin (9 : ℂ) = ((Real.sin 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 9).symm

theorem lp64Cx27_cx_cos_9 : Complex.cos (9 : ℂ) = ((Real.cos 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 9).symm

theorem lp64Cx27_cx_sqrt_10 : FnC.sqrt (10 : ℂ) = ((Real.sqrt 10 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx27_cx_sqrt_ofReal (r := 10) (by norm_num)

theorem lp64Cx27_cx_sqrt_inv_10 : FnC.sqrt ((10 : ℂ)⁻¹) = ((Real.sqrt (10 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx27_cx_sqrt_ofReal (r := (10 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx27_cx_sin_10 : Complex.sin (10 : ℂ) = ((Real.sin 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 10).symm

theorem lp64Cx27_cx_cos_10 : Complex.cos (10 : ℂ) = ((Real.cos 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 10).symm

theorem lp64Cx27_cx_sqrt_11 : FnC.sqrt (11 : ℂ) = ((Real.sqrt 11 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx27_cx_sqrt_ofReal (r := 11) (by norm_num)

theorem lp64Cx27_cx_sqrt_inv_11 : FnC.sqrt ((11 : ℂ)⁻¹) = ((Real.sqrt (11 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx27_cx_sqrt_ofReal (r := (11 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx27_cx_sin_11 : Complex.sin (11 : ℂ) = ((Real.sin 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 11).symm

theorem lp64Cx27_cx_cos_11 : Complex.cos (11 : ℂ) = ((Real.cos 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 11).symm

theorem lp64Cx27_cx_sqrt_12 : FnC.sqrt (12 : ℂ) = ((Real.sqrt 12 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx27_cx_sqrt_ofReal (r := 12) (by norm_num)

theorem lp64Cx27_cx_sqrt_inv_12 : FnC.sqrt ((12 : ℂ)⁻¹) = ((Real.sqrt (12 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx27_cx_sqrt_ofReal (r := (12 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx27_cx_sin_12 : Complex.sin (12 : ℂ) = ((Real.sin 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 12).symm

theorem lp64Cx27_cx_cos_12 : Complex.cos (12 : ℂ) = ((Real.cos 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 12).symm

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem lp64Cx28_cx_sqrt_eq_zero (z : ℂ) : FnC.sqrt z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h2 := Complex.cpow_ofNat_inv_pow z 2
    simp only [FnC.sqrt] at h
    rw [h] at h2
    simpa using h2.symm
  · intro h
    subst h
    exact Complex.zero_cpow (by norm_num)

theorem lp64Cx28_cx_sqrt_one : FnC.sqrt 1 = 1 := by simp [FnC.sqrt]

theorem lp64Cx28_cx_sin_one : Complex.sin 1 = ((Real.sin 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 1).symm

theorem lp64Cx28_cx_cos_one : Complex.cos 1 = ((Real.cos 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 1).symm

theorem lp64Cx28_cx_sqrt_2 : FnC.sqrt (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx28_cx_sqrt_ofReal (r := 2) (by norm_num)

theorem lp64Cx28_cx_sqrt_inv_2 : FnC.sqrt ((2 : ℂ)⁻¹) = ((Real.sqrt (2 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx28_cx_sqrt_ofReal (r := (2 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx28_cx_sin_2 : Complex.sin (2 : ℂ) = ((Real.sin 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 2).symm

theorem lp64Cx28_cx_cos_2 : Complex.cos (2 : ℂ) = ((Real.cos 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 2).symm

theorem lp64Cx28_cx_sqrt_3 : FnC.sqrt (3 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx28_cx_sqrt_ofReal (r := 3) (by norm_num)

theorem lp64Cx28_cx_sqrt_inv_3 : FnC.sqrt ((3 : ℂ)⁻¹) = ((Real.sqrt (3 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx28_cx_sqrt_ofReal (r := (3 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx28_cx_sin_3 : Complex.sin (3 : ℂ) = ((Real.sin 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 3).symm

theorem lp64Cx28_cx_cos_3 : Complex.cos (3 : ℂ) = ((Real.cos 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 3).symm

theorem lp64Cx28_cx_sqrt_4 : FnC.sqrt (4 : ℂ) = ((Real.sqrt 4 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx28_cx_sqrt_ofReal (r := 4) (by norm_num)

theorem lp64Cx28_cx_sqrt_inv_4 : FnC.sqrt ((4 : ℂ)⁻¹) = ((Real.sqrt (4 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx28_cx_sqrt_ofReal (r := (4 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx28_cx_sin_4 : Complex.sin (4 : ℂ) = ((Real.sin 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 4).symm

theorem lp64Cx28_cx_cos_4 : Complex.cos (4 : ℂ) = ((Real.cos 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 4).symm

theorem lp64Cx28_cx_sqrt_5 : FnC.sqrt (5 : ℂ) = ((Real.sqrt 5 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx28_cx_sqrt_ofReal (r := 5) (by norm_num)

theorem lp64Cx28_cx_sqrt_inv_5 : FnC.sqrt ((5 : ℂ)⁻¹) = ((Real.sqrt (5 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx28_cx_sqrt_ofReal (r := (5 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx28_cx_sin_5 : Complex.sin (5 : ℂ) = ((Real.sin 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 5).symm

theorem lp64Cx28_cx_cos_5 : Complex.cos (5 : ℂ) = ((Real.cos 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 5).symm

theorem lp64Cx28_cx_sqrt_6 : FnC.sqrt (6 : ℂ) = ((Real.sqrt 6 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx28_cx_sqrt_ofReal (r := 6) (by norm_num)

theorem lp64Cx28_cx_sqrt_inv_6 : FnC.sqrt ((6 : ℂ)⁻¹) = ((Real.sqrt (6 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx28_cx_sqrt_ofReal (r := (6 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx28_cx_sin_6 : Complex.sin (6 : ℂ) = ((Real.sin 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 6).symm

theorem lp64Cx28_cx_cos_6 : Complex.cos (6 : ℂ) = ((Real.cos 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 6).symm

theorem lp64Cx28_cx_sqrt_7 : FnC.sqrt (7 : ℂ) = ((Real.sqrt 7 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx28_cx_sqrt_ofReal (r := 7) (by norm_num)

theorem lp64Cx28_cx_sqrt_inv_7 : FnC.sqrt ((7 : ℂ)⁻¹) = ((Real.sqrt (7 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx28_cx_sqrt_ofReal (r := (7 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx28_cx_sin_7 : Complex.sin (7 : ℂ) = ((Real.sin 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 7).symm

theorem lp64Cx28_cx_cos_7 : Complex.cos (7 : ℂ) = ((Real.cos 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 7).symm

theorem lp64Cx28_cx_sqrt_8 : FnC.sqrt (8 : ℂ) = ((Real.sqrt 8 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx28_cx_sqrt_ofReal (r := 8) (by norm_num)

theorem lp64Cx28_cx_sqrt_inv_8 : FnC.sqrt ((8 : ℂ)⁻¹) = ((Real.sqrt (8 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx28_cx_sqrt_ofReal (r := (8 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx28_cx_sin_8 : Complex.sin (8 : ℂ) = ((Real.sin 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 8).symm

theorem lp64Cx28_cx_cos_8 : Complex.cos (8 : ℂ) = ((Real.cos 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 8).symm

theorem lp64Cx28_cx_sqrt_9 : FnC.sqrt (9 : ℂ) = ((Real.sqrt 9 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx28_cx_sqrt_ofReal (r := 9) (by norm_num)

theorem lp64Cx28_cx_sqrt_inv_9 : FnC.sqrt ((9 : ℂ)⁻¹) = ((Real.sqrt (9 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx28_cx_sqrt_ofReal (r := (9 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx28_cx_sin_9 : Complex.sin (9 : ℂ) = ((Real.sin 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 9).symm

theorem lp64Cx28_cx_cos_9 : Complex.cos (9 : ℂ) = ((Real.cos 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 9).symm

theorem lp64Cx28_cx_sqrt_10 : FnC.sqrt (10 : ℂ) = ((Real.sqrt 10 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx28_cx_sqrt_ofReal (r := 10) (by norm_num)

theorem lp64Cx28_cx_sqrt_inv_10 : FnC.sqrt ((10 : ℂ)⁻¹) = ((Real.sqrt (10 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx28_cx_sqrt_ofReal (r := (10 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx28_cx_sin_10 : Complex.sin (10 : ℂ) = ((Real.sin 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 10).symm

theorem lp64Cx28_cx_cos_10 : Complex.cos (10 : ℂ) = ((Real.cos 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 10).symm

theorem lp64Cx28_cx_sqrt_11 : FnC.sqrt (11 : ℂ) = ((Real.sqrt 11 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx28_cx_sqrt_ofReal (r := 11) (by norm_num)

theorem lp64Cx28_cx_sqrt_inv_11 : FnC.sqrt ((11 : ℂ)⁻¹) = ((Real.sqrt (11 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx28_cx_sqrt_ofReal (r := (11 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx28_cx_sin_11 : Complex.sin (11 : ℂ) = ((Real.sin 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 11).symm

theorem lp64Cx28_cx_cos_11 : Complex.cos (11 : ℂ) = ((Real.cos 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 11).symm

theorem lp64Cx28_cx_sqrt_12 : FnC.sqrt (12 : ℂ) = ((Real.sqrt 12 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx28_cx_sqrt_ofReal (r := 12) (by norm_num)

theorem lp64Cx28_cx_sqrt_inv_12 : FnC.sqrt ((12 : ℂ)⁻¹) = ((Real.sqrt (12 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx28_cx_sqrt_ofReal (r := (12 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx28_cx_sin_12 : Complex.sin (12 : ℂ) = ((Real.sin 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 12).symm

theorem lp64Cx28_cx_cos_12 : Complex.cos (12 : ℂ) = ((Real.cos 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 12).symm

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem lp64Cx3_cx_sqrt_eq_zero (z : ℂ) : FnC.sqrt z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h2 := Complex.cpow_ofNat_inv_pow z 2
    simp only [FnC.sqrt] at h
    rw [h] at h2
    simpa using h2.symm
  · intro h
    subst h
    exact Complex.zero_cpow (by norm_num)

theorem lp64Cx3_cx_sqrt_one : FnC.sqrt 1 = 1 := by simp [FnC.sqrt]

theorem lp64Cx3_cx_sin_one : Complex.sin 1 = ((Real.sin 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 1).symm

theorem lp64Cx3_cx_cos_one : Complex.cos 1 = ((Real.cos 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 1).symm

theorem lp64Cx3_cx_sqrt_2 : FnC.sqrt (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx3_cx_sqrt_ofReal (r := 2) (by norm_num)

theorem lp64Cx3_cx_sqrt_inv_2 : FnC.sqrt ((2 : ℂ)⁻¹) = ((Real.sqrt (2 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx3_cx_sqrt_ofReal (r := (2 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx3_cx_sin_2 : Complex.sin (2 : ℂ) = ((Real.sin 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 2).symm

theorem lp64Cx3_cx_cos_2 : Complex.cos (2 : ℂ) = ((Real.cos 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 2).symm

theorem lp64Cx3_cx_sqrt_3 : FnC.sqrt (3 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx3_cx_sqrt_ofReal (r := 3) (by norm_num)

theorem lp64Cx3_cx_sqrt_inv_3 : FnC.sqrt ((3 : ℂ)⁻¹) = ((Real.sqrt (3 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx3_cx_sqrt_ofReal (r := (3 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx3_cx_sin_3 : Complex.sin (3 : ℂ) = ((Real.sin 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 3).symm

theorem lp64Cx3_cx_cos_3 : Complex.cos (3 : ℂ) = ((Real.cos 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 3).symm

theorem lp64Cx3_cx_sqrt_4 : FnC.sqrt (4 : ℂ) = ((Real.sqrt 4 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx3_cx_sqrt_ofReal (r := 4) (by norm_num)

theorem lp64Cx3_cx_sqrt_inv_4 : FnC.sqrt ((4 : ℂ)⁻¹) = ((Real.sqrt (4 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx3_cx_sqrt_ofReal (r := (4 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx3_cx_sin_4 : Complex.sin (4 : ℂ) = ((Real.sin 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 4).symm

theorem lp64Cx3_cx_cos_4 : Complex.cos (4 : ℂ) = ((Real.cos 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 4).symm

theorem lp64Cx3_cx_sqrt_5 : FnC.sqrt (5 : ℂ) = ((Real.sqrt 5 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx3_cx_sqrt_ofReal (r := 5) (by norm_num)

theorem lp64Cx3_cx_sqrt_inv_5 : FnC.sqrt ((5 : ℂ)⁻¹) = ((Real.sqrt (5 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx3_cx_sqrt_ofReal (r := (5 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx3_cx_sin_5 : Complex.sin (5 : ℂ) = ((Real.sin 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 5).symm

theorem lp64Cx3_cx_cos_5 : Complex.cos (5 : ℂ) = ((Real.cos 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 5).symm

theorem lp64Cx3_cx_sqrt_6 : FnC.sqrt (6 : ℂ) = ((Real.sqrt 6 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx3_cx_sqrt_ofReal (r := 6) (by norm_num)

theorem lp64Cx3_cx_sqrt_inv_6 : FnC.sqrt ((6 : ℂ)⁻¹) = ((Real.sqrt (6 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx3_cx_sqrt_ofReal (r := (6 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx3_cx_sin_6 : Complex.sin (6 : ℂ) = ((Real.sin 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 6).symm

theorem lp64Cx3_cx_cos_6 : Complex.cos (6 : ℂ) = ((Real.cos 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 6).symm

theorem lp64Cx3_cx_sqrt_7 : FnC.sqrt (7 : ℂ) = ((Real.sqrt 7 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx3_cx_sqrt_ofReal (r := 7) (by norm_num)

theorem lp64Cx3_cx_sqrt_inv_7 : FnC.sqrt ((7 : ℂ)⁻¹) = ((Real.sqrt (7 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx3_cx_sqrt_ofReal (r := (7 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx3_cx_sin_7 : Complex.sin (7 : ℂ) = ((Real.sin 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 7).symm

theorem lp64Cx3_cx_cos_7 : Complex.cos (7 : ℂ) = ((Real.cos 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 7).symm

theorem lp64Cx3_cx_sqrt_8 : FnC.sqrt (8 : ℂ) = ((Real.sqrt 8 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx3_cx_sqrt_ofReal (r := 8) (by norm_num)

theorem lp64Cx3_cx_sqrt_inv_8 : FnC.sqrt ((8 : ℂ)⁻¹) = ((Real.sqrt (8 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx3_cx_sqrt_ofReal (r := (8 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx3_cx_sin_8 : Complex.sin (8 : ℂ) = ((Real.sin 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 8).symm

theorem lp64Cx3_cx_cos_8 : Complex.cos (8 : ℂ) = ((Real.cos 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 8).symm

theorem lp64Cx3_cx_sqrt_9 : FnC.sqrt (9 : ℂ) = ((Real.sqrt 9 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx3_cx_sqrt_ofReal (r := 9) (by norm_num)

theorem lp64Cx3_cx_sqrt_inv_9 : FnC.sqrt ((9 : ℂ)⁻¹) = ((Real.sqrt (9 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx3_cx_sqrt_ofReal (r := (9 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx3_cx_sin_9 : Complex.sin (9 : ℂ) = ((Real.sin 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 9).symm

theorem lp64Cx3_cx_cos_9 : Complex.cos (9 : ℂ) = ((Real.cos 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 9).symm

theorem lp64Cx3_cx_sqrt_10 : FnC.sqrt (10 : ℂ) = ((Real.sqrt 10 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx3_cx_sqrt_ofReal (r := 10) (by norm_num)

theorem lp64Cx3_cx_sqrt_inv_10 : FnC.sqrt ((10 : ℂ)⁻¹) = ((Real.sqrt (10 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx3_cx_sqrt_ofReal (r := (10 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx3_cx_sin_10 : Complex.sin (10 : ℂ) = ((Real.sin 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 10).symm

theorem lp64Cx3_cx_cos_10 : Complex.cos (10 : ℂ) = ((Real.cos 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 10).symm

theorem lp64Cx3_cx_sqrt_11 : FnC.sqrt (11 : ℂ) = ((Real.sqrt 11 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx3_cx_sqrt_ofReal (r := 11) (by norm_num)

theorem lp64Cx3_cx_sqrt_inv_11 : FnC.sqrt ((11 : ℂ)⁻¹) = ((Real.sqrt (11 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx3_cx_sqrt_ofReal (r := (11 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx3_cx_sin_11 : Complex.sin (11 : ℂ) = ((Real.sin 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 11).symm

theorem lp64Cx3_cx_cos_11 : Complex.cos (11 : ℂ) = ((Real.cos 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 11).symm

theorem lp64Cx3_cx_sqrt_12 : FnC.sqrt (12 : ℂ) = ((Real.sqrt 12 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx3_cx_sqrt_ofReal (r := 12) (by norm_num)

theorem lp64Cx3_cx_sqrt_inv_12 : FnC.sqrt ((12 : ℂ)⁻¹) = ((Real.sqrt (12 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx3_cx_sqrt_ofReal (r := (12 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx3_cx_sin_12 : Complex.sin (12 : ℂ) = ((Real.sin 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 12).symm

theorem lp64Cx3_cx_cos_12 : Complex.cos (12 : ℂ) = ((Real.cos 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 12).symm

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem lp64Cx8_cx_sqrt_eq_zero (z : ℂ) : FnC.sqrt z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h2 := Complex.cpow_ofNat_inv_pow z 2
    simp only [FnC.sqrt] at h
    rw [h] at h2
    simpa using h2.symm
  · intro h
    subst h
    exact Complex.zero_cpow (by norm_num)

theorem lp64Cx8_cx_sqrt_one : FnC.sqrt 1 = 1 := by simp [FnC.sqrt]

theorem lp64Cx8_cx_sin_one : Complex.sin 1 = ((Real.sin 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 1).symm

theorem lp64Cx8_cx_cos_one : Complex.cos 1 = ((Real.cos 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 1).symm

theorem lp64Cx8_cx_sqrt_2 : FnC.sqrt (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx8_cx_sqrt_ofReal (r := 2) (by norm_num)

theorem lp64Cx8_cx_sqrt_inv_2 : FnC.sqrt ((2 : ℂ)⁻¹) = ((Real.sqrt (2 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx8_cx_sqrt_ofReal (r := (2 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx8_cx_sin_2 : Complex.sin (2 : ℂ) = ((Real.sin 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 2).symm

theorem lp64Cx8_cx_cos_2 : Complex.cos (2 : ℂ) = ((Real.cos 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 2).symm

theorem lp64Cx8_cx_sqrt_3 : FnC.sqrt (3 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx8_cx_sqrt_ofReal (r := 3) (by norm_num)

theorem lp64Cx8_cx_sqrt_inv_3 : FnC.sqrt ((3 : ℂ)⁻¹) = ((Real.sqrt (3 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx8_cx_sqrt_ofReal (r := (3 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx8_cx_sin_3 : Complex.sin (3 : ℂ) = ((Real.sin 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 3).symm

theorem lp64Cx8_cx_cos_3 : Complex.cos (3 : ℂ) = ((Real.cos 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 3).symm

theorem lp64Cx8_cx_sqrt_4 : FnC.sqrt (4 : ℂ) = ((Real.sqrt 4 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx8_cx_sqrt_ofReal (r := 4) (by norm_num)

theorem lp64Cx8_cx_sqrt_inv_4 : FnC.sqrt ((4 : ℂ)⁻¹) = ((Real.sqrt (4 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx8_cx_sqrt_ofReal (r := (4 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx8_cx_sin_4 : Complex.sin (4 : ℂ) = ((Real.sin 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 4).symm

theorem lp64Cx8_cx_cos_4 : Complex.cos (4 : ℂ) = ((Real.cos 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 4).symm

theorem lp64Cx8_cx_sqrt_5 : FnC.sqrt (5 : ℂ) = ((Real.sqrt 5 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx8_cx_sqrt_ofReal (r := 5) (by norm_num)

theorem lp64Cx8_cx_sqrt_inv_5 : FnC.sqrt ((5 : ℂ)⁻¹) = ((Real.sqrt (5 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx8_cx_sqrt_ofReal (r := (5 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx8_cx_sin_5 : Complex.sin (5 : ℂ) = ((Real.sin 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 5).symm

theorem lp64Cx8_cx_cos_5 : Complex.cos (5 : ℂ) = ((Real.cos 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 5).symm

theorem lp64Cx8_cx_sqrt_6 : FnC.sqrt (6 : ℂ) = ((Real.sqrt 6 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx8_cx_sqrt_ofReal (r := 6) (by norm_num)

theorem lp64Cx8_cx_sqrt_inv_6 : FnC.sqrt ((6 : ℂ)⁻¹) = ((Real.sqrt (6 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx8_cx_sqrt_ofReal (r := (6 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx8_cx_sin_6 : Complex.sin (6 : ℂ) = ((Real.sin 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 6).symm

theorem lp64Cx8_cx_cos_6 : Complex.cos (6 : ℂ) = ((Real.cos 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 6).symm

theorem lp64Cx8_cx_sqrt_7 : FnC.sqrt (7 : ℂ) = ((Real.sqrt 7 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx8_cx_sqrt_ofReal (r := 7) (by norm_num)

theorem lp64Cx8_cx_sqrt_inv_7 : FnC.sqrt ((7 : ℂ)⁻¹) = ((Real.sqrt (7 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx8_cx_sqrt_ofReal (r := (7 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx8_cx_sin_7 : Complex.sin (7 : ℂ) = ((Real.sin 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 7).symm

theorem lp64Cx8_cx_cos_7 : Complex.cos (7 : ℂ) = ((Real.cos 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 7).symm

theorem lp64Cx8_cx_sqrt_8 : FnC.sqrt (8 : ℂ) = ((Real.sqrt 8 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx8_cx_sqrt_ofReal (r := 8) (by norm_num)

theorem lp64Cx8_cx_sqrt_inv_8 : FnC.sqrt ((8 : ℂ)⁻¹) = ((Real.sqrt (8 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx8_cx_sqrt_ofReal (r := (8 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx8_cx_sin_8 : Complex.sin (8 : ℂ) = ((Real.sin 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 8).symm

theorem lp64Cx8_cx_cos_8 : Complex.cos (8 : ℂ) = ((Real.cos 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 8).symm

theorem lp64Cx8_cx_sqrt_9 : FnC.sqrt (9 : ℂ) = ((Real.sqrt 9 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx8_cx_sqrt_ofReal (r := 9) (by norm_num)

theorem lp64Cx8_cx_sqrt_inv_9 : FnC.sqrt ((9 : ℂ)⁻¹) = ((Real.sqrt (9 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx8_cx_sqrt_ofReal (r := (9 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx8_cx_sin_9 : Complex.sin (9 : ℂ) = ((Real.sin 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 9).symm

theorem lp64Cx8_cx_cos_9 : Complex.cos (9 : ℂ) = ((Real.cos 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 9).symm

theorem lp64Cx8_cx_sqrt_10 : FnC.sqrt (10 : ℂ) = ((Real.sqrt 10 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx8_cx_sqrt_ofReal (r := 10) (by norm_num)

theorem lp64Cx8_cx_sqrt_inv_10 : FnC.sqrt ((10 : ℂ)⁻¹) = ((Real.sqrt (10 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx8_cx_sqrt_ofReal (r := (10 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx8_cx_sin_10 : Complex.sin (10 : ℂ) = ((Real.sin 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 10).symm

theorem lp64Cx8_cx_cos_10 : Complex.cos (10 : ℂ) = ((Real.cos 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 10).symm

theorem lp64Cx8_cx_sqrt_11 : FnC.sqrt (11 : ℂ) = ((Real.sqrt 11 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx8_cx_sqrt_ofReal (r := 11) (by norm_num)

theorem lp64Cx8_cx_sqrt_inv_11 : FnC.sqrt ((11 : ℂ)⁻¹) = ((Real.sqrt (11 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx8_cx_sqrt_ofReal (r := (11 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx8_cx_sin_11 : Complex.sin (11 : ℂ) = ((Real.sin 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 11).symm

theorem lp64Cx8_cx_cos_11 : Complex.cos (11 : ℂ) = ((Real.cos 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 11).symm

theorem lp64Cx8_cx_sqrt_12 : FnC.sqrt (12 : ℂ) = ((Real.sqrt 12 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx8_cx_sqrt_ofReal (r := 12) (by norm_num)

theorem lp64Cx8_cx_sqrt_inv_12 : FnC.sqrt ((12 : ℂ)⁻¹) = ((Real.sqrt (12 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx8_cx_sqrt_ofReal (r := (12 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx8_cx_sin_12 : Complex.sin (12 : ℂ) = ((Real.sin 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 12).symm

theorem lp64Cx8_cx_cos_12 : Complex.cos (12 : ℂ) = ((Real.cos 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 12).symm

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem lp64Cx9_cx_sqrt_eq_zero (z : ℂ) : FnC.sqrt z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h2 := Complex.cpow_ofNat_inv_pow z 2
    simp only [FnC.sqrt] at h
    rw [h] at h2
    simpa using h2.symm
  · intro h
    subst h
    exact Complex.zero_cpow (by norm_num)

theorem lp64Cx9_cx_sqrt_one : FnC.sqrt 1 = 1 := by simp [FnC.sqrt]

theorem lp64Cx9_cx_sin_one : Complex.sin 1 = ((Real.sin 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 1).symm

theorem lp64Cx9_cx_cos_one : Complex.cos 1 = ((Real.cos 1 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 1).symm

theorem lp64Cx9_cx_sqrt_2 : FnC.sqrt (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx9_cx_sqrt_ofReal (r := 2) (by norm_num)

theorem lp64Cx9_cx_sqrt_inv_2 : FnC.sqrt ((2 : ℂ)⁻¹) = ((Real.sqrt (2 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx9_cx_sqrt_ofReal (r := (2 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx9_cx_sin_2 : Complex.sin (2 : ℂ) = ((Real.sin 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 2).symm

theorem lp64Cx9_cx_cos_2 : Complex.cos (2 : ℂ) = ((Real.cos 2 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 2).symm

theorem lp64Cx9_cx_sqrt_3 : FnC.sqrt (3 : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx9_cx_sqrt_ofReal (r := 3) (by norm_num)

theorem lp64Cx9_cx_sqrt_inv_3 : FnC.sqrt ((3 : ℂ)⁻¹) = ((Real.sqrt (3 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx9_cx_sqrt_ofReal (r := (3 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx9_cx_sin_3 : Complex.sin (3 : ℂ) = ((Real.sin 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 3).symm

theorem lp64Cx9_cx_cos_3 : Complex.cos (3 : ℂ) = ((Real.cos 3 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 3).symm

theorem lp64Cx9_cx_sqrt_4 : FnC.sqrt (4 : ℂ) = ((Real.sqrt 4 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx9_cx_sqrt_ofReal (r := 4) (by norm_num)

theorem lp64Cx9_cx_sqrt_inv_4 : FnC.sqrt ((4 : ℂ)⁻¹) = ((Real.sqrt (4 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx9_cx_sqrt_ofReal (r := (4 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx9_cx_sin_4 : Complex.sin (4 : ℂ) = ((Real.sin 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 4).symm

theorem lp64Cx9_cx_cos_4 : Complex.cos (4 : ℂ) = ((Real.cos 4 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 4).symm

theorem lp64Cx9_cx_sqrt_5 : FnC.sqrt (5 : ℂ) = ((Real.sqrt 5 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx9_cx_sqrt_ofReal (r := 5) (by norm_num)

theorem lp64Cx9_cx_sqrt_inv_5 : FnC.sqrt ((5 : ℂ)⁻¹) = ((Real.sqrt (5 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx9_cx_sqrt_ofReal (r := (5 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx9_cx_sin_5 : Complex.sin (5 : ℂ) = ((Real.sin 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 5).symm

theorem lp64Cx9_cx_cos_5 : Complex.cos (5 : ℂ) = ((Real.cos 5 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 5).symm

theorem lp64Cx9_cx_sqrt_6 : FnC.sqrt (6 : ℂ) = ((Real.sqrt 6 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx9_cx_sqrt_ofReal (r := 6) (by norm_num)

theorem lp64Cx9_cx_sqrt_inv_6 : FnC.sqrt ((6 : ℂ)⁻¹) = ((Real.sqrt (6 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx9_cx_sqrt_ofReal (r := (6 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx9_cx_sin_6 : Complex.sin (6 : ℂ) = ((Real.sin 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 6).symm

theorem lp64Cx9_cx_cos_6 : Complex.cos (6 : ℂ) = ((Real.cos 6 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 6).symm

theorem lp64Cx9_cx_sqrt_7 : FnC.sqrt (7 : ℂ) = ((Real.sqrt 7 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx9_cx_sqrt_ofReal (r := 7) (by norm_num)

theorem lp64Cx9_cx_sqrt_inv_7 : FnC.sqrt ((7 : ℂ)⁻¹) = ((Real.sqrt (7 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx9_cx_sqrt_ofReal (r := (7 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx9_cx_sin_7 : Complex.sin (7 : ℂ) = ((Real.sin 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 7).symm

theorem lp64Cx9_cx_cos_7 : Complex.cos (7 : ℂ) = ((Real.cos 7 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 7).symm

theorem lp64Cx9_cx_sqrt_8 : FnC.sqrt (8 : ℂ) = ((Real.sqrt 8 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx9_cx_sqrt_ofReal (r := 8) (by norm_num)

theorem lp64Cx9_cx_sqrt_inv_8 : FnC.sqrt ((8 : ℂ)⁻¹) = ((Real.sqrt (8 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx9_cx_sqrt_ofReal (r := (8 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx9_cx_sin_8 : Complex.sin (8 : ℂ) = ((Real.sin 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 8).symm

theorem lp64Cx9_cx_cos_8 : Complex.cos (8 : ℂ) = ((Real.cos 8 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 8).symm

theorem lp64Cx9_cx_sqrt_9 : FnC.sqrt (9 : ℂ) = ((Real.sqrt 9 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx9_cx_sqrt_ofReal (r := 9) (by norm_num)

theorem lp64Cx9_cx_sqrt_inv_9 : FnC.sqrt ((9 : ℂ)⁻¹) = ((Real.sqrt (9 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx9_cx_sqrt_ofReal (r := (9 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx9_cx_sin_9 : Complex.sin (9 : ℂ) = ((Real.sin 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 9).symm

theorem lp64Cx9_cx_cos_9 : Complex.cos (9 : ℂ) = ((Real.cos 9 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 9).symm

theorem lp64Cx9_cx_sqrt_10 : FnC.sqrt (10 : ℂ) = ((Real.sqrt 10 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx9_cx_sqrt_ofReal (r := 10) (by norm_num)

theorem lp64Cx9_cx_sqrt_inv_10 : FnC.sqrt ((10 : ℂ)⁻¹) = ((Real.sqrt (10 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx9_cx_sqrt_ofReal (r := (10 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx9_cx_sin_10 : Complex.sin (10 : ℂ) = ((Real.sin 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 10).symm

theorem lp64Cx9_cx_cos_10 : Complex.cos (10 : ℂ) = ((Real.cos 10 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 10).symm

theorem lp64Cx9_cx_sqrt_11 : FnC.sqrt (11 : ℂ) = ((Real.sqrt 11 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx9_cx_sqrt_ofReal (r := 11) (by norm_num)

theorem lp64Cx9_cx_sqrt_inv_11 : FnC.sqrt ((11 : ℂ)⁻¹) = ((Real.sqrt (11 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx9_cx_sqrt_ofReal (r := (11 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx9_cx_sin_11 : Complex.sin (11 : ℂ) = ((Real.sin 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 11).symm

theorem lp64Cx9_cx_cos_11 : Complex.cos (11 : ℂ) = ((Real.cos 11 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 11).symm

theorem lp64Cx9_cx_sqrt_12 : FnC.sqrt (12 : ℂ) = ((Real.sqrt 12 : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx9_cx_sqrt_ofReal (r := 12) (by norm_num)

theorem lp64Cx9_cx_sqrt_inv_12 : FnC.sqrt ((12 : ℂ)⁻¹) = ((Real.sqrt (12 : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using Toolkit.lp64Cx9_cx_sqrt_ofReal (r := (12 : ℝ)⁻¹) (by norm_num)

theorem lp64Cx9_cx_sin_12 : Complex.sin (12 : ℂ) = ((Real.sin 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_sin 12).symm

theorem lp64Cx9_cx_cos_12 : Complex.cos (12 : ℂ) = ((Real.cos 12 : ℝ) : ℂ) := by simpa using (Complex.ofReal_cos 12).symm

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {α : Type} [Field α] [CharZero α]

theorem integrationRec125_iv0 : intValue? (0 : α) = some 0 := by simpa using intValue?_intCast (α := α) 0

theorem integrationRec125_iv1 : intValue? (1 : α) = some 1 := by simpa using intValue?_intCast (α := α) 1

theorem integrationRec125_iv2 : intValue? (2 : α) = some 2 := by simpa using intValue?_intCast (α := α) 2

theorem integrationRec125_iv3 : intValue? (3 : α) = some 3 := by simpa using intValue?_intCast (α := α) 3

theorem integrationRec125_iv4 : intValue? (4 : α) = some 4 := by simpa using intValue?_intCast (α := α) 4

theorem integrationRec125_ivm1 : intValue? (-1 : α) = some (-1) := by simpa using intValue?_intCast (α := α) (-1)

theorem integrationRec125_ivm2 : intValue? (-2 : α) = some (-2) := by simpa using intValue?_intCast (α := α) (-2)

theorem integrationRec125_ivm3 : intValue? (-3 : α) = some (-3) := by simpa using intValue?_intCast (α := α) (-3)

theorem integrationRec125_ivm4 : intValue? (-4 : α) = some (-4) := by simpa using intValue?_intCast (α := α) (-4)

theorem integrationRec125_ivm5 : intValue? (-5 : α) = some (-5) := by simpa using intValue?_intCast (α := α) (-5)

theorem integrationRec125_ivm6 : intValue? (-6 : α) = some (-6) := by simpa using intValue?_intCast (α := α) (-6)

theorem integrationRec125_ivm7 : intValue? (-7 : α) = some (-7) := by simpa using intValue?_intCast (α := α) (-7)

theorem integrationRec125_ivm8 : intValue? (-8 : α) = some (-8) := by simpa using intValue?_intCast (α := α) (-8)

theorem integrationRec125_ivm9 : intValue? (-9 : α) = some (-9) := by simpa using intValue?_intCast (α := α) (-9)

theorem integrationRec125_ivm10 : intValue? (-10 : α) = some (-10) := by simpa using intValue?_intCast (α := α) (-10)

theorem integrationRec125_ivm11 : intValue? (-11 : α) = some (-11) := by simpa using intValue?_intCast (α := α) (-11)

theorem integrationRec125_ivm12 : intValue? (-12 : α) = some (-12) := by simpa using intValue?_intCast (α := α) (-12)

theorem integrationRec125_ivnat (n : ℕ) [n.AtLeastTwo] : intValue? (OfNat.ofNat n : α) = some (OfNat.ofNat n) := by
  simpa using intValue?_intCast (α := α) (OfNat.ofNat n : ℤ)

theorem integrationRec125_ivneg (n : ℕ) [n.AtLeastTwo] :
    intValue? (-(OfNat.ofNat n : α)) = some (-(OfNat.ofNat n)) := by
  simpa using intValue?_intCast (α := α) (-(OfNat.ofNat n : ℤ))

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {α : Type} [Field α] [CharZero α]

theorem integrationRec126_iv0 : intValue? (0 : α) = some 0 := by simpa using intValue?_intCast (α := α) 0

theorem integrationRec126_iv1 : intValue? (1 : α) = some 1 := by simpa using intValue?_intCast (α := α) 1

theorem integrationRec126_iv2 : intValue? (2 : α) = some 2 := by simpa using intValue?_intCast (α := α) 2

theorem integrationRec126_iv3 : intValue? (3 : α) = some 3 := by simpa using intValue?_intCast (α := α) 3

theorem integrationRec126_iv4 : intValue? (4 : α) = some 4 := by simpa using intValue?_intCast (α := α) 4

theorem integrationRec126_ivm1 : intValue? (-1 : α) = some (-1) := by simpa using intValue?_intCast (α := α) (-1)

theorem integrationRec126_ivm2 : intValue? (-2 : α) = some (-2) := by simpa using intValue?_intCast (α := α) (-2)

theorem integrationRec126_ivm3 : intValue? (-3 : α) = some (-3) := by simpa using intValue?_intCast (α := α) (-3)

theorem integrationRec126_ivm4 : intValue? (-4 : α) = some (-4) := by simpa using intValue?_intCast (α := α) (-4)

theorem integrationRec126_ivm5 : intValue? (-5 : α) = some (-5) := by simpa using intValue?_intCast (α := α) (-5)

theorem integrationRec126_ivm6 : intValue? (-6 : α) = some (-6) := by simpa using intValue?_intCast (α := α) (-6)

theorem integrationRec126_ivm7 : intValue? (-7 : α) = some (-7) := by simpa using intValue?_intCast (α := α) (-7)

theorem integrationRec126_ivm8 : intValue? (-8 : α) = some (-8) := by simpa using intValue?_intCast (α := α) (-8)

theorem integrationRec126_ivm9 : intValue? (-9 : α) = some (-9) := by simpa using intValue?_intCast (α := α) (-9)

theorem integrationRec126_ivm10 : intValue? (-10 : α) = some (-10) := by simpa using intValue?_intCast (α := α) (-10)

theorem integrationRec126_ivm11 : intValue? (-11 : α) = some (-11) := by simpa using intValue?_intCast (α := α) (-11)

theorem integrationRec126_ivm12 : intValue? (-12 : α) = some (-12) := by simpa using intValue?_intCast (α := α) (-12)

theorem integrationRec126_ivnat (n : ℕ) [n.AtLeastTwo] : intValue? (OfNat.ofNat n : α) = some (OfNat.ofNat n) := by
  simpa using intValue?_intCast (α := α) (OfNat.ofNat n : ℤ)

theorem integrationRec126_ivneg (n : ℕ) [n.AtLeastTwo] :
    intValue? (-(OfNat.ofNat n : α)) = some (-(OfNat.ofNat n)) := by
  simpa using intValue?_intCast (α := α) (-(OfNat.ofNat n : ℤ))

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- `artanh u = log(1 + u)/2 - log(1 - u)/2` on `(-1, 1)`. -/
theorem artanh_split (u : ℝ) (h1 : -1 < u) (h2 : u < 1) :
    Real.artanh u = 1 / 2 * Real.log (1 + u) - 1 / 2 * Real.log (1 - u) := by
  rw [Real.artanh_eq_half_log ⟨h1.le, h2.le⟩, Real.log_div (by linarith) (by linarith)]
  ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem artanh_split' (u : ℝ) (h1 : -1 < u) (h2 : u < 1) :
    Real.artanh u = 1 / 2 * Real.log (1 + u) - 1 / 2 * Real.log (1 - u) := by
  rw [Real.artanh_eq_half_log ⟨h1.le, h2.le⟩, Real.log_div (by linarith) (by linarith)]
  ring

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem zpow_succ_of (A : ℝ) (k : ℤ) (h : A ≠ 0 ∨ 0 ≤ k) : A ^ (k + 1) = A ^ k * A := by
  rcases h with h | h
  · exact zpow_add_one₀ h k
  · lift k to ℕ using h
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
      pow_succ]

theorem integrationRec213_ivm1R : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec213_iv2R : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem one_sub_sq_ne {u : ℝ} (h1 : -1 < u) (h2 : u < 1) : 1 - u ^ 2 ≠ 0 :=
  (sub_pos.mpr (by nlinarith)).ne'

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

/-- `artanh (c x)` has derivative `c / (1 - c^2 x^2)` on `|c x| < 1`. -/
theorem hasDerivAt_artanh_mul {c t : ℝ} (h1 : -1 < c * t) (h2 : c * t < 1) :
    HasDerivAt (fun w => Real.artanh (c * w)) (c * (1 - c ^ 2 * t ^ 2)⁻¹) t := by
  have h := (Toolkit.hasDerivAt_artanh h1 h2).comp t
    ((hasDerivAt_id' t).const_mul c)
  refine h.congr_deriv ?_
  rw [mul_pow]; ring

/-- `artanh (1/(c x))` has derivative `c / (1 - c^2 x^2)` on `|c x| > 1`. -/
theorem hasDerivAt_artanh_inv {c t : ℝ} (hct : c * t ≠ 0) (h1 : -1 < (c * t)⁻¹)
    (h2 : (c * t)⁻¹ < 1) :
    HasDerivAt (fun w => Real.artanh (c * w)⁻¹) (c * (1 - c ^ 2 * t ^ 2)⁻¹) t := by
  have h := (Toolkit.hasDerivAt_artanh h1 h2).comp t
    (((hasDerivAt_id' t).const_mul c).inv hct)
  refine h.congr_deriv ?_
  have hy2 : ((c * t)⁻¹) ^ 2 < 1 := by nlinarith
  have hm : (c * t) ^ 2 * ((c * t)⁻¹) ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hct, one_pow]
  have hgt : 1 < (c * t) ^ 2 := by nlinarith [sq_nonneg ((c * t)⁻¹)]
  have hD2 : 1 - (c * t) ^ 2 ≠ 0 := by linarith
  have hc0 : c ≠ 0 := left_ne_zero_of_mul hct
  have ht0 : t ≠ 0 := right_ne_zero_of_mul hct
  have hD2' : 1 - c ^ 2 * t ^ 2 ≠ 0 := by rwa [mul_pow] at hD2
  have h3 : 1 - ((c * t)⁻¹) ^ 2 = -(1 - (c * t) ^ 2) / (c * t) ^ 2 := by
    field_simp
    ring
  rw [h3, ← mul_pow]
  field_simp

/-- On `|c x| < 1` or `|c x| > 1`, `1 - c^2 x^2 ≠ 0`. -/
theorem one_sub_sq_mul_ne {c t : ℝ} (h1 : -1 < c * t) (h2 : c * t < 1) :
    1 - c ^ 2 * t ^ 2 ≠ 0 := by
  rw [← mul_pow]; exact (sub_pos.mpr (by nlinarith)).ne'

theorem one_sub_sq_inv_ne {c t : ℝ} (hct : c * t ≠ 0) (h1 : -1 < (c * t)⁻¹)
    (h2 : (c * t)⁻¹ < 1) : 1 - c ^ 2 * t ^ 2 ≠ 0 := by
  have hy2 : ((c * t)⁻¹) ^ 2 < 1 := by nlinarith
  have hm : (c * t) ^ 2 * ((c * t)⁻¹) ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hct, one_pow]
  have hgt : 1 < (c * t) ^ 2 := by nlinarith [sq_nonneg ((c * t)⁻¹)]
  rw [← mul_pow]; linarith

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem integrationRec230_ivm1R : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem integrationRec235_ivm1R : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec235_iv2R : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem atanh_r (u : ℝ) : Interp.real.fn .arctanh u = Real.artanh u := rfl

theorem atanhD_r (u : ℝ) : Interp.real.fnDefined .arctanh u ↔ -1 < u ∧ u < 1 := Iff.rfl

theorem ln_r (u : ℝ) : Interp.real.ln u = Real.log u := rfl

theorem lnD_r (u : ℝ) : Interp.real.lnDefined u ↔ 0 < u := Iff.rfl

theorem artanh_log {u : ℝ} (h : -1 < u ∧ u < 1) :
    Real.artanh u = 2⁻¹ * Real.log (1 + u) + -(2⁻¹ * Real.log (1 + -u)) := by
  have h1 : 0 < 1 + u := by linarith [h.1]
  have h2 : 0 < 1 + -u := by linarith [h.2]
  rw [Real.artanh, Real.log_sqrt (by rw [sub_eq_add_neg]; positivity), sub_eq_add_neg,
    Real.log_div h1.ne' h2.ne']
  ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem real_ord : (∀ a, Interp.real.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
    ∀ a, Interp.real.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0 := by
  refine ⟨fun a (h : 1 < a) => ⟨?_, ?_, ?_⟩, fun a (h : a < -1) => ⟨?_, ?_, ?_⟩⟩ <;> intro h0 <;>
    linarith

theorem complex_ord :
    (∀ a, Interp.complex.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, Interp.complex.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0 := by
  constructor <;> intro a h <;> simp only [Interp.complex] at h <;>
    refine ⟨?_, ?_, ?_⟩ <;> intro h' <;> have h1 := congrArg Complex.re h' <;>
    simp at h1 h <;> linarith [h.1]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem pow_r (u p : ℝ) : PowerExt.real.pow u p = u ^ p := rfl

theorem def_r (u p : ℝ) :
    PowerExt.real.powDefined u p ↔ 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k := Iff.rfl

theorem exp_r (u : ℝ) : Interp.real.exp u = Real.exp u := rfl

theorem at_r (u : ℝ) : Interp.real.fn .arctanh u = Real.artanh u := rfl

theorem atd_r (u : ℝ) : Interp.real.fnDefined .arctanh u ↔ -1 < u ∧ u < 1 := Iff.rfl

/-- `exp (n artanh u)` as a product of powers of `1 + u` and `1 - u`. -/
theorem exp_artanh {u : ℝ} (n : ℝ) (h1 : 0 < 1 + u) (h2 : 0 < 1 + -u) :
    Real.exp (n * Real.artanh u) = (1 + u) ^ (n * 2⁻¹) * ((1 + -u) ^ (n * 2⁻¹))⁻¹ := by
  have e : Real.artanh u = (Real.log (1 + u) - Real.log (1 + -u)) * 2⁻¹ := by
    rw [Real.artanh, Real.log_sqrt (by rw [sub_eq_add_neg]; positivity), sub_eq_add_neg,
      Real.log_div h1.ne' h2.ne']
    ring
  rw [e, Real.rpow_def_of_pos h1, Real.rpow_def_of_pos h2, ← Real.exp_neg, ← Real.exp_add]
  congr 1
  ring

theorem pos_of {u : ℝ} (h : -1 < u ∧ u < 1) : 0 < 1 + u ∧ 0 < 1 + -u :=
  ⟨by linarith [h.1], by linarith [h.2]⟩

theorem sq_fac (a x : ℝ) : 1 + -(a ^ 2 * x ^ 2) = (1 + a * x) * (1 + -(a * x)) := by ring

theorem ne_of_inv {a x : ℝ} (h : ¬a = 0 ∧ ¬x = 0 ∨
    (0 < a * x ∨ a * x ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k)) : a * x ≠ 0 :=
  h.elim (fun h => mul_ne_zero h.1 h.2) fun h => h.elim (fun h => h.ne') fun h => h.1

theorem exp_inv_d {a t : ℝ} (n : ℝ) (h0 : a * t ≠ 0)
    (h : -1 < (a * t)⁻¹ ∧ (a * t)⁻¹ < 1) :
    HasDerivAt (fun v => Real.exp (n * Real.artanh (a * v)⁻¹))
      (Real.exp (n * Real.artanh (a * t)⁻¹) * (-(n * a) * ((a * t) ^ 2 - 1)⁻¹)) t := by
  have hi : HasDerivAt (fun v => (a * v)⁻¹) (-a / (a * t) ^ 2) t := by
    simpa using ((hasDerivAt_id' t).const_mul a).fun_inv h0
  have hb := InvCalc.real.arctanh _ h
  have hd := ((hb.comp t hi).const_mul n).exp
  refine hd.congr_deriv ?_
  have h2 := (Toolkit.inv_sq h0 h).ne'
  have h3 := InvCalc.real.arctanh_ne _ h
  change Real.exp (n * Real.artanh (a * t)⁻¹) * _ = _
  generalize Real.artanh (a * t)⁻¹ = X
  congr 1
  generalize a * t = w at *
  have e : 1 - w⁻¹ ^ 2 = (w ^ 2 - 1) * (w ^ 2)⁻¹ := by field_simp
  rw [e]
  field_simp

theorem not_int {n : ℝ} (h : ∀ x : ℤ, ¬Interp.real.toInt? n = some x) (k : ℤ) : n ≠ k :=
  fun e => h k ((Interp.real.toInt?_eq _ _).2 e)

end

end OSR.Rubi.S7_3
