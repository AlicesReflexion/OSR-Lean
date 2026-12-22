module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Rubi.C7.S7_3_6.Stated
public import OSR.Rubi.C7.S7_3_7.Stated
public import OSR.Toolkit.General

@[expose] public section
noncomputable section

/-! Lemmas shared by the proofs of the inverse hyperbolic tangent sections. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open OSR OSR.Calculus

theorem evenExpArtanh {n y:ℝ} {k:ℤ} (he:n*2⁻¹=(k:ℝ)) (lo:-1<y) (hi:y<1) :
    Real.exp (n*Real.artanh y)=(1+y)^k*((1-y)^k)⁻¹ := by
  have p : 0<1+y := by linarith
  have m : 0<1-y := by linarith
  have t : Real.exp (2*Real.artanh y) = (1+y)/(1-y) := by
    rw [Real.artanh_eq_half_log ⟨lo.le,hi.le⟩,show 2*(1/2*Real.log ((1+y)/(1-y)))=Real.log ((1+y)/(1-y)) by ring,Real.exp_log (div_pos p m)]
  rw [show n*Real.artanh y = (k:ℝ)*(2*Real.artanh y) by rw [←he]; ring,
    real_exp_intCast_mul,t,div_zpow,div_eq_mul_inv]

def quadraticAtanh : CRule where
  id := "integration.release4173_7_3_6_r33"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:33"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.pow (.var "c") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.int (1)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.int (2)) (.int (-1))))))) (.pow (.app2 .add (.int (1)) (.app2 .mul (.var "a") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.var "n") (.pow (.int (2)) (.int (-1))))))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int (2))) (.var "c")) (.var "d")) (.int (0)), .or (.int (.var "p")) (.gt (.var "c") (.int (0)))]
  independent := ["a", "c", "d", "n", "p", "u"]
  priority := 6795
  description := "Integrate under the printed RUBI conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#33", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def atanhExp : CRule where
  id := "integration.release4173_7_3_6_r41"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:41"
  x := "x"
  shape := .antiderivRec
  body := (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.int (1)) (.app2 .mul (.var "a") (.var "c"))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x"))) (.app2 .mul (.var "n") (.pow (.int (2)) (.int (-1))))) (.pow (.pow (.app2 .add (.app2 .add (.int (1)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "x"))) (.app2 .mul (.var "n") (.pow (.int (2)) (.int (-1))))) (.int (-1)))))]
  conditions := []
  independent := ["a", "b", "c", "n"]
  priority := 6802
  description := "Integrate under the printed RUBI conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#41", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def weightedAtanhExp : CRule where
  id := "integration.release4173_7_3_6_r43"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:43"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.int (1)) (.app2 .mul (.var "a") (.var "c"))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x"))) (.app2 .mul (.var "n") (.pow (.int (2)) (.int (-1)))))) (.pow (.pow (.app2 .add (.app2 .add (.int (1)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "x"))) (.app2 .mul (.var "n") (.pow (.int (2)) (.int (-1))))) (.int (-1)))))]
  conditions := []
  independent := ["a", "b", "c", "d", "e", "m", "n"]
  priority := 6804
  description := "Integrate under the printed RUBI conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#43", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def shiftedAtanh : CRule where
  id := "integration.release4173_7_3_6_r44"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m:44"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  result := (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.int (1)) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int (2))))) (.int (-1)))) (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .add (.int (1)) (.app2 .mul (.int (-1)) (.var "a"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.int (2)) (.int (-1))))))) (.pow (.app2 .add (.app2 .add (.int (1)) (.var "a")) (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.var "n") (.pow (.int (2)) (.int (-1))))))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "a")) (.var "e"))) (.int (0)), .eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int (2))) (.var "c")) (.app2 .mul (.var "e") (.app2 .add (.int (1)) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int (2))))))) (.int (0)), .or (.int (.var "p")) (.gt (.app2 .mul (.var "c") (.pow (.app2 .add (.int (1)) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int (2))))) (.int (-1)))) (.int (0)))]
  independent := ["a", "b", "c", "d", "e", "n", "p", "u"]
  priority := 6805
  description := "Integrate under the printed RUBI conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#44", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def constantDenom : Expr := .app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))

def coefficientGuard : Cond := .or (.eq (.var "p") (.int 0))
  (.eq (.app2 .add (.app2 .mul constantDenom (.var "d"))
    (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "c"))) (.int 0))

end

end OSR.Toolkit

namespace OSR.Lp41HyperAngles

section
open OSR OSR.Calculus OSR.SymDeriv

theorem ratio {N D : ℝ → ℝ} {a b z : ℝ}
    (hn : HasDerivAt N a z) (hd : HasDerivAt D b z) (hd0 : D z ≠ 0)
    (lo : -1 < N z / D z) (hi : N z / D z < 1) :
    D z ^ 2 - N z ^ 2 ≠ 0 ∧ HasDerivAt (fun w => Real.artanh (N w / D w))
      ((a * D z - N z * b) / (D z ^ 2 - N z ^ 2)) z := by
  have h : 1 - (N z/D z)^2 ≠ 0 := by nlinarith
  have hs : D z ^ 2 - N z ^ 2 ≠ 0 := by
    intro he
    apply h
    field_simp [hd0]
    linear_combination he
  have inner : HasDerivAt (fun w => N w / D w) ((a*D z-N z*b)/D z^2) z := hn.div hd hd0
  have outer : HasDerivAt Real.artanh (1 - (N z/D z)^2)⁻¹ (N z/D z) :=
    (RealDerivatives.artanh_strict lo hi).hasDerivAt
  have deriv := outer.comp (h₂ := Real.artanh) (h := fun w => N w / D w) z inner
  have eqSlope : (1 - (N z/D z)^2)⁻¹ * ((a * D z - N z * b) / D z ^ 2) =
      (a * D z - N z * b) / (D z ^ 2 - N z ^ 2) := by
    rw [div_pow, show 1 - N z ^ 2 / D z ^ 2 = (D z ^ 2 - N z ^ 2) / D z ^ 2 by
      field_simp [hd0]]
    rw [inv_div]
    field_simp [hd0,hs]
  exact ⟨hs, by simpa only [Function.comp_def] using deriv.congr_deriv eqSlope⟩

theorem cothTan (z : ℝ) (ht : Real.tan z ≠ 0) (lo : -1 < (Real.tan z)⁻¹)
    (hi : (Real.tan z)⁻¹ < 1) :
    Real.cos (2*z) ≠ 0 ∧
    HasDerivAt (fun w => Real.artanh (Real.tan w)⁻¹) (Fn.sec (2*z)) z := by
  have hs : Real.sin z ≠ 0 := by
    intro h
    apply ht
    simp [Real.tan_eq_sin_div_cos, h]
  simp only [Real.tan_eq_sin_div_cos, inv_div] at lo hi ⊢
  obtain ⟨h,hd⟩ := ratio (Real.hasDerivAt_cos z) (Real.hasDerivAt_sin z) hs lo hi
  have trig := Real.sin_sq_add_cos_sq z
  have hc : Real.cos (2*z) = -(Real.sin z^2-Real.cos z^2) := by
    rw [Real.cos_two_mul]
    linarith
  refine ⟨by rw [hc]; exact neg_ne_zero.mpr h, hd.congr_deriv ?_⟩
  rw [Fn.sec,hc]
  field_simp
  nlinarith

theorem cothCot (z : ℝ) (ht : Real.cot z ≠ 0) (lo : -1 < (Real.cot z)⁻¹)
    (hi : (Real.cot z)⁻¹ < 1) :
    Real.cos (2*z) ≠ 0 ∧
    HasDerivAt (fun w => Real.artanh (Real.cot w)⁻¹) (Fn.sec (2*z)) z := by
  have hc : Real.cos z ≠ 0 := by
    intro h
    apply ht
    simp [Real.cot_eq_cos_div_sin, h]
  simp only [Real.cot_eq_cos_div_sin, inv_div] at lo hi ⊢
  obtain ⟨h,hd⟩ := ratio (Real.hasDerivAt_sin z) (Real.hasDerivAt_cos z) hc lo hi
  have trig := Real.sin_sq_add_cos_sq z
  have hc2 : Real.cos (2*z) = Real.cos z^2-Real.sin z^2 := by
    rw [Real.cos_two_mul]
    linarith
  refine ⟨by simpa [hc2] using h, hd.congr_deriv ?_⟩
  rw [Fn.sec,hc2]
  field_simp
  nlinarith

end

end OSR.Lp41HyperAngles

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem cos_at : Real.cos (Real.arctan 2) ≠ 0 := (Real.cos_arctan_pos 2).ne'

theorem cot_at : Real.cot (Real.arctan (1/2)) = 2 := by
  rw [show ∀ z, Real.cot z = (Real.tan z)⁻¹ from fun z => by
    rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos,inv_div],Real.tan_arctan]
  norm_num

noncomputable def lp37InverseHyper_E (z : ℝ) := Real.exp (2*z)

noncomputable def quotient (s z : ℝ) := (lp37InverseHyper_E z-s)/(lp37InverseHyper_E z+s)

theorem tanhEq (z : ℝ) : Real.tanh z = quotient 1 z := by
  rw [Real.tanh_eq, Real.exp_neg]
  simp only [quotient,lp37InverseHyper_E,two_mul,Real.exp_add]
  have p := Real.exp_pos z
  have d1 : Real.exp z + (Real.exp z)⁻¹ ≠ 0 := by positivity
  have d2 : Real.exp z * Real.exp z + 1 ≠ 0 := by positivity
  field_simp [d1,d2,p.ne']

theorem cancelExceptional {e s d R D : ℝ} (hn : e+s ≠ 0) (hr : R ≠ 0)
    (hd : D ≠ 0) (h : R*(e+s)^2 = -4*d*s*e*D) :
    R⁻¹*(d*((2*e*(e+s)-(e-s)*(2*e))/(e+s)^2)) = -D⁻¹ := by
  field_simp [hn, hr, hd]
  linear_combination h

end

section
open Filter Topology

theorem odd_exp_artanh (y:ℝ) (k:ℤ) (lo:-1<y) (hi:y<1) :
    Real.exp ((2*(k:ℝ)+1)*Real.artanh y) =
      (1+y)^(k+1)*((1-y)^k*Real.sqrt (1-y^2))⁻¹ := by
  have p : 0<1+y := by linarith
  have m : 0<1-y := by linarith
  have h : 0<1-y^2 := by nlinarith [mul_pos p m]
  have s := Real.sqrt_pos.mpr h
  have ss := Real.sq_sqrt h.le
  have twice : Real.exp (2*Real.artanh y) = (1+y)/(1-y) := by
    rw [Real.artanh_eq_half_log ⟨lo.le,hi.le⟩,show 2*(1/2*Real.log ((1+y)/(1-y)))=Real.log ((1+y)/(1-y)) by ring,Real.exp_log (div_pos p m)]
  have once : Real.exp (Real.artanh y)*Real.sqrt (1-y^2)=1+y := by
    have e2 : Real.exp (Real.artanh y)^2 = (1+y)/(1-y) := by
      rwa [←Real.exp_nat_mul, Nat.cast_ofNat]
    have q : (Real.exp (Real.artanh y)*Real.sqrt (1-y^2))^2 = (1+y)^2 := by
      rw [mul_pow,e2,ss]
      field_simp
      ring
    nlinarith [mul_pos (Real.exp_pos (Real.artanh y)) s, sq_nonneg (Real.exp (Real.artanh y)*Real.sqrt (1-y^2)-(1+y))]
  have intmul (w:ℝ) : Real.exp ((k:ℝ)*w) = Real.exp w ^ k := by
    apply Complex.ofReal_injective
    push_cast
    rw [Complex.exp_int_mul]
  rw [show (2*(k:ℝ)+1)*Real.artanh y=(k:ℝ)*(2*Real.artanh y)+Real.artanh y by ring,
    Real.exp_add,intmul,twice,div_zpow,zpow_add_one₀ p.ne']
  field_simp [(zpow_ne_zero k m.ne'),s.ne']
  linear_combination once

end

section
open OSR OSR.Calculus Filter Topology

abbrev c : Expr := .var "c"

abbrev m : Expr := .var "m"

/-- Required catalogue finding for the independent binder introduced by evaluating IntegerQ. -/
def oddExponentFinding := "independence: Rubi tests IntegerQ[(n-1)/2] after evaluation. Success supplies a literal integer k, so the matched exponent n=2k+1 is independent of x."

noncomputable def lp43HyperExp_E (z : ℝ) := Real.exp (2*z)

noncomputable def wave (s z : ℝ) := (lp43HyperExp_E z-s)/(lp43HyperExp_E z+s)

theorem tanh_eq (z : ℝ) : Real.tanh z = wave 1 z := by
  rw [Real.tanh_eq_sinh_div_cosh,Real.sinh_eq,Real.cosh_eq,wave,lp43HyperExp_E,two_mul,Real.exp_add,Real.exp_neg]
  have h := Real.exp_pos z
  have unit : Real.exp z+ (Real.exp z)⁻¹ ≠ 0 := by positivity
  have unit₂ : Real.exp z * Real.exp z + 1 ≠ 0 := by positivity
  field_simp [h.ne',unit,unit₂]

def r366 : CRule where
  id := "integration.release4173_7_3_3_r18"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 (d+e x)^m (a+b arctanh(c x^n))^p.m:18"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1))))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .add (.int (1)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int (2)))) (.pow (.var "x") (.app2 .mul (.int (2)) (.var "n"))))) (.int (-1)))))]
  conditions := [.ne (.var "m") (.int (-1))]
  independent := ["a", "b", "c", "d", "e", "m", "n"]
  priority := 6578
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 (d+e x)^m (a+b arctanh(c x^n))^p.m#18", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def lp56QuadraticDomain_sample (n : ℝ) (s : String) : ℝ :=
  if s="n" then n else if s="c" ∨ s="p" ∨ s="u" then 1 else 0

def setting (slope : ℝ) (s : String) : ℝ :=
  if s="n" then 2 else if s="c" ∨ s="p" ∨ s="u" then 1 else if s="d" then slope else 0

theorem artanh_eq_half_log_difference (x : ℝ) (lo : -1 < x) (hi : x < 1) :
    Real.artanh x = (Real.log (1+x)-Real.log (1+-x))/2 := by
  rw [Real.artanh_eq_half_log ⟨lo.le,hi.le⟩,
    Real.log_div (by linarith : 1 + x ≠ 0) (by linarith : 1 - x ≠ 0),sub_eq_add_neg 1 x]
  ring

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem one_sub_sq_ne_zero_of_mem {u : ℝ} (h1 : -1 < u) (h2 : u < 1) : 1 - u ^ 2 ≠ 0 :=
  (sub_pos.mpr (by nlinarith)).ne'

end

section
open OSR OSR.Calculus Filter Topology

/-- RUBI 7.3.6 #56 -/
def rubi736r56 : CRule where
  id := "integration.rubi_7_3_6_r56"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent:56"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.var "n"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2))) (.pow (.pow (.var "a") (.int 2)) (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "c", "d", "p", "m", "n"]
  conditions := [.eq (.app2 .add (.var "c") (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.var "m"),
    .or (.or (.or (.int (.var "p")) (.eq (.var "p") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.eq (.var "p") (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.int 1)))) (.gt (.var "m") (.int (-5))),
    .int (.app2 .mul (.int 2) (.var "p"))]
  priority := 19058
  description := "RUBI 7.3.6 #56"
  provenance := Statements.Helpers.integrationRec194_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent:56" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#56"

/-- RUBI 7.3.3 #40 -/
def rubi733er40 : CRule where
  id := "integration.rubi_7_3_3_exp_r40"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:40"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))
  result := (.app2 .mul (.app2 .mul (.int 4) (.pow (.app2 .mul (.app2 .mul (.var "n") (.pow (.var "b") (.app2 .add (.var "m") (.int 1)))) (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1))))) (.pow (.app2 .add (.app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))) (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1))))))) (.var "m"))) (.pow (.pow (.app2 .add (.int 1) (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1)))))) (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  independent := ["a", "b", "c", "m", "n"]
  conditions := [.int (.var "m"),
    .gt (.int 0) (.var "m"),
    .gt (.var "n") (.int (-1))]
  priority := 19376
  description := "RUBI 7.3.3 #40"
  provenance := Statements.Helpers.integrationRec195_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:40" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#40"

/-- RUBI 7.3.3 #78 -/
def rubi733er78 : CRule where
  id := "integration.rubi_7_3_3_exp_r78"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:78"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.int (-4)) (.pow (.app2 .mul (.app2 .mul (.var "n") (.pow (.var "b") (.app2 .add (.var "m") (.int 1)))) (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1))))) (.pow (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "c"))) (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))) (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1))))))) (.var "m"))) (.pow (.pow (.app2 .add (.int (-1)) (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1)))))) (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  independent := ["a", "b", "c", "m", "n"]
  conditions := [.int (.var "m"),
    .gt (.int 0) (.var "m"),
    .gt (.var "n") (.int (-1))]
  priority := 19377
  description := "RUBI 7.3.3 #78"
  provenance := Statements.Helpers.integrationRec195_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:78" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#78"

/-- RUBI 7.3.3 #56 -/
def rubi733er56 : CRule where
  id := "integration.rubi_7_3_3_exp_r56"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:56"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.var "n"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2))) (.pow (.pow (.var "a") (.int 2)) (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "c", "d", "p", "m", "n"]
  conditions := [.eq (.app2 .add (.var "c") (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.var "m"),
    .or (.or (.or (.int (.var "p")) (.eq (.var "p") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.eq (.var "p") (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.int 1)))) (.gt (.var "m") (.int (-5))),
    .int (.app2 .mul (.int 2) (.var "p"))]
  priority := 19633
  description := "RUBI 7.3.3 #56"
  provenance := Statements.Helpers.integrationRec196_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:56" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#56"

/-- RUBI 7.3.6 #40 -/
def rubi736r40 : CRule where
  id := "integration.rubi_7_3_6_r40"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent:40"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))
  result := (.app2 .mul (.app2 .mul (.int 4) (.pow (.app2 .mul (.app2 .mul (.var "n") (.pow (.var "b") (.app2 .add (.var "m") (.int 1)))) (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1))))) (.pow (.app2 .add (.app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))) (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1))))))) (.var "m"))) (.pow (.pow (.app2 .add (.int 1) (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1)))))) (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  independent := ["a", "b", "c", "m", "n"]
  conditions := [.int (.var "m"),
    .gt (.int 0) (.var "m"),
    .gt (.var "n") (.int (-1))]
  priority := 19699
  description := "RUBI 7.3.6 #40"
  provenance := Statements.Helpers.integrationRec196_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent:40" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#40"

/-- RUBI 7.3.6 #78 -/
def rubi736r78 : CRule where
  id := "integration.rubi_7_3_6_r78"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent:78"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.int (-4)) (.pow (.app2 .mul (.app2 .mul (.var "n") (.pow (.var "b") (.app2 .add (.var "m") (.int 1)))) (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1))))) (.pow (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "c"))) (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))) (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1))))))) (.var "m"))) (.pow (.pow (.app2 .add (.int (-1)) (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1)))))) (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  independent := ["a", "b", "c", "m", "n"]
  conditions := [.int (.var "m"),
    .gt (.int 0) (.var "m"),
    .gt (.var "n") (.int (-1))]
  priority := 19700
  description := "RUBI 7.3.6 #78"
  provenance := Statements.Helpers.integrationRec196_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent:78" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#78"

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

/-- Where `|tan u| < 1`, `cos^2 u - sin^2 u = cos (2 u)` is positive. -/
theorem cos_two_pos {u : ℝ} (hc : Real.cos u ≠ 0) (h1 : -1 < Real.tan u)
    (h2 : Real.tan u < 1) : 0 < 2 * Real.cos u ^ 2 - 1 := by
  have hT : Real.tan u ^ 2 < 1 := by
    rw [sq_lt_one_iff_abs_lt_one, abs_lt]; exact ⟨h1, h2⟩
  have hC : 0 < Real.cos u ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hc))
  rw [Real.tan_eq_sin_div_cos, div_pow, div_lt_one hC] at hT
  nlinarith [Real.sin_sq_add_cos_sq u]

theorem integrationRec234_exp_two_lin (a b t : ℝ) :
    Real.exp (2 * a + 2 * b * t) = (Real.cosh (a + b * t) + Real.sinh (a + b * t)) ^ 2 := by
  rw [Real.cosh_add_sinh, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- `1 - (c + d tanh u)^2 = -d (c - d + c exp(2 u)) / cosh^2 u` when `(c - d)^2 = 1`. -/
theorem one_sub_sq_tanh {c d : ℝ} (hcd : (c - d) ^ 2 = 1) (u : ℝ) :
    1 - (c + d * Real.tanh u) ^ 2 =
      -d * (c - d + c * (Real.cosh u + Real.sinh u) ^ 2) / Real.cosh u ^ 2 := by
  have hC : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hcs := Real.cosh_sq_sub_sinh_sq u
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp
  linear_combination (-Real.cosh u ^ 2) * hcd + (d ^ 2 - c * d) * hcs

theorem den_facts {c d : ℝ} (hcd : (c - d) ^ 2 = 1) {u : ℝ}
    (h : 1 - (c + d * Real.tanh u) ^ 2 ≠ 0) :
    d ≠ 0 ∧ c - d + c * (Real.cosh u + Real.sinh u) ^ 2 ≠ 0 := by
  rw [one_sub_sq_tanh hcd] at h
  have h' := div_ne_zero_iff.mp h
  have h'' := mul_ne_zero_iff.mp h'.1
  exact ⟨neg_ne_zero.mp h''.1, h''.2⟩

theorem deriv_eq {b c d : ℝ} (hcd : (c - d) ^ 2 = 1) {u : ℝ}
    (h : 1 - (c + d * Real.tanh u) ^ 2 ≠ 0) :
    (1 - (c + d * Real.tanh u) ^ 2)⁻¹ * (d * (b / Real.cosh u ^ 2)) =
      -b * (c - d + c * (Real.cosh u + Real.sinh u) ^ 2)⁻¹ := by
  obtain ⟨hd, hD⟩ := den_facts hcd h
  have hC : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  rw [one_sub_sq_tanh hcd]
  field_simp

theorem integrationRec237_exp_two_lin (a b t : ℝ) :
    Real.exp (2 * a + 2 * b * t) = Real.exp (a + b * t) ^ 2 := by
  rw [show 2 * a + 2 * b * t = ((2 : ℕ) : ℝ) * (a + b * t) by push_cast; ring, Real.exp_nat_mul]

theorem tanh_exp (u : ℝ) :
    Real.tanh u = (Real.exp u ^ 2 - 1) / (Real.exp u ^ 2 + 1) := by
  have hy := (Real.exp_pos u).ne'
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  field_simp

theorem cosh_exp (u : ℝ) : Real.cosh u = (Real.exp u ^ 2 + 1) / (2 * Real.exp u) := by
  have hy := (Real.exp_pos u).ne'
  rw [Real.cosh_eq, Real.exp_neg]
  field_simp

theorem sinh_exp (u : ℝ) : Real.sinh u = (Real.exp u ^ 2 - 1) / (2 * Real.exp u) := by
  have hy := (Real.exp_pos u).ne'
  rw [Real.sinh_eq, Real.exp_neg]
  field_simp

theorem one_sub_sq_tanh_factor (c d y : ℝ) (hy : y ≠ 0) :
    1 - (c + d * ((y ^ 2 - 1) / (y ^ 2 + 1))) ^ 2 =
      (1 - c + d + (1 - c - d) * y ^ 2) * (1 + c - d + (1 + c + d) * y ^ 2) /
        (y ^ 2 + 1) ^ 2 := by
  have h1 : y ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem dens_tanh {a b c d w : ℝ}
    (h : 1 - (c + d * Real.tanh (a + b * w)) ^ 2 ≠ 0) :
    1 - c + d + (1 - c - d) * Real.exp (2 * a + 2 * b * w) ≠ 0 ∧
      1 + c - d + (1 + c + d) * Real.exp (2 * a + 2 * b * w) ≠ 0 := by
  rw [tanh_exp, one_sub_sq_tanh_factor c d _ (Real.exp_pos _).ne'] at h
  rw [integrationRec237_exp_two_lin]
  have h' := div_ne_zero_iff.mp h
  exact mul_ne_zero_iff.mp h'.1

theorem deriv_val_tanh {a b c d t : ℝ}
    (hY : 1 - (c + d * Real.tanh (a + b * t)) ^ 2 ≠ 0) :
    (1 - (c + d * Real.tanh (a + b * t)) ^ 2)⁻¹ * (d * (b / Real.cosh (a + b * t) ^ 2)) =
      b * (-(1 - c - d) * Real.exp (2 * a + 2 * b * t) *
          (1 - c + d + (1 - c - d) * Real.exp (2 * a + 2 * b * t))⁻¹ +
        (1 + c + d) * Real.exp (2 * a + 2 * b * t) *
          (1 + c - d + (1 + c + d) * Real.exp (2 * a + 2 * b * t))⁻¹) := by
  obtain ⟨hD1, hD2⟩ := dens_tanh hY
  rw [integrationRec237_exp_two_lin] at hD1 hD2 ⊢
  rw [tanh_exp, one_sub_sq_tanh_factor c d _ (Real.exp_pos _).ne', cosh_exp]
  have hy := (Real.exp_pos (a + b * t)).ne'
  generalize Real.exp (a + b * t) = y at hy hD1 hD2 ⊢
  have h1 : y ^ 2 + 1 ≠ 0 := by positivity
  generalize hE1 : 1 - c + d + (1 - c - d) * y ^ 2 = D1 at hD1 ⊢
  generalize hE2 : 1 + c - d + (1 + c + d) * y ^ 2 = D2 at hD2 ⊢
  field_simp
  rw [← hE1, ← hE2]
  ring

/-- `(1 - (1/z)^2)⁻¹ (-z' / z^2) = (1 - z^2)⁻¹ z'`. -/
theorem inv_deriv_val {z z' : ℝ} (h0 : z ≠ 0) (hY : 1 - z ^ 2 ≠ 0) :
    (1 - (z⁻¹) ^ 2)⁻¹ * (-z' / z ^ 2) = (1 - z ^ 2)⁻¹ * z' := by
  have hY3 : z ^ 2 - 1 ≠ 0 := by intro h; apply hY; linarith
  rw [inv_pow, show (1 - (z ^ 2)⁻¹) = (z ^ 2 - 1) / z ^ 2 by field_simp]
  rw [show (1 - z ^ 2) = -(z ^ 2 - 1) by ring]
  field_simp

theorem one_sub_sq_ne_zero_of_inv_mem {z : ℝ} (h1 : -1 < z⁻¹) (h2 : z⁻¹ < 1) :
    1 - z ^ 2 ≠ 0 := by
  by_cases h0 : z = 0
  · rw [h0]; norm_num
  have hlt : (z⁻¹) ^ 2 < 1 := by rw [sq_lt_one_iff_abs_lt_one, abs_lt]; exact ⟨h1, h2⟩
  have hp : 0 < z ^ 2 := by positivity
  rw [inv_pow, inv_lt_one₀ hp] at hlt
  linarith

theorem one_sub_sq_coth_factor (c d y : ℝ) (hy : y ^ 2 - 1 ≠ 0) :
    1 - (c + d * ((y ^ 2 + 1) / (y ^ 2 - 1))) ^ 2 =
      (1 + c - d - (1 + c + d) * y ^ 2) * (1 - c + d - (1 - c - d) * y ^ 2) /
        (y ^ 2 - 1) ^ 2 := by
  field_simp
  ring

theorem coth_exp {u : ℝ} (hs : Real.sinh u ≠ 0) :
    Fn.coth u = (Real.exp u ^ 2 + 1) / (Real.exp u ^ 2 - 1) := by
  have hy := (Real.exp_pos u).ne'
  have hs' : Real.exp u ^ 2 - 1 ≠ 0 := by
    intro h; apply hs; rw [sinh_exp, h, zero_div]
  rw [Fn.coth, tanh_exp]
  field_simp

theorem dens_coth {a b c d w : ℝ} (hs : Real.sinh (a + b * w) ≠ 0)
    (h : 1 - (c + d * Fn.coth (a + b * w)) ^ 2 ≠ 0) :
    1 + c - d - (1 + c + d) * Real.exp (2 * a + 2 * b * w) ≠ 0 ∧
      1 - c + d - (1 - c - d) * Real.exp (2 * a + 2 * b * w) ≠ 0 := by
  have hs' : Real.exp (a + b * w) ^ 2 - 1 ≠ 0 := by
    intro h; apply hs; rw [sinh_exp, h, zero_div]
  rw [coth_exp hs, one_sub_sq_coth_factor c d _ hs'] at h
  rw [integrationRec237_exp_two_lin]
  have h' := div_ne_zero_iff.mp h
  exact mul_ne_zero_iff.mp h'.1

theorem deriv_val_coth {a b c d t : ℝ} (hs : Real.sinh (a + b * t) ≠ 0)
    (hY : 1 - (c + d * Fn.coth (a + b * t)) ^ 2 ≠ 0) :
    (1 - (c + d * Fn.coth (a + b * t)) ^ 2)⁻¹ * (d * (-b / Real.sinh (a + b * t) ^ 2)) =
      b * (-(1 + c + d) * Real.exp (2 * a + 2 * b * t) *
          (1 + c - d - (1 + c + d) * Real.exp (2 * a + 2 * b * t))⁻¹ +
        (1 - c - d) * Real.exp (2 * a + 2 * b * t) *
          (1 - c + d - (1 - c - d) * Real.exp (2 * a + 2 * b * t))⁻¹) := by
  obtain ⟨hD1, hD2⟩ := dens_coth hs hY
  have hs' : Real.exp (a + b * t) ^ 2 - 1 ≠ 0 := by
    intro h; apply hs; rw [sinh_exp, h, zero_div]
  rw [integrationRec237_exp_two_lin] at hD1 hD2 ⊢
  rw [coth_exp hs, one_sub_sq_coth_factor c d _ hs', sinh_exp]
  have hy := (Real.exp_pos (a + b * t)).ne'
  generalize Real.exp (a + b * t) = y at hy hs' hD1 hD2 ⊢
  generalize hE1 : 1 + c - d - (1 + c + d) * y ^ 2 = D1 at hD1 ⊢
  generalize hE2 : 1 - c + d - (1 - c - d) * y ^ 2 = D2 at hD2 ⊢
  field_simp
  rw [← hE1, ← hE2]
  ring

end

section
open OSR OSR.Calculus Filter Topology

noncomputable def plusD (s c d z : ℝ) := 1+c-d+s*(1+c+d)*lp37InverseHyper_E z

noncomputable def minusD (s c d z : ℝ) := 1-c+d+s*(1-c-d)*lp37InverseHyper_E z

theorem cancelGeneral {e s d R P M a b : ℝ} (hn : e+s ≠ 0) (hr : R ≠ 0)
    (hp : P ≠ 0) (hm : M ≠ 0) (split : R*(e+s)^2 = P*M)
    (cross : a*M - b*P = 4*d) :
    R⁻¹*(d*((2*e*(e+s)-(e-s)*(2*e))/(e+s)^2)) = s*e*(a/P-b/M) := by
  calc
    _ = (4*d*s*e)/(R*(e+s)^2) := by field_simp [hn,hr]; ring
    _ = _ := by rw [split,← cross]; field_simp [hp,hm]

end

section
open OSR

theorem lp42HyperAngles_coth_deriv (a b c t:ℝ) (hb : b = c^2) (hp : 0<a+b*t^2) (ct : c*t ≠ 0)
    (lo : -1 < ratio a b c t) (hi : ratio a b c t < 1) :
    HasDerivAt (fun w => Real.artanh (ratio a b c w)) (c / rad a b t) t := by
  have h := (hasDerivAt_artanh_of_mem lo hi).comp t (ratio_deriv a b c t hp ct)
  apply h.congr_deriv
  let R := rad a b t
  have nz : R ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  change (1-(R/(c*t))^2)⁻¹*((b*t/R*(c*t)-R*c)/(c*t)^2) = c/R
  obtain ⟨cn,tn⟩ := mul_ne_zero_iff.mp ct
  have ht : 1-(R/(c*t))^2 ≠ 0 := by
    change -1<R/(c*t) at lo
    change R/(c*t)<1 at hi
    nlinarith
  rw [inv_mul_eq_iff_eq_mul₀ ht,hb]
  field_simp [cn,tn,nz]

end

section
open OSR OSR.Calculus

theorem lp43HyperKernels_coth_deriv {f : ℝ → ℝ} {v t : ℝ} (hd : HasDerivAt f v t) (nz : f t ≠ 0)
    (lo : -1 < (f t)⁻¹) (hi : (f t)⁻¹ < 1) :
    1 - f t ^ 2 ≠ 0 ∧ HasDerivAt (fun x => Real.artanh (f x)⁻¹) (v / (1 - f t ^ 2)) t := by
  have p : 1 - (f t)⁻¹ ^ 2 ≠ 0 := by nlinarith
  have q : 1 - f t ^ 2 ≠ 0 := by
    intro eq
    apply p
    rw [inv_pow,show f t ^ 2 = 1 by linarith]
    norm_num
  refine ⟨q,?_⟩
  apply ((hasDerivAt_artanh_of_mem lo hi).comp t (hd.inv nz)).congr_deriv
  rw [inv_mul_eq_iff_eq_mul₀ p]
  field_simp [nz,q]
  all_goals ring

end

section
open OSR OSR.Calculus Filter Topology

theorem separateCharts {w : ℝ} (nz:w≠0) (lo:-1<w) (hi:w<1)
    (loi:-1<w⁻¹) (hii:w⁻¹<1) : False := by
  rcases lt_or_gt_of_ne nz with h | h
  · have h' : (-w)⁻¹<1 := by rw [inv_neg];linarith
    have := (inv_lt_one₀ (neg_pos.mpr h)).1 h'
    linarith
  · have := (inv_lt_one₀ h).1 hii
    linarith

theorem oddExpValue {y n:ℝ} {j:ℤ} (hn:n=2*(j:ℝ)+1) (lo:-1<y) (hi:y<1) :
    Real.exp (n*Real.artanh y)=(1+y)^(j+1)/((1-y)^j*Real.sqrt (1-y^2)) := by
  have P : 0<1+y := by linarith
  have M : 0<1-y := by linarith
  have S : 0<Real.sqrt (1-y^2) := Real.sqrt_pos.mpr (by nlinarith [mul_pos M P])
  have e := evenExpArtanh (n:=2*(j:ℝ)) (k:=j) (by ring) lo hi
  have lin : Real.exp (Real.artanh y) = (1+y)/Real.sqrt (1-y^2) := by
    rw [←Real.cosh_add_sinh,Real.cosh_artanh ⟨lo,hi⟩,Real.sinh_artanh ⟨lo,hi⟩]
    ring
  rw [hn,add_mul,one_mul,Real.exp_add,e,lin,zpow_add_one₀ P.ne']
  field_simp [zpow_ne_zero j M.ne',S.ne']

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted Filter Topology

theorem atanh_core (a b c x n : ℝ) (j : ℤ) (hj : n * 2⁻¹ = (j:ℝ))
    (hz : -1 < c*(a+b*x) ∧ c*(a+b*x) < 1) :
    1+a*c+b*c*x ≠ 0 ∧ 1+-a*c+ -b*c*x ≠ 0 ∧
    Real.exp (n*Real.artanh (c*(a+b*x))) =
      (1+a*c+b*c*x)^j * ((1+-a*c+ -b*c*x)^j)⁻¹ := by
  have hp : 1+a*c+b*c*x = 1+c*(a+b*x) := by ring
  have hm : 1+-a*c+ -b*c*x = 1-c*(a+b*x) := by ring
  rw [hp,hm]
  exact ⟨by linarith [hz.1],by linarith [hz.2],evenExpArtanh hj hz.1 hz.2⟩

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology

theorem nonpolar {q : ℝ} (h : (-1<q ∧ q<1) ∨ (-1<q⁻¹ ∧ q⁻¹<1)) :
    1-q^2 ≠ 0 := by
  intro hh
  have hp : (q-1)*(q+1)=0 := by linarith [sq q, mul_add (q-1) q 1, sub_mul q 1 q]
  rcases mul_eq_zero.mp hp with hq | hq
  · have : q=1 := by linarith
    norm_num [this] at h
  · have : q = -1 := by linarith
    norm_num [this] at h

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology

theorem ordinary (ρ : String → ℝ) (t:ℝ)
    (gs : ∀ g ∈ Rubi.S7_3_7.rule20.conditions, g.Holds Interp.real ρ)
    (h : Defined Interp.real (Function.update ρ "x" t) Rubi.S7_3_7.rule20.body) :
    let U := fun w => Real.artanh (Real.sqrt (ρ "a"+ρ "b"*w^2)*(w⁻¹*(ρ "c")⁻¹))
    U t ≠ 0 ∧ HasDerivAt U (ρ "c"*(Real.sqrt (ρ "a"+ρ "b"*t^2))⁻¹) t ∧
      ρ "c" ≠ 0 ∧ Real.sqrt (ρ "a"+ρ "b"*t^2) ≠ 0 := by
  dsimp only
  have hb := gs _ (show Rubi.S7_3_7.rule20.conditions[0]! ∈ Rubi.S7_3_7.rule20.conditions by simp [Rubi.S7_3_7.rule20])
  norm_num [Rubi.S7_3_7.rule20,Cond.Holds,Defined,eval,Interp.real] at h hb
  have pos : 0 < ρ "a"+ρ "b"*t^2 := by by_contra! hh; grind [Real.sqrt_eq_zero_of_nonpos]
  have ct : ρ "c"*t ≠ 0 := by simp; tauto
  have lo : -1 < ratio (ρ "a") (ρ "b") (ρ "c") t := by simp [ratio,rad,div_eq_mul_inv]; tauto
  have hi : ratio (ρ "a") (ρ "b") (ρ "c") t < 1 := by simp [ratio,rad,div_eq_mul_inv]; tauto
  have angle := lp42HyperAngles_coth_deriv (ρ "a") (ρ "b") (ρ "c") t hb pos ct lo hi
  simp only [ratio,rad,div_eq_mul_inv,mul_inv_rev] at angle
  refine ⟨?_,angle,(mul_ne_zero_iff.mp ct).1,(Real.sqrt_pos.mpr pos).ne'⟩
  tauto

end

section
open OSR OSR.Calculus Filter Topology

theorem coth_domains_disjoint (env : String → ℝ) (x : ℝ)
    (h : Defined .real (Function.update env "x" x) Rubi.S7_3_6.rule47.body) :
    ¬ Defined .real (Function.update env "x" x) Rubi.S7_3_6.rule47.integrals[0]!.2 := by
  intro hr
  simp [Rubi.S7_3_6.rule47,Defined,eval,Interp.real,intValue_real_neg_one] at h hr
  let z := env "a"*x
  have hn : z ≠ 0 := mul_ne_zero h.1.1 h.1.2
  have hl : -1 < z⁻¹ := by simpa [z] using h.2.1
  have hu : z⁻¹ < 1 := by simpa [z] using h.2.2
  obtain ⟨hl',hu'⟩ := hr
  rcases lt_or_gt_of_ne hn with hneg|hpos
  · have hh := (lt_div_iff_of_neg hneg).mp (show -1 < 1/z by simpa using hl)
    change -1 < z at hl'
    linarith
  · have hh := (div_lt_iff₀ hpos).mp (show 1/z < 1 by simpa using hu)
    change z < 1 at hu'
    linarith

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted Filter Topology

abbrev lp56Quadratic_coeff := Expr.pow (.var "c") (.var "p")

theorem lp56Quadratic_factor (a c d x n : ℝ) (k j : ℤ)
    (rel : a^2*c+d=0) (hn : n*2⁻¹=(j:ℝ)) (hz : -1<a*x ∧ a*x<1) :
    (c+d*x^2)^k * Real.exp (n*Real.artanh (a*x)) =
      c^k * ((1+ -a*x)^(k-j) * (1+a*x)^(k+j)) := by
  have hp : 1+a*x ≠ 0 := by linarith [hz.1]
  have hm : 1+ -a*x ≠ 0 := by rw [neg_mul]; linarith [hz.2]
  have fac : c+d*x^2 = c * (1+ -a*x) * (1+a*x) := by
    linear_combination x^2 * rel
  rw [fac, mul_zpow, mul_zpow, evenExpArtanh hn hz.1 hz.2,
    zpow_sub₀ hm, zpow_add₀ hp]
  simp only [neg_mul, sub_eq_add_neg, div_eq_mul_inv]
  ring

abbrev lp56Shift_coeff := Expr.pow (.app2 .mul (.var "c") (.pow constantDenom (.int (-1)))) (.var "p")

theorem powerFactor (P D M U : ℝ) (k : ℤ)
    (fac : k=0 ∨ P=D*M*U) (dom : k<0 → P≠0) :
    (k<0 → D≠0) ∧ P^k=D^k*M^k*U^k := by
  rcases fac with rfl|e
  · simp
  · constructor
    · intro hk hd
      exact dom hk (by simp [e,hd])
    · rw [e,mul_zpow,mul_zpow]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Over `ℝ`, the exponential of a multiple of `artanh` is a quotient of powers. -/
structure ArtanhExp (I : Interp 𝕜) (P : PowerExt I) : Prop where
  int : ∀ u q, I.fnDefined .arctanh u → P.powDefined (1 + u) q ∧ P.powDefined (1 + -u) q ∧
    I.exp (2 * q * I.fn .arctanh u) = P.pow (1 + u) q * (P.pow (1 + -u) q)⁻¹
  odd : ∀ u q, I.fnDefined .arctanh u → P.powDefined (1 + u) (q + 1) ∧
    P.powDefined (1 + -u) q ∧ I.rootDefined (1 + -(u ^ 2)) 2 ∧ I.root (1 + -(u ^ 2)) 2 ≠ 0 ∧
    I.exp ((2 * q + 1) * I.fn .arctanh u) =
      P.pow (1 + u) (q + 1) * (P.pow (1 + -u) q * I.root (1 + -(u ^ 2)) 2)⁻¹
  split : ∀ c u p q, I.fnDefined .arctanh u → P.powDefined (c * (1 + -(u ^ 2))) p →
    P.powDefined (1 + -u) (p + -q) ∧ P.powDefined (1 + u) (p + q) ∧ P.powDefined c p ∧
    P.pow (c * (1 + -(u ^ 2))) p * I.exp (2 * q * I.fn .arctanh u) =
      P.pow c p * (P.pow (1 + -u) (p + -q) * P.pow (1 + u) (p + q))

theorem artanh_parts {u : ℝ} (h : Interp.real.fnDefined .arctanh u) :
    0 < 1 + u ∧ 0 < 1 + -u ∧ 0 < 1 + -(u ^ 2) ∧ 1 + -(u ^ 2) = (1 + u) * (1 + -u) ∧
    ∀ q : ℝ, Real.exp (2 * q * Interp.real.fn .arctanh u) = (1 + u) ^ q * ((1 + -u) ^ q)⁻¹ := by
  obtain ⟨h1, h2, h3⟩ := InvValues.real.arctanh_ln u h
  have h1 : 0 < 1 + u := by linarith [(show -1 < u ∧ u < 1 from h).1]
  have h2 : 0 < 1 + -u := by linarith [(show -1 < u ∧ u < 1 from h).2]
  have h4 : 1 + -(u ^ 2) = (1 + u) * (1 + -u) := by ring
  refine ⟨h1, h2, h4 ▸ mul_pos h1 h2, h4, fun q => ?_⟩
  rw [h3, Real.rpow_def_of_pos h1, Real.rpow_def_of_pos h2, ← Real.exp_neg, ← Real.exp_add]
  congr 1
  show 2 * q * (2⁻¹ * Real.log (1 + u) + -(2⁻¹ * Real.log (1 + -u))) = _
  ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Where `artanh (a x)⁻¹` is defined, `(a x)² > 1`. -/
theorem inv_sq {a x : ℝ} (h0 : a * x ≠ 0) (h : -1 < (a * x)⁻¹ ∧ (a * x)⁻¹ < 1) :
    0 < (a * x) ^ 2 - 1 := by
  have h1 : (a * x)⁻¹ ^ 2 < 1 := by nlinarith [h.1, h.2]
  have h2 : 0 < (a * x) ^ 2 := by positivity
  have h3 : (a * x)⁻¹ ^ 2 * (a * x) ^ 2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ h0, one_pow]
  nlinarith

/-- `tanh y = (e^(2y) - 1) / (e^(2y) + 1)`, with `e^(2y) = e^y e^y`. -/
theorem tform (y : ℝ) :
    Interp.real.fn .tanh y = (Interp.real.exp y * Interp.real.exp y - 1) *
      (Interp.real.exp y * Interp.real.exp y + 1)⁻¹ := by
  have hX : 0 < Interp.real.exp y := Real.exp_pos y
  rw [FunCalc.real.tanh_eq, FunCalc.real.sinh_exp, FunCalc.real.cosh_exp]
  have h1 : Interp.real.exp y * Interp.real.exp y + 1 ≠ 0 := by positivity
  have h2 : Interp.real.exp y + (Interp.real.exp y)⁻¹ ≠ 0 := by positivity
  field_simp

end

section
open OSR OSR.Calculus Filter Topology

theorem artanh_eq_half_log_sub_half_log (u : ℝ) (h1 : -1 < u) (h2 : u < 1) :
    Real.artanh u = 1 / 2 * Real.log (1 + u) - 1 / 2 * Real.log (1 - u) := by
  rw [Real.artanh_eq_half_log ⟨h1.le, h2.le⟩, Real.log_div (by linarith) (by linarith)]
  ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem real_arctanh_eq (u : ℝ) : OSR.Interp.real.fn .arctanh u = Real.artanh u := rfl

theorem real_arctanh_defined_iff (u : ℝ) : OSR.Interp.real.fnDefined .arctanh u ↔ -1 < u ∧ u < 1 := Iff.rfl

end

end OSR.Toolkit
