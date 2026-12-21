module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rubi.C1.S1_1_3_4.Stated
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Statements.AffineTransfer
public import OSR.Toolkit.Statements.BinomialSplit
public import OSR.Toolkit.Statements.MixedTransfer

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.Statements.ratio _root_.OSR.Toolkit.Statements.offset _root_.OSR.Toolkit.Statements.combine
  _root_.OSR.Toolkit.Statements.increment _root_.OSR.Toolkit.Statements.monomial _root_.OSR.Toolkit.Statements.factor _root_.OSR.Toolkit.Statements.scaled
  _root_.OSR.Toolkit.Statements.binomialBody _root_.OSR.Toolkit.Statements.binomialInts
  _root_.OSR.Rubi.S1_1_3_4.rule55
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
theorem section1_1_3_4_Full_scale_int {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P) {e x m n : 𝕜} {k : ℤ}
    (he : e ≠ 0) (hn : n = k) (hx : P.powDefined x n) (hm : P.powDefined (e * x) m) :
    P.powDefined e n ∧ P.pow e n ≠ 0 ∧ P.powDefined (e * x) (m + n) ∧
      P.pow (e * x) (m + n) = P.pow (e * x) m * (P.pow e n * P.pow x n) := by
  subst hn
  rw [K.pow_add_int _ _ _ (mul_ne_zero he (K.ne_zero _ _ hx)), K.pow_int, K.pow_int, mul_zpow]
  exact ⟨K.int_defined _ _ he, zpow_ne_zero _ he, K.shift_defined _ _ _ hm, rfl⟩

theorem real_scale' (e x m n : ℝ) (he : PowerExt.real.powDefined e n)
    (hx : PowerExt.real.powDefined x n) (hm : PowerExt.real.powDefined (e * x) m) :
    PowerExt.real.powDefined e n ∧ PowerExt.real.pow e n ≠ 0 ∧
      PowerExt.real.powDefined (e * x) (m + n) ∧ PowerExt.real.pow (e * x) (m + n) =
        PowerExt.real.pow (e * x) m * (PowerExt.real.pow e n * PowerExt.real.pow x n) := by
  have he0 := PowerCalc.real.ne_zero _ _ he
  rcases he with he | ⟨-, k, hk⟩
  · rcases hx with hx | ⟨hx0, k, hk⟩
    · have h := mul_pos he hx
      exact ⟨Or.inl he, (Real.rpow_pos_of_pos he n).ne', Or.inl h,
        (Real.rpow_add h m n).trans (congrArg _ (Real.mul_rpow he.le hx.le))⟩
    · exact section1_1_3_4_Full_scale_int PowerCalc.real he0 hk (Or.inr ⟨hx0, k, hk⟩) hm
  · exact section1_1_3_4_Full_scale_int PowerCalc.real he0 hk hx hm

end

end OSR.Toolkit
