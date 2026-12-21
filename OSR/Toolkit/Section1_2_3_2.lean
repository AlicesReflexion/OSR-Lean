module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rubi.C1.S1_2_3_2.Stated
public import OSR.Rubi.C1.S1_2_3_5.Stated
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S1_2_3_2.rule14 _root_.OSR.Rubi.S1_2_3_2.rule22
  _root_.OSR.Rubi.S1_2_3_2.rule17 _root_.OSR.Rubi.S1_2_3_2.rule20 _root_.OSR.Rubi.S1_2_3_5.rule2
  _root_.OSR.Rubi.S1_2_3_5.rule3 _root_.OSR.Rubi.S1_2_3_5.rule5 _root_.OSR.Rubi.S1_2_3_5.rule6
  _root_.OSR.Rubi.S1_2_3_5.rule7 _root_.OSR.Rubi.S1_2_3_5.rule8
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- The square of `x^n`. -/
theorem section1_2_3_2_double {I : Interp 𝕜} {P : PowerExt I}
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    {x n : 𝕜} (h : P.powDefined x n) :
    P.powDefined x (2 * n) ∧ P.pow x (2 * n) = P.pow x n ^ 2 := by
  have := combine x n n 1 h h
  rwa [zpow_one, ← sq, show n + n * ((1 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at this

omit [CharZero 𝕜] in
/-- A trinomial base `a + b v^n + c v^(2 n)`. -/
theorem section1_2_3_2_hasDerivAt_trinomial {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    {a b c n t p : 𝕜} (hn : P.powDefined t n) (h2 : P.powDefined t (2 * n))
    (h : P.powDefined (a + b * P.pow t n + c * P.pow t (2 * n)) p) :
    HasDerivAt (fun v => P.pow (a + b * P.pow v n + c * P.pow v (2 * n)) p)
      (p * P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p *
        (b * (n * P.pow t n / t) + c * (2 * n * P.pow t (2 * n) / t)) /
          (a + b * P.pow t n + c * P.pow t (2 * n))) t :=
  K.hasDerivAt_comp' (f := fun v => a + b * P.pow v n + c * P.pow v (2 * n)) h
    ((((K.hasDerivAt_var hn).const_mul b).const_add a).add ((K.hasDerivAt_var h2).const_mul c))

omit [CharZero 𝕜] in
/-- The cube of `x^n`. -/
theorem triple {I : Interp 𝕜} {P : PowerExt I}
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    {x n : 𝕜} (h : P.powDefined x n) : P.pow x (3 * n) = P.pow x n ^ 3 := by
  have := (combine x n n 2 h h).2
  rw [show n + n * ((2 : ℤ) : 𝕜) = 3 * n by push_cast; ring] at this
  rw [this]
  norm_cast
  ring

end

end OSR.Toolkit
