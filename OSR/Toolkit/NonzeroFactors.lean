module

public import OSR.Toolkit.General
public import OSR.Toolkit.BranchCutLogarithm

@[expose] public section

/-!
# Factors that are not zero by the conditions of a rule

Many reduction rules divide by a product such as `b n (p + 1)`. That it is not zero follows from the
conditions `b ≠ 0`, `n ≠ 0`, and one of `p ≠ -1`, `p < -1`, and `p > 0`. `implied_conditions N`
proves a
conjunction of such facts from the hypotheses, one factor at a time.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

/-- What the order of an interpretation says about `a + 1` and `2 a + 1`. -/
structure OrderNe {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) : Prop where
  below : ∀ a, I.lt a (-1) → ¬a + 1 = 0
  above : ∀ a, I.lt 0 a → ¬a + 1 = 0
  double : ∀ a, I.lt 0 a → ¬2 * a + 1 = 0
  pos : ∀ a, I.lt 0 a → ¬a = 0
  neg : ∀ a, I.lt a (-1) → ¬a = 0

theorem OrderNe.realWith (E : Ext ℝ) : OrderNe (Interp.real.withExt E) :=
  ⟨fun a h => (real_ne_of_one_lt_or_lt_neg_one.2 a h).2.1, OrdPos.real.add_one_ne,
    OrdPos.real.odd_ne,
    fun _ h => ne_of_gt (show (0 : ℝ) < _ from h), fun a h =>
        (real_ne_of_one_lt_or_lt_neg_one.2 a h).1⟩

theorem OrderNe.offLog (E : Ext ℂ) : OrderNe (offLog E) :=
  ⟨fun a h => (complex_ne_of_one_lt_or_lt_neg_one.2 a h).2.1, OrdPos.complex.add_one_ne,
    OrdPos.complex.odd_ne,
    fun a h h0 => by
      have h1 : (0 : ℝ) < a.re := h.2.2
      simp [h0] at h1, fun a h => (complex_ne_of_one_lt_or_lt_neg_one.2 a h).1⟩

theorem add_ne_zero_of_ne_neg {𝕜 : Type} [Field 𝕜] {a b : 𝕜} (h : ¬a = -b) : ¬a + b = 0 :=
  fun h0 => h (eq_neg_of_add_eq_zero_left h0)

theorem two_mul_add_ne_zero {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] {a b : 𝕜} (h : ¬a = -(b * 2⁻¹)) :
    ¬2 * a + b = 0 := fun h0 => h (by linear_combination h0 / 2)

theorem _root_.OSR.FractionalPower.PowerCalc.pow_three {𝕜 : Type}
    [NontriviallyNormedField 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (K : PowerCalc I P) (u : 𝕜) : P.pow u 3 = u ^ 3 := by
  simpa using K.pow_int u 3

/-- See the head of the file. -/
macro "implied_conditions" N:term : tactic => `(tactic| (
  casesm* _ ∧ _
  (repeat' apply And.intro) <;> first
    | assumption
    | exact add_ne_zero_of_ne_neg (by assumption)
    | exact ($N).below _ (by assumption)
    | exact ($N).above _ (by assumption)
    | exact ($N).double _ (by assumption)
    | exact ($N).pos _ (by assumption)
    | exact ($N).neg _ (by assumption)
    | exact two_mul_add_ne_zero (by assumption)
    | skip))

end OSR.Toolkit
