module

public import OSR.IntegrationFindings
public import OSR.SymDeriv

@[expose] public section
noncomputable section

/-! Support for the trinomial proofs of section 1.2.3, with their global `simp` lemmas. -/

namespace OSR.TrinomialProofs

section
open OSR OSR.Calculus OSR.SymDeriv

def explicitPart : Expr → Expr
  | .app2 .add E _ => E
  | E => E

def coefficient : Expr → Expr
  | .app2 .add _ (.app2 .mul K _) => K
  | _ => .int 1

end

end OSR.TrinomialProofs

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.SymDeriv

theorem real_zpow_add_neg_one_mul (t : ℝ) (n : ℤ) (hn : n ≠ 0) (ht : n < 0 → t ≠ 0) :
    t ^ (n + -1) * t = t ^ n := by
  by_cases h : t = 0
  · subst t
    simp [zero_zpow _ hn]
  · simpa using (zpow_add_one₀ h (n + -1)).symm

end

end OSR.Toolkit

namespace OSR.TrinomialProofs

section
open OSR OSR.Calculus OSR.SymDeriv

@[simp] theorem readNegOne : Interp.real.toInt? (-1 : ℝ) = some (-1) := by
  simpa using Interp.toInt?_cast Interp.real (-1)

@[simp] theorem readTwo : Interp.real.toInt? (2 : ℝ) = some 2 := by
  simpa using Interp.toInt?_cast Interp.real 2

@[simp] theorem readNegTwo : Interp.real.toInt? (-2 : ℝ) = some (-2) := by
  simpa using Interp.toInt?_cast Interp.real (-2)

theorem doublePred (x : ℝ) (n : ℤ) : x^(2*n-1) = x^(n-1)*x^n := by
  by_cases h : x = 0
  · subst x
    by_cases hn : n = 0
    · simp [hn]
    · simp [zero_zpow _ hn, zero_zpow _ (show 2*n-1 ≠ 0 by omega)]
  · rw [← zpow_add₀ h, show n-1+n = 2*n-1 by omega]

end

end OSR.TrinomialProofs
