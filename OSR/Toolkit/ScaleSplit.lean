module

public import OSR.Expr
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

def scaleSplit_shifted : Expr := .app2 .mul
  (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.var "n")))
  (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
    (.pow (.app2 .mul (.var "c") (.var "x")) (.var "n")))) (.app2 .add (.var "p") (.int (-1))))

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

/-- On the intersection of the two power domains, including zero. -/
theorem addPowers (x : 𝕜) (m n : ℤ) (hm : m < 0 → x ≠ 0) (hn : n < 0 → x ≠ 0) :
    x ^ (m+n) = x^m * x^n := by
  by_cases h : x = 0
  · lift m to ℕ using (show 0 ≤ m by exact le_of_not_gt fun l => hm l h)
    lift n to ℕ using (show 0 ≤ n by exact le_of_not_gt fun l => hn l h)
    rw [← Int.natCast_add, zpow_natCast, zpow_natCast, zpow_natCast, _root_.pow_add]
  · exact zpow_add₀ h m n

end

end OSR.Toolkit
