module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Interp
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

def weight : Expr := .pow (.app2 .add (.app2 .add (.var "m") (.int 1))
  (.app2 .mul (.var "n") (.var "p"))) (.int (-1))

def scaleReduction_product (k : Expr) : Expr := .app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m"))
  (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
    (.pow (.app2 .mul (.var "c") (.var "x")) (.var "n")))) k)

def leading : Expr := .app2 .mul (.app2 .mul (.var "x") (scaleReduction_product (.var "p"))) weight

def reduced : Expr := scaleReduction_product (.app2 .add (.var "p") (.int (-1)))

def scaleReduction_coeff : Expr := .app2 .mul (.app2 .mul (.var "a") (.app2 .mul (.var "n") (.var "p"))) weight

def rubi1132r83Lower : CRule where
  id := "integration.rubi_1_1_3_2_r83_lower"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:83"
  x := "x"
  shape := .antiderivRec
  body := scaleReduction_product (.var "p")
  result := .app2 .add leading (.app2 .mul scaleReduction_coeff (.var "I1"))
  integrals := [("I1", reduced)]
  independent := ["a", "b", "c", "d", "m", "n", "p"]
  conditions := [.gt (.var "p") (.int 0), .ne (.app2 .add (.app2 .add (.var "m") (.int 1))
    (.app2 .mul (.var "n") (.var "p"))) (.int 0)]
  priority := 19331
  description := "RUBI 1.1.3.2 #83: reduce p without an inverse scale"
  provenance := {method := .derived, sources := [
    {name := "OpenSymbolicRules/Integration", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6",
     locator := "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:83", license := some "MIT"},
    {name := "Rubi", revision := some "4.16.1", license := some "MIT",
     locator := "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#83"}]}

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

lemma lt_cast (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) {j k : ℤ}
    (h : I.lt (j : 𝕜) (k : 𝕜)) : j < k := by
  have hh := (hlt j k).mp (by simpa using h)
  exact_mod_cast hh

lemma pred_mul (t : 𝕜) (k : ℤ) (hk : k ≠ 0) (ht : k < 0 → t ≠ 0) :
    t ^ (k + -1) * t = t ^ k := by
  by_cases h : t = 0
  · subst t; simp [zero_zpow _ hk]
  · simpa using (zpow_add_one₀ h (k + -1)).symm

lemma euler (t : 𝕜) (k : ℤ) (ht : k < 0 → t ≠ 0) :
    (k : 𝕜) * t ^ (k + -1) * t = k * t ^ k := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [mul_assoc, pred_mul t k hk ht]

end

end OSR.Toolkit
