module

public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.Lp49AlgebraKernels
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Laws for products of exponents and of bases, where the powers involved are defined. -/
structure PowerLaws (I : Interp 𝕜) (P : PowerExt I) : Prop where
  pow_ne : ∀ u p, P.powDefined u p → P.pow u p ≠ 0
  defined_mul_int : ∀ u p (k : ℤ), P.powDefined u p → P.powDefined u (p * k)
  pow_mul_int : ∀ u p (k : ℤ), P.powDefined u p → P.pow u (p * k) = P.pow u p ^ k
  defined_add : ∀ u p q, P.powDefined u p → P.powDefined u q → P.powDefined u (p + q)
  pow_add : ∀ u p q, P.powDefined u p → P.powDefined u q →
    P.pow u (p + q) = P.pow u p * P.pow u q
  pos_defined : ∀ e q, I.lt 0 e → P.powDefined e q
  pos_mul_defined : ∀ e u q, I.lt 0 e → P.powDefined u q → P.powDefined (e * u) q
  pos_mul_pow : ∀ e u q, I.lt 0 e → P.powDefined u q →
    P.pow (e * u) q = P.pow e q * P.pow u q

theorem complex_pos {e : ℂ} (h : Interp.complex.lt 0 e) :
    ∃ r : ℝ, 0 < r ∧ e = r := by
  obtain ⟨-, h1, h2⟩ := h
  exact ⟨e.re, by simpa using h2, Complex.ext (by simp) (by simpa using h1)⟩

/-- Splitting `x ^ s` as `x ^ r * x ^ (s - r)`. -/
theorem _root_.OSR.FractionalPower.PowerCalc.lowered {I : Interp 𝕜} {P : PowerExt I}
    (_ : PowerCalc I P) (L : PowerLaws I P) {x r s : 𝕜} (hr : P.powDefined x r)
    (hs : P.powDefined x s) :
    P.powDefined x (s + -r) ∧ P.pow x s = P.pow x r * P.pow x (s + -r) := by
  have hn : P.powDefined x (-r) := by
    have := L.defined_mul_int x r (-1) hr
    rwa [show r * ((-1 : ℤ) : 𝕜) = -r by push_cast; ring] at this
  have hd := L.defined_add x s (-r) hs hn
  refine ⟨hd, ?_⟩
  rw [← L.pow_add x r _ hr hd]
  congr 1; ring

/-- Moving the power `(x ^ r) ^ k` into a power of `e x`, when `k r` is an integer or `e` is
positive. -/
theorem _root_.OSR.FractionalPower.PowerCalc.scaled {I : Interp 𝕜} {P : PowerExt I}
    (K : PowerCalc I P) (L : PowerLaws I P) {e x m r : 𝕜} {k : ℤ}
    (hX : P.powDefined (e * x) m) (hR : P.powDefined x r)
    (hc : (∃ j : ℤ, (k : 𝕜) * r = j) ∨ I.lt 0 e) :
    P.powDefined e (k * r) ∧ P.pow e (k * r) ≠ 0 ∧ P.powDefined (e * x) (m + k * r) ∧
      P.pow (e * x) (m + k * r) = P.pow (e * x) m * (P.pow e (k * r) * P.pow x r ^ k) := by
  have hex := K.ne_zero _ _ hX
  have he : e ≠ 0 := left_ne_zero_of_mul hex
  have hxk : P.pow x r ^ k = P.pow x (k * r) := by rw [← L.pow_mul_int x r k hR, mul_comm]
  have hxd : P.powDefined x (k * r) := by
    have := L.defined_mul_int x r k hR
    rwa [mul_comm] at this
  rw [hxk]
  rcases hc with ⟨j, hj⟩ | hpos
  · rw [hj]
    refine ⟨K.int_defined e j he, ?_, K.shift_defined _ _ j hX, ?_⟩
    · rw [K.pow_int]; exact zpow_ne_zero j he
    · rw [K.pow_add_int _ _ j hex, K.pow_int, K.pow_int, mul_zpow]
  · have hd := L.pos_mul_defined e x _ hpos hxd
    refine ⟨L.pos_defined e _ hpos, L.pow_ne _ _ (L.pos_defined e _ hpos),
      L.defined_add _ _ _ hX hd, ?_⟩
    rw [L.pow_add _ _ _ hX hd, L.pos_mul_pow e x _ hpos hxd]

/-- With one residual integral, a result undefined at `0` refutes the rule. -/
theorem undefinedAtZero (I : Interp 𝕜) (F G H : Expr) (cs : List Cond)
    (env : String → 𝕜) (hc : ∀ c ∈ cs, c.Holds I env)
    (src : ∀ z, Defined I (Function.update env "x" z) F)
    (bad : ∀ Φ, ¬ Defined I (recEnv env ["I1"] Φ "x" 0) G) :
    ¬ AntiderivRecHolds I "x" cs F G [("I1", H)] := by
  let k := eval I (Function.update env "x" 0) H
  apply not_antiderivRecHolds_result (ints := [("I1", H)]) env 0 hc
    (Eventually.of_forall src) (fun _ z => k * z) _ (bad _)
  intro i hi
  simp only [List.mem_singleton] at hi
  subst i
  simpa [k] using (hasDerivAt_id' (0:𝕜)).const_mul k

/-- The value `1` at the listed metavariables and `0` at the others. -/
def ones (names : List String) : String → 𝕜 := fun s => if s ∈ names then 1 else 0

/-- Cancelling `a + b y` between opposite integer powers, where `c + d y²` is a multiple of
`a² - b² y²`. -/
theorem cancelConjugate {a b c d y : 𝕜} (k : ℤ) (ha : a ≠ 0)
    (h : b ^ 2 * c + a ^ 2 * d = 0) (hA : a + b * y ≠ 0) (hC : c + d * y ^ 2 ≠ 0) :
    c ≠ 0 ∧ a + -(b * y) ≠ 0 ∧
      (a + b * y) ^ (-k) * (c + d * y ^ 2) ^ k =
        c ^ k * ((a ^ (2 * k))⁻¹) * (a + -(b * y)) ^ k := by
  have e : c + d * y ^ 2 = c * (a ^ 2)⁻¹ * (a + -(b * y)) * (a + b * y) := by
    field_simp
    linear_combination y ^ 2 * h
  have hc : c ≠ 0 := by rintro rfl; exact hC (by rw [e]; simp)
  have hB : a + -(b * y) ≠ 0 := fun h0 => hC (by rw [e, h0]; simp)
  refine ⟨hc, hB, ?_⟩
  rw [e, mul_zpow, mul_zpow, mul_zpow, zpow_neg, inv_zpow, zpow_mul, zpow_ofNat]
  have := zpow_ne_zero k hA
  field_simp

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 1.1.1.1 #29 -/
def r1111c29 : CRule where
  id := "integration.release4173_1_1_1_1_r29"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.var "p")) (.pow (.pow (.var "x") (.app2 .mul (.var "n") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p")))))]
  independent := ["m", "a", "n", "p"]
  priority := 200022
  description := "Rubi 4.17.3.0 1.1.1.1 #29"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#29"

/-- Rubi 4.17.3.0 1.1.1.1 #35 -/
def r1111c35 : CRule where
  id := "integration.release4173_1_1_1_1_r35"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "a") (.var "x")) (.var "m"))) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "i"))) (.var "p"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "j"))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "i"))) (.var "p")) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "j"))) (.var "q"))) (.pow (.pow (.app2 .mul (.var "a") (.var "x")) (.app2 .add (.app2 .mul (.var "i") (.var "p")) (.app2 .mul (.var "j") (.var "q")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "a") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "i") (.var "p"))) (.app2 .mul (.var "j") (.var "q"))))))]
  independent := ["u", "a", "m", "b", "i", "p", "c", "j", "q"]
  priority := 200028
  description := "Rubi 4.17.3.0 1.1.1.1 #35"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#35"

/-- Rubi 4.17.3.0 1.1.1.1 #38 -/
def r1111c38 : CRule where
  id := "integration.release4173_1_1_1_1_r38"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.var "p"))) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.var "q"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "k"))) (.var "r")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.var "p")) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.var "q"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "k"))) (.var "r"))) (.pow (.pow (.var "x") (.app2 .add (.app2 .add (.app2 .mul (.var "m") (.var "p")) (.app2 .mul (.var "n") (.var "q"))) (.app2 .mul (.var "k") (.var "r")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.var "x") (.app2 .add (.app2 .add (.app2 .mul (.var "m") (.var "p")) (.app2 .mul (.var "n") (.var "q"))) (.app2 .mul (.var "k") (.var "r"))))))]
  independent := ["u", "a", "m", "p", "b", "n", "q", "c", "k", "r"]
  priority := 200031
  description := "Rubi 4.17.3.0 1.1.1.1 #38"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#38"

end

end OSR.Toolkit
