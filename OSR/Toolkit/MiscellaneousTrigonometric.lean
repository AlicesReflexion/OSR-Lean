module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Export
public import OSR.IntegrationNum1.Provenance
public import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Integer frequencies, exponential forms of trigonometric functions, and corrected rules -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The integer value of a metavariable constrained by `.int` and `.gt`. -/
theorem int_gt [CharZero 𝕜] {I : Interp 𝕜}
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) {v : 𝕜} {k : ℤ}
    (hk : I.toInt? v = some k) (z : ℤ) (h : I.lt (z : 𝕜) v) : z < k := by
  rw [eq_intCast_of_toInt hk] at h
  have h' : I.lt ((z : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by simpa using h
  exact_mod_cast (hlt _ _).1 h'

/-- `(b - a s)(a + b s) = a b c²` when `a² = b²` and `s² + c² = 1`, rearranged. -/
theorem quot_core {a b s c P : 𝕜} (j : ℕ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hD : a + b * s ≠ 0) (hab : a ^ 2 = b ^ 2) (hP : s ^ 2 + c ^ 2 = 1) :
    a⁻¹ * (P * c ^ j) - b⁻¹ * (P * c ^ j * s) = P * c ^ (j + 2) * (a + b * s)⁻¹ := by
  field_simp
  linear_combination (-(P * c ^ j * a * b)) * hP + (-(P * c ^ j * s)) * hab

/-- The integer value of a metavariable constrained to lie below `z`. -/
theorem int_lt [CharZero 𝕜] {I : Interp 𝕜}
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) {v : 𝕜} {k : ℤ}
    (hk : I.toInt? v = some k) (z : ℤ) (h : I.lt v (z : 𝕜)) : k < z := by
  rw [eq_intCast_of_toInt hk] at h
  have h' : I.lt ((k : ℚ) : 𝕜) ((z : ℚ) : 𝕜) := by simpa using h
  exact_mod_cast (hlt _ _).1 h'

end

section
open OSR OSR.Calculus Filter Topology

theorem integerFrequency (u : ℂ) (hu : Complex.exp (2*(Real.pi:ℂ)*u) = 1) :
    ∃ k : ℤ, u*Complex.I = k := by
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp hu
  have p : (2*(Real.pi:ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
  have he : u = (k:ℂ)*Complex.I := by
    apply mul_left_cancel₀ p
    linear_combination hk
  refine ⟨-k,?_⟩
  rw [he,mul_assoc,Complex.I_mul_I]
  push_cast
  ring

theorem expLog (a b y : ℂ) (k : ℤ) (hb : b = k) (hy : y ≠ 0) :
    HasDerivAt (fun z => Complex.exp (a+b*Complex.log z))
      (Complex.exp (a+b*Complex.log y)*b/y) y := by
  subst b
  have he : (fun z => Complex.exp (a+(k:ℂ)*Complex.log z)) =ᶠ[𝓝 y]
      fun z => Complex.exp a * z^k := by
    filter_upwards [eventually_ne_nhds hy] with z hz
    rw [Complex.exp_add, Complex.exp_int_mul, Complex.exp_log hz]
  apply ((((hasDerivAt_zpow k y (Or.inl hy)).const_mul (Complex.exp a)).congr_of_eventuallyEq he).congr_deriv)
  rw [Complex.exp_add,Complex.exp_int_mul,Complex.exp_log hy,zpow_sub_one₀ hy]
  ring

theorem trigAt (a b y : ℂ) (k : ℤ) (hb : b*Complex.I = k) (hy : y ≠ 0) :
    HasDerivAt (fun z => Complex.sin (a+b*Complex.log z)) (Complex.cos (a+b*Complex.log y)*(b/y)) y ∧
    HasDerivAt (fun z => Complex.cos (a+b*Complex.log z)) (-Complex.sin (a+b*Complex.log y)*(b/y)) y := by
  let U z := Complex.exp (a*Complex.I+(b*Complex.I)*Complex.log z)
  let V z := Complex.exp (-a*Complex.I+(-(b*Complex.I))*Complex.log z)
  have eU (z : ℂ) : Complex.exp ((a+b*Complex.log z)*Complex.I) = U z := by
    unfold U; congr 1; ring
  have eV (z : ℂ) : Complex.exp (-(a+b*Complex.log z)*Complex.I) = V z := by
    unfold V; congr 1; ring
  have u : HasDerivAt U (U y*(b*Complex.I)/y) y := expLog _ _ _ k hb hy
  have v : HasDerivAt V (V y* -(b*Complex.I)/y) y := expLog _ _ _ (-k) (by rw [hb]; push_cast; rfl) hy
  simp only [Complex.sin,Complex.cos,eU,eV]
  constructor
  · apply ((((v.sub u).mul_const Complex.I).div_const 2).congr_deriv)
    ring_nf
    simp [Complex.I_sq]
    ring
  · apply (((u.add v).div_const 2).congr_deriv)
    ring

theorem expReduction (a b v : ℂ) (hs : a^2+b^2=0) (hb : b≠0) :
    a*Complex.cos v+b*Complex.sin v = a*Complex.exp (-(a*b⁻¹)*v) := by
  have prod : (a-b*Complex.I)*(a+b*Complex.I)=0 := by
    linear_combination hs - b^2 * Complex.I_sq
  rcases mul_eq_zero.mp prod with ha | ha
  · have eq : a=b*Complex.I := sub_eq_zero.mp ha
    subst a
    have e : -(b*Complex.I*b⁻¹)*v = (-v)*Complex.I := by field_simp
    rw [e,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
    linear_combination b*Complex.sin v*Complex.I_sq
  · have eq : a=-(b*Complex.I) := eq_neg_of_add_eq_zero_left ha
    subst a
    have e : -(-(b*Complex.I)*b⁻¹)*v = v*Complex.I := by field_simp
    rw [e,Complex.exp_mul_I]
    linear_combination b*Complex.sin v*Complex.I_sq

def ExpAdmitsNonzero {K : Type} [NontriviallyNormedField K] (I : Interp K) (r : CRule) (env : String → K) (t : K) : Prop :=
  (∀ c ∈ r.conditions,c.Holds I env) ∧ (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) r.body) ∧
  eval I (Function.update env "x" t) r.body ≠ 0

def r288 : CRule where
  id := "integration.release4173_4_7_9_r14"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m:14"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))))), ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  conditions := [.int (.var "m"), .gt (.var "m") (.int (0)), .int (.var "n"), .gt (.var "n") (.int (0))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  priority := 5130
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#14", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r294 : CRule where
  id := "integration.release4173_4_7_9_r26"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m:26"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))))), ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  conditions := [.int (.var "m"), .gt (.var "m") (.int (0)), .int (.var "n"), .gt (.var "n") (.int (0)), .int (.var "p"), .gt (.var "p") (.int (0))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  priority := 5142
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#26", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

theorem argUp : Complex.I/2 * ((Real.pi:ℂ)*Complex.I) = -((Real.pi:ℂ)/2) := by
  linear_combination ((Real.pi:ℂ)/2)*Complex.I_sq

noncomputable def witness : ℝ := Real.pi / 4 + Real.pi

theorem sinTwo : Real.sin (2 * witness) = 1 := by
  rw [show 2*witness = Real.pi / 2 + 2 * Real.pi by unfold witness; ring,
    Real.sin_add_two_pi, Real.sin_pi_div_two]

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

def rubi479r79Nondeg : CRule where
  id := "integration.rubi_4_7_9_r79_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:79"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.pow (.app2 .add (.app2 .mul (.var "c") (.app1 .cos (.app2 .mul (.var "a") (.var "x")))) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.app1 .sin (.app2 .mul (.var "a") (.var "x"))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app1 .cos (.app2 .mul (.var "a") (.var "x")))) (.app2 .add (.app2 .mul (.var "c") (.app1 .cos (.app2 .mul (.var "a") (.var "x")))) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.app1 .sin (.app2 .mul (.var "a") (.var "x")))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "d") (.int 2)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.pow (.app1 .cos (.app2 .mul (.var "a") (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["a", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.int (-1)) (.var "d"))) (.int 0),
    .ne (.pow (.var "d") (.int 2)) (.int 0)]
  priority := 4100
  description := "RUBI 4.7.9 #79"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:79" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#79"

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

noncomputable def A : ℂ := 2⁻¹*Complex.I

end

end OSR.Toolkit
