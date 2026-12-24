module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.QuadraticToolkit
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_2.Lemmas
public import OSR.Rubi.C1.S1_2_1.Lemmas
public import OSR.Rubi.C1.S1_2_1_2.Lemmas
public import OSR.Rubi.C1.S1_2_1_2.RuleLemmas
public import OSR.Rubi.C1.S1_2_1_2.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrinomialProducts
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_1_2

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.FractionalPower.CondF _root_.OSR.FractionalPower.DefinedF _root_.OSR.FractionalPower.evalF _root_.OSR.FractionalPower.PowerExt.real _root_.OSR.FractionalPower.PowerExt.complex _root_.OSR.Interp.real
  _root_.OSR.Interp.complex Function.update _root_.OSR.Toolkit.Statements.trinomialWeight_coeff _root_.OSR.Toolkit.Statements.trinomialWeight_weight
  _root_.OSR.Toolkit.Statements.trinomial _root_.OSR.Toolkit.Statements.xn _root_.OSR.Toolkit.Statements.total _root_.OSR.Rubi.S1_2_1_2.rule1

/-- Release 1.2.1.2 #79: at `e = -1`, `m = 1/2`, `a = 1`, `b = c = 0` and `x = -1` the integrand
is defined, but the integral contains `x^(1/2)`. -/
theorem rule79_fractional_counterexample_real : ¬rule79.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "e" then -1 else if s = "a" then 1 else if s = "m" then
    1/2 else 0
  have hcs : ∀ c ∈ rule79.conditions, FractionalPower.CondF Interp.real FractionalPower.PowerExt.real env c := by
    simp [rule79, env]
    norm_num [Real.rpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (-1 : ℝ), FractionalPower.DefinedF Interp.real FractionalPower.PowerExt.real (Function.update env "x" v)
      rule79.body := by
    simp [rule79, env]
    have hne : ∀ᶠ x in 𝓝 (-1 : ℝ), x ≠ 0 := eventually_ne_nhds (by norm_num)
    exact ⟨S1_2.real_neg.mono fun x hx => Or.inl hx, Eventually.of_forall fun x => Or.inl
      ⟨2, Toolkit.intValue_two_of_field, by norm_num⟩, Toolkit.intValue_two_of_field⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rule79, env] at hI
  exact hI.1.elim (by norm_num) (S1.not_int (1) 2 (by norm_num) (by norm_num))

/-- The same constants over `ℂ`, where the powers are principal. -/
theorem rule79_fractional_counterexample_complex : ¬rule79.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "e" then -1 else if s = "a" then 1 else if s = "m" then
    1/2 else 0
  have hcs : ∀ c ∈ rule79.conditions, FractionalPower.CondF Interp.complex FractionalPower.PowerExt.complex env c :=
    by
    simp [rule79, env]
    refine ⟨Or.inl ⟨2, Toolkit.intValue_two_of_field⟩, ?_⟩
    norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), FractionalPower.DefinedF Interp.complex FractionalPower.PowerExt.complex (Function.update env "x" v)
      rule79.body := by
    simp [rule79, env]
    have hne : ∀ᶠ x in 𝓝 (-1 : ℂ), x ≠ 0 := eventually_ne_nhds (by norm_num)
    exact ⟨S1_2.complex_neg.mono fun x hx => Or.inl hx, ⟨Eventually.of_forall fun x => Or.inl
      ⟨2, Toolkit.intValue_two_of_field, by norm_num⟩, Toolkit.intValue_two_of_field⟩,
      Or.inl ⟨-1, (intValue?_eq _ _).2 (by norm_num), fun _ => by simp [FnC.sqrt]⟩⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rule79, env] at hI
  exact hI.1.elim S1.neg_one_notMem (S1.not_int (1) 2 (by norm_num) (by norm_num))

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem rule68_cubic_real : rule68_cubic.Holds .real :=
  cubic_holds Calc.real rule68_cubic.conditions (by simp [rule68_cubic])

theorem rule68_cubic_complex : rule68_cubic.Holds .complex :=
  cubic_holds Calc.complex rule68_cubic.conditions (by simp [rule68_cubic])

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem rule68_hermite_real : rule68_hermite.Holds .real :=
  raiseQuadratic Calc.real rule68_hermite.conditions (by simp [rule68_hermite]) (by simp [rule68_hermite])

theorem rule68_hermite_complex : rule68_hermite.Holds .complex :=
  raiseQuadratic Calc.complex rule68_hermite.conditions (by simp [rule68_hermite]) (by simp [rule68_hermite])

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 1.2.1.2 #65 fails over `ℝ` at `a = 0`, `p = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule65_fractional_counterexample_real : ¬rule65.HoldsF .real := by
  show ¬rule65.HoldsF .real
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule65 h (by simp [rule65, List.lookup])
    (fun s => if s = "a" then 0 else if s = "p" then -2 else 1)
    (by real_defined [rule65])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule65, h0, h0.ne', pow_pos h0 2])
  real_defined [rule65] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

/-- 1.2.1.2 #60 fails over `ℝ` at `a = 0` and `d = 0`, `m = -3`, `p = 1 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rule60_fractional_counterexample_real : ¬rule60.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule60 h (by simp [rule60, List.lookup])
    (fun s => if s = "a" then 0 else if s = "d" then 0 else if s = "m" then -3 else if s = "p" then
      1 / 2 else 1)
    (by real_defined [rule60])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule60, h0, h0.ne', pow_pos h0 2])
  real_defined [rule60] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | exact Or.inl ⟨real_root_ne (by nlinarith), real_root_ne (by nlinarith)⟩
              | exact Or.inl (real_pow_ne _ (by nlinarith))
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 1.2.1.2 c76: `√(b x + c x²) = √(b x) √(1 + c x / b)` where `c < 0` and the left side is
positive. -/
theorem rule76_fractional_real : rule76.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule76.conditions
    rule76.body rule76.result
      rule76.integrals
  intro env hcs t hF
  simp [rule76, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_neg_one, K.pow_two, Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  have hc : c < 0 := hcs.2.2.1
  obtain ⟨hD, hR, hS⟩ := hF
  have hQ : ∀ᶠ x in 𝓝 t, 0 < b * x + c * x ^ 2 := hS.mono fun x h => by
    apply Real.sqrt_ne_zero'.1
    rcases h with h | h | h; exacts [h, h.ne', h.1]
  have hP := hQ.mono fun x h => split_q hc h
  refine ⟨⟨hD, ⟨hP.mono fun x h => h.2.1.le, Or.inl hP.self_of_nhds.1,
    hP.mono fun x h => h.2.2.1.le⟩, hP.mono fun x h =>
      Or.inl ⟨Real.sqrt_ne_zero'.2 h.2.1, Real.sqrt_ne_zero'.2 h.2.2.1⟩⟩,
    fun Φ i1 => i1.congr_deriv ?_⟩
  obtain ⟨-, hbx, -, e⟩ := hP.self_of_nhds
  rw [e, Real.sqrt_mul hbx.le]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
theorem r1212c58_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" rule58.conditions rule58.body rule58.result rule58.integrals := by
  intro env _ t hF
  simp [rule58, DefinedF, evalF, recEnv] at hF ⊢
  exact hF

theorem rule58_fractional_real : rule58.HoldsF .real :=
  r1212c58_holdsF Interp.real PowerExt.real

theorem rule58_fractional_complex : rule58.HoldsF .complex :=
  r1212c58_holdsF Interp.complex PowerExt.complex

/-- `rule66` with the condition `b^2 - 4 a c ≠ 0`. -/
def rule66_nondegenerate : CRule :=
  { rule66 with
    id := rule66.id ++ "_nondegenerate"
    conditions := [] ++ [.ne (.app2 .add (.pow (.var "b") (.int 2))
      (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")))) (.int 0)] }

theorem r1212c66Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (R : Toolkit.RootPower I P) :
    AntiderivHoldsUnderF I P "x" rule66_nondegenerate.conditions rule66_nondegenerate.body
      rule66_nondegenerate.result := by
  intro env hcs t hF
  simp [rule66_nondegenerate, rule66, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hd := hcs
  have hR := hF.1.mono fun v hv => R _ hv
  refine ⟨⟨hR.mono fun v hv => hv.2.1, hR.mono fun v hv =>
    Or.inl ⟨hd, hv.2.2.2 _ ▸ hv.2.2.1⟩⟩, ?_⟩
  have h := (Toolkit.hasDerivAt_over_root K R (f := fun v => a + b * v + c * v ^ 2)
    (r := b * d + -(2 * a * e)) (s := 2 * c * d + -(b * e)) (k := b ^ 2 + -(4 * a * c))
    hF.1.self_of_nhds (hasDerivAt_trinomial a b c t)).const_mul (-2)
  convert h using 1
  · funext v; ring
  generalize (P.pow (a + b * t + c * t ^ 2) (3 * 2⁻¹))⁻¹ = W
  have hk := mul_inv_cancel₀ hd
  generalize (b ^ 2 + -(4 * a * c))⁻¹ = k at hk ⊢
  linear_combination (-((d + e * t) * W)) * hk

theorem rule66_nondegenerate_fractional_real : rule66_nondegenerate.HoldsF .real :=
  r1212c66Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real rootPower_real

theorem rule66_nondegenerate_fractional_complex : rule66_nondegenerate.HoldsF .complex :=
  r1212c66Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex rootPower_complex

/-- `rule60` with the condition `c d^2 - b d e + a e^2 ≠ 0`. -/
def rule60_nondegenerate : CRule :=
  { rule60 with
    id := rule60.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0),
    .gt (.var "p") (.int 0)] ++ [.ne (.app2 .add
      (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
      (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "e"))))
      (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)] }

/-- Lowering the exponent of the quadratic when `m + 2 p + 2 = 0`. -/
theorem r1212c60Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
  (hlt : ¬ I.lt 0 (-1 / 2)) :
    AntiderivRecHoldsF I P "x" rule60_nondegenerate.conditions rule60_nondegenerate.body
      rule60_nondegenerate.result rule60_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule60_nondegenerate, rule60, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hm, h3, h2⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have h1 : m + 1 ≠ 0 := fun h => hlt (by
    rwa [show p = -1 / 2 by linear_combination (hm - h) / 2] at h3)
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  have hD2 := hD.mono fun v hv => K.defined_add_two hv
  have hQm1 := hQ.mono fun v hv => K.defined_add_neg_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((hasDerivAt_pair K (m' := m + 1) (p' := p) (1) (0) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).mul
      (hasDerivAt_line (d * b + -(2 * a * e)) (2 * c * d + -(b * e)) t)).const_mul
        (-(2 * (m + 1) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2))⁻¹)).add
    (hΦ.const_mul (p * (b ^ 2 + -(4 * a * c)) * (2 * (m + 1) *
      (c * d ^ 2 + -(b * d * e) + a * e ^ 2))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_one m hDn, K.pow_add_two m hDn, K.pow_add_neg_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := 2 * (m + 1) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2))
    (mul_ne_zero (mul_ne_zero (two_ne_zero) (h1)) (h2))
  generalize (2 * (m + 1) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_zero, mul_one, zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  obtain rfl : m = -2 * p - 2 := by linear_combination hm
  clear * - hk0 hDi hQi 
  grind

theorem rule60_nondegenerate_fractional_real : rule60_nondegenerate.HoldsF .real :=
  r1212c60Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real (by norm_num [Interp.real])

theorem rule60_nondegenerate_fractional_complex : rule60_nondegenerate.HoldsF .complex :=
  r1212c60Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    (by norm_num [Interp.complex])

/-- `Toolkit.r1212c65` with the conditions `m + 1 ≠ 0` and `c d^2 - b d e + a e^2 ≠ 0`. -/
def rule65_nondegenerate : CRule :=
  { Toolkit.r1212c65 with
    id := Toolkit.r1212c65.id ++ "_nondegenerate"
    conditions := Toolkit.r1212c65.conditions ++ [.ne (.app2 .add (.var "m") (.int 1)) (.int 0), .ne
      (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
      (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "e"))))
      (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)] }

/-- Raising the exponent of the linear factor when `m + 2 p + 3 = 0`. -/
theorem r1212c65Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule65_nondegenerate.conditions rule65_nondegenerate.body
      rule65_nondegenerate.result rule65_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule65_nondegenerate, Toolkit.r1212c65, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hm, h1, h2⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m + 1) (p' := p + 1) (1) (1) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul
      (e * ((m + 1) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2))⁻¹)).add
    (hΦ.const_mul ((2 * c * d + -(b * e)) * (2 * (c * d ^ 2 + -(b * d * e) + a * e ^ 2))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_one m hDn]
  have hk0 := mul_inv_cancel₀ (a := (m + 1) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2))
    (mul_ne_zero (h1) (h2))
  generalize ((m + 1) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ (a := 2 * (c * d ^ 2 + -(b * d * e) + a * e ^ 2))
    (mul_ne_zero (two_ne_zero) (h2))
  generalize (2 * (c * d ^ 2 + -(b * d * e) + a * e ^ 2))⁻¹ = k1 at hk1 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  obtain rfl : m = -2 * p - 3 := by linear_combination hm
  clear * - hk0 hk1 hDi hQi 
  grind

theorem rule65_nondegenerate_fractional_real : rule65_nondegenerate.HoldsF .real :=
  r1212c65Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule65_nondegenerate_fractional_complex : rule65_nondegenerate.HoldsF .complex :=
  r1212c65Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 1.2.1.2 #68: the derivative of the quadratic is split off the linear factor. -/
theorem linearTimesPower_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule68.conditions rule68.body rule68.result
      rule68.integrals := by
  intro env hcs t hF
  simp [rule68, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hp, he, hb, hc, hp0⟩ := hcs
  have hp1 : p + 1 ≠ 0 := fun h => hp (by linear_combination h)
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hQ := K.ne_zero _ _ hF.self_of_nhds
  refine ⟨hF, fun Φ h1 => ⟨⟨⟨hF.mono fun x h => K.defined_add_one h, by tauto⟩, by tauto⟩, ?_⟩⟩
  have hq : HasDerivAt (fun x => a + b * x + c * x ^ 2) (b + c * (2 * t)) t := by
    have h := (((hasDerivAt_id' t).const_mul b).const_add a).add ((hasDerivAt_pow 2 t).const_mul c)
    exact h.congr_deriv (by simp)
  have hd := K.hasDerivAt_comp (f := fun x => a + b * x + c * x ^ 2)
    (K.defined_add_one hF.self_of_nhds) hq
  rw [show p + 1 - 1 = p by ring] at hd
  refine (((hd.const_mul e).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  generalize P.pow (a + b * t + c * t ^ 2) p = W
  field_simp
  ring

theorem rule68_fractional_real : rule68.HoldsF .real :=
  linearTimesPower_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule68_fractional_complex : rule68.HoldsF .complex :=
  linearTimesPower_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule61` where the denominators of the result are not zero. -/
def rule61_nondegenerate : CRule := {rule61 with
  id := rule61.id ++ "_nondegenerate"
  conditions := rule61.conditions ++ [.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.var "a"))
      (.var "c")) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)]}

theorem rule61_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule61_nondegenerate.conditions rule61_nondegenerate.body
        rule61_nondegenerate.result rule61_nondegenerate.integrals := by
  refine L.reduction (derivative% rule61_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule61_nondegenerate, rule61, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨hq1, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : m = (-1) * 2 * (p + 1) := by linear_combination hq1
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := ((-1) * 2 * (p + 1)) + -1 * 1) (r := P.pow (d + e
      * x) ((-1) * 2 * (p + 1)) * (d + e * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := ((-1) * 2 * (p + 1)) + -1
      * 1 + -1) (r := P.pow (d + e * x) ((-1) * 2 * (p + 1)) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c
      * x ^ 2) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := d + e * x) (e := ((-1) * 2 * (p + 1)) + -1 * 2) (r := P.pow (d + e
      * x) ((-1) * 2 * (p + 1)) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn1 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H5 (by linear_combination h)
  have hn2 : p + 1 ≠ 0 := fun h => H2 (by linear_combination -2 * h)
  have hn3 : (p + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show (p + 1) * (b ^ 2 + -1 * 4 * a * c) = (-1) * (4 * a * c - b ^ 2) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  refine ⟨⟨hp5.1, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn4 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn5 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h => hn1 (by linear_combination -h)
  generalize P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize P.pow (d + e * x) ((-1) * 2 * (p + 1)) = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : b ^ 2 + -1 * 4 * a * c = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule61_nondegenerate_fractional_real : rule61_nondegenerate.HoldsF .real :=
    rule61_nondegenerate_reduction Laws.real

theorem rule61_nondegenerate_fractional_complex : rule61_nondegenerate.HoldsF .complex :=
    rule61_nondegenerate_reduction Laws.complex

/-- `rule64` where the denominators of the result are not zero. -/
def rule64_nondegenerate : CRule := {rule64 with
  id := rule64.id ++ "_nondegenerate"
  conditions := rule64.conditions ++ [.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.var "a"))
      (.var "c")) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)]}

theorem rule64_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule64_nondegenerate.conditions rule64_nondegenerate.body
        rule64_nondegenerate.result rule64_nondegenerate.integrals := by
  refine L.reduction (derivative% rule64_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule64_nondegenerate, rule64, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨hq1, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : m = (-1) * 2 * p - 3 := by linear_combination hq1
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := ((-1) * 2 * p - 3) + -1) (r := P.pow (d + e
      * x) ((-1) * 2 * p - 3) * (d + e * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c
      * x ^ 2) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := d + e * x) (e := ((-1) * 2 * p - 3) + -1 * 1) (r := P.pow (d + e
      * x) ((-1) * 2 * p - 3) * (d + e * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H5 (by linear_combination h)
  have hn2 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : (p + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show (p + 1) * (b ^ 2 + -1 * 4 * a * c) = (-1) * (4 * a * c - b ^ 2) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  refine ⟨⟨hp4.1, hp1.1⟩, ⟨⟨⟨H6, hp1.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn4 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn5 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h => hn1 (by linear_combination -h)
  generalize P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize P.pow (d + e * x) ((-1) * 2 * p - 3) = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : b ^ 2 + -1 * 4 * a * c = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule64_nondegenerate_fractional_real : rule64_nondegenerate.HoldsF .real :=
    rule64_nondegenerate_reduction Laws.real .real

theorem rule64_nondegenerate_fractional_complex : rule64_nondegenerate.HoldsF .complex :=
    rule64_nondegenerate_reduction Laws.complex .complex

/-- `rule67` where the denominators of the result are not zero. -/
def rule67_nondegenerate : CRule := {rule67 with
  id := rule67.id ++ "_nondegenerate"
  conditions := rule67.conditions ++ [.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.var "a"))
      (.var "c")) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)]}

theorem rule67_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule67_nondegenerate.conditions rule67_nondegenerate.body
        rule67_nondegenerate.result rule67_nondegenerate.integrals := by
  refine L.reduction (derivative% rule67_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule67_nondegenerate, rule67, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨Ho1, H1, H2, H3, H4, H5⟩ := hc
  have hp1 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 hF rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c
      * x ^ 2) p) 1 0 hF rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H5 (by linear_combination h)
  have hn2 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : (p + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show (p + 1) * (b ^ 2 + -1 * 4 * a * c) = (-1) * (4 * a * c - b ^ 2) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  refine ⟨hp1.1, ⟨⟨hn3, hp1.1⟩, hn3⟩, ?_⟩
  have hn4 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn5 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h => hn1 (by linear_combination -h)
  generalize P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize eD1 : p + 1 = D1 at *
  generalize eD2 : b ^ 2 + -1 * 4 * a * c = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule67_nondegenerate_fractional_real : rule67_nondegenerate.HoldsF .real :=
    rule67_nondegenerate_reduction Laws.real .real

theorem rule67_nondegenerate_fractional_complex : rule67_nondegenerate.HoldsF .complex :=
    rule67_nondegenerate_reduction Laws.complex .complex

end

end OSR.Rubi.S1_2_1_2
