module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1.Lemmas
public import OSR.Rubi.C1.S1_1_1_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.LiteralSubstitution
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.SubstitutionRule
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_1_4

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
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 1.1.1.4 #31 fails over `ℝ` at `c = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule31_fractional_counterexample_real : ¬rule31.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    rule31 h (by simp [rule31, List.lookup])
    (fun s => if s = "c" then 0 else 1)
    (by real_defined [rule31])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule31, h0, h0.ne', pow_pos h0 2])
  real_defined [rule31] at hΦ

/-- 1.1.1.4 #33 fails over `ℝ` at `c = 0`, `m = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule33_fractional_counterexample_real : ¬rule33.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule33 h (by simp [rule33, List.lookup])
    (fun s => if s = "c" then 0 else if s = "m" then -3 else 1)
    (by real_defined [rule33])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule33, h0, h0.ne', pow_pos h0 2])
  real_defined [rule33] at hΦ

/-- 1.1.1.4 #39 fails over `ℝ` at `c = 0`, `m = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule39_fractional_counterexample_real : ¬rule39.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule39 h (by simp [rule39, List.lookup])
    (fun s => if s = "c" then 0 else if s = "m" then -3 else 1)
    (by real_defined [rule39])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule39, h0, h0.ne', pow_pos h0 2])
  real_defined [rule39] at hΦ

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

/-- 1.1.1.4 #32 fails over `ℝ` at , with `1` for every other parameter: the integrand is defined
near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule32_fractional_counterexample_real : ¬rule32.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined rule32 h
    (by simp [rule32, List.lookup])
    (fun s => 1)
    (by real_defined [rule32, Toolkit.real_toInt_halves_ne, Toolkit.halves_are_rational, Toolkit.real_toInt_fractions_ne, Toolkit.real_inverse_hyperbolic_defined, Toolkit.real_hyperbolic_values])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule32, h0, h0.ne', pow_pos h0 2, Toolkit.real_toInt_halves_ne, Toolkit.halves_are_rational, Toolkit.real_toInt_fractions_ne,
        Toolkit.real_inverse_hyperbolic_defined, Toolkit.real_hyperbolic_values])
  real_defined [rule32, substAtF, List.lookup, Toolkit.real_root_one_and_four, Toolkit.real_toInt_halves_ne, Toolkit.halves_are_rational,
    Toolkit.real_toInt_fractions_ne, Toolkit.real_inverse_hyperbolic_defined, Toolkit.real_hyperbolic_values] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.4 #42: rewriting as the same integral. -/
theorem r1114c42_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule42.conditions
      rule42.body rule42.result
      rule42.integrals := by
  intro env hcs t hF
  simp [rule42, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule42_fractional_real : rule42.HoldsF .real :=
  r1114c42_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule42_fractional_complex : rule42.HoldsF .complex :=
  r1114c42_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.1.4 #44: rewriting as the same integral. -/
theorem r1114c44_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule44.conditions
      rule44.body rule44.result
      rule44.integrals := by
  intro env _ t hF
  simp [rule44, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule44_fractional_real : rule44.HoldsF .real :=
  r1114c44_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule44_fractional_complex : rule44.HoldsF .complex :=
  r1114c44_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.1.4 #1: rewriting as the same integral. -/
theorem rubi1114r1_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule1.conditions
      listRule1.body listRule1.result
      listRule1.integrals := by
  intro env hcs t hF
  simp [listRule1, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem listRule1_fractional_real : listRule1.HoldsF .real :=
  rubi1114r1_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule1_fractional_complex : listRule1.HoldsF .complex :=
  rubi1114r1_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 1.1.1.4 c41: `(a + b x)^m (c + d x)^n / (√(e + f x) √(g + h x))` with `m` and `n + 1/2`
integers is `(a + b x)^m (c + d x)^(n+1/2) / (√(c + d x) √(e + f x) √(g + h x))`. -/
theorem rule41_fractional_real : rule41.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule41.conditions
    rule41.body rule41.result
      rule41.integrals
  intro env hcs t hF
  simp [rule41, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "g" = g, env "h" = h, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one, Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨-, k0, hn⟩ := hcs
  rw [Interp.real.toInt?_eq] at hn
  obtain ⟨⟨hA, hU⟩, ⟨hE, hG⟩, hS⟩ := hF
  have hU : ∀ᶠ x in 𝓝 t, 0 < c + d * x :=
    hU.mono fun x h => h.resolve_right fun ⟨_, hk⟩ => S1_1.not_int_of_half hn hk
  have hS : ∀ᶠ x in 𝓝 t, √(e + f * x) ≠ 0 ∧ √(g + h * x) ≠ 0 := hS.mono fun x h => by
    rcases h with h | h | ⟨h, -⟩
    exacts [h, mul_ne_zero_iff.1 h.ne', mul_ne_zero_iff.1 h]
  refine ⟨⟨⟨⟨⟨hU.mono fun x h => h.le, hE⟩, hG⟩, (hU.and hS).mono fun x h =>
    Or.inl ⟨⟨Real.sqrt_ne_zero'.2 h.1, h.2.1⟩, h.2.2⟩⟩, hA, hU.mono fun x h => Or.inl h⟩,
    fun Φ i1 => i1.congr_deriv ?_⟩
  have hu := hU.self_of_nhds
  obtain ⟨he, hg⟩ := hS.self_of_nhds
  rw [Real.rpow_add hu, show (2⁻¹ : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have := Real.sqrt_ne_zero'.2 hu
  field_simp

end

section
open OSR OSR.Calculus

/-- `r1114c33` with the conditions `m + 1 ≠ 0`, `b c - a d ≠ 0`, `b e - a f ≠ 0` and `b g - a h ≠
0`. -/
def rule33_nondegenerate : CRule :=
  { rule33 with
    id := rule33.id ++ "_nondegenerate"
    conditions := [.int (.app2 .mul (.int 2) (.var "m")),
    .ge (.int (-2)) (.var "m")] ++ [.ne (.app2 .add (.var "m") (.int 1))
      (.int 0), .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2
      .mul (.var "a") (.var "d")))) (.int 0), .ne (.app2 .add (.app2 .mul (.var "b") (.var "e"))
      (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "f")))) (.int 0), .ne (.app2 .add
      (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var
      "h")))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.1.4 #33: raising `m` by 1. -/
theorem r1114c33Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule33_nondegenerate.conditions
      rule33_nondegenerate.body
        rule33_nondegenerate.result
      rule33_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule33_nondegenerate, rule33, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hi1, -, hn1, hn2, hn3, hn4⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  obtain ⟨⟨hbea0, hbeb0⟩, hbec0⟩ :=
    hbe.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp' (f := fun v => a + b * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (chain (f := fun v => c + d * v) (ic.root _ hbb.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (chain (f := fun v => e + f * v) (ic.root _ hbc.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (chain (f := fun v => g + h * v) (ic.root _ hbd.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + 1) = P.pow (a + b * t) m * (a + b * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbe hd1 h1 hp1
  generalize P.pow (a + b * t) (m + 1) = W1 at *
  generalize I.root (c + d * t) 2 = z1 at *
  generalize I.root (e + f * t) 2 = z2 at *
  generalize I.root (g + h * t) 2 = z3 at *
  generalize P.pow (a + b * t) m = W2 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hw1 : m + 1 = w1 at *
  generalize hw2 : b * c + -(a * d) = w2 at *
  generalize hw3 : b * e + -(a * f) = w3 at *
  generalize hw4 : b * g + -(a * h) = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz1
  grind

theorem rule33_nondegenerate_fractional_real : rule33_nondegenerate.HoldsF .real :=
  r1114c33Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rule33_nondegenerate_fractional_complex : rule33_nondegenerate.HoldsF .complex
  :=
  r1114c33Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

end

section
open OSR OSR.Calculus

/-- `r1114c27` with the conditions `d ≠ 0`, `f ≠ 0`, `h ≠ 0` and `2 m - 1 ≠ 0`. -/
def rule27_nondegenerate : CRule :=
  { Toolkit.r1114c27 with
    id := Toolkit.r1114c27.id ++ "_nondegenerate"
    conditions := Toolkit.r1114c27.conditions ++ [.ne (.var "d") (.int 0), .ne (.var
      "f") (.int 0), .ne (.var "h") (.int 0), .ne (.app2 .add (.app2 .mul (.int 2) (.var "m"))
      (.app2 .mul (.int (-1)) (.int 1))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.1.4 #27: lowering `m` by 3. -/
theorem r1114c27Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule27_nondegenerate.conditions
      rule27_nondegenerate.body
        rule27_nondegenerate.result
      rule27_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule27_nondegenerate, Toolkit.r1114c27, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hba, ⟨⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hi1, -, hn1, hn2, hn3, hn4⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  obtain ⟨⟨hbea0, hbeb0⟩, hbec0⟩ :=
    hbe.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-3)) :=
    hba.mono fun x h => K.defined_of_eq (-3) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp' (f := fun v => a + b * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (chain (f := fun v => c + d * v) (ic.root _ hbb.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (chain (f := fun v => e + f * v) (ic.root _ hbc.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (chain (f := fun v => g + h * v) (ic.root _ hbd.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + (-2)) = P.pow (a + b * t) m / (a + b * t) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (a + b * t) (m + (-3)) = P.pow (a + b * t) m / (a + b * t) ^ 3 := by
    rw [K.pow_shift hba0 m (m + (-3)) 3 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t) (m + (-2)) = W1 at *
  generalize P.pow (a + b * t) (m + (-3)) = W2 at *
  generalize I.root (c + d * t) 2 = z1 at *
  generalize I.root (e + f * t) 2 = z2 at *
  generalize I.root (g + h * t) 2 = z3 at *
  generalize P.pow (a + b * t) m = W3 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hw1 : 2 * m + -1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rule27_nondegenerate_fractional_real : rule27_nondegenerate.HoldsF .real :=
  r1114c27Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rule27_nondegenerate_fractional_complex : rule27_nondegenerate.HoldsF .complex
  :=
  r1114c27Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

end

section
open OSR OSR.Calculus

/-- `r1114c40` with the condition `b c - a d ≠ 0`. -/
def rule40_nondegenerate : CRule :=
  { Toolkit.r1114c40 with
    id := Toolkit.r1114c40.id ++ "_nondegenerate"
    conditions := Toolkit.r1114c40.conditions ++ [.ne (.app2 .add (.app2 .mul (.var
      "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.4 #40: splitting into two integrals. -/
theorem r1114c40Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule40_nondegenerate.conditions
      rule40_nondegenerate.body
        rule40_nondegenerate.result
      rule40_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule40_nondegenerate, Toolkit.r1114c40, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨ho1, ho2, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 ∨ P.powDefined (a + b * x) (-1) := by
    filter_upwards [hba, hbb, hbc] with x hba hbb hbc
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := hbc.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬c + d * x = 0 ∨ P.powDefined (c + d * x) (-1) := by
    filter_upwards [hba, hbb, hbc] with x hba hbb hbc
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := hbc.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (e + f * t) (p + (-1)) = P.pow (e + f * t) p / (e + f * t) ^ 1 := by
    rw [K.pow_shift hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hbc hd1 h1 h2 hp1
  generalize P.pow (e + f * t) (p + (-1)) = W1 at *
  generalize P.pow (e + f * t) p = W2 at *
  generalize P.pow (g + h * t) q = W3 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz2 : g + h * t = z2 at *
  generalize hz4 : a + b * t = z4 at *
  generalize hz5 : c + d * t = z5 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1 hz2 hz4 hz5
  grind

theorem rule40_nondegenerate_fractional_real : rule40_nondegenerate.HoldsF .real :=
  r1114c40Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule40_nondegenerate_fractional_complex : rule40_nondegenerate.HoldsF .complex
  :=
  r1114c40Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule47_fractional_real : rule47.HoldsF .real :=
  antiderivRecHoldsF_self (by decide)

theorem rule47_fractional_complex : rule47.HoldsF .complex :=
  antiderivRecHoldsF_self (by decide)

theorem rule48_fractional_real : rule48.HoldsF .real :=
  antiderivRecHoldsF_self (by decide)

theorem rule48_fractional_complex : rule48.HoldsF .complex :=
  antiderivRecHoldsF_self (by decide)

theorem rule49_fractional_real : rule49.HoldsF .real :=
  antiderivRecHoldsF_self (by decide)

theorem rule49_fractional_complex : rule49.HoldsF .complex :=
  antiderivRecHoldsF_self (by decide)

theorem rule50_fractional_real : rule50.HoldsF .real :=
  antiderivRecHoldsF_self (by decide)

theorem rule50_fractional_complex : rule50.HoldsF .complex :=
  antiderivRecHoldsF_self (by decide)

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule45_fractional_real : CRule.HoldsF rule45 .real :=
  antiderivSubstHoldsF_linear PowerCalc.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rule45_fractional_complex : CRule.HoldsF rule45 .complex :=
  antiderivSubstHoldsF_linear PowerCalc.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end

end OSR.Rubi.S1_1_1_4

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_1_1_4.rule27_fractional_complex : OSR.Rubi.S1_1_1_4.rule27.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_1_4.rule27_nondegenerate) rfl [(.ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_1_4.rule27, OSR.Rubi.S1_1_1_4.rule27_nondegenerate, OSR.Toolkit.r1114c27]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [OSR.Rubi.S1_1_1_4.rule27])
      have h1 := h (.ge (.var "m") (.int 2)) (by simp [OSR.Rubi.S1_1_1_4.rule27])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_1_4.rule27_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_1_4.rule27_fractional_real : OSR.Rubi.S1_1_1_4.rule27.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_1_4.rule27_nondegenerate) rfl [(.ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_1_4.rule27, OSR.Rubi.S1_1_1_4.rule27_nondegenerate, OSR.Toolkit.r1114c27]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [OSR.Rubi.S1_1_1_4.rule27])
      have h1 := h (.ge (.var "m") (.int 2)) (by simp [OSR.Rubi.S1_1_1_4.rule27])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_1_4.rule27_nondegenerate_fractional_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_1_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule43_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule43.conditions rule43.body rule43.result rule43.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule43, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "p" = p, env "g" = g, env "h" = h, env "q" = q at *
  obtain ⟨⟨k1, rfl⟩, Hg1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨⟨H8, H9⟩, H10⟩, H11⟩ := hF
  have hp1 := L.int_pow (v := g + h * x) (e := (k1 : 𝕜)) (r := (g + h
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hp2 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * (a + b
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz1 : (g + h * x) ^ (k1 - 1) = (g + h * x) ^ k1 * (g + h
      * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H11) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.int_pow (v := g + h * x) (e := (k1 : 𝕜) + -1 * 1) (r := (g + h * x) ^ k1 * (g + h
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨⟨⟨⟨hp2.1, H9⟩, H10⟩, hp3.1⟩, ⟨⟨H8, H9⟩, H10⟩, hp3.1⟩, ⟨H1, H1⟩, ?_⟩
  have hx1 : g + h * x ≠ 0 := (L.pow.ne_zero _ _ H11)
  generalize P.pow (a + b * x) m = X1 at *
  generalize P.pow (c + d * x) n = X2 at *
  generalize P.pow (e + f * x) p = X3 at *
  generalize (g + h * x) ^ k1 = X4 at *
  generalize eD1 : g + h * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rule43_fractional_real : rule43.HoldsF .real := rule43_linear Laws.real

theorem rule43_fractional_complex : rule43.HoldsF .complex := rule43_linear Laws.complex

theorem rule26_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule26.conditions rule26.body rule26.result rule26.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule26, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
      env "g" = g, env "h" = h₀ at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, ⟨⟨H6, H7⟩, H8⟩, H9⟩ := hF
  replace H5 := H5.resolve_left (Laws.not_int 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H5 (by push_cast; ring)
  have hp1 := L.half_pow (v := a + b * x) (e := 3 * 2⁻¹) (r := I.root (a + b * x) 2 * (a + b
      * x)) 1 H5
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn1 : I.root (e + f
      * x) 2 ≠ 0 := fun h => H9 (by linear_combination (I.root (c + d * x) 2 * I.root (g + h₀ * x) 2) * h)
  have hn2 := L.of_root_ne H7 hn1
  have hn3 : -e - f * x ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn4 : I.root (e + f * x) 2 ≠ 0 := fun h => hn3 (by
    linear_combination -I.root (e + f * x) 2 * h + 1 * L.root_sq _ H7)
  have hn5 : I.root (g + h₀
      * x) 2 ≠ 0 := fun h => H9 (by linear_combination (I.root (c + d * x) 2 * I.root (e + f * x) 2) * h)
  have hn6 := L.of_root_ne H8 hn5
  have hn7 : -g - h₀ * x ≠ 0 := fun h => hn6 (by linear_combination -h)
  have hn8 : I.root (g + h₀ * x) 2 ≠ 0 := fun h => hn7 (by
    linear_combination -I.root (g + h₀ * x) 2 * h + 1 * L.root_sq _ H8)
  have hn9 : I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 ≠ 0 := by
    rw [show I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 = I.root (e + f * x) 2 * I.root (g + h₀
        * x) 2 by ring]
    exact mul_ne_zero (hn4) (hn8)
  refine ⟨⟨⟨⟨hr1, H6⟩, ⟨H7, H8⟩, hn9⟩, hr1, ⟨⟨H6, H7⟩, H8⟩, H9⟩, ⟨H2, H2⟩, ?_⟩
  have hx1 : I.root (a + b * x) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H5))
  have hn10 : I.root (c + d
      * x) 2 ≠ 0 := fun h => H9 (by linear_combination (I.root (e + f * x) 2 * I.root (g + h₀ * x) 2) * h)
  have hn11 := L.of_root_ne H6 hn10
  have hn12 : -c - d * x ≠ 0 := fun h => hn11 (by linear_combination -h)
  have hn13 : I.root (c + d * x) 2 ≠ 0 := fun h => hn12 (by
    linear_combination -I.root (c + d * x) 2 * h + 1 * L.root_sq _ H6)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H6
  generalize I.root (a + b * x) 2 = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize I.root (e + f * x) 2 = X3 at *
  generalize I.root (g + h₀ * x) 2 = X4 at *
  obtain rfl : a = -(b * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs2
  field_simp
  ring

theorem rule26_fractional_real : rule26.HoldsF .real := rule26_linear Laws.real

theorem rule26_fractional_complex : rule26.HoldsF .complex := rule26_linear Laws.complex

theorem rule36_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule36.conditions rule36.body rule36.result rule36.integrals := by
  refine L.linear_near [] (by decide) fun env hc x hN => ?_
  simp only [rule36, Away, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hN ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "e" = e, env "f" = f,
      env "g" = g, env "h" = h₀ at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨H5, ⟨H6, H7⟩, H8⟩ := hF
  have hr1 : c + d * x ≠ 0 := L.radicand_linear (a := c) (b := d) (f := fun y => c + d * y)
      (hN.mono fun y hy => by
      obtain ⟨H, ⟨_, _⟩, _⟩ := hy
      exact H) (fun y => by ring) H1
  have hr2 : e + f * x ≠ 0 := L.radicand_linear (a := e) (b := f) (f := fun y => e + f * y)
      (hN.mono fun y hy => by
      obtain ⟨_, ⟨H, _⟩, _⟩ := hy
      exact H) (fun y => by ring) H3
  have hr3 : g + h₀ * x ≠ 0 := L.radicand_linear (a := g) (b := h₀) (f := fun y => g + h₀ * y)
      (hN.mono fun y hy => by
      obtain ⟨_, ⟨_, H⟩, _⟩ := hy
      exact H) (fun y => by ring) H4
  have hn1 : I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 = I.root (c + d
        * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne H5 hr1)) ((L.root_ne H6 hr2))) ((L.root_ne H7 hr3))
  have hn2 : a + b * x ≠ 0 := fun h => H8 (by linear_combination (I.root (e + f * x) 2 * I.root (g + h₀ * x) 2) * h)
  have hn3 : (a + b * x) * I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀
      * x) 2 ≠ 0 := by
    rw [show (a + b * x) * I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀
        * x) 2 = I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 * (a + b
        * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ((L.root_ne H5 hr1)) ((L.root_ne H6 hr2))) ((L.root_ne H7 hr3))) (hn2)
  refine ⟨⟨⟨⟨⟨H5, H6⟩, H7⟩, hn1⟩, ⟨⟨H5, H6⟩, H7⟩, hn3⟩, ⟨H2, H2⟩, ?_⟩
  have hx1 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne H5 hr1)
  have hx2 : I.root (e + f * x) 2 ≠ 0 := (L.root_ne H6 hr2)
  have hx3 : I.root (g + h₀ * x) 2 ≠ 0 := (L.root_ne H7 hr3)
  have hn4 : a + b * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hs1 := L.root_sq _ H5
  generalize I.root (c + d * x) 2 = X1 at *
  generalize I.root (e + f * x) 2 = X2 at *
  generalize I.root (g + h₀ * x) 2 = X3 at *
  obtain rfl : c = -(d * x) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : a + b * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rule36_fractional_real : rule36.HoldsF .real := rule36_linear NearLaws.real

theorem rule36_fractional_complex : rule36.HoldsF .complex := rule36_linear NearLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule34_reduction [CharZero 𝕜] (L : Laws I P) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" rule34.conditions rule34.body rule34.result rule34.integrals := by
  refine L.reduction_near (derivative% rule34) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule34, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero, Smooth] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
      env "g" = g, env "h" = h₀ at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, ⟨H7, H8⟩, H9⟩ := hF
  have hn1 : f ^ 2 - 4 * e * 0 ≠ 0 := by
    rw [show f ^ 2 - 4 * e * 0 = f ^ 2 by ring]
    exact pow_ne_zero _ H3
  have hn2 : e + f * x ≠ 0 := fun h => E.quadratic e f 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2.1.1) hn1
          (by linear_combination 1 * h)
  have hn3 : e + f * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hp1 := L.half_pow (v := e + f * x) (e := 3 * 2⁻¹) (r := I.root (e + f * x) 2 * (e + f
      * x)) 1 (L.root_pow _ _ H7 hn3)
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn4 : b ^ 2 - 4 * a * 0 ≠ 0 := by
    rw [show b ^ 2 - 4 * a * 0 = b ^ 2 by ring]
    exact pow_ne_zero _ H1
  have hn5 : a + b * x ≠ 0 := fun h => E.quadratic a b 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1) hn4
          (by linear_combination 1 * h)
  have hn6 : a + b * x ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : d ^ 2 - 4 * c * 0 ≠ 0 := by
    rw [show d ^ 2 - 4 * c * 0 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  have hn8 : c + d * x ≠ 0 := fun h => E.quadratic c d 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn7
          (by linear_combination 1 * h)
  have hn9 : c + d * x ≠ 0 := fun h => hn8 (by linear_combination h)
  have hn10 : h₀ ^ 2 - 4 * g * 0 ≠ 0 := by
    rw [show h₀ ^ 2 - 4 * g * 0 = h₀ ^ 2 by ring]
    exact pow_ne_zero _ H4
  have hn11 : g + h₀ * x ≠ 0 := fun h => E.quadratic g h₀ 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2.1.2) hn10
          (by linear_combination 1 * h)
  have hn12 : g + h₀ * x ≠ 0 := fun h => hn11 (by linear_combination h)
  have hn13 : I.root (a + b * x) 2 * I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀
      * x) 2 ≠ 0 := by
    rw [show I.root (a + b * x) 2 * I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀
        * x) 2 = I.root (a + b * x) 2 * I.root (c + d * x) 2 * I.root (e + f * x) 2
        * I.root (g + h₀ * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ((L.root_ne H5 hn6)) ((L.root_ne H6 hn9)))
        ((L.root_ne H7 hn3))) ((L.root_ne H8 hn12))
  have hn14 : I.root (a + b * x) 2 * I.root (c + d * x) 2 * I.root (g + h₀ * x) 2 ≠ 0 := by
    rw [show I.root (a + b * x) 2 * I.root (c + d * x) 2 * I.root (g + h₀ * x) 2 = I.root (a + b
        * x) 2 * I.root (c + d * x) 2 * I.root (g + h₀ * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne H5 hn6)) ((L.root_ne H6 hn9))) ((L.root_ne H8 hn12))
  have hn15 : I.root (c + d * x) 2 * (I.root (e + f * x) 2 * (e + f * x)) * I.root (g + h₀
      * x) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * (I.root (e + f * x) 2 * (e + f * x)) * I.root (g + h₀
        * x) 2 = I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 * (e + f
        * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ((L.root_ne H6 hn9)) ((L.root_ne H7 hn3)))
        ((L.root_ne H8 hn12))) (hn2)
  have hn16 : h₀ * I.root (e + f * x) 2 ≠ 0 := by
    rw [show h₀ * I.root (e + f * x) 2 = h₀ * I.root (e + f * x) 2 by ring]
    exact mul_ne_zero (H4) ((L.root_ne H7 hn3))
  refine ⟨⟨⟨⟨⟨⟨H5, H6⟩, H7⟩, H8⟩, hn13⟩, ⟨H7, ⟨⟨H5, H6⟩, H8⟩, hn14⟩, H5, ⟨⟨H6, Or.inr hp1.1⟩, H8⟩,
      hn15⟩, ⟨⟨⟨⟨⟨⟨⟨H5, H6⟩, H8⟩, H7, hn16⟩,
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (H3))) (H4)⟩,
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (H3))) (H4)⟩,
      mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)⟩, ⟨⟨fun _ => hn6, fun _ => hn9⟩,
      fun _ => hn12⟩, fun _ => hn3⟩, ?_⟩
  have hx1 : I.root (a + b * x) 2 ≠ 0 := (L.root_ne H5 hn6)
  have hx2 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne H6 hn9)
  have hx3 : I.root (e + f * x) 2 ≠ 0 := (L.root_ne H7 hn3)
  have hx4 : I.root (g + h₀ * x) 2 ≠ 0 := (L.root_ne H8 hn12)
  have hs1 := L.root_sq _ H7
  have hs2 := L.root_sq _ H5
  have hs3 := L.root_sq _ H6
  have hs4 := L.root_sq _ H8
  generalize I.root (e + f * x) 2 = X1 at *
  generalize I.root (a + b * x) 2 = X2 at *
  generalize I.root (c + d * x) 2 = X3 at *
  generalize I.root (g + h₀ * x) 2 = X4 at *
  obtain rfl : e = -(f * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x) + X2 ^ 2 := by linear_combination -hs2
  obtain rfl : c = -(d * x) + X3 ^ 2 := by linear_combination -hs3
  obtain rfl : g = -(h₀ * x) + X4 ^ 2 := by linear_combination -hs4
  generalize eD1 : (-(b * x) + X2 ^ 2) + b * x = D1 at *
  generalize eD2 : (-(d * x) + X3 ^ 2) + d * x = D2 at *
  generalize eD3 : (-(h₀ * x) + X4 ^ 2) + h₀ * x = D3 at *
  generalize eD4 : (-(f * x) + X1 ^ 2) + f * x = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rule34_fractional_real : rule34.HoldsF .real := rule34_reduction Laws.real .real

theorem rule34_fractional_complex : rule34.HoldsF .complex := rule34_reduction Laws.complex .complex

theorem rule35_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" rule35.conditions rule35.body rule35.result rule35.integrals := by
  refine L.reduction_near (derivative% rule35) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule35, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨⟨k1, hi1⟩, Ho1, H1, H2, H3, H4⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H5, H6⟩, ⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow (a + b
      * x) ((k1 : 𝕜) / 2) * (a + b * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x) (e := (k1 : 𝕜) / 2 + -1 * 1 + -1) (r := P.pow (a + b
      * x) ((k1 : 𝕜) / 2) * ((a + b * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x) (e := (k1 : 𝕜) / 2 + -1 * 2) (r := P.pow (a + b
      * x) ((k1 : 𝕜) / 2) * ((a + b * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : d ^ 2 - 4 * c * 0 ≠ 0 := by
    rw [show d ^ 2 - 4 * c * 0 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  have hn2 : c + d * x ≠ 0 := fun h => E.quadratic c d 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn1
          (by linear_combination 1 * h)
  have hn3 : c + d * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : f ^ 2 - 4 * e * 0 ≠ 0 := by
    rw [show f ^ 2 - 4 * e * 0 = f ^ 2 by ring]
    exact pow_ne_zero _ H3
  have hn5 : e + f * x ≠ 0 := fun h => E.quadratic e f 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2.1.1) hn4
          (by linear_combination 1 * h)
  have hn6 : e + f * x ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : h₀ ^ 2 - 4 * g * 0 ≠ 0 := by
    rw [show h₀ ^ 2 - 4 * g * 0 = h₀ ^ 2 by ring]
    exact pow_ne_zero _ H4
  have hn8 : g + h₀ * x ≠ 0 := fun h => E.quadratic g h₀ 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2.1.2) hn7
          (by linear_combination 1 * h)
  have hn9 : g + h₀ * x ≠ 0 := fun h => hn8 (by linear_combination h)
  have hn10 : I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 = I.root (c + d
        * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne H6 hn3)) ((L.root_ne H7 hn6))) ((L.root_ne H8 hn9))
  have hn11 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 3 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn12 : f * h₀ * (2 * ((k1 : 𝕜) / 2) + 1) ≠ 0 := by
    rw [show f * h₀ * (2 * ((k1 : 𝕜) / 2) + 1) = f * h₀ * ((k1 : 𝕜) + 1) by (field_simp)]
    exact mul_ne_zero (mul_ne_zero (H3) (H4)) (hn11)
  refine ⟨⟨hp3.1, ⟨⟨H6, H7⟩, H8⟩, hn10⟩, ⟨⟨⟨⟨⟨⟨hp1.1, H6⟩, H7⟩, H8⟩, hn12⟩, hn12⟩, ⟨fun _ => hn3,
      fun _ => hn6⟩, fun _ => hn9⟩, ?_⟩
  have hx1 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne H6 hn3)
  have hx2 : I.root (e + f * x) 2 ≠ 0 := (L.root_ne H7 hn6)
  have hx3 : I.root (g + h₀ * x) 2 ≠ 0 := (L.root_ne H8 hn9)
  have hx4 : a + b * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn13 : 2 * ((k1 : 𝕜) / 2) + 1 ≠ 0 := fun h => hn11 (by linear_combination h)
  have hs1 := L.root_sq _ H6
  have hs2 := L.root_sq _ H7
  have hs3 := L.root_sq _ H8
  generalize P.pow (a + b * x) ((k1 : 𝕜) / 2) = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize I.root (e + f * x) 2 = X3 at *
  generalize I.root (g + h₀ * x) 2 = X4 at *
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : e = -(f * x) + X3 ^ 2 := by linear_combination -hs2
  obtain rfl : g = -(h₀ * x) + X4 ^ 2 := by linear_combination -hs3
  generalize eD1 : a + b * x = D1 at *
  generalize eD2 : (-(d * x) + X2 ^ 2) + d * x = D2 at *
  generalize eD3 : (-(f * x) + X3 ^ 2) + f * x = D3 at *
  generalize eD4 : (-(h₀ * x) + X4 ^ 2) + h₀ * x = D4 at *
  generalize eD5 : 2 * ((k1 : 𝕜) / 2) + 1 = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  field_simp
  ring

theorem rule35_fractional_real : rule35.HoldsF .real := rule35_reduction Laws.real .real .real

theorem rule35_fractional_complex : rule35.HoldsF .complex :=
    rule35_reduction Laws.complex .complex .complex

/-- `listRule2` where the denominators of the result are not zero. -/
def listRule2_nondegenerate : CRule := {listRule2 with
  id := listRule2.id ++ "_nondegenerate"
  conditions := listRule2.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "a") (.var "d"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0)]}

theorem listRule2_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule2_nondegenerate.conditions listRule2_nondegenerate.body
        listRule2_nondegenerate.result listRule2_nondegenerate.integrals := by
  refine L.reduction (derivative% listRule2_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule2_nondegenerate, listRule2, List.cons_append, List.nil_append, Conds, CondVal,
    Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨hq1, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : m = -n - 2 := by linear_combination hq1
  obtain ⟨H10, H11⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := (-n - 2) + 1) (r := P.pow (a + b * x) (-n - 2)
      * (a + b * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x) (e := (-n - 2) + 1 + -1) (r := P.pow (a + b
      * x) (-n - 2)) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : n + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination -1 * h)
  have hn2 : a * d - b * c ≠ 0 := fun h => H9 (by linear_combination h)
  have hn3 : b ^ 2 * d * (b * c + -1 * a * d) * ((-n - 2) + 1) ≠ 0 := by
    rw [show b ^ 2 * d * (b * c + -1 * a * d) * ((-n - 2) + 1) = (n + 1) * d * b ^ 2 * (a * d - b
        * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H4)) (pow_ne_zero _ H2)) (hn2)
  refine ⟨⟨hp1.1, H11⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, mul_ne_zero (pow_ne_zero _ (H2)) (H4)⟩, ?_⟩
  have hn4 : b * c + -1 * a * d ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn5 : (-n - 2) + 1 ≠ 0 := fun h => hn1 (by linear_combination -h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x) (-n - 2) = X2 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : (-n - 2) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem listRule2_nondegenerate_fractional_real : listRule2_nondegenerate.HoldsF .real :=
    listRule2_nondegenerate_reduction Laws.real

theorem listRule2_nondegenerate_fractional_complex : listRule2_nondegenerate.HoldsF .complex :=
    listRule2_nondegenerate_reduction Laws.complex

end

end OSR.Rubi.S1_1_1_4
