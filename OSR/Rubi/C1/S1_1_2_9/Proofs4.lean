module

public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1.Lemmas
public import OSR.Rubi.C1.S1_1_2_9.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_2_9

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
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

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

/-- 1.1.2.9 #167 fails over `ℝ` at `a = -1`, `b = 4`, `e = 2`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule101_fractional_counterexample_real :
    ¬rule101.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule101 h (by simp [rule101, List.lookup])
    (fun s => if s = "a" then -1 else if s = "b" then 4 else if s = "e" then 2 else 1)
    (by real_defined [rule101])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule101, h0, h0.ne', pow_pos h0 2, Toolkit.real_pow_four v]
      have hn := Toolkit.power_bounds_near_one h1 h2
      real_near hn)
  real_defined [rule101] at hΦ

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
open OSR OSR.Calculus

/-- `rubi1129r155` with the condition `e ≠ 0`. -/
def rule87_nondegenerate : CRule :=
  { rule87 with
    id := rule87.id ++ "_nondegenerate"
    conditions := [.or (.nint (.var "m")) (.ge (.int 0) (.var "m"))] ++ [.ne (.var "e") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.9 #155: splitting into two integrals. -/
theorem rubi1129r155Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule87_nondegenerate.conditions
      rule87_nondegenerate.body
        rule87_nondegenerate.result
      rule87_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule87_nondegenerate, rule87, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (d + e * t) (m + 1) = W1 at *
  generalize P.pow (a + c * t ^ 2) p = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  field_simp
  subst hz1 hz2
  grind

theorem rule87_nondegenerate_fractional_real : rule87_nondegenerate.HoldsF
  .real :=
  rubi1129r155Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule87_nondegenerate_fractional_complex : rule87_nondegenerate.HoldsF
  .complex :=
  rubi1129r155Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1129r164` with the conditions `c ≠ 0`, `g ≠ 0` and `2 m - 1 ≠ 0`. -/
def rule96_nondegenerate : CRule :=
  { rule96 with
    id := rule96.id ++ "_nondegenerate"
    conditions := [.int (.app2 .mul (.int 2) (.var "m")),
    .ge (.var "m") (.int 2)] ++ [.ne (.var "c") (.int 0), .ne
      (.var "g") (.int 0), .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.app2 .mul (.int
      (-1)) (.int 1))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.9 #164: lowering `m` by 3. -/
theorem rubi1129r164Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule96_nondegenerate.conditions
      rule96_nondegenerate.body
        rule96_nondegenerate.result
      rule96_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule96_nondegenerate, rule96, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, -, hn1, hn2, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  obtain ⟨hbda0, hbdb0⟩ :=
    hbd.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-3)) :=
    hba.mono fun x h => K.defined_of_eq (-3) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => d + e * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (chain (f := fun v => f + g * v) (ic.root _ hbb.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (chain (f := fun v => a + c * v ^ 2) (ic.root _ hbc.self_of_nhds (by grind))
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + (-2)) = P.pow (d + e * t) m / (d + e * t) ^ 2 := by
    rw [K.pow_shift hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (d + e * t) (m + (-3)) = P.pow (d + e * t) m / (d + e * t) ^ 3 := by
    rw [K.pow_shift hba0 m (m + (-3)) 3 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 hp1 hp2
  generalize P.pow (d + e * t) (m + (-2)) = W1 at *
  generalize P.pow (d + e * t) (m + (-3)) = W2 at *
  generalize I.root (a + c * t ^ 2) 2 = z1 at *
  generalize I.root (f + g * t) 2 = z2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : 2 * m + -1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rule96_nondegenerate_fractional_real : rule96_nondegenerate.HoldsF
  .real :=
  rubi1129r164Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real

theorem rule96_nondegenerate_fractional_complex : rule96_nondegenerate.HoldsF
  .complex :=
  rubi1129r164Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1129r156` with the conditions `e ≠ 0` and `e f - d g ≠ 0`. -/
def rule88_nondegenerate : CRule :=
  { rule88 with
    id := rule88.id ++ "_nondegenerate"
    conditions := [.rat (.var "p"),
    .nint (.var "p"),
    .gt (.var "p") (.int 0)] ++ [.ne (.var "e") (.int 0), .ne
      (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.int (-1)) (.app2 .mul (.var
      "d") (.var "g")))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.9 #156: splitting into two integrals. -/
theorem rubi1129r156Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule88_nondegenerate.conditions
      rule88_nondegenerate.body
        rule88_nondegenerate.result
      rule88_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule88_nondegenerate, rule88, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, -, ho1, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬d + e * x = 0 ∨ P.powDefined (d + e * x) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬f + g * x = 0 ∨ P.powDefined (f + g * x) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 2) (p + (-1)) = P.pow (a + c * t ^ 2) p / (a + c * t ^ 2) ^ 1 := by
    rw [K.pow_shift hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + c * t ^ 2) (p + (-1)) = W1 at *
  generalize P.pow (a + c * t ^ 2) p = W2 at *
  generalize hz1 : a + c * t ^ 2 = z1 at *
  generalize hz3 : d + e * t = z3 at *
  generalize hz4 : f + g * t = z4 at *
  generalize hw1 : e * f + -(d * g) = w1 at *
  field_simp
  subst hw1 hz1 hz3 hz4
  grind

theorem rule88_nondegenerate_fractional_real : rule88_nondegenerate.HoldsF
  .real :=
  rubi1129r156Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule88_nondegenerate_fractional_complex : rule88_nondegenerate.HoldsF
  .complex :=
  rubi1129r156Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1129r174` with the conditions `e ≠ 0` and `e f - d g ≠ 0`. -/
def rule108_nondegenerate : CRule :=
  { rule108 with
    id := rule108.id ++ "_nondegenerate"
    conditions := [.nint (.var "n"),
    .nint (.var "p"),
    .gt (.var "p") (.int 0),
    .gt (.int (-1)) (.var "n")] ++ [.ne (.var "e") (.int 0), .ne
      (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.int (-1)) (.app2 .mul (.var
      "d") (.var "g")))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.9 #174: splitting into two integrals. -/
theorem rubi1129r174Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule108_nondegenerate.conditions
      rule108_nondegenerate.body
        rule108_nondegenerate.result
      rule108_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule108_nondegenerate, rule108, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨-, -, ho1, hl1, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f + g * x) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 2) (p + (-1)) = P.pow (a + c * t ^ 2) p / (a + c * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f + g * t) (n + 1) = P.pow (f + g * t) n * (f + g * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + c * t ^ 2) (p + (-1)) = W1 at *
  generalize P.pow (f + g * t) (n + 1) = W2 at *
  generalize P.pow (a + c * t ^ 2) p = W3 at *
  generalize P.pow (f + g * t) n = W4 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  generalize hz3 : d + e * t = z3 at *
  generalize hw1 : e * f + -(d * g) = w1 at *
  field_simp
  subst hw1 hz1 hz2 hz3
  grind

theorem rule108_nondegenerate_fractional_real : rule108_nondegenerate.HoldsF
  .real :=
  rubi1129r174Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule108_nondegenerate_fractional_complex : rule108_nondegenerate.HoldsF
  .complex :=
  rubi1129r174Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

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

end OSR.Rubi.S1_1_2_9

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_1_2_9.rule87_fractional_complex : OSR.Rubi.S1_1_2_9.rule87.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_9.rule87_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_9.rule87, OSR.Rubi.S1_1_2_9.rule87_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_9.rule87_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_9.rule87_fractional_real : OSR.Rubi.S1_1_2_9.rule87.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_9.rule87_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_9.rule87, OSR.Rubi.S1_1_2_9.rule87_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_9.rule87_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_2_9.rule96_fractional_complex : OSR.Rubi.S1_1_2_9.rule96.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_9.rule96_nondegenerate) rfl [(.ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_2_9.rule96, OSR.Rubi.S1_1_2_9.rule96_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [OSR.Rubi.S1_1_2_9.rule96])
      have h1 := h (.ge (.var "m") (.int 2)) (by simp [OSR.Rubi.S1_1_2_9.rule96])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_2_9.rule96_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_9.rule96_fractional_real : OSR.Rubi.S1_1_2_9.rule96.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_9.rule96_nondegenerate) rfl [(.ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_2_9.rule96, OSR.Rubi.S1_1_2_9.rule96_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [OSR.Rubi.S1_1_2_9.rule96])
      have h1 := h (.ge (.var "m") (.int 2)) (by simp [OSR.Rubi.S1_1_2_9.rule96])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_2_9.rule96_nondegenerate_fractional_real
