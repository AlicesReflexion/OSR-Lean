module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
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
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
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

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule84_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule84.conditions rule84.body rule84.result rule84.integrals := by
  refine L.reduction (derivative% rule84) rfl (by decide) fun env hc x hF => ?_
  simp only [rule84, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.int_pow (v := d + e * x) (e := (k2 : 𝕜)) (r := (d + e
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hp3 := L.int_pow (v := g) (e := (k1 : 𝕜)) (r := g ^ k1) k1 (H4)
      (by ring) (rfl)
  have hz1 : (d + e * x) ^ (k1 + k2 - 1) = (d + e * x) ^ k1 * (d + e * x) ^ k2 * (d + e
      * x)⁻¹ := zpow_shift₂ (m := k1) (n := k2) (L.pow.ne_zero _ _ H8) 1 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := d + e * x) (e := (k2 : 𝕜) + (k1 : 𝕜) + -1 * 1) (r := (d + e
      * x) ^ k1 * (d + e * x) ^ k2 * (d + e * x)⁻¹) (k1 + k2 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz1)
  have hp5 := L.shift (v := a + c * x ^ 2) (e := p + 1) (r := P.pow (a + c * x ^ 2) p * (a + c
      * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz2 : e ^ (k1 - 1) = e ^ k1
      * e⁻¹ := zpow_shift (n := k1) H2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp6 := L.int_pow (v := e) (e := (k1 : 𝕜) + -1 * 1) (r := e ^ k1 * e⁻¹) (k1 - 1) (H2)
      (by push_cast; ring) (hz2)
  have hp7 := L.int_pow (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (H2)
      (by ring) (rfl)
  have hz3 : (d + e * x) ^ (k1 + k2 - 2) = (d + e * x) ^ k1 * (d + e * x) ^ k2 * ((d + e
      * x) ^ 2)⁻¹ := zpow_shift₂ (m := k1) (n := k2) (L.pow.ne_zero _ _ H8) 1 1 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.int_pow (v := d + e * x) (e := (k2 : 𝕜) + (k1 : 𝕜) + -1 * 1 + -1) (r := (d + e
      * x) ^ k1 * (d + e * x) ^ k2 * ((d + e * x) ^ 2)⁻¹) (k1 + k2 - 2) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz3)
  have hp9 := L.shift (v := a + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + c
      * x ^ 2) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp10 := L.int_pow (v := d + e * x) (e := (k1 : 𝕜)) (r := (d + e
      * x) ^ k1) k1 ((L.pow.ne_zero _ _ H8))
      (by ring) (rfl)
  have hz4 : (d + e * x) ^ (k1 - 2) = (d + e * x) ^ k1 * ((d + e
      * x) ^ 2)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp11 := L.int_pow (v := d + e * x) (e := (k1 : 𝕜) + -1 * 2) (r := (d + e * x) ^ k1
      * ((d + e * x) ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz4)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2, hp11.2]
  refine ⟨⟨⟨hp1.1, H10⟩, ⟨⟨hp7.1, hp2.1⟩, hp3.1, hp10.1⟩, hp3.1, hp11.1⟩, ⟨⟨⟨⟨hp3.1, hp4.1⟩,
      hp5.1⟩, hp6.1, mul_ne_zero (mul_ne_zero (H6) (mul_ne_zero ((zpow_ne_zero k1 H2)) (inv_ne_zero
          (H2)))) (H1)⟩, hp7.1, mul_ne_zero (mul_ne_zero (H6) ((zpow_ne_zero k1 H2))) (H1)⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow (a + c * x ^ 2) p = X1 at *
  generalize (d + e * x) ^ k2 = X2 at *
  generalize (f + g * x) ^ k1 = X3 at *
  generalize g ^ k1 = X4 at *
  generalize (d + e * x) ^ k1 = X5 at *
  generalize e ^ k1 = X6 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : (k2 : 𝕜) + (k1 : 𝕜) + 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule84_fractional_real : rule84.HoldsF .real := rule84_reduction Laws.real

theorem rule84_fractional_complex : rule84.HoldsF .complex := rule84_reduction Laws.complex

theorem rule89_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" rule89.conditions rule89.body rule89.result rule89.integrals := by
  refine L.reduction_near (derivative% rule89) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule89, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a,
      env "c" = c at *
  obtain ⟨⟨k1, hi1⟩, Ho1, H1, H2, H3, H4⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (d + e
      * x) ((k1 : 𝕜) / 2) * (d + e * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (d + e
      * x) ((k1 : 𝕜) / 2)) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : 0 ^ 2 - 4 * a * c ≠ 0 := by
    rw [show 0 ^ 2 - 4 * a * c = (-4) * a * c by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)
  have hn2 : a + c * x ^ 2 ≠ 0 := fun h => E.quadratic a 0 c x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2) hn1
          (by linear_combination 1 * h)
  have hn3 : a + c * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : g ^ 2 - 4 * f * 0 ≠ 0 := by
    rw [show g ^ 2 - 4 * f * 0 = g ^ 2 by ring]
    exact pow_ne_zero _ H2
  have hn5 : f + g * x ≠ 0 := fun h => E.quadratic f g 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn4
          (by linear_combination 1 * h)
  have hn6 : f + g * x ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 = I.root (a + c * x ^ 2) 2
        * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne H7 hn3)) ((L.root_ne H6 hn6))
  have hn8 : (k1 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn9 : e * ((k1 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show e * ((k1 : 𝕜) / 2 + 1) = (1 / 2) * e * ((k1 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (hn8)
  have hn10 : 2 * e * ((k1 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show 2 * e * ((k1 : 𝕜) / 2 + 1) = e * ((k1 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (H1) (hn8)
  refine ⟨⟨hp1.1, ⟨H6, H7⟩, hn7⟩, ⟨⟨⟨⟨⟨hp1.1, H6⟩, H7⟩, hn9⟩, hn10⟩, fun _ => hn6, fun _ => hn3⟩,
      ?_⟩
  have hx1 : I.root (a + c * x ^ 2) 2 ≠ 0 := (L.root_ne H7 hn3)
  have hx2 : I.root (f + g * x) 2 ≠ 0 := (L.root_ne H6 hn6)
  have hn11 : (k1 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + 1 = (1 / 2) * ((k1 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (by norm_num) (hn8)
  have hs1 := L.root_sq _ H6
  have hs2 := L.root_sq _ H7
  generalize P.pow (d + e * x) ((k1 : 𝕜) / 2) = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + c * x ^ 2) 2 = X3 at *
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(c * x ^ 2) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(g * x) + X2 ^ 2) + g * x = D1 at *
  generalize eD2 : (-(c * x ^ 2) + X3 ^ 2) + c * x ^ 2 = D2 at *
  generalize eD3 : (k1 : 𝕜) / 2 + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule89_fractional_real : rule89.HoldsF .real := rule89_reduction Laws.real .real .real

theorem rule89_fractional_complex : rule89.HoldsF .complex :=
    rule89_reduction Laws.complex .complex .complex

theorem rule91_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" rule91.conditions rule91.body rule91.result rule91.integrals := by
  refine L.reduction_near (derivative% rule91) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule91, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "f" = f,
      env "g" = g at *
  obtain ⟨⟨k1, hi1⟩, Hg1, H1, H2, H3, H4⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H5, H6⟩, H7, H8⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow (d + e
      * x) ((k1 : 𝕜) / 2) * (d + e * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow (d + e
      * x) ((k1 : 𝕜) / 2) * (d + e * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hn1 : 0 ^ 2 - 4 * a * c ≠ 0 := by
    rw [show 0 ^ 2 - 4 * a * c = (-4) * a * c by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H3)
  have hn2 : a + c * x ^ 2 ≠ 0 := fun h => E.quadratic a 0 c x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn1
          (by linear_combination 1 * h)
  have hn3 : a + c * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 = I.root (a + c * x ^ 2) 2
        * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne H6 hn3)) (H8)
  have hn5 : (k1 : 𝕜) + 3 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 3 (by decide) Hg1 Hg1
      (by push_cast; linear_combination h)
  have hn6 : g * (2 * ((k1 : 𝕜) / 2) + 3) ≠ 0 := by
    rw [show g * (2 * ((k1 : 𝕜) / 2) + 3) = g * ((k1 : 𝕜) + 3) by (field_simp)]
    exact mul_ne_zero (H4) (hn5)
  have hn7 := L.of_root_ne H7 H8
  have hn8 : f + g * x ≠ 0 := fun h => hn7 (by linear_combination h)
  refine ⟨⟨hp2.1, ⟨H7, H6⟩, hn4⟩, ⟨⟨⟨⟨⟨H5, H7⟩, H6⟩, hn6⟩, hn6⟩, fun _ => hn8, fun _ => hn3⟩, ?_⟩
  have hx1 : I.root (a + c * x ^ 2) 2 ≠ 0 := (L.root_ne H6 hn3)
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn9 : 2 * ((k1 : 𝕜) / 2) + 3 ≠ 0 := fun h => hn5 (by linear_combination h)
  have hs1 := L.root_sq _ H6
  have hs2 := L.root_sq _ H7
  generalize P.pow (d + e * x) ((k1 : 𝕜) / 2) = X1 at *
  generalize I.root (a + c * x ^ 2) 2 = X2 at *
  generalize I.root (f + g * x) 2 = X3 at *
  obtain rfl : a = -(c * x ^ 2) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : f = -(g * x) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : (-(g * x) + X3 ^ 2) + g * x = D2 at *
  generalize eD3 : (-(c * x ^ 2) + X2 ^ 2) + c * x ^ 2 = D3 at *
  generalize eD4 : 2 * ((k1 : 𝕜) / 2) + 3 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rule91_fractional_real : rule91.HoldsF .real := rule91_reduction Laws.real .real .real

theorem rule91_fractional_complex : rule91.HoldsF .complex :=
    rule91_reduction Laws.complex .complex .complex

/-- `rule93` where the denominators of the result are not zero. -/
def rule93_nondegenerate : CRule := {rule93 with
  id := rule93.id ++ "_nondegenerate"
  conditions := rule93.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "d") (.var "g"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f"))) (.int 0)]}

theorem rule93_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I)
    (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" rule93_nondegenerate.conditions rule93_nondegenerate.body
        rule93_nondegenerate.result rule93_nondegenerate.integrals := by
  refine L.reduction_near (derivative% rule93_nondegenerate) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rule93_nondegenerate, rule93, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "f" = f,
      env "g" = g at *
  obtain ⟨⟨k1, hi1⟩, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (d + e
      * x) ((k1 : 𝕜) / 2) * (d + e * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (d + e
      * x) ((k1 : 𝕜) / 2)) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : 0 ^ 2 - 4 * a * c ≠ 0 := by
    rw [show 0 ^ 2 - 4 * a * c = (-4) * a * c by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H3)
  have hn2 : a + c * x ^ 2 ≠ 0 := fun h => E.quadratic a 0 c x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn1
          (by linear_combination 1 * h)
  have hn3 : a + c * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 = I.root (a + c * x ^ 2) 2
        * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne H7 hn3)) (H9)
  have hn5 : (k1 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn6 : d * g - e * f ≠ 0 := fun h => H5 (by linear_combination h)
  have hn7 : ((k1 : 𝕜) / 2 + 1) * (e * f + -1 * d * g) ≠ 0 := by
    rw [show ((k1 : 𝕜) / 2 + 1) * (e * f + -1 * d * g) = (-1 / 2) * ((k1 : 𝕜) + 2) * (d * g - e
        * f) by (field_simp; ring)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hn8 : 2 * ((k1 : 𝕜) / 2 + 1) * (e * f + -1 * d * g) ≠ 0 := by
    rw [show 2 * ((k1 : 𝕜) / 2 + 1) * (e * f + -1 * d * g) = (-1) * ((k1 : 𝕜) + 2) * (d * g - e
        * f) by (field_simp; ring)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hn9 := L.of_root_ne H8 H9
  have hn10 : f + g * x ≠ 0 := fun h => hn9 (by linear_combination h)
  refine ⟨⟨hp1.1, ⟨H8, H7⟩, hn4⟩, ⟨⟨⟨⟨⟨hp1.1, H8⟩, H7⟩, hn7⟩, hn8⟩, fun _ => hn10, fun _ => hn3⟩,
      ?_⟩
  have hx1 : I.root (a + c * x ^ 2) 2 ≠ 0 := (L.root_ne H7 hn3)
  have hn11 : (k1 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + 1 = (1 / 2) * ((k1 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (by norm_num) (hn5)
  have hn12 : e * f + -1 * d * g ≠ 0 := fun h => hn6 (by linear_combination -h)
  have hs1 := L.root_sq _ H7
  have hs2 := L.root_sq _ H8
  generalize P.pow (d + e * x) ((k1 : 𝕜) / 2) = X1 at *
  generalize I.root (a + c * x ^ 2) 2 = X2 at *
  generalize I.root (f + g * x) 2 = X3 at *
  obtain rfl : a = -(c * x ^ 2) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : f = -(g * x) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(g * x) + X3 ^ 2) + g * x = D1 at *
  generalize eD2 : (-(c * x ^ 2) + X2 ^ 2) + c * x ^ 2 = D2 at *
  generalize eD3 : (k1 : 𝕜) / 2 + 1 = D3 at *
  generalize eD4 : e * (-(g * x) + X3 ^ 2) + -1 * d * g = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rule93_nondegenerate_fractional_real : rule93_nondegenerate.HoldsF .real :=
    rule93_nondegenerate_reduction Laws.real .real .real

theorem rule93_nondegenerate_fractional_complex : rule93_nondegenerate.HoldsF .complex :=
    rule93_nondegenerate_reduction Laws.complex .complex .complex

/-- `rule104` where the denominators of the result are not zero. -/
def rule104_nondegenerate : CRule := {rule104 with
  id := rule104.id ++ "_nondegenerate"
  conditions := rule104.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "d") (.var "g"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "f"))) (.int 0), .ne (.app2 .add
      (.app2 .mul (.pow (.var "e") (.int 2)) (.var "a")) (.app2 .mul (.pow (.var "d") (.int 2))
      (.var "c"))) (.int 0)]}

theorem rule104_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule104_nondegenerate.conditions rule104_nondegenerate.body
        rule104_nondegenerate.result rule104_nondegenerate.integrals := by
  refine L.reduction (derivative% rule104_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule104_nondegenerate, rule104, List.cons_append, List.nil_append, Conds, CondVal,
    Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a,
      env "c" = c at *
  obtain ⟨⟨k1, hi1⟩, Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (d + e
      * x) ((k1 : 𝕜) / 2) * (d + e * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (d + e
      * x) ((k1 : 𝕜) / 2)) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : d * g - e * f ≠ 0 := fun h => H5 (by linear_combination h)
  have hn2 : (k1 : 𝕜) + 2 ≠ 0 := fun h0 => Ho1.elim (fun Ho1' => O.combination _ _ _ _ 2 0 2
      (by decide) Ho1' Ho1' (by push_cast; linear_combination (-1) * h0)) (fun Ho1' =>
      (by norm_num : (-2 : 𝕜) ≠ 0) (by linear_combination h0 - (-2) * Ho1'))
  have hn3 : a * e ^ 2 + c * d ^ 2 ≠ 0 := fun h => H6 (by linear_combination h)
  have hn4 : ((k1 : 𝕜) / 2 + 1) * (e * f + -1 * d * g) * (c * d ^ 2 + a * e ^ 2) ≠ 0 := by
    rw [show ((k1 : 𝕜) / 2 + 1) * (e * f + -1 * d * g) * (c * d ^ 2 + a * e ^ 2) = (-1 / 2) * (d
        * g - e * f) * ((k1 : 𝕜) + 2) * (a * e ^ 2 + c * d ^ 2) by (field_simp; ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (hn3)
  have hn5 : 2 * ((k1 : 𝕜) / 2 + 1) * (e * f + -1 * d * g) * (c * d ^ 2 + a * e ^ 2) ≠ 0 := by
    rw [show 2 * ((k1 : 𝕜) / 2 + 1) * (e * f + -1 * d * g) * (c * d ^ 2 + a * e ^ 2) = (-1) * (d
        * g - e * f) * ((k1 : 𝕜) + 2) * (a * e ^ 2 + c * d ^ 2) by (field_simp; ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (hn3)
  have hn6 : I.root (f + g
      * x) 2 ≠ 0 := fun h => H10 (by linear_combination I.root (a + c * x ^ 2) 2 * h)
  have hn7 := L.of_root_ne H8 hn6
  have hn8 : f + g * x ≠ 0 := fun h => hn7 (by linear_combination h)
  have hn9 : I.root (a + c
      * x ^ 2) 2 ≠ 0 := fun h => H10 (by linear_combination I.root (f + g * x) 2 * h)
  have hn10 := L.of_root_ne H9 hn9
  have hn11 : a + c * x ^ 2 ≠ 0 := fun h => hn10 (by linear_combination h)
  refine ⟨⟨hp1.1, ⟨H8, H9⟩, H10⟩, ⟨⟨⟨⟨⟨hp1.1, H8⟩, H9⟩, hn4⟩, hn5⟩, fun _ => hn8, fun _ => hn11⟩,
      ?_⟩
  have hn12 : (k1 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + 1 = (1 / 2) * ((k1 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (by norm_num) (hn2)
  have hn13 : e * f + -1 * d * g ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hn14 : c * d ^ 2 + a * e ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hs1 := L.root_sq _ H8
  have hs2 := L.root_sq _ H9
  generalize P.pow (d + e * x) ((k1 : 𝕜) / 2) = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + c * x ^ 2) 2 = X3 at *
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(c * x ^ 2) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(g * x) + X2 ^ 2) + g * x = D1 at *
  generalize eD2 : (-(c * x ^ 2) + X3 ^ 2) + c * x ^ 2 = D2 at *
  generalize eD3 : (k1 : 𝕜) / 2 + 1 = D3 at *
  generalize eD4 : e * (-(g * x) + X2 ^ 2) + -1 * d * g = D4 at *
  generalize eD5 : c * d ^ 2 + (-(c * x ^ 2) + X3 ^ 2) * e ^ 2 = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  field_simp
  ring

theorem rule104_nondegenerate_fractional_real : rule104_nondegenerate.HoldsF .real :=
    rule104_nondegenerate_reduction Laws.real .real

theorem rule104_nondegenerate_fractional_complex : rule104_nondegenerate.HoldsF .complex :=
    rule104_nondegenerate_reduction Laws.complex .complex

theorem rule105_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" rule105.conditions rule105.body rule105.result rule105.integrals :=
        by
  refine L.reduction_near (derivative% rule105) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule105, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a,
      env "c" = c at *
  obtain ⟨⟨k1, hi1⟩, Ho1, H1, H2, H3, H4⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H5, H6⟩, H7, H8⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow (d + e
      * x) ((k1 : 𝕜) / 2) * (d + e * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := (k1 : 𝕜) / 2 + -1 * 1 + -1) (r := P.pow (d + e
      * x) ((k1 : 𝕜) / 2) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := (k1 : 𝕜) / 2 + -1 * 2) (r := P.pow (d + e
      * x) ((k1 : 𝕜) / 2) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : g ^ 2 - 4 * f * 0 ≠ 0 := by
    rw [show g ^ 2 - 4 * f * 0 = g ^ 2 by ring]
    exact pow_ne_zero _ H2
  have hn2 : f + g * x ≠ 0 := fun h => E.quadratic f g 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn1
          (by linear_combination 1 * h)
  have hn3 : f + g * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 = I.root (a + c * x ^ 2) 2
        * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero (H8) ((L.root_ne H6 hn3))
  have hn5 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 3 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn6 : c * (2 * ((k1 : 𝕜) / 2) + 1) ≠ 0 := by
    rw [show c * (2 * ((k1 : 𝕜) / 2) + 1) = c * ((k1 : 𝕜) + 1) by (field_simp)]
    exact mul_ne_zero (H4) (hn5)
  have hn7 := L.of_root_ne H7 H8
  have hn8 : a + c * x ^ 2 ≠ 0 := fun h => hn7 (by linear_combination h)
  refine ⟨⟨hp3.1, ⟨H6, H7⟩, hn4⟩, ⟨⟨⟨⟨⟨hp1.1, H6⟩, H7⟩, hn6⟩, hn6⟩, fun _ => hn3, fun _ => hn8⟩, ?_⟩
  have hx1 : I.root (f + g * x) 2 ≠ 0 := (L.root_ne H6 hn3)
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn9 : 2 * ((k1 : 𝕜) / 2) + 1 ≠ 0 := fun h => hn5 (by linear_combination h)
  have hs1 := L.root_sq _ H6
  have hs2 := L.root_sq _ H7
  generalize P.pow (d + e * x) ((k1 : 𝕜) / 2) = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + c * x ^ 2) 2 = X3 at *
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(c * x ^ 2) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : (-(g * x) + X2 ^ 2) + g * x = D2 at *
  generalize eD3 : (-(c * x ^ 2) + X3 ^ 2) + c * x ^ 2 = D3 at *
  generalize eD4 : 2 * ((k1 : 𝕜) / 2) + 1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rule105_fractional_real : rule105.HoldsF .real := rule105_reduction Laws.real .real .real

theorem rule105_fractional_complex : rule105.HoldsF .complex :=
    rule105_reduction Laws.complex .complex .complex

/-- `rule107` where the denominators of the result are not zero. -/
def rule107_nondegenerate : CRule := {rule107 with
  id := rule107.id ++ "_nondegenerate"
  conditions := rule107.conditions ++ [.ne (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2))
      (.var "a")) (.app2 .mul (.pow (.var "d") (.int 2)) (.var "c"))) (.int 0)]}

theorem rule107_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I)
    (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" rule107_nondegenerate.conditions rule107_nondegenerate.body
        rule107_nondegenerate.result rule107_nondegenerate.integrals := by
  refine L.reduction_near (derivative% rule107_nondegenerate) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rule107_nondegenerate, rule107, List.cons_append, List.nil_append, Conds, CondVal,
    Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a,
      env "c" = c at *
  obtain ⟨⟨k1, hi1⟩, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (d + e
      * x) ((k1 : 𝕜) / 2) * (d + e * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (d + e
      * x) ((k1 : 𝕜) / 2)) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : g ^ 2 - 4 * f * 0 ≠ 0 := by
    rw [show g ^ 2 - 4 * f * 0 = g ^ 2 by ring]
    exact pow_ne_zero _ H2
  have hn2 : f + g * x ≠ 0 := fun h => E.quadratic f g 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn1
          (by linear_combination 1 * h)
  have hn3 : f + g * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 = I.root (a + c * x ^ 2) 2
        * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero (H9) ((L.root_ne H7 hn3))
  have hn5 : (k1 : 𝕜) + 2 ≠ 0 := fun h0 => Ho1.elim (fun Ho1' => O.combination _ _ _ _ 2 0 2
      (by decide) Ho1' Ho1' (by push_cast; linear_combination (-1) * h0)) (fun Ho1' =>
      (by norm_num : (-2 : 𝕜) ≠ 0) (by linear_combination h0 - (-2) * Ho1'))
  have hn6 : a * e ^ 2 + c * d ^ 2 ≠ 0 := fun h => H5 (by linear_combination h)
  have hn7 : ((k1 : 𝕜) / 2 + 1) * (c * d ^ 2 + a * e ^ 2) ≠ 0 := by
    rw [show ((k1 : 𝕜) / 2 + 1) * (c * d ^ 2 + a * e ^ 2) = (1 / 2) * ((k1 : 𝕜) + 2) * (a
        * e ^ 2 + c * d ^ 2) by (field_simp; ring)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hn8 : 2 * ((k1 : 𝕜) / 2 + 1) * (c * d ^ 2 + a * e ^ 2) ≠ 0 := by
    rw [show 2 * ((k1 : 𝕜) / 2 + 1) * (c * d ^ 2 + a * e ^ 2) = ((k1 : 𝕜) + 2) * (a * e ^ 2 + c
        * d ^ 2) by (field_simp; ring)]
    exact mul_ne_zero (hn5) (hn6)
  have hn9 := L.of_root_ne H8 H9
  have hn10 : a + c * x ^ 2 ≠ 0 := fun h => hn9 (by linear_combination h)
  refine ⟨⟨hp1.1, ⟨H7, H8⟩, hn4⟩, ⟨⟨⟨⟨⟨hp1.1, H7⟩, H8⟩, hn7⟩, hn8⟩, fun _ => hn3, fun _ => hn10⟩,
      ?_⟩
  have hx1 : I.root (f + g * x) 2 ≠ 0 := (L.root_ne H7 hn3)
  have hn11 : (k1 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + 1 = (1 / 2) * ((k1 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (by norm_num) (hn5)
  have hn12 : c * d ^ 2 + a * e ^ 2 ≠ 0 := fun h => hn6 (by linear_combination h)
  have hs1 := L.root_sq _ H7
  have hs2 := L.root_sq _ H8
  generalize P.pow (d + e * x) ((k1 : 𝕜) / 2) = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + c * x ^ 2) 2 = X3 at *
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(c * x ^ 2) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(g * x) + X2 ^ 2) + g * x = D1 at *
  generalize eD2 : (-(c * x ^ 2) + X3 ^ 2) + c * x ^ 2 = D2 at *
  generalize eD3 : (k1 : 𝕜) / 2 + 1 = D3 at *
  generalize eD4 : c * d ^ 2 + (-(c * x ^ 2) + X3 ^ 2) * e ^ 2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rule107_nondegenerate_fractional_real : rule107_nondegenerate.HoldsF .real :=
    rule107_nondegenerate_reduction Laws.real .real .real

theorem rule107_nondegenerate_fractional_complex : rule107_nondegenerate.HoldsF .complex :=
    rule107_nondegenerate_reduction Laws.complex .complex .complex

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

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_2_9

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule85_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule85.conditions rule85.body rule85.result rule85.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule85, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hq1, Hg1, Hg2, H1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hs_1 : -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = (-(c * d ^ 2) / e ^ 2 * d⁻¹ + c * e⁻¹ * x)
      * (d + e * x) := by field_simp; ring
  have hc_1 : (∃ k : ℤ, p = k) ∨ (I.lt 0 (-(c * d) / e ^ 2) ∧ I.lt 0 d) := by
    refine Or.inr ⟨?_, ?_⟩
    · rw [show -(c * d) / e ^ 2 = (-(c * d ^ 2) / e ^ 2) * d⁻¹ by (field_simp)]
      exact (L.lt_mul _ _ Hg1 (L.lt_inv _ Hg2))
    · exact Hg2
  have hj1 := L.conj (-(c * d ^ 2) / e ^ 2 * d⁻¹ + c * e⁻¹ * x) (d + e * x) (-(c
      * d) / e ^ 2) d p hc_1 (by field_simp; ring)
  have hj1d := hj1.1.1 (by rw [← hs_1]; exact H9)
  have hp1 : P.powDefined (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p ∧ P.pow (-(c * d ^ 2) / e ^ 2 + c
      * x ^ 2) p = P.pow (-(c * d ^ 2) / e ^ 2 * d⁻¹ + c * e⁻¹ * x) p * P.pow (d + e * x) p :=
      ⟨H9, by rw [hs_1, hj1.2 (by rw [← hs_1]; exact H9)]⟩
  have hp2 := L.shift₂ (v := d + e * x) (e := m + p) (r := P.pow (d + e * x) m * P.pow (d + e
      * x) p) 1 1 0 H7 hj1d.2
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨hp2.1, H8⟩, ⟨(L.root_of_pos _ Hg2).2, H1⟩, hj1d.1⟩, ?_⟩
  ring

theorem rule85_fractional_real : rule85.HoldsF .real := rule85_linear NearLaws.real

theorem rule85_fractional_complex : rule85.HoldsF .complex := rule85_linear NearLaws.complex

theorem rule92_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule92.conditions rule92.body rule92.result rule92.integrals := by
  refine L.linear_near [] (by decide) fun env hc x hN => ?_
  simp only [rule92, Away, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨H5, H6, H7⟩ := hF
  have hr1 : a + c * x ^ 2 ≠ 0 := L.radicand_pow (a := a) (b := c) 1 (f := fun y => a + c * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨H, _, _⟩ := hy
      exact H) (fun y => by ring) H1 H2
  have hr2 : f + g * x ≠ 0 := L.radicand_linear (a := f) (b := g) (f := fun y => f + g * y)
      (hN.mono fun y hy => by
      obtain ⟨_, H, _⟩ := hy
      exact H) (fun y => by ring) H4
  have hn1 : d + e * x ≠ 0 := fun h => H7 (by linear_combination I.root (f + g * x) 2 * h)
  have hn2 : (d + e * x) * I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 ≠ 0 := by
    rw [show (d + e * x) * I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 = I.root (a + c
        * x ^ 2) 2 * I.root (f + g * x) 2 * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne H5 hr1)) ((L.root_ne H6 hr2))) (hn1)
  have hn3 : I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 = I.root (a + c * x ^ 2) 2
        * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne H5 hr1)) ((L.root_ne H6 hr2))
  refine ⟨⟨⟨⟨H6, H5⟩, hn2⟩, ⟨H6, H5⟩, hn3⟩, ⟨pow_ne_zero _ (H3), pow_ne_zero _ (H3)⟩, ?_⟩
  have hx1 : I.root (a + c * x ^ 2) 2 ≠ 0 := (L.root_ne H5 hr1)
  have hx2 : I.root (f + g * x) 2 ≠ 0 := (L.root_ne H6 hr2)
  have hn4 : d + e * x ≠ 0 := fun h => hn1 (by linear_combination h)
  have hs1 := L.root_sq _ H5
  generalize I.root (a + c * x ^ 2) 2 = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  obtain rfl : a = -(c * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rule92_fractional_real : rule92.HoldsF .real := rule92_linear NearLaws.real

theorem rule92_fractional_complex : rule92.HoldsF .complex := rule92_linear NearLaws.complex

theorem rule95_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule95.conditions rule95.body rule95.result rule95.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule95, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, ⟨H6, H7⟩, H8⟩ := hF
  replace H5 := H5.resolve_left (Laws.not_int 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H5 (by push_cast; ring)
  have hp1 := L.half_pow (v := d + e * x) (e := 3 * 2⁻¹) (r := I.root (d + e * x) 2 * (d + e
      * x)) 1 H5
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn1 : I.root (a + c
      * x ^ 2) 2 ≠ 0 := fun h => H8 (by linear_combination I.root (f + g * x) 2 * h)
  have hn2 := L.of_root_ne H7 hn1
  have hn3 : -a - c * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn4 : I.root (a + c * x ^ 2) 2 ≠ 0 := fun h => hn3 (by
    linear_combination -I.root (a + c * x ^ 2) 2 * h + 1 * L.root_sq _ H7)
  refine ⟨⟨⟨⟨hr1, H6⟩, H7, hn4⟩, hr1, ⟨H6, H7⟩, H8⟩, ⟨H2, H2⟩, ?_⟩
  have hx1 : I.root (d + e * x) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H5))
  have hn6 : I.root (f + g
      * x) 2 ≠ 0 := fun h => H8 (by linear_combination I.root (a + c * x ^ 2) 2 * h)
  have hn7 := L.of_root_ne H6 hn6
  have hn8 : -f - g * x ≠ 0 := fun h => hn7 (by linear_combination -h)
  have hn9 : I.root (f + g * x) 2 ≠ 0 := fun h => hn8 (by
    linear_combination -I.root (f + g * x) 2 * h + 1 * L.root_sq _ H6)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H6
  generalize I.root (d + e * x) 2 = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + c * x ^ 2) 2 = X3 at *
  obtain rfl : d = -(e * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs2
  field_simp
  ring

theorem rule95_fractional_real : rule95.HoldsF .real := rule95_linear Laws.real

theorem rule95_fractional_complex : rule95.HoldsF .complex := rule95_linear Laws.complex

theorem rule100_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule100.conditions rule100.body rule100.result rule100.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule100, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨⟨ha0, hb⟩, ha, -⟩ := hc
  obtain ⟨⟨h1, h2⟩, h0⟩ := hF
  have h3 : I.lt 0 (-1 * b * a⁻¹) := by
    rw [show -1 * b * a⁻¹ = -(b * a⁻¹) by ring]
    exact L.lt_neg _ hb
  have h4 := (L.root_of_pos _ h3).1
  have h5 := L.root_sq _ h4
  generalize I.root (-1 * b * a⁻¹) 2 = r at *
  have h6 : a + b * x ^ 2 = a * ((1 + -1 * r * x) * (1 + r * x)) := by
    have h7 : a * r ^ 2 = -b := by rw [h5]; field_simp
    linear_combination x ^ 2 * h7
  rw [h6] at h2 h0 ⊢
  obtain ⟨h9, h10⟩ := L.root_scale _ _ ha h2
  have h11 : I.lt 0 (1 : 𝕜) := by simpa using L.lt_nat 1 one_ne_zero
  have h12 := L.root_conj (1 + -1 * r * x) (1 + r * x) 1 1 h11 h11 (by ring)
  obtain ⟨h13, h14⟩ := h12.1.1 h9
  have h15 := L.root_of_pos a ha
  have h16 := L.root_ne h15.1 h15.2
  rw [h10, h12.2 h9] at h0 ⊢
  have h17 : (e + f * x) * I.root (c + d * x) 2 * I.root (1 + -1 * r * x) 2 * I.root (1 + r
      * x) 2 ≠ 0 :=
    fun h => h0 (by linear_combination I.root a 2 * h)
  exact ⟨⟨⟨⟨h1, ⟨ha0, h4⟩, h13⟩, ⟨ha0, h4⟩, h14⟩, h17⟩, ⟨h15.1, h16⟩, by
    rw [one_mul, one_mul, one_mul, ← mul_inv]; exact congrArg _ (by ring)⟩

theorem rule100_fractional_real : rule100.HoldsF .real := rule100_linear NearLaws.real

theorem rule100_fractional_complex : rule100.HoldsF .complex := rule100_linear NearLaws.complex

/-- RUBI 1.1.2.9 #169, with d e - c f ≠ 0. -/
def rule103_nondegenerate : CRule where
  id := "integration.rubi_1_1_2_9_r169_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:169"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.pow (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["c", "d", "e", "f", "a", "b"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0)]
  priority := 200916
  description := "RUBI 1.1.2.9 #169"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:169" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p.m#169"

theorem rule103_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule103_nondegenerate.conditions rule103_nondegenerate.body rule103_nondegenerate.result rule103_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule103_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨⟨H6, H7⟩, H8⟩, H9⟩ := hF
  replace H7 := H7.resolve_left (Laws.not_int 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H7 (by push_cast; ring)
  have hp1 := L.half_pow (v := e + f * x) (e := 3 * 2⁻¹) (r := I.root (e + f * x) 2 * (e + f
      * x)) 1 H7
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2] at H9 ⊢
  have hn1 : I.root (a + b
      * x ^ 2) 2 ≠ 0 := fun h => H9 (by linear_combination (I.root (c + d * x) 2 * I.root (e + f * x) 2 * (e + f * x)) * h)
  have hn2 : I.root (c + d
      * x) 2 ≠ 0 := fun h => H9 (by linear_combination (I.root (a + b * x ^ 2) 2 * I.root (e + f * x) 2 * (e + f * x)) * h)
  have hn3 : I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (a + b * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (a + b
        * x ^ 2) 2 = I.root (a + b * x ^ 2) 2 * I.root (c + d * x) 2 * I.root (e + f * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (hn2)) ((L.root_ne hr1 (L.pow.ne_zero _ _ H7)))
  have hn4 : I.root (e + f * x) 2 * (e + f * x) * I.root (a + b * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (e + f * x) 2 * (e + f * x) * I.root (a + b * x ^ 2) 2 = I.root (a + b
        * x ^ 2) 2 * I.root (e + f * x) 2 * (e + f * x) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) ((L.root_ne hr1 (L.pow.ne_zero _ _ H7)))) ((L.pow.ne_zero _ _ H7))
  refine ⟨⟨⟨⟨⟨H6, hr1⟩, H8⟩, hn3⟩, H6, ⟨Or.inr hp1.1, H8⟩, hn4⟩, ⟨H5, H5⟩, ?_⟩
  have hx1 : I.root (e + f * x) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H7))
  have hx2 : e + f * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H6
  generalize I.root (e + f * x) 2 = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize I.root (a + b * x ^ 2) 2 = X3 at *
  obtain rfl : e = -(f * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs2
  generalize eD1 : d * (-(f * x) + X1 ^ 2) + -1 * (-(d * x) + X2 ^ 2) * f = D1 at *
  generalize eD2 : (-(f * x) + X1 ^ 2) + f * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule103_nondegenerate_fractional_real : rule103_nondegenerate.HoldsF .real := rule103_nondegenerate_linear Laws.real

theorem rule103_nondegenerate_fractional_complex : rule103_nondegenerate.HoldsF .complex := rule103_nondegenerate_linear Laws.complex

theorem rule106_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule106.conditions rule106.body rule106.result rule106.integrals := by
  refine L.linear_near [] (by decide) fun env hc x hN => ?_
  simp only [rule106, Away, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "f" = f, env "g" = g, env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨H5, H6, H7⟩ := hF
  have hr1 : a + c * x ^ 2 ≠ 0 := L.radicand_pow (a := a) (b := c) 1 (f := fun y => a + c * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨_, H, _⟩ := hy
      exact H) (fun y => by ring) H3 H4
  have hr2 : f + g * x ≠ 0 := L.radicand_linear (a := f) (b := g) (f := fun y => f + g * y)
      (hN.mono fun y hy => by
      obtain ⟨H, _, _⟩ := hy
      exact H) (fun y => by ring) H1
  have hn1 : I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 = I.root (a + c * x ^ 2) 2
        * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne H6 hr1)) ((L.root_ne H5 hr2))
  have hn2 : d + e * x ≠ 0 := fun h => H7 (by linear_combination I.root (a + c * x ^ 2) 2 * h)
  have hn3 : (d + e * x) * I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 ≠ 0 := by
    rw [show (d + e * x) * I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 = I.root (a + c
        * x ^ 2) 2 * I.root (f + g * x) 2 * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne H6 hr1)) ((L.root_ne H5 hr2))) (hn2)
  refine ⟨⟨⟨⟨H5, H6⟩, hn1⟩, ⟨H5, H6⟩, hn3⟩, ⟨H2, H2⟩, ?_⟩
  have hx1 : I.root (a + c * x ^ 2) 2 ≠ 0 := (L.root_ne H6 hr1)
  have hx2 : I.root (f + g * x) 2 ≠ 0 := (L.root_ne H5 hr2)
  have hn4 : d + e * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hs1 := L.root_sq _ H5
  generalize I.root (f + g * x) 2 = X1 at *
  generalize I.root (a + c * x ^ 2) 2 = X2 at *
  obtain rfl : f = -(g * x) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rule106_fractional_real : rule106.HoldsF .real := rule106_linear NearLaws.real

theorem rule106_fractional_complex : rule106.HoldsF .complex := rule106_linear NearLaws.complex

/-- RUBI 1.1.2.9 #175, with c d^2 + a e^2 ≠ 0. -/
def rule109_nondegenerate : CRule where
  id := "integration.rubi_1_1_2_9_r175_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:175"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "g"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["f", "g", "n", "a", "c", "p", "d", "e"]
  conditions := [.nint (.var "n"),
    .nint (.var "p"),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "n") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)]
  priority := 200922
  description := "RUBI 1.1.2.9 #175"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:175" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p.m#175"

theorem rule109_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule109_nondegenerate.conditions rule109_nondegenerate.body rule109_nondegenerate.result rule109_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule109_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p,
      env "d" = d, env "e" = e at *
  obtain ⟨-, -, -, Hg1, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := f + g * x) (e := n + -1 * 1) (r := P.pow (f + g * x) n * (f + g
      * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + c * x ^ 2) (e := p + 1) (r := P.pow (a + c * x ^ 2) p * (a + c
      * x ^ 2)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, H8⟩, hp1.1, H7⟩, ⟨H5, H5⟩, ?_⟩
  have hx1 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (f + g * x) n = X1 at *
  generalize P.pow (a + c * x ^ 2) p = X2 at *
  generalize eD1 : c * d ^ 2 + a * e ^ 2 = D1 at *
  generalize eD2 : f + g * x = D2 at *
  generalize eD3 : d + e * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule109_nondegenerate_fractional_real : rule109_nondegenerate.HoldsF .real := rule109_nondegenerate_linear Laws.real

theorem rule109_nondegenerate_fractional_complex : rule109_nondegenerate.HoldsF .complex := rule109_nondegenerate_linear Laws.complex

end

end OSR.Rubi.S1_1_2_9
