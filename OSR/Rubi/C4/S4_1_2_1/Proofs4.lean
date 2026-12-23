module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Decide
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.RecLin
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C4.S4.Lemmas
public import OSR.Rubi.C4.S4_1.Lemmas
public import OSR.Rubi.C4.S4_1_2.Lemmas
public import OSR.Rubi.C4.S4_1_2_1.Stated
public import OSR.Rubi.C4.S4_1_2_2.Stated
public import OSR.Rubi.C4.S4_1_2_3.Stated
public import OSR.Rubi.C4.S4_7_8.Proofs1
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Sine
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction
public import OSR.Toolkit.Trigonometric
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_2_1

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.complex,
    substEnv, substAt, recEnv, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply Filter.Eventually.and
       all_goals first | (apply _root_.OSR.Rubi.S4_7_8.nearNonzero; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_complex_neg_three
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rule100_real : rule100.Holds .real := by
  apply S4.lp41ElementaryAlgebra_replace_one
  intro env guards t h
  norm_num [rule100, Defined, eval, Interp.real, Fn.csc] at h ⊢
  obtain ⟨weight,hs,k,hk,hz⟩ := h
  have prod : env "d" + env "c" * Real.sin (env "e" + env "f" * t) = (env "c" + env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) * Real.sin (env "e" + env "f" * t) := by
    field_simp [hs]
    ring
  have hn := S4.numerator_iff hs prod hz
  refine ⟨⟨⟨weight,⟨k,hk,hn⟩⟩,⟨k,hk,fun _ => hs⟩,?_⟩,?_⟩
  · simpa [hk] using zpow_ne_zero k hs
  · simp only [hk]
    exact S4.scaled_div _ _ _ _ k hs prod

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
open OSR.IntegrationNum1
open OSR OSR.Calculus OSR.IntegrationFindings

def rule93_nondegenerate : CRule where
  id := "integration.rubi_4_1_2_1_r90_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:90"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "a") (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "d", "e", "f", "n"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "d") (.int 0),
    .or (.gt (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (.eq (.var "a") (.int 0))]
  priority := 13111
  description := "RUBI 4.1.2.1 #90"
  provenance := _root_.OSR.Handoff.ReauthProposals.Helpers.migrated "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:90" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#90"

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

/-- The added alternative makes the quadratic residual denominator locally
nonzero wherever the original reciprocal is defined. -/
theorem rubi4121r90Nondeg_real : rule93_nondegenerate.Holds .real := by
  refine antiderivRec_lin2_def (I := Interp.real) rule93_nondegenerate.body
    (rule93_nondegenerate.integrals[0]!).2 (rule93_nondegenerate.integrals[1]!).2
    (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b"))
      (.pow (.var "d") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rule93_nondegenerate, Interp.real, Defined, eval, hn] at h
  have en := (intValue?_eq _ _).mp hn
  have i0 : intValue? (0 : ℝ) = some 0 := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1 : ℝ) = some 1 := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have in0 : intValue? (n : ℝ) = some n := (intValue?_eq _ _).2 (by norm_num)
  have in1 : intValue? ((n : ℝ) + 1) = some (n + 1) :=
    (intValue?_eq _ _).2 (by push_cast; ring)
  have guard0 := hcs (rule93_nondegenerate.conditions[0]!) (by simp [rule93_nondegenerate])
  have guard1 := hcs (rule93_nondegenerate.conditions[1]!) (by simp [rule93_nondegenerate])
  have guard2 := hcs (rule93_nondegenerate.conditions[2]!) (by simp [rule93_nondegenerate])
  norm_num [rule93_nondegenerate, Cond.Holds, Defined, eval, Interp.real,
    en, i0, i1, i2, im1, in0, in1] at guard0 guard1 guard2
  have h0 := hF.self_of_nhds
  norm_num [rule93_nondegenerate, Defined, eval, Interp.real,
    en, i0, i1, i2, im1, in0, in1] at h0
  rcases h0 with ⟨hpow, hden⟩
  have hd : env "d" ≠ 0 := guard1
  let S := Real.sin (env "e" + env "f" * t)
  have hquad : env "a" ^ 2 - env "b" ^ 2 * S ^ 2 ≠ 0 := by
    rcases guard2 with hpos | ha
    · have hs : S ^ 2 ≤ 1 := by
        exact Real.sin_sq_le_one _
      nlinarith
    · rw [ha]
      intro hz
      have hb : env "b" ≠ 0 := by
        intro hb
        apply guard0
        rw [ha, hb]
        norm_num
      have hS : S ≠ 0 := by
        intro hs
        apply hden
        dsimp only [S] at hs
        rw [ha, hs]
        ring
      have hmul : env "b" ^ 2 * S ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 hb) (pow_ne_zero 2 hS)
      apply hmul
      nlinarith [hz]
  have hquad_nhds : ∀ᶠ w in 𝓝 t,
      env "a" ^ 2 - env "b" ^ 2 * Real.sin (env "e" + env "f" * w) ^ 2 ≠ 0 := by
    let q : ℝ → ℝ := fun w => env "a" ^ 2 - env "b" ^ 2 *
      Real.sin (env "e" + env "f" * w) ^ 2
    have hcont : ContinuousAt q t := by
      dsimp [q]
      fun_prop
    exact hcont.eventually_ne (by simpa [q, S] using hquad)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · trivial
  · norm_num [Defined, eval, Interp.real, im1, hd]
  · filter_upwards [hF, hquad_nhds] with w hw hq
    norm_num [rule93_nondegenerate, Defined, eval, Interp.real,
      en, i0, i1, i2, im1, in0, in1] at hw ⊢
    grind
  · filter_upwards [hF, hquad_nhds] with w hw hq
    norm_num [rule93_nondegenerate, Defined, eval, Interp.real,
      en, i0, i1, i2, im1, in0, in1] at hw ⊢
    grind
  · norm_num [rule93_nondegenerate, eval, Interp.real,
      en, i0, i1, i2, im1, in0, in1]
    have hbase : env "d" * S ≠ 0 ∨ 0 ≤ n := by
      by_cases hn : n < 0
      · left
        exact mul_ne_zero hd (hpow hn).2
      · right
        omega
    have hshift : (env "d" * S) ^ (1 + n) =
        (env "d" * S) ^ n * (env "d" * S) ^ (1 : ℕ) := by
      exact (congrArg (fun k : ℤ => (env "d" * S) ^ k)
        (show 1 + n = n + (1 : ℕ) by omega)).trans
        (TrigPower.shift (env "d" * S) n 1 hbase)
    change (env "d" * S) ^ n / (env "a" + env "b" * S) = _
    dsimp only [S] at hquad ⊢
    dsimp only [S] at hshift
    rw [show n + 1 = 1 + n by omega, hshift]
    have hden' : Real.sin (env "e" + env "f" * t) * env "b" + env "a" ≠ 0 := by
      intro hz
      apply hden
      linear_combination hz
    have hquad' : -(Real.sin (env "e" + env "f" * t) ^ 2 * env "b" ^ 2) +
        env "a" ^ 2 ≠ 0 := by
      intro hz
      apply hquad
      linear_combination hz
    have hinv : (Real.sin (env "e" + env "f" * t) * env "b" + env "a")⁻¹ =
        (env "a" - Real.sin (env "e" + env "f" * t) * env "b") *
          (-(Real.sin (env "e" + env "f" * t) ^ 2 * env "b" ^ 2) + env "a" ^ 2)⁻¹ := by
      field_simp [hden', hquad']
      ring
    have hquadEq : env "a" ^ 2 +
        -(env "b" ^ 2 * Real.sin (env "e" + env "f" * t) ^ 2) =
        -(Real.sin (env "e" + env "f" * t) ^ 2 * env "b" ^ 2) + env "a" ^ 2 := by
      ring
    rw [hquadEq]
    simp only [div_eq_mul_inv]
    rw [show env "a" + env "b" * Real.sin (env "e" + env "f" * t) =
      Real.sin (env "e" + env "f" * t) * env "b" + env "a" by ring, hinv]
    field_simp [hd]
    ring

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem lower_holds (C : Calc I) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    rule92_listRule89_transfer.HoldsIn I := by
  show AntiderivRecHolds I "x" rule92_listRule89_transfer.conditions rule92_listRule89_transfer.body rule92_listRule89_transfer.result rule92_listRule89_transfer.integrals
  refine antiderivRec_lin2 C _ (Toolkit.Statements.wavePair (Toolkit.Statements.decrement "m") (.var "n")) (Toolkit.Statements.wavePair (Toolkit.Statements.decrement "m") (Toolkit.Statements.increment "n"))
    (Toolkit.Statements.offset "c" "d" "a" "b") (Toolkit.Statements.ratio "d" "b") (by decide) (by decide) ?_
  intro env hcs t hF
  have hd := hcs (.ne (.var "d") (.int 0)) (by simp [rule92_listRule89_transfer])
  norm_num [Cond.Holds, Defined, eval] at hd
  have h := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [rule92_listRule89_transfer, Toolkit.Statements.wavePair, Toolkit.Statements.wave, Toolkit.Statements.angle, Toolkit.Statements.linearParts_affine, Defined, eval, hm] at h
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [rule92_listRule89_transfer, Toolkit.Statements.wavePair, Toolkit.Statements.wave, Toolkit.Statements.angle, Toolkit.Statements.linearParts_affine, Defined, eval, hn] at h
  have em := (I.toInt?_eq _ _).mp hm
  have pos := hcs (.gt (.var "m") (.int 0)) (by simp [rule92_listRule89_transfer])
  have hpos : 0 < m := Toolkit.lt_cast hlt (by simpa [Cond.Holds, Defined, eval, em] using pos)
  norm_num [rule92_listRule89_transfer, Toolkit.Statements.wavePair, Toolkit.Statements.wave, Toolkit.Statements.angle, Toolkit.Statements.linearParts_affine, Defined, eval, hm, hn] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rule92_listRule89_transfer, Toolkit.Statements.wavePair, Toolkit.Statements.wave, Toolkit.Statements.angle, Toolkit.Statements.linearParts_affine, Toolkit.Statements.offset, Toolkit.Statements.ratio, Toolkit.Statements.decrement, Toolkit.Statements.increment, Defined, Ok, eval,
    Expr.varList, hm, hn, Toolkit.readPrev hm, Toolkit.affineTransfer_readNext hn, Toolkit.toInt_neg_one, hd]
  all_goals try solve | grind -ring
  rw [Toolkit.raisePower _ n (by grind), ← Toolkit.pred_mul _ m hpos.ne' (by omega)]
  generalize I.sin (env "e" + env "f" * t) = y
  have eq := Toolkit.exchange (env "c") _ (env "a") (env "b") y hd
  linear_combination
    (env "a" + env "b" * y)^(m + -1) * (env "c" + env "d" * y)^n * eq

theorem rule92_listRule89_transfer_real : rule92_listRule89_transfer.Holds .real :=
  lower_holds Calc.real Interp.real_lt_rat

theorem rule92_listRule89_transfer_complex : rule92_listRule89_transfer.Holds .complex :=
  lower_holds Calc.complex Interp.complex_lt_rat

theorem rule92_transfer_real : rule92_transfer.Holds .real :=
  lower_holds Calc.real Interp.real_lt_rat

theorem rule92_transfer_complex : rule92_transfer.Holds .complex :=
  lower_holds Calc.complex Interp.complex_lt_rat

end

section
open Calculus

def rule91 : CRule := { Toolkit.rubi4121r88 with
  conditions := [(.ne (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_v "b") (Toolkit.Statements.Helpers.integrationBounds_v "c")) (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z (-1)) (Toolkit.Statements.Helpers.integrationBounds_v "a")) (Toolkit.Statements.Helpers.integrationBounds_v "d"))) (Toolkit.Statements.Helpers.integrationBounds_z 0)), (.ne (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_pow
    (Toolkit.Statements.Helpers.integrationBounds_v "a") (Toolkit.Statements.Helpers.integrationBounds_z 2)) (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z (-1)) (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_v "b") (Toolkit.Statements.Helpers.integrationBounds_z 2)))) (Toolkit.Statements.Helpers.integrationBounds_z 0)), (.ne (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_v "c") (Toolkit.Statements.Helpers.integrationBounds_z 2)) (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z (-1))
    (Toolkit.Statements.Helpers.integrationBounds_pow (Toolkit.Statements.Helpers.integrationBounds_v "d") (Toolkit.Statements.Helpers.integrationBounds_z 2)))) (Toolkit.Statements.Helpers.integrationBounds_z 0)), (.gt (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_z 0)), (.gt (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_v "m")), (.gt (Toolkit.Statements.Helpers.integrationBounds_v "n") (Toolkit.Statements.Helpers.integrationBounds_z (-1))), (.gt (Toolkit.Statements.Helpers.integrationBounds_z 2)
    (Toolkit.Statements.Helpers.integrationBounds_v "n")), (.ne (Toolkit.Statements.Helpers.integrationBounds_add (Toolkit.Statements.Helpers.integrationBounds_v "m") (Toolkit.Statements.Helpers.integrationBounds_v "n")) (Toolkit.Statements.Helpers.integrationBounds_z 0)), (.or (Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "m")) (Cond.int (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_v "m")))), (.or
    (Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "m")) (Cond.int (Toolkit.Statements.Helpers.integrationBounds_mul (Toolkit.Statements.Helpers.integrationBounds_z 2) (Toolkit.Statements.Helpers.integrationBounds_v "n")))),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_zero _root_.OSR.Toolkit.intValue_one _root_.OSR.Toolkit.intValue_two _root_.OSR.Toolkit.intValue_three _root_.OSR.Toolkit.intValue_four _root_.OSR.Toolkit.iv5 _root_.OSR.Toolkit.iv6 _root_.OSR.Toolkit.iv7 _root_.OSR.Toolkit.iv8 _root_.OSR.Toolkit.iv9 _root_.OSR.Toolkit.iv10 _root_.OSR.Toolkit.iv11 _root_.OSR.Toolkit.iv12 _root_.OSR.Toolkit.intValue_neg_one _root_.OSR.Toolkit.intValue_neg_two _root_.OSR.Toolkit.intValue_neg_three _root_.OSR.Toolkit.intValue_neg_four _root_.OSR.Toolkit.intValue_neg_five _root_.OSR.Toolkit.intValue_neg_six _root_.OSR.Toolkit.intValue_neg_seven _root_.OSR.Toolkit.intValue_neg_eight _root_.OSR.Toolkit.intValue_neg_nine _root_.OSR.Toolkit.intValue_neg_ten _root_.OSR.Toolkit.intValue_neg_eleven _root_.OSR.Toolkit.intValue_neg_twelve _root_.OSR.Toolkit.intValue_ofNat _root_.OSR.Toolkit.intValue_neg_ofNat
open Calculus
open Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_2_1_r89 with non-degeneracy conditions (numerically checked) -/
def rule92_nondegenerate : CRule where
  id := "integration.rubi_4_1_2_1_r89_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:89"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "d") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 13020
  description := "RUBI 4.1.2.1 #89"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:89" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#89"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule92_nondegenerate_real : rule92_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule92_nondegenerate.conditions rule92_nondegenerate.body
    rule92_nondegenerate.result rule92_nondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rule92_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule92_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule92_nondegenerate, Defined, eval, Interp.real, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule92_nondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Cond.Holds, Defined, eval, Interp.real] using h
    rw [(intValue?_eq _ _).1 hkm] at h'
    exact_mod_cast h'
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have enp1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have ho0 : ¬ m - 1 < 0 := by omega
  have ho1 : ¬ m < 1 := by omega
  have ho2 : ¬ m < 0 := by omega
  have ho3 : k + 1 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule92_nondegenerate.body →
      (k < 0 → env "c" + env "d" * Real.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rule92_nondegenerate, Defined, eval, Interp.real, hkm, hkk] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule92_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, Interp.real, hkk, emm1, enp1] at h ⊢
      tauto
  · filter_upwards with w
    simp [rule92_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hd]
  · simp only [rule92_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m -
        1) * (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ (k + 1)) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, emm1, enp1, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m -
        1) * (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ k) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, hkk, emm1, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule92_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule92_nondegenerate.result) = fun w => env "b" * (env "d")⁻¹ * Φ "I1" w +
            -((env "b" * env "c" - env "a" * env "d") * (env "d")⁻¹) * Φ "I2" w := by
      funext w
      simp [rule92_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    have hEF : eval Interp.real (Function.update env "x" t) rule92_nondegenerate.body =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
        (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ k := by
      simp [rule92_nondegenerate, eval, Interp.real, hkm, hkk]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain hC0 := hD t hF.self_of_nhds
    have eX0 : (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m) =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m - 1) *
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ 1 := by
      have := Toolkit.zpow_add_natCast_of (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) (m -
          1) 1 ((Or.inr (by omega)))
      rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
    have eX1 : (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ (k + 1) =
        (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ (k) *
        (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ 1 := by
      have := Toolkit.zpow_add_natCast_of (env "c" + env "d" *
          Real.sin (env "e" + env "f" *
          t)) (k) 1 ((by by_cases hk : k < 0; exacts [Or.inl (hC0 hk), Or.inr (by omega)]))
      rwa [show k + ((1 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
    rw [eX0, eX1]
    rw [pow_one, pow_one]
    generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m - 1) = G0
    generalize (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ k = G1
    field_simp
    ring

theorem rule92_nondegenerate_complex : rule92_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule92_nondegenerate.conditions rule92_nondegenerate.body
    rule92_nondegenerate.result rule92_nondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rule92_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule92_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule92_nondegenerate, Defined, eval, Interp.complex, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule92_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex] at h
    have h' := h.2
    rw [(intValue?_eq _ _).1 hkm] at h'
    have h'' : (0 : ℝ) < m := by simpa using h'
    exact_mod_cast h''
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have enp1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have ho0 : ¬ m - 1 < 0 := by omega
  have ho1 : ¬ m < 1 := by omega
  have ho2 : ¬ m < 0 := by omega
  have ho3 : k + 1 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule92_nondegenerate.body →
      (k < 0 → env "c" + env "d" * Complex.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rule92_nondegenerate, Defined, eval, Interp.complex, hkm, hkk] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule92_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, Interp.complex, hkk, emm1, enp1] at h ⊢
      tauto
  · filter_upwards with w
    simp [rule92_nondegenerate, Defined, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, hd]
  · simp only [rule92_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "a" + env "b" *
        Complex.sin (env "e" + env "f" * t)) ^ (m - 1) *
        (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ (k + 1)) t := by
      convert hΦ1 using 1
      simp [eval, Interp.complex, emm1, enp1, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "a" + env "b" *
        Complex.sin (env "e" + env "f" * t)) ^ (m - 1) *
        (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ k) t := by
      convert hΦ2 using 1
      simp [eval, Interp.complex, hkk, emm1, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule92_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule92_nondegenerate.result) = fun w => env "b" * (env "d")⁻¹ * Φ "I1" w +
            -((env "b" * env "c" - env "a" * env "d") * (env "d")⁻¹) * Φ "I2" w := by
      funext w
      simp [rule92_nondegenerate, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    have hEF : eval Interp.complex (Function.update env "x" t) rule92_nondegenerate.body =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
        (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ k := by
      simp [rule92_nondegenerate, eval, Interp.complex, hkm, hkk]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain hC0 := hD t hF.self_of_nhds
    have eX0 : (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m) =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m - 1) *
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ 1 := by
      have := Toolkit.zpow_add_natCast_of (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) (m -
          1) 1 ((Or.inr (by omega)))
      rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
    have eX1 : (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ (k + 1) =
        (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ (k) *
        (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ 1 := by
      have := Toolkit.zpow_add_natCast_of (env "c" + env "d" *
          Complex.sin (env "e" + env "f" *
          t)) (k) 1 ((by by_cases hk : k < 0; exacts [Or.inl (hC0 hk), Or.inr (by omega)]))
      rwa [show k + ((1 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
    rw [eX0, eX1]
    rw [pow_one, pow_one]
    generalize (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m - 1) = G0
    generalize (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ k = G1
    field_simp
    ring

end

section
open OSR OSR.IntegrationNum1

theorem rule93_nondegenerate_real : rule93_nondegenerate.Holds .real := by
  show Toolkit.rubi4121r90Nondeg.Holds .real
  exact rubi4121r90Nondeg_real

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.2.1 #92: rewriting as the same integral. -/
theorem rubi4121r92_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule95.conditions
      rule95.body rule95.result
      rule95.integrals := by
  intro env hcs t hF
  simp [rule95, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rule95_fractional_real : rule95.HoldsF .real :=
  rubi4121r92_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule95_fractional_complex : rule95.HoldsF .complex :=
  rubi4121r92_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- 4.1.2.1 #96: pulling the integer power through. -/
theorem rubi4121r96_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule101.conditions
      rule101.body rule101.result
      rule101.integrals := by
  intro env hcs t hF
  simp [rule101, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨M0, hi_m⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  obtain ⟨h1, h2, h3⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h2] with x h
    exact fc.csc_ne _ h
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.fn .csc (e + f * x) ≠ 0 := by
    intro x s0
    simp [fc.csc_eq, *]
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → 
      b + a * I.fn .csc (e + f * x) = (a + b * I.sin (e + f * x)) * I.fn .csc (e + f * x) := by
    intro x s0
    simp only [fc.csc_eq]
    field_simp
    ring
  simp only [K.pow_int]
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, h1, h3] with x s0 h1x h3x
      first
        | exact fc.csc_of _ s0
        | exact h3x
        | (rw [e1 x s0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h1x) (z1 x s0)))
        | exact K.int_defined _ _ (by simp [fc.csc_eq, *])
        | exact Or.inl (zpow_ne_zero _ (by simp [fc.csc_eq, *]))
  have s0 := hs.self_of_nhds
  have h1t := K.ne_zero _ _ h1.self_of_nhds
  have h3t := K.ne_zero _ _ h3.self_of_nhds
  refine h.congr_deriv ?_
  rw [e1 t s0]
  generalize P.pow (c + d * I.fn .csc (e + f * t)) n = W at *
  generalize a + b * I.sin (e + f * t) = B1 at *
  clear h
  simp only [fc.csc_eq] at *
  generalize I.sin (e + f * t) = sn at *
  simp only [mul_zpow, inv_zpow]
  field_simp

theorem rule101_fractional_real : rule101.HoldsF .real :=
  rubi4121r96_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule101_fractional_complex : rule101.HoldsF .complex :=
  rubi4121r96_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.1.2.1 #97: pulling the integer power through. -/
theorem rubi4121r97_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule102.conditions
      rule102.body rule102.result
      rule102.integrals := by
  intro env hcs t hF
  simp [rule102, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨M0, hi_m⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  obtain ⟨h1, h2, h3⟩ := hF
  have hc : ∀ᶠ x in 𝓝 t, I.cos (e + f * x) ≠ 0 := by
    filter_upwards [h2] with x h
    exact fc.sec_ne _ h
  have z1 : ∀ x, I.cos (e + f * x) ≠ 0 → I.fn .sec (e + f * x) ≠ 0 := by
    intro x c0
    simp [fc.sec_eq, *]
  have e1 : ∀ x, I.cos (e + f * x) ≠ 0 → 
      b + a * I.fn .sec (e + f * x) = (a + b * I.cos (e + f * x)) * I.fn .sec (e + f * x) := by
    intro x c0
    simp only [fc.sec_eq]
    field_simp
    ring
  simp only [K.pow_int]
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hc, h1, h3] with x c0 h1x h3x
      first
        | exact fc.sec_of _ c0
        | exact h3x
        | (rw [e1 x c0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h1x) (z1 x c0)))
        | exact K.int_defined _ _ (by simp [fc.sec_eq, *])
        | exact Or.inl (zpow_ne_zero _ (by simp [fc.sec_eq, *]))
  have c0 := hc.self_of_nhds
  have h1t := K.ne_zero _ _ h1.self_of_nhds
  have h3t := K.ne_zero _ _ h3.self_of_nhds
  refine h.congr_deriv ?_
  rw [e1 t c0]
  generalize P.pow (c + d * I.fn .sec (e + f * t)) n = W at *
  generalize a + b * I.cos (e + f * t) = B1 at *
  clear h
  simp only [fc.sec_eq] at *
  generalize I.cos (e + f * t) = cs at *
  simp only [mul_zpow, inv_zpow]
  field_simp

theorem rule102_fractional_real : rule102.HoldsF .real :=
  rubi4121r97_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule102_fractional_complex : rule102.HoldsF .complex :=
  rubi4121r97_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S4_1_2_1.rule15
  _root_.OSR.Rubi.S4_1_2_1.rule50
  _root_.OSR.Rubi.S4_1_2_2.rule47
  _root_.OSR.Rubi.S4_1_2_2.rule86
  _root_.OSR.Rubi.S4_1_2_1.rule27
  _root_.OSR.Rubi.S4_1_2_2.rule28
  _root_.OSR.Rubi.S4_1_2_2.rule35
  _root_.OSR.Rubi.S4_1_2_2.rule38
  _root_.OSR.Rubi.S4_1_2_2.rule46
  _root_.OSR.Rubi.S4_1_2_2.rule48
  _root_.OSR.Rubi.S4_1_2_2.rule6
  _root_.OSR.Rubi.S4_1_2_1.rule16
  _root_.OSR.Rubi.S4_1_2_1.rule17
  _root_.OSR.Rubi.S4_1_2_1.rule23
  _root_.OSR.Rubi.S4_1_2_1.rule25_listRule25
  _root_.OSR.Rubi.S4_1_2_1.rule56
  _root_.OSR.Rubi.S4_1_2_1.rule57_listRule57
  _root_.OSR.Rubi.S4_1_2_1.rule92_listRule89
  _root_.OSR.Rubi.S4_1_2_1.rule9
  _root_.OSR.Rubi.S4_1_2_1.rule93_listRule90
  _root_.OSR.Rubi.S4_1_2_2.rule25
  _root_.OSR.Rubi.S4_1_2_2.rule33
  _root_.OSR.Rubi.S4_1_2_2.rule34
  _root_.OSR.Rubi.S4_1_2_2.rule39_listRule39
  _root_.OSR.Rubi.S4_1_2_2.rule81
  _root_.OSR.Rubi.S4_1_2_2.rule16
  _root_.OSR.Rubi.S4_1_2_2.rule23
  _root_.OSR.Rubi.S4_1_2_1.rule28
  _root_.OSR.Rubi.S4_1_2_1.rule58
  _root_.OSR.Rubi.S4_1_2_2.rule26_listRule26
  _root_.OSR.Rubi.S4_1_2_2.rule45_listRule45
  _root_.OSR.Rubi.S4_1_2_1.rule18
  _root_.OSR.Rubi.S4_1_2_1.rule26
  _root_.OSR.Rubi.S4_1_2_1.rule29
  _root_.OSR.Rubi.S4_1_2_1.rule30
  _root_.OSR.Rubi.S4_1_2_1.rule60
  _root_.OSR.Rubi.S4_1_2_2.rule1
  _root_.OSR.Rubi.S4_1_2_2.rule69
  _root_.OSR.Rubi.S4_1_2_2.rule70
  _root_.OSR.Rubi.S4_1_2_2.rule79
  _root_.OSR.Rubi.S4_1_2_2.rule80
  _root_.OSR.Rubi.S4_1_2_2.rule68
  _root_.OSR.Rubi.S4_1_2_3.rule29
  _root_.OSR.Rubi.S4_1_2_1.rule45
  _root_.OSR.Rubi.S4_1_2_1.rule46
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem real_split (a b z : ℝ) (h : a + b * Interp.real.sin z ≠ 0)
    (hab : Interp.real.lt 0 (a ^ 2 + -b ^ 2) ∨ a = 0) :
    ¬a ^ 2 + -(b ^ 2 * Interp.real.sin z ^ 2) = 0 := by
  rcases hab with hab | rfl
  · have h1 : 0 < a ^ 2 + -b ^ 2 := hab
    have h2 : Interp.real.sin z ^ 2 ≤ 1 := Real.sin_sq_le_one z
    nlinarith [mul_nonneg (sq_nonneg b) (sub_nonneg.2 h2)]
  · intro h1
    exact h (by simpa using h1)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S4_1_2_1.rule15
  _root_.OSR.Rubi.S4_1_2_1.rule50
  _root_.OSR.Rubi.S4_1_2_2.rule47
  _root_.OSR.Rubi.S4_1_2_2.rule86
  _root_.OSR.Rubi.S4_1_2_1.rule27
  _root_.OSR.Rubi.S4_1_2_2.rule28
  _root_.OSR.Rubi.S4_1_2_2.rule35
  _root_.OSR.Rubi.S4_1_2_2.rule38
  _root_.OSR.Rubi.S4_1_2_2.rule46
  _root_.OSR.Rubi.S4_1_2_2.rule48
  _root_.OSR.Rubi.S4_1_2_2.rule6
  _root_.OSR.Rubi.S4_1_2_1.rule16
  _root_.OSR.Rubi.S4_1_2_1.rule17
  _root_.OSR.Rubi.S4_1_2_1.rule23
  _root_.OSR.Rubi.S4_1_2_1.rule25_listRule25
  _root_.OSR.Rubi.S4_1_2_1.rule56
  _root_.OSR.Rubi.S4_1_2_1.rule57_listRule57
  _root_.OSR.Rubi.S4_1_2_1.rule92_listRule89
  _root_.OSR.Rubi.S4_1_2_1.rule9
  _root_.OSR.Rubi.S4_1_2_1.rule93_listRule90
  _root_.OSR.Rubi.S4_1_2_2.rule25
  _root_.OSR.Rubi.S4_1_2_2.rule33
  _root_.OSR.Rubi.S4_1_2_2.rule34
  _root_.OSR.Rubi.S4_1_2_2.rule39_listRule39
  _root_.OSR.Rubi.S4_1_2_2.rule81
  _root_.OSR.Rubi.S4_1_2_2.rule16
  _root_.OSR.Rubi.S4_1_2_2.rule23
  _root_.OSR.Rubi.S4_1_2_1.rule28
  _root_.OSR.Rubi.S4_1_2_1.rule58
  _root_.OSR.Rubi.S4_1_2_2.rule26_listRule26
  _root_.OSR.Rubi.S4_1_2_2.rule45_listRule45
  _root_.OSR.Rubi.S4_1_2_1.rule18
  _root_.OSR.Rubi.S4_1_2_1.rule26
  _root_.OSR.Rubi.S4_1_2_1.rule29
  _root_.OSR.Rubi.S4_1_2_1.rule30
  _root_.OSR.Rubi.S4_1_2_1.rule60
  _root_.OSR.Rubi.S4_1_2_2.rule1
  _root_.OSR.Rubi.S4_1_2_2.rule69
  _root_.OSR.Rubi.S4_1_2_2.rule70
  _root_.OSR.Rubi.S4_1_2_2.rule79
  _root_.OSR.Rubi.S4_1_2_2.rule80
  _root_.OSR.Rubi.S4_1_2_2.rule68
  _root_.OSR.Rubi.S4_1_2_3.rule29
  _root_.OSR.Rubi.S4_1_2_1.rule45
  _root_.OSR.Rubi.S4_1_2_1.rule46
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.2.1 #89: splitting into two integrals. -/
theorem rubi4121r89Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" rule92_nondegenerate.conditions
      rule92_nondegenerate.body
      rule92_nondegenerate.result rule92_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule92_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, -, -, hn2⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_neg_one _ hb10, K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hn2 hb10 hb20
  grind

theorem rule92_nondegenerate_fractional_real : rule92_nondegenerate.HoldsF .real :=
  rubi4121r89Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives

theorem rule92_nondegenerate_fractional_complex : rule92_nondegenerate.HoldsF .complex :=
  rubi4121r89Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives

omit [CharZero 𝕜] in
/-- 4.1.2.1 #90: splitting into two integrals. -/
theorem rubi4121r90Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (split : ∀ a b z, a + b * I.sin z ≠ 0 → (I.lt 0 (a ^ 2 + -b ^ 2) ∨ a = 0) →
      ¬a ^ 2 + -(b ^ 2 * I.sin z ^ 2) = 0) :
    AntiderivRecHoldsF I P "x" Toolkit.rubi4121r90Nondeg.conditions
      Toolkit.rubi4121r90Nondeg.body
      Toolkit.rubi4121r90Nondeg.result Toolkit.rubi4121r90Nondeg.integrals := by
  intro env hcs t hF
  simp [Toolkit.rubi4121r90Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hd, hab⟩ := hcs
  obtain ⟨hb1, hb2⟩ := hF
  have hq : ∀ᶠ x in 𝓝 t, ¬a ^ 2 + -(b ^ 2 * I.sin (e + f * x) ^ 2) = 0 :=
    hb2.mono fun x h => split _ _ _ (K.ne_of_closed_neg_one h) hab
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_of_closed_neg_one hb2.self_of_nhds
  have hq0 := hq.self_of_nhds
  have hq1 := hq.mono fun x h => (Or.inl h : _ ∨
    P.powDefined (a ^ 2 + -(b ^ 2 * I.sin (e + f * x) ^ 2)) (-1))
  refine ⟨⟨⟨hb1, hq1⟩, hb1.mono fun x h => K.defined_add_one h, hq1⟩, fun Φ h1 h2 =>
    ⟨Or.inl hd, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one _ hb10]
  generalize P.pow (d * I.sin (e + f * t)) n = U
  generalize I.sin (e + f * t) = sn at *
  generalize hw : a ^ 2 + -(b ^ 2 * sn ^ 2) = w at *
  generalize hz : a + b * sn = z at *
  field_simp
  rw [← hw, ← hz]
  ring

theorem rule93_nondegenerate_fractional_real : rule93_nondegenerate.HoldsF .real := by
  show Toolkit.rubi4121r90Nondeg.HoldsF .real
  exact rubi4121r90Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real real_split

omit [CharZero 𝕜] in
/-- 4.1.2.1 #100: rewriting as another integral. -/
theorem r4121c100_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (csc : ∀ z, I.fnDefined .csc z → I.sin z ≠ 0) :
    AntiderivRecHoldsF I P "x" rule100.conditions rule100.body
      rule100.result rule100.integrals := by
  intro env hcs t hF
  simp [rule100, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨k, hk⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨hb1, hb2, hb3⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := hb2.mono fun x h => csc _ h
  have e1 (z : 𝕜) (h : I.sin z ≠ 0) :
      c + d * I.fn .csc z = (d + c * I.sin z) * (I.sin z)⁻¹ := by
    rw [tri.2.2.1]
    field_simp
    ring
  refine ⟨⟨⟨hb1, (hb3.and hs).mono fun x h => K.int_defined _ k
      (left_ne_zero_of_mul (e1 _ h.2 ▸ K.ne_zero _ _ h.1))⟩, hs.mono fun x h => K.int_defined _ k h,
    hs.mono fun x h => Or.inl (by rw [K.pow_int]; exact zpow_ne_zero k h)⟩, fun Φ h1 => ?_⟩
  refine h1.congr_deriv ?_
  rw [e1 _ hs.self_of_nhds]
  simp only [K.pow_int, mul_zpow, inv_zpow]
  ring

theorem rule100_fractional_real : rule100.HoldsF .real :=
  r4121c100_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_quotients Toolkit.real_sin_ne_zero_of_csc_defined

theorem rule100_fractional_complex : rule100.HoldsF .complex :=
  r4121c100_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_quotients Toolkit.complex_sin_ne_zero_of_csc_defined

/-- #90 fails over `ℂ`: at `a = 2`, `b = d = f = 1`, `n = 0` and `sin (e + f x) = 2` the integrand
  is `1/4`,
but the integrals divide by `a ^ 2 - b ^ 2 sin ^ 2 = 0`. -/
theorem rule93_nondegenerate_fractional_counterexample_complex : ¬rule93_nondegenerate.HoldsF .complex := by
  show ¬Toolkit.rubi4121r90Nondeg.HoldsF .complex
  intro h
  obtain ⟨z, hz⟩ := Complex.sin_surjective 2
  let env : String → ℂ := fun s => if s = "a" then 2 else if s = "e" then z else
    if s = "n" then 0 else 1
  have hcs : ∀ c ∈ Toolkit.rubi4121r90Nondeg.conditions,
      CondF Interp.complex PowerExt.complex env c := by
    simp [Toolkit.rubi4121r90Nondeg, CondF, DefinedF, evalF, PowerExt.complex,
      Interp.complex, env]
    norm_num
  have hs : ∀ᶠ v in 𝓝 (0 : ℂ), Complex.sin (z + v) ≠ 0 :=
    ContinuousAt.eventually_ne (by fun_prop) (by simp [hz])
  have hb : ∀ᶠ v in 𝓝 (0 : ℂ), 2 + Complex.sin (z + v) ≠ 0 :=
    ContinuousAt.eventually_ne (by fun_prop) (by simp [hz])
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedF Interp.complex PowerExt.complex
      (Function.update env "x" v) Toolkit.rubi4121r90Nondeg.body := by
    simp [Toolkit.rubi4121r90Nondeg, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
      Function.update]
    exact ⟨hs.mono fun _ h => Or.inr ⟨h, 0, by simp⟩, hb.mono fun _ h => Or.inr
      (Or.inr ⟨h, -1, by simp⟩)⟩
  have hI := ((h env hcs 0 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [Toolkit.rubi4121r90Nondeg, DefinedF, evalF, PowerExt.complex, Interp.complex, env,
    Function.update, hz] at hI

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.2.1 #89: splitting into two integrals. -/
theorem lower_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule92_listRule89_transfer.conditions
      rule92_listRule89_transfer.body rule92_listRule89_transfer.result
      rule92_listRule89_transfer.integrals := by
  intro env hcs t hF
  simp [rule92_listRule89_transfer, Toolkit.Statements.wavePair, Toolkit.Statements.wave, Toolkit.Statements.angle,
    Toolkit.Statements.increment, Toolkit.Statements.decrement, Toolkit.Statements.combine,
    Toolkit.Statements.offset, Toolkit.Statements.ratio, Toolkit.Statements.linearParts_affine, CondF, DefinedF, evalF,
    recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hi1, ho1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * I.sin (e + f * x)) (n + 1) :=
    hb2.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + (-1)) = P.pow (a + b * I.sin (e + f * t)) m /
    (a + b * I.sin (e + f * t)) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (c + d * I.sin (e + f * t)) (n + 1) = P.pow (c + d * I.sin (e + f * t)) n *
    (c + d * I.sin (e + f * t)) ^ 1 :=
    K.pow_shift hb20 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * I.sin (e + f * t)) (m + (-1)) = W1 at *
  generalize P.pow (c + d * I.sin (e + f * t)) (n + 1) = W2 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W3 at *
  generalize P.pow (c + d * I.sin (e + f * t)) n = W4 at *
  have hsc4 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : a + b * sn1 = z1 at *
  generalize hz2 : c + d * sn1 = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rule92_listRule89_transfer_fractional_real : rule92_listRule89_transfer.HoldsF .real :=
  lower_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule92_listRule89_transfer_fractional_complex : rule92_listRule89_transfer.HoldsF .complex :=
  lower_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex OrdCalc.complex

omit [CharZero 𝕜] in
/-- 4.1.2.1 #92: splitting into two integrals. -/
theorem releaseLower_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule92_transfer.conditions
      rule92_transfer.body rule92_transfer.result
      rule92_transfer.integrals := by
  intro env hcs t hF
  simp [rule92_transfer, Toolkit.Statements.wavePair, Toolkit.Statements.wave, Toolkit.Statements.angle,
    Toolkit.Statements.increment, Toolkit.Statements.decrement, Toolkit.Statements.combine,
    Toolkit.Statements.offset, Toolkit.Statements.ratio, Toolkit.Statements.linearParts_affine, CondF, DefinedF, evalF,
    recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hi1, ho1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * I.sin (e + f * x)) (n + 1) :=
    hb2.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + (-1)) = P.pow (a + b * I.sin (e + f * t)) m /
    (a + b * I.sin (e + f * t)) ^ 1 := by
    rw [K.pow_shift hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (c + d * I.sin (e + f * t)) (n + 1) = P.pow (c + d * I.sin (e + f * t)) n *
    (c + d * I.sin (e + f * t)) ^ 1 :=
    K.pow_shift hb20 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * I.sin (e + f * t)) (m + (-1)) = W1 at *
  generalize P.pow (c + d * I.sin (e + f * t)) (n + 1) = W2 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W3 at *
  generalize P.pow (c + d * I.sin (e + f * t)) n = W4 at *
  have hsc4 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : a + b * sn1 = z1 at *
  generalize hz2 : c + d * sn1 = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rule92_transfer_fractional_real : rule92_transfer.HoldsF .real :=
  releaseLower_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule92_transfer_fractional_complex : rule92_transfer.HoldsF .complex :=
  releaseLower_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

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
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule90_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule90.conditions rule90.body rule90.result rule90.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule90, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6, H7⟩ := hF
  replace H5 := H5.resolve_left (Laws.not_int 3 2 (by decide) (by norm_num))
  have hn1 := L.of_root_ne H6 H7
  have hr1 := L.root_of_half _ _ 2 H5 (by push_cast; ring)
  have hp1 := L.half_pow (v := d * I.sin (e + f * x)) (e := 3 * 2⁻¹) (r := I.root (d * I.sin
      (e + f * x)) 2 * (d * I.sin (e + f * x))) 1 H5
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨hr1, H6, H7⟩, hr1, H6, H7⟩, ⟨mul_ne_zero (by norm_num) (H4), mul_ne_zero (by norm_num)
      (H4)⟩, ?_⟩
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (d * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  field_simp
  ring

theorem rule90_fractional_real : rule90.HoldsF .real := rule90_linear Laws.real

theorem rule90_fractional_complex : rule90.HoldsF .complex := rule90_linear Laws.complex

end

end OSR.Rubi.S4_1_2_1

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S4_1_2_1.rule92_listRule89_complex : OSR.Rubi.S4_1_2_1.rule92_listRule89.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_2_1.rule92_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_2_1.rule92_listRule89, OSR.Rubi.S4_1_2_1.rule92_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_2_1.rule92_nondegenerate_complex

theorem OSR.Rubi.S4_1_2_1.rule92_listRule89_fractional_complex : OSR.Rubi.S4_1_2_1.rule92_listRule89.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_2_1.rule92_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_2_1.rule92_listRule89, OSR.Rubi.S4_1_2_1.rule92_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_2_1.rule92_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_2_1.rule92_listRule89_fractional_real : OSR.Rubi.S4_1_2_1.rule92_listRule89.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_2_1.rule92_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_2_1.rule92_listRule89, OSR.Rubi.S4_1_2_1.rule92_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_2_1.rule92_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_2_1.rule92_listRule89_real : OSR.Rubi.S4_1_2_1.rule92_listRule89.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_2_1.rule92_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_2_1.rule92_listRule89, OSR.Rubi.S4_1_2_1.rule92_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_2_1.rule92_nondegenerate_real
