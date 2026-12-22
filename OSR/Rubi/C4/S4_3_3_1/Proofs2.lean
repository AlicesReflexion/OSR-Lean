module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Export
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.RecLin
public import OSR.Registry
public import OSR.Rubi.C4.S4.Lemmas
public import OSR.Rubi.C4.S4_3_10.Stated
public import OSR.Rubi.C4.S4_3_11.Stated
public import OSR.Rubi.C4.S4_3_1_1.Stated
public import OSR.Rubi.C4.S4_3_1_2.Stated
public import OSR.Rubi.C4.S4_3_2_1.Stated
public import OSR.Rubi.C4.S4_3_2_3.Stated
public import OSR.Rubi.C4.S4_3_3_1.Stated
public import OSR.Rubi.C4.S4_3_4_1.Stated
public import OSR.Rubi.C4.S4_3_4_2.Stated
public import OSR.Rubi.C4.S4_3_9.Proofs1
public import OSR.Rubi.C4.S4_3_9.Stated
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.LogarithmProducts
public import OSR.Toolkit.Sine
public import OSR.Toolkit.Statements
public import OSR.Toolkit.Tangent
public import OSR.Toolkit.Trigonometric
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.MonomialCarry

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_3_3_1

section
attribute [local simp] _root_.OSR.Toolkit.sin3_2 _root_.OSR.Toolkit.sin3_1 _root_.OSR.Toolkit.sin2_1 _root_.OSR.Toolkit.sin1_2 _root_.OSR.Toolkit.complex_sin_one_ne_zero _root_.OSR.Toolkit.logThree _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.cos3_2 _root_.OSR.Toolkit.cos3_1 _root_.OSR.Toolkit.cos2_1 _root_.OSR.Toolkit.cos1_2 _root_.OSR.Toolkit.cos1_1 _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.complex,
    substEnv, substAt, recEnv, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [show CRule.x $r:ident = "x" from rfl, Function.update, $e:ident, Complex.tan_eq_sin_div_cos])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply And.intro
       all_goals first | (apply _root_.OSR.Rubi.S4_3_9.nearNonzero; fun_prop; norm_num) | assumption | (filter_upwards with w; simp)))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem r4331c27_algebra {K : Type} [Field K] (a b A B w z : K)
    (g : a^2+b^2 ≠ 0) (hn : a+b*z ≠ 0) :
    ((w * (A + (B * z))) * ((a + (b * z)))⁻¹) = (((1 * (((a ^ 2) + (b ^ 2)))⁻¹) * (w * (((a * A) + (b * B)) + ((-1 * ((A * b) + ((-1 * a) * B))) * z)))) + (((b * ((A * b) + ((-1 * a) * B))) * (((a ^ 2) + (b ^ 2)))⁻¹) * ((w * (1 + (z ^ 2))) * ((a + (b * z)))⁻¹))) := by
  generalize hL : a+b*z = L at hn ⊢
  generalize hP : a^2+b^2 = P at g ⊢
  field_simp [g,hn]
  subst L P
  ring

theorem rule27_real : rule27.Holds .real := by
  apply Toolkit.holds_of_two_constant_residuals rule27.body (rule27.integrals[0]!).2 (rule27.integrals[1]!).2 (S4.lp40ElementaryProofs_coeff1 rule27.result) (S4.lp40ElementaryProofs_coeff2 rule27.result) (by decide) (by decide)
  intro env guards t h
  have g := guards _ (show rule27.conditions[1]! ∈ rule27.conditions by simp [rule27])
  norm_num [rule27, Cond.Holds, Defined, eval, Interp.real] at g
  norm_num [rule27, S4.lp40ElementaryProofs_coeff1, S4.lp40ElementaryProofs_coeff2, Toolkit.lp40ElementaryProofs_leftFactor, Defined, eval, Interp.real, g] at h ⊢
  have hn := h.2.2
  and_intros <;> try first | exact hn | exact h.1.1.1 | exact h.1.1.2
  obtain ⟨n, hInt, _⟩ := h.1.1.2
  simp only [hInt]
  convert r4331c27_algebra (env "a") (env "b") (env "A") (env "B") ((env "c" + env "d" * Real.tan (env "e" + env "f"*t)) ^ n) (Real.tan (env "e" + env "f"*t)) g hn using 1
  ring

theorem rule27_complex : rule27.Holds .complex := by
  apply Toolkit.holds_of_two_constant_residuals rule27.body (rule27.integrals[0]!).2 (rule27.integrals[1]!).2 (S4.lp40ElementaryProofs_coeff1 rule27.result) (S4.lp40ElementaryProofs_coeff2 rule27.result) (by decide) (by decide)
  intro env guards t h
  have g := guards _ (show rule27.conditions[1]! ∈ rule27.conditions by simp [rule27])
  norm_num [rule27, Cond.Holds, Defined, eval, Interp.complex] at g
  norm_num [rule27, S4.lp40ElementaryProofs_coeff1, S4.lp40ElementaryProofs_coeff2, Toolkit.lp40ElementaryProofs_leftFactor, Defined, eval, Interp.complex, g] at h ⊢
  have hn := h.2.2
  and_intros <;> try first | exact hn | exact h.1.1.1 | exact h.1.1.2
  obtain ⟨n, hInt, _⟩ := h.1.1.2
  simp only [hInt]
  convert r4331c27_algebra (env "a") (env "b") (env "A") (env "B") ((env "c" + env "d" * Complex.tan (env "e" + env "f"*t)) ^ n) (Complex.tan (env "e" + env "f"*t)) g hn using 1
  ring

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
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S4_3_1_2.listRule23
  _root_.OSR.Rubi.S4_3_10.rule5_listRule5
  _root_.OSR.Rubi.S4_3_1_1.rule1_listRule1
  _root_.OSR.Rubi.S4_3_1_1.rule12
  _root_.OSR.Rubi.S4_3_1_1.rule8
  _root_.OSR.Rubi.S4_3_2_1.rule8
  _root_.OSR.Rubi.S4_3_4_1.rule13
  _root_.OSR.Rubi.S4_3_4_1.rule3
  _root_.OSR.Rubi.S4_3_4_2.rule1
  _root_.OSR.Rubi.S4_3_4_2.rule15_listRule15
  _root_.OSR.Rubi.S4_3_4_2.rule4
  _root_.OSR.Rubi.S4_3_1_1.rule13
  _root_.OSR.Rubi.S4_3_2_1.rule23
  _root_.OSR.Rubi.S4_3_2_1.rule7
  _root_.OSR.Rubi.S4_3_4_1.rule12
  _root_.OSR.Rubi.S4_3_4_1.rule4
  _root_.OSR.Rubi.S4_3_4_2.rule14
  _root_.OSR.Rubi.S4_3_9.rule1
  _root_.OSR.Rubi.S4_3_4_2.rule2
  _root_.OSR.Rubi.S4_3_9.rule16
  _root_.OSR.Rubi.S4_3_9.rule2
  _root_.OSR.Rubi.S4_3_9.rule15
  _root_.OSR.Rubi.S4_3_3_1.rule4
  _root_.OSR.Rubi.S4_3_9.rule21
  _root_.OSR.Rubi.S4_3_9.rule22
  _root_.OSR.Rubi.S4_3_4_2.rule7_listRule7
  _root_.OSR.Rubi.S4_3_11.rule23_listRule19
  _root_.OSR.Rubi.S4_3_11.rule24
  _root_.OSR.Rubi.S4_3_4_2.rule6_listRule6
  _root_.OSR.Rubi.S4_3_1_2.rule1
  _root_.OSR.Rubi.S4_3_2_1.rule24
  _root_.OSR.Rubi.S4_3_3_1.rule19_listRule18
  _root_.OSR.Rubi.S4_3_3_1.rule5
  _root_.OSR.Rubi.S4_3_4_1.rule14
  _root_.OSR.Rubi.S4_3_4_1.rule15
  _root_.OSR.Rubi.S4_3_4_2.rule3
  _root_.OSR.Rubi.S4_3_9.rule19
  _root_.OSR.Rubi.S4_3_1_2.rule23
  _root_.OSR.Rubi.S4_3_4_1.rule2
  _root_.OSR.Rubi.S4_3_4_1.rule1
  _root_.OSR.Rubi.S4_3_9.rule20
  _root_.OSR.Rubi.S4_3_2_3.rule5
  _root_.OSR.Toolkit.crossSum
  _root_.OSR.Rubi.S4_3_3_1.rule13
  _root_.OSR.Rubi.S4_3_2_1.rule46
  _root_.OSR.Rubi.S4_3_2_1.rule49
  _root_.OSR.Rubi.S4_3_2_1.rule51
  _root_.OSR.Rubi.S4_3_3_1.rule18
  _root_.OSR.Rubi.S4_3_4_2.rule5
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.3.3.1 #27: splitting into two integrals. -/
theorem r4331c27_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" rule27.conditions rule27.body
      rule27.result rule27.integrals := by
  intro env hcs t hF
  simp [rule27, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb50 := K.ne_of_closed_neg_one hb5.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  generalize P.pow (c + d * I.tan (e + f * t)) n = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : c + d * tn = z2 at *
  generalize hz5 : a + b * tn = z5 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + d ^ 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2 hz5
  clear hn1 hn2 hn3 hb20 hb50
  grind

theorem rule27_fractional_real : rule27.HoldsF .real :=
  r4331c27_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.hasDerivAt_real_interp_tan_linear

theorem rule27_fractional_complex : rule27.HoldsF .complex :=
  r4331c27_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.hasDerivAt_complex_interp_tan_linear

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule31_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule31.x rule31.conditions rule31.body rule31.result
      rule31.integrals rule31.substs :=
  antiderivSubstHoldsF_pair (by decide) (.tan A) fun env hc => by
    have h0f : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have h0B : env "B" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 8) rfl))
    have he : env "A" ^ 2 + env "B" ^ 2 = 0 := by simpa [evalF, K.pow_two] using (hc _
      (List.mem_of_getElem? (i := 2) rfl)).2.2
    have h0A : env "A" ≠ 0 := fun h => h0B (by simpa [h] using he)
    have fr := Frame.affine (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.pow_int (z := 2) K (.var (m := "A") (by decide) (by
      decide)) h0A (.int 2) (by
          push_cast
          ring))
      (.inv K (.var (m := "f") (by decide) (by decide)) h0f))
    refine ⟨_, _, _, _, fr.line_self _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.ne_of_tan A (by decide) hF
    have hφ0 := (fr.arg _ (.update v)).2.trans (congrArg (fun w => env "e" + env "f" * w)
      (Function.update_self ..))
    have hq0 := (TrigPair.tan (P := P) A).square u hcos
    have hr1 : (env "A" + env "B" * I.tan u) * (env "A" - env "B" * I.tan u) = env "A" ^ 2 * I.cos
      u ^ (-2 : ℤ) := by
      linear_combination -I.tan u ^ 2 * he + env "A" ^ 2 * hq0
    have hr0 : (env "A" + env "B" * I.tan u) ≠ 0 :=
      left_ne_zero_of_mul (hr1 ▸ mul_ne_zero (pow_ne_zero 2 h0A) (zpow_ne_zero _ hcos))
    refine ⟨hcos, hcos, (env "A" + env "B" * I.tan u), (env "A"), 1, hr0, h0A, one_ne_zero, by rw
      [zpow_zero, zpow_zero], fun N ha hb hc' ht hφ => ⟨0, 2, ?_, ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.spot_of v (1 * I.tan u) (I.tan u) (by rw [one_mul, one_mul])
    have hy : Function.update env "x" (1 * I.tan u) "x" = I.tan u := (Function.update_self
      ..).trans (one_mul _)
    have hT : evalF I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul
      (.var "f") (.var "x")))) = I.tan u := congrArg (I.tan) hφ
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have g1 : (env "A" + ((((-1 : ℤ) : 𝕜) * env "B") * (1 * I.tan u))) = N.mon (-1) 2 (-2) 0 :=
      N.mon_of_mul ha (by
          rw [hb]
          push_cast
          simp only [zpow_ofNat]
          linear_combination -I.tan u ^ 2 * he)
      hq
    have g2 : (env "A" + (env "B" * I.tan u)) = N.mon 1 0 0 0 := N.mon_self ha
    have vg2 : evalF I P (Function.update env "x" v) (.app2 .add (.var "A") (.app2 .mul (.var "B")
      (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) = _ := (congrArg (fun
      w => (env "A" + (env "B" * I.tan w))) hφ).trans g2
    exact Mono.congr (.right (.absorb_one vg2 (.of_agree (.app2 _ (.pow (.app2 _ (S.var (by
      decide)) (.app2 _ (S.var (by decide)) (.to_var (hT.trans hy.symm)))) (S.var (by decide)) (by
      decide)) (.pow (.app2 _ (S.var (by decide)) (.app2 _ (S.var (by decide)) (.to_var (hT.trans
      hy.symm)))) (S.var (by decide)) (by decide))))) (.pow K ⟨⟨trivial, ⟨⟨trivial, trivial⟩,
      trivial⟩⟩, g1⟩ (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rule31_fractional_complex : CRule.HoldsF rule31 .complex :=
  rule31_substF PowerCalc.complex FunCalc.complex

end

end OSR.Rubi.S4_3_3_1
