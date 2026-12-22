module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C4.S4.Lemmas
public import OSR.Rubi.C4.S4_3_10.Stated
public import OSR.Rubi.C4.S4_3_11.Stated
public import OSR.Rubi.C4.S4_3_1_1.Stated
public import OSR.Rubi.C4.S4_3_1_2.Stated
public import OSR.Rubi.C4.S4_3_1_3.Stated
public import OSR.Rubi.C4.S4_3_2_1.Stated
public import OSR.Rubi.C4.S4_3_2_3.Stated
public import OSR.Rubi.C4.S4_3_3_1.Stated
public import OSR.Rubi.C4.S4_3_4_1.Stated
public import OSR.Rubi.C4.S4_3_4_2.Stated
public import OSR.Rubi.C4.S4_3_9.Proofs1
public import OSR.Rubi.C4.S4_3_9.Stated
public import OSR.Rubi.Stated.Common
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

/-! # Rubi section 4.3.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_3_1_3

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
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_complex_neg_three
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem scaled_sub {K : Type} [Field K] (w y z s : K) (n m : ℤ)
    (hs : s ≠ 0) (hy : y = z*s) :
    s^(m-n)*w*y^n = s^m*w*z^n := by
  rw [hy, mul_zpow, zpow_sub₀ hs]
  field_simp [zpow_ne_zero n hs]

theorem rule3_real : rule3.Holds .real := by
  apply S4.lp41ElementaryAlgebra_replace_one
  intro env guards t h
  norm_num [rule3, Defined, eval, Interp.real, Fn.csc] at h ⊢
  obtain ⟨weight,hs,k,hk,hz⟩ := h
  have prod : env "a" * Real.cos (env "e" + env "f" * t) + env "b" * Real.sin (env "e" + env "f" * t) = (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) * Real.cos (env "e" + env "f" * t) := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hs]
  have hn := S4.numerator_iff hs prod hz
  refine ⟨⟨⟨weight,⟨k,hk,hn⟩⟩,⟨k,hk,fun _ => hs⟩,?_⟩,?_⟩
  · simpa [hk] using zpow_ne_zero k hs
  · simp only [hk]
    exact S4.scaled_div _ _ _ _ k hs prod

theorem rule5_real : rule5.Holds .real := by
  apply S4.lp41ElementaryAlgebra_replace_one
  intro env guards t h
  norm_num [rule5, Defined, eval, Interp.real, Fn.csc] at h ⊢
  obtain ⟨⟨⟨m,hm,_⟩,weight⟩,hs,k,hk,hz⟩ := h
  have prod : env "a" * Real.cos (env "e" + env "f" * t) + env "b" * Real.sin (env "e" + env "f" * t) = (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) * Real.cos (env "e" + env "f" * t) := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hs]
  have hn := S4.numerator_iff hs prod hz
  have hmk : intValue? (env "m" + -env "n") = some (m-k) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hm,(intValue?_eq _ _).1 hk]; push_cast; ring)
  refine ⟨⟨⟨⟨m-k,hmk,fun _ => hs⟩,weight⟩,⟨k,hk,hn⟩⟩,?_⟩
  simp only [hmk,hm,hk]
  exact scaled_sub _ _ _ _ k m hs prod

theorem rule5_complex : rule5.Holds .complex := by
  apply S4.lp41ElementaryAlgebra_replace_one
  intro env guards t h
  norm_num [rule5, Defined, eval, Interp.complex, Fn.csc] at h ⊢
  obtain ⟨⟨⟨m,hm,_⟩,weight⟩,hs,k,hk,hz⟩ := h
  have prod : env "a" * Complex.cos (env "e" + env "f" * t) + env "b" * Complex.sin (env "e" + env "f" * t) = (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) * Complex.cos (env "e" + env "f" * t) := by
    rw [Complex.tan_eq_sin_div_cos]
    field_simp [hs]
  have hn := S4.numerator_iff hs prod hz
  have hmk : intValue? (env "m" + -env "n") = some (m-k) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hm,(intValue?_eq _ _).1 hk]; push_cast; ring)
  refine ⟨⟨⟨⟨m-k,hmk,fun _ => hs⟩,weight⟩,⟨k,hk,hn⟩⟩,?_⟩
  simp only [hmk,hm,hk]
  exact scaled_sub _ _ _ _ k m hs prod

theorem rule6_real : rule6.Holds .real := by
  apply S4.lp41ElementaryAlgebra_replace_one
  intro env guards t h
  norm_num [rule6, Defined, eval, Interp.real, Fn.csc] at h ⊢
  obtain ⟨⟨⟨m,hm,_⟩,weight⟩,hs,k,hk,hz⟩ := h
  have prod : env "a" * Real.sin (env "e" + env "f" * t) + env "b" * Real.cos (env "e" + env "f" * t) = (env "a" + env "b" * Real.cot (env "e" + env "f" * t)) * Real.sin (env "e" + env "f" * t) := by
    rw [Real.cot_eq_cos_div_sin]
    field_simp [hs]
  have hn := S4.numerator_iff hs prod hz
  have hmk : intValue? (env "m" + -env "n") = some (m-k) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hm,(intValue?_eq _ _).1 hk]; push_cast; ring)
  refine ⟨⟨⟨⟨m-k,hmk,fun _ => hs⟩,weight⟩,⟨k,hk,hn⟩⟩,?_⟩
  simp only [hmk,hm,hk]
  exact scaled_sub _ _ _ _ k m hs prod

theorem rule6_complex : rule6.Holds .complex := by
  apply S4.lp41ElementaryAlgebra_replace_one
  intro env guards t h
  norm_num [rule6, Defined, eval, Interp.complex, Fn.csc] at h ⊢
  obtain ⟨⟨⟨m,hm,_⟩,weight⟩,hs,k,hk,hz⟩ := h
  have prod : env "a" * Complex.sin (env "e" + env "f" * t) + env "b" * Complex.cos (env "e" + env "f" * t) = (env "a" + env "b" * Complex.cot (env "e" + env "f" * t)) * Complex.sin (env "e" + env "f" * t) := by
    rw [Complex.cot_eq_cos_div_sin]
    field_simp [hs]
  have hn := S4.numerator_iff hs prod hz
  have hmk : intValue? (env "m" + -env "n") = some (m-k) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hm,(intValue?_eq _ _).1 hk]; push_cast; ring)
  refine ⟨⟨⟨⟨m-k,hmk,fun _ => hs⟩,weight⟩,⟨k,hk,hn⟩⟩,?_⟩
  simp only [hmk,hm,hk]
  exact scaled_sub _ _ _ _ k m hs prod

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
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.3.1.3 #2: rewriting as the same integral. -/
theorem rubi4313r2_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule2.conditions
      rule2.body rule2.result
      rule2.integrals := by
  intro env hcs t hF
  simp [rule2, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rule2_fractional_real : rule2.HoldsF .real :=
  rubi4313r2_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule2_fractional_complex : rule2.HoldsF .complex :=
  rubi4313r2_holdsF Interp.complex PowerExt.complex PowerCalc.complex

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

theorem real_cotne (z : ℝ) (h : Interp.real.fnDefined .cot z) : Interp.real.sin z ≠ 0 := h

theorem complex_cotne (z : ℂ) (h : Interp.complex.fnDefined .cot z) : Interp.complex.sin z
  ≠ 0 := h

/-- 4.3.1.3 #5: rewriting as another integral. -/
theorem r4313c5_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    AntiderivRecHoldsF I P "x" rule5.conditions rule5.body
      rule5.result rule5.integrals := by
  intro env hcs t hF
  simp [rule5, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env
    "p" = p at *
  obtain ⟨k, hk⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  have hc : ∀ᶠ x in 𝓝 t, I.cos (e + f * x) ≠ 0 := hb3.mono fun x h => tri.2.2.2.2 _ h
  have e1 (z : 𝕜) (h : I.cos z ≠ 0) :
      a + b * I.tan z = (a * I.cos z + b * I.sin z) * (I.cos z)⁻¹ := by
    rw [tri.1]
    field_simp
  refine ⟨⟨⟨hb1.mono fun x h => by simpa using K.defined_add_int (-k) h, hb2⟩,
    (hb4.and hc).mono fun x h => K.int_defined _ k
      (left_ne_zero_of_mul (e1 _ h.2 ▸ K.ne_zero _ _ h.1))⟩, fun Φ h1 => ?_⟩
  refine h1.congr_deriv ?_
  have hc0 := hc.self_of_nhds
  have h3 := zpow_ne_zero k hc0
  rw [e1 _ hc0, K.pow_eq (p := m) (-k) hc0 (by push_cast; ring)]
  simp only [K.pow_int, mul_zpow, inv_zpow, zpow_neg]
  ring

theorem rule5_fractional_real : rule5.HoldsF .real :=
  r4313c5_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_quotients

theorem rule5_fractional_complex : rule5.HoldsF .complex :=
  r4313c5_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_quotients

/-- 4.3.1.3 #6: rewriting as another integral. -/
theorem r4313c6_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cot : ∀ z, I.fn .cot z = I.cos z * (I.sin z)⁻¹)
    (cotne : ∀ z, I.fnDefined .cot z → I.sin z ≠ 0) :
    AntiderivRecHoldsF I P "x" rule6.conditions rule6.body
      rule6.result rule6.integrals := by
  intro env hcs t hF
  simp [rule6, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env
    "p" = p at *
  obtain ⟨k, hk⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  have hc : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := hb3.mono fun x h => cotne _ h
  have e1 (z : 𝕜) (h : I.sin z ≠ 0) :
      a + b * I.fn .cot z = (a * I.sin z + b * I.cos z) * (I.sin z)⁻¹ := by
    rw [cot]
    field_simp
  refine ⟨⟨⟨hb1.mono fun x h => by simpa using K.defined_add_int (-k) h, hb2⟩,
    (hb4.and hc).mono fun x h => K.int_defined _ k
      (left_ne_zero_of_mul (e1 _ h.2 ▸ K.ne_zero _ _ h.1))⟩, fun Φ h1 => ?_⟩
  refine h1.congr_deriv ?_
  have hc0 := hc.self_of_nhds
  have h3 := zpow_ne_zero k hc0
  rw [e1 _ hc0, K.pow_eq (p := m) (-k) hc0 (by push_cast; ring)]
  simp only [K.pow_int, mul_zpow, inv_zpow, zpow_neg]
  ring

theorem rule6_fractional_real : rule6.HoldsF .real :=
  r4313c6_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_cot_eq real_cotne

theorem rule6_fractional_complex : rule6.HoldsF .complex :=
  r4313c6_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_cot_eq complex_cotne

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule1_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : FunCalc I) :
    AntiderivSubstHoldsF I P rule1.x rule1.conditions rule1.body rule1.result
      rule1.integrals rule1.substs :=
  antiderivSubstHoldsF_pair (by decide) (.tan A) fun env hc => by
    have h0f : env "f" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have h0b : env "b" ≠ 0 := value_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))
    obtain ⟨jm, hm⟩ := even_param K (n := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have fr := Frame.affine (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.var (m := "b") (by decide) (by decide)) (.inv K (.var (m
      := "f") (by decide) (by decide)) h0f))
    refine ⟨_, _, _, _, fr.line_scaled (.var (m := "b") (by decide) (by decide)) h0b _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.ne_of_tan A (by decide) hF
    have hsin : I.sin u ≠ 0 := fr.ne_of_pow K (o₂ := .sin) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hcos, hcos, 1, env "b", I.tan u, one_ne_zero, h0b, (A.tan_eq u ▸ mul_ne_zero hsin
      (inv_ne_zero hcos)), rfl, fun N ha hb hc' ht hφ => ⟨0, 2, ?_, ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.spot_of v (env "b" * I.tan u) (env "b" * I.tan u) (one_mul _)
    have hy : Function.update env "x" (env "b" * I.tan u) "x" = env "b" * I.tan u :=
      Function.update_self ..
    have hT : evalF I P (Function.update env "x" v) (.app2 .mul (.var "b") (.app1 .tan (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "b" * I.tan u := congrArg (fun w => env
      "b" * I.tan w) hφ
    have fx : Function.update env "x" (env "b" * I.tan u) "x" = N.mon 0 1 0 1 :=
      (Function.update_self ..).trans (by simp [Bases.mon, ha, hb, ht, mul_comm])
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : env "b" ^ 2 + (env "b" * I.tan u) ^ 2 = N.mon 0 2 (-2) 0 := N.mon_of (by
          rw [hb]
          simp only [zpow_ofNat]
          ring)
      hq
    have vsin : evalF I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.mon 0 0 1 1 := (congrArg I.sin hφ).trans (by
          rw [A.sin_tan _ hcos]
          simp [Bases.mon, hc', ht, mul_comm])
    exact Mono.congr (.right (.left (.absorb (m := "m") K vsin hm (.of_agree (.pow (.app2 _ (S.var
      (by decide)) (.to_var (hT.trans hy.symm))) (S.var (by decide)) (by decide)))) (.pow K (.var fx)
      (S.int_var (m := "m") hm (by decide)))) (.pow K (.pow K (.add_square_var K hy (S.square (m :=
      "b") K (by decide)) q1) (.add (.half K (S.int_var (m := "m") hm (by decide)) (jm) (by ring))
      (.lit 1))) (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rule1_fractional_real : CRule.HoldsF rule1 .real :=
  rule1_substF PowerCalc.real FunCalc.real

theorem rule1_fractional_complex : CRule.HoldsF rule1 .complex :=
  rule1_substF PowerCalc.complex FunCalc.complex

end

end OSR.Rubi.S4_3_1_3
