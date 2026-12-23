module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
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
public import OSR.Rubi.C4.S4_5.Lemmas
public import OSR.Rubi.C4.S4_5_2_1.Stated
public import OSR.Rubi.C4.S4_5_2_2.Stated
public import OSR.Rubi.C4.S4_5_3_1.Stated
public import OSR.Rubi.C4.S4_5_4_1.Stated
public import OSR.Rubi.C4.S4_5_4_2.Stated
public import OSR.Rubi.C4.S4_5_7.Stated
public import OSR.Rubi.C4.S4_5_9.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction
public import OSR.Toolkit.Trigonometric
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.WeakerConditions
public import OSRTest.Calculus
public import OSR.Toolkit.CosecantReduction
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.ConstantAngle

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_5_2_2

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus
set_option maxHeartbeats 170000

theorem rule27_source_real : rule27_source.Holds .real := by
  apply Toolkit.pointwise rule27_source.body (rule27_source.integrals[0]!).2 (rule27_source.integrals[1]!).2 (Toolkit.firstCoeff rule27_source.result) (Toolkit.secondCoeff rule27_source.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rule27_source.conditions[0]! ∈ rule27_source.conditions by simp [rule27_source])
  have g1 := guards _ (show rule27_source.conditions[1]! ∈ rule27_source.conditions by simp [rule27_source])
  clear guards
  norm_num [rule27_source, Toolkit.firstCoeff, Toolkit.secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.csc] at g0 g1 hw ⊢
  generalize Real.sin (env "e" + env "f" * w) = sn at *
  simp only [← inv_pow] at *
  generalize sn⁻¹ = s at *
  generalize env "a" = a at *
  generalize env "b" = b at *
  generalize env "c" = c at *
  generalize env "d" = d at *
  try casesm* _ ∧ _
  have hs : Real.sqrt (a + b * s) ^ 2 = a + b * s := Real.sq_sqrt (by assumption)
  generalize Real.sqrt (a + b * s) = u at *
  generalize hK : b*c + -(a*d) = k at *
  generalize hD : c+d*s = v at *
  have kn : k ≠ 0 := by assumption
  have vn : v ≠ 0 := by assumption
  have un : u ≠ 0 := by assumption
  repeat' apply And.intro
  all_goals first | assumption | (field_simp [kn,vn,un]; grobner)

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
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem values (g s X Y : ℝ) (m n p : ℤ) (hs : s ≠ 0) (hg : g^(m+n) ≠ 0) :
    (g*s⁻¹)^p * X^m * Y^n =
      (g^(m+n))⁻¹ * ((g*s⁻¹)^(m+n+p) * (s*X)^m * (s*Y)^n) := by
  have hsplit : g^(m+n+p) = g^(m+n)*g^p := by
    by_cases hz : g=0
    · have hmn : m+n=0 := by
        by_contra hn
        simp [hz, zero_zpow _ hn] at hg
      simp [hmn]
    · exact zpow_add₀ hz _ _
  simp only [mul_zpow, inv_zpow, hsplit, zpow_add₀ hs (m+n) p, zpow_add₀ hs m n]
  field_simp

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_5_2_2_r39 with non-degeneracy conditions (numerically checked) -/
def rule39_nondegenerate : CRule where
  id := "integration.rubi_4_5_2_2_r39_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "g") (.app2 .add (.var "m") (.var "n"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p"))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "p", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "m"),
    .int (.var "n"),
    .ne (.pow (.var "g") (.app2 .add (.var "m") (.var "n"))) (.int 0)]
  priority := 13528
  description := "RUBI 4.5.2.2 #39"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n:39" "4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n.m#39"

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule39_nondegenerate_real : rule39_nondegenerate.Holds .real := by
  refine SymDeriv.antiderivRec_lin1_def rule39_nondegenerate.body (rule39_nondegenerate.integrals[0]!).2
    (.app2 .mul (.int 1) (.pow (.pow (.var "g") (.app2 .add (.var "m") (.var "n"))) (.int (-1)))) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rule39_nondegenerate, Defined, eval, Interp.real, hm] at h
  have em := (intValue?_eq _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rule39_nondegenerate, Defined, eval, Interp.real, hn] at h
  have en := (intValue?_eq _ _).mp hn
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rule39_nondegenerate, Defined, eval, Interp.real, hp] at h
  have ep := (intValue?_eq _ _).mp hp
  have hmn : intValue? (env "m" + env "n") = some (m+n) :=
    (intValue?_eq _ _).mpr (by simp [em,en])
  have hmnp : intValue? (env "m" + env "n" + env "p") = some (m+n+p) :=
    (intValue?_eq _ _).mpr (by simp [em,en,ep])
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have hg := hcs (rule39_nondegenerate.conditions[3]!) (by simp [rule39_nondegenerate])
  norm_num [rule39_nondegenerate, Cond.Holds, Defined, eval, Interp.real, hmn] at hg
  refine ⟨?_,?_,?_⟩
  · simpa [Defined, eval, Interp.real, hmn, im] using hg
  · filter_upwards [hF] with v h
    simp [rule39_nondegenerate, Defined, eval, Interp.real, hp, hm, hn, hmnp, Fn.csc, one_div] at h ⊢
    let S := Real.sin (env "e"+env "f"*v)
    have hs : S ≠ 0 := by unfold S; tauto
    have base (a b : ℝ) : b+a*S = S*(a+b*S⁻¹) := by field_simp; ring
    have positiveSplit : m+n+p < 0 → env "g" ≠ 0 := by
      intro hneg hz
      have hsum : m+n=0 := by
        by_contra hne
        simp [hz, zero_zpow _ hne] at hg
      have hpneg : p<0 := by omega
      grind -ring
    simp only [show Real.sin (env "e"+env "f"*v) = S from rfl] at h ⊢
    simp only [base (env "a") (env "b"), base (env "c") (env "d"), mul_eq_zero, not_or]
    grind -ring
  · let S := Real.sin (env "e"+env "f"*t)
    have ht := hF.self_of_nhds
    simp [rule39_nondegenerate, Defined, eval, Interp.real, hm, hn, hp] at ht
    have hs : S ≠ 0 := by unfold S; tauto
    have base (a b : ℝ) : b+a*S = S*(a+b*S⁻¹) := by field_simp; ring
    simp [rule39_nondegenerate, eval, Interp.real, im, hmn, hmnp, hm, hn, hp, Fn.csc, one_div]
    change (env "g"*S⁻¹)^p * (env "a"+env "b"*S⁻¹)^m * (env "c"+env "d"*S⁻¹)^n = _
    simp only [show Real.sin (env "e"+env "f"*t) = S from rfl, base (env "a") (env "b"), base (env "c") (env "d")]
    exact values (env "g") S (env "a"+env "b"*S⁻¹) (env "c"+env "d"*S⁻¹)
      m n p hs hg.2

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_nine _root_.OSR.Toolkit.intValue_real_eight _root_.OSR.Toolkit.intValue_real_seven _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_five _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_eight _root_.OSR.Toolkit.intValue_real_neg_seven _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_five _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
local macro "source_norm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident, $e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.real, recEnv, substEnv,
    substAt, List.lookup, _root_.OSR.Fn.sec, _root_.OSR.Fn.csc, _root_.OSR.Fn.coth, _root_.OSR.Fn.csch, _root_.OSR.Fn.sech, Real.sin_pi_div_six,
    Real.cos_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.sin_two_mul,
    Real.sqrt_pos, Real.tan_eq_sin_div_cos] )
local macro "on_source" r:ident e:ident : tactic =>
  `(tactic| (source_norm $r:ident $e:ident <;> (repeat' constructor) <;> first | positivity | linarith | nlinarith))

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
/-- 4.5.2.2 #44: rewriting as the same integral. -/
theorem rubi4522r44_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule44.conditions
      rule44.body rule44.result
      rule44.integrals := by
  intro env _ t hF
  simp [rule44, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule44_fractional_real : rule44.HoldsF .real :=
  rubi4522r44_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule44_fractional_complex : rule44.HoldsF .complex :=
  rubi4522r44_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S4_5_9.rule1
  _root_.OSR.Rubi.S4_5_3_1.rule14_listRule14
  _root_.OSR.Rubi.S4_5_3_1.rule33
  _root_.OSR.Rubi.S4_5_3_1.rule7
  _root_.OSR.Rubi.S4_5_4_1.rule7
  _root_.OSR.Rubi.S4_5_4_2.rule10
  _root_.OSR.Rubi.S4_5_4_2.rule27
  _root_.OSR.Rubi.S4_5_4_2.rule3
  _root_.OSR.Rubi.S4_5_2_2.rule39
  _root_.OSR.Rubi.S4_5_3_1.rule22_listRule22
  _root_.OSR.Rubi.S4_5_3_1.rule26
  _root_.OSR.Rubi.S4_5_3_1.rule34_listRule34
  _root_.OSR.Rubi.S4_5_3_1.rule43_listRule43
  _root_.OSR.Rubi.S4_5_3_1.rule8
  _root_.OSR.Rubi.S4_5_4_1.rule1
  _root_.OSR.Rubi.S4_5_4_2.rule2
  _root_.OSR.Rubi.S4_5_4_2.rule20_listRule20
  _root_.OSR.Rubi.S4_5_4_2.rule28
  _root_.OSR.Rubi.S4_5_4_2.rule4
  _root_.OSR.Rubi.S4_5_4_2.rule9
  _root_.OSR.Rubi.S4_5_9.rule2
  _root_.OSR.Rubi.S4_5_9.rule12
  _root_.OSR.Rubi.S4_5_2_2.rule1
  _root_.OSR.Rubi.S4_5_3_1.rule12
  _root_.OSR.Rubi.S4_5_3_1.rule27_listRule27
  _root_.OSR.Rubi.S4_5_3_1.rule4
  _root_.OSR.Rubi.S4_5_4_1.rule16
  _root_.OSR.Rubi.S4_5_4_1.rule2
  _root_.OSR.Rubi.S4_5_4_1.rule3
  _root_.OSR.Rubi.S4_5_4_2.rule1
  _root_.OSR.Rubi.S4_5_4_2.rule19_listRule19
  _root_.OSR.Rubi.S4_5_4_2.rule31
  _root_.OSR.Rubi.S4_5_4_2.rule32
  _root_.OSR.Rubi.S4_5_9.rule11
  _root_.OSR.Rubi.S4_5_3_1.rule15
  _root_.OSR.Rubi.S4_5_3_1.rule29
  _root_.OSR.Rubi.S4_5_3_1.rule30
  _root_.OSR.Rubi.S4_5_3_1.rule6
  _root_.OSR.Rubi.S4_5_4_1.rule14
  _root_.OSR.Rubi.S4_5_4_1.rule5
  _root_.OSR.Rubi.S4_5_4_2.rule11
  _root_.OSR.Rubi.S4_5_4_2.rule18
  _root_.OSR.Rubi.S4_5_4_2.rule21
  _root_.OSR.Rubi.S4_5_4_2.rule22
  _root_.OSR.Rubi.S4_5_4_2.rule34
  _root_.OSR.Rubi.S4_5_4_2.rule5
  _root_.OSR.Rubi.S4_5_4_2.rule6
  _root_.OSR.Rubi.S4_5_3_1.rule1
  _root_.OSR.Rubi.S4_5_3_1.rule23
  _root_.OSR.Rubi.S4_5_3_1.rule39
  _root_.OSR.Rubi.S4_5_4_1.rule15
  _root_.OSR.Rubi.S4_5_4_2.rule12
  _root_.OSR.Rubi.S4_5_4_2.rule17
  _root_.OSR.Rubi.S4_5_4_2.rule23_listRule23
  _root_.OSR.Rubi.S4_5_4_2.rule24_listRule24
  _root_.OSR.Rubi.S4_5_4_2.rule33
  _root_.OSR.Rubi.S4_5_4_2.rule15_listRule15
  _root_.OSR.Rubi.S4_5_4_2.rule16_listRule16
  _root_.OSR.Rubi.S4_5_3_1.rule18
  _root_.OSR.Rubi.S4_5_3_1.rule2
  _root_.OSR.Rubi.S4_5_4_1.rule6
  _root_.OSR.Rubi.S4_5_4_2.rule25
  _root_.OSR.Rubi.S4_5_4_2.rule26
  _root_.OSR.Rubi.S4_5_2_1.rule15
  _root_.OSR.Rubi.S4_5_2_1.rule16
  _root_.OSR.Rubi.S4_5_2_1.rule20
  _root_.OSR.Rubi.S4_5_2_1.rule21
  _root_.OSR.Rubi.S4_5_4_1.rule12
  _root_.OSR.Rubi.S4_5_4_1.rule13
  _root_.OSR.Rubi.S4_5_4_1.rule20
  _root_.OSR.Rubi.S4_5_4_1.rule21
  _root_.OSR.Rubi.S4_5_7.rule23
  _root_.OSR.Rubi.S4_5_7.rule24
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.5.2.2 #39: rewriting as another integral. -/
theorem rubi4522r39Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (cscne : ∀ z, I.fnDefined .csc z → I.sin z ≠ 0) :
    AntiderivRecHoldsF I P "x" rule39_nondegenerate.conditions
      rule39_nondegenerate.body
      rule39_nondegenerate.result rule39_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule39_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨i, hi⟩, ⟨j, hj⟩, hg1, hg2⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hi
  obtain rfl := (I.toInt?_eq _ _).1 hj
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.fn .csc (e + f * x)) p := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn .csc (e + f * x)) i := by tauto
  have hb3 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * I.fn .csc (e + f * x)) j := by tauto
  have hb4 : ∀ᶠ x in 𝓝 t, I.fnDefined .csc (e + f * x) := by tauto
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := hb4.mono fun x h => cscne _ h
  have e1 (a b z : 𝕜) (h : I.sin z ≠ 0) :
      a + b * I.fn .csc z = (b + a * I.sin z) * (I.sin z)⁻¹ := by
    rw [tri.2.2.1]
    field_simp
    ring
  have hb5 : ∀ᶠ x in 𝓝 t, P.powDefined (b + a * I.sin (e + f * x)) i :=
    (hb2.and hs).mono fun x h => K.int_defined _ _
      (left_ne_zero_of_mul (e1 _ _ _ h.2 ▸ K.ne_zero _ _ h.1))
  have hb6 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c * I.sin (e + f * x)) j :=
    (hb3.and hs).mono fun x h => K.int_defined _ _
      (left_ne_zero_of_mul (e1 _ _ _ h.2 ▸ K.ne_zero _ _ h.1))
  have hb7 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.fn .csc (e + f * x)) (i + j + p) :=
    hb1.mono fun x h => K.defined_of_eq (i + j) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hs0 := hs.self_of_nhds
  have h10 := K.ne_zero _ _ hb1.self_of_nhds
  have hg0 := left_ne_zero_of_mul h10
  rw [e1 _ _ _ hs0, e1 _ _ _ hs0, K.pow_eq (p := p) (i + j) h10 (by push_cast; ring),
    show (i : 𝕜) + j = ((i + j : ℤ) : 𝕜) by push_cast; ring, tri.2.2.1]
  simp only [K.pow_int, mul_zpow, inv_zpow, zpow_add₀ hs0, zpow_add₀ hg0]
  have h3 := zpow_ne_zero i hg0
  have h4 := zpow_ne_zero j hg0
  field_simp

theorem rule39_nondegenerate_fractional_real : rule39_nondegenerate.HoldsF .real :=
  rubi4522r39Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_quotients Toolkit.real_sin_ne_zero_of_csc_defined

theorem rule39_nondegenerate_fractional_complex : rule39_nondegenerate.HoldsF .complex :=
  rubi4522r39Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_quotients Toolkit.complex_sin_ne_zero_of_csc_defined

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

theorem rule30_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule30.conditions rule30.body rule30.result rule30.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule30, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c,
      env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, ⟨⟨H11, H12⟩, H13⟩, H14⟩ := hF
  replace H10 := H10.resolve_left (Laws.not_int 5 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 3 H10 (by push_cast; ring)
  have hp1 := L.half_pow (v := g * I.fn .csc (e + f * x)) (e := 5 * 2⁻¹) (r := I.root
      (g * I.fn .csc (e + f * x)) 2 * (g * I.fn .csc (e + f * x)) ^ 2) 2 H10
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.half_pow (v := g * I.fn .csc (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (g * I.fn .csc (e + f * x)) 2 * (g * I.fn .csc (e + f * x))) 1 (L.root_pow _ _ hr1
      (L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := fun h => H14 (by
      linear_combination (c + I.fn .csc (e + f * x) * d) * h)
  refine ⟨⟨⟨⟨H13, Or.inr hp2.1⟩, ⟨H13, H12⟩, hn1⟩, ⟨H13, Or.inr hp2.1⟩, ⟨⟨H13, H12⟩, H13⟩, H14⟩,
      ⟨H8, H8⟩, ?_⟩
  have hn3 : c + I.fn .csc (e + f * x) * d ≠ 0 := fun h => H14 (by
      linear_combination I.root (a + b * I.fn .csc (e + f * x)) 2 * h)
  have hn4 : c + d * I.fn .csc (e + f * x) ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (g * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule30_fractional_real : rule30.HoldsF .real := rule30_linear Laws.real

theorem rule30_fractional_complex : rule30.HoldsF .complex := rule30_linear Laws.complex

theorem rule29_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule29.conditions rule29.body rule29.result rule29.integrals := by
  refine L.reduction (derivative% rule29) rfl (by decide) fun env hc x hF => ?_
  simp only [rule29, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c,
      env "d" = d at *
  obtain ⟨H1, hq1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, ⟨⟨H10, H11⟩, H12⟩, H13⟩ := hF
  replace H9 := H9.resolve_left (Laws.not_int 5 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 3 H9 (by push_cast; ring)
  have hp1 := L.half_pow (v := g * I.fn .csc (e + f * x)) (e := 5 * 2⁻¹) (r := I.root
      (g * I.fn .csc (e + f * x)) 2 * (g * I.fn .csc (e + f * x)) ^ 2) 2 H9
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : c + I.fn .csc (e + f * x) * d ≠ 0 := fun h => H13 (by
      linear_combination I.root (a + b * I.fn .csc (e + f * x)) 2 * h)
  have hn2 : c + d * I.fn .csc (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn3 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := fun h => H13 (by
      linear_combination (c + I.fn .csc (e + f * x) * d) * h)
  refine ⟨⟨⟨⟨⟨H12, hr1⟩, H12, H11⟩, H12, hn2⟩, ⟨⟨H12, hr1⟩, H12⟩, ⟨H12, H11⟩, hn3⟩, ⟨mul_ne_zero
      (H7) (H1), mul_ne_zero (H7) (H1)⟩, ?_⟩
  have hn5 : I.fn .csc (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H9)
      (by linear_combination g * h)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H11
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (g * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  have hd_hs1 : X1 ≠ 0 := by
      simp only [ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero,
        pow_eq_zero_iff, not_false_eq_true, or_self, *]
  obtain rfl : g = X2 ^ 2 / X1 := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  obtain rfl : a = -(b * X1) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : b * c + -1 * (-(b * X1) + X3 ^ 2) * d = D1 at *
  generalize eD2 : c + d * X1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule29_fractional_real : rule29.HoldsF .real := rule29_reduction Laws.real

theorem rule29_fractional_complex : rule29.HoldsF .complex := rule29_reduction Laws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule37_reduction [CharZero 𝕜] (L : Laws I P) (W2 : CosecantEdge I) :
    AntiderivRecHoldsF I P "x" rule37.conditions rule37.body rule37.result rule37.integrals := by
  refine L.reduction_near (derivative% rule37) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule37, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H2, H4, hn10⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, ⟨H12, H13⟩, H14⟩ := hF
  replace H13 := H13.resolve_left (Laws.not_int 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H13 (by push_cast; ring)
  have hp1 := L.half_pow (v := c + d * I.fn .csc (e + f * x)) (e := 3 * 2⁻¹) (r := I.root (c + d * I.fn .csc (e + f * x)) 2 * (c + d * I.fn .csc (e + f * x))) 1 H13
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true] at H14 ⊢
  have hn1 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => W2.ne_zero_or L.fn a b e f x H4 hn3 (L.fn.csc_ne _ H9)
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2.2) (by linear_combination 1 * h)
  have hn5 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (c + d * I.fn .csc (e + f * x)) 2 ≠ 0 := by
    rw [show I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (c + d * I.fn .csc (e + f * x)) 2 = I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (c + d * I.fn .csc (e + f * x)) 2 by ring]
    exact mul_ne_zero ((L.root_ne H11 hn5)) ((L.root_ne hr1 (L.pow.ne_zero _ _ H13)))
  have hn7 := L.of_root_ne hr1 (L.root_ne hr1 (L.pow.ne_zero _ _ H13))
  have hn8 : I.root (a + b * I.fn .csc (e + f * x)) 2 * (I.root (c + d * I.fn .csc (e + f * x)) 2 * (c + d * I.fn .csc (e + f * x))) ≠ 0 := by
    rw [show I.root (a + b * I.fn .csc (e + f * x)) 2 * (I.root (c + d * I.fn .csc (e + f * x)) 2 * (c + d * I.fn .csc (e + f * x))) = I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (c + d * I.fn .csc (e + f * x)) 2 * (c + I.fn .csc (e + f * x) * d) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne H11 hn5)) ((L.root_ne hr1 (L.pow.ne_zero _ _ H13)))) (fun h => hn7 (by linear_combination h))
  refine ⟨⟨⟨H12, ⟨⟨H12, H11⟩, H12, hr1⟩, hn6⟩, ⟨H12, H12⟩, ⟨⟨H12, H11⟩, H12, Or.inr hp1.1⟩, hn8⟩, ⟨hn10, hn10⟩, ?_⟩
  have hx1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne H11 hn5)
  have hx2 : I.root (c + d * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H13))
  have hx3 : c + d * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H11
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (c + d * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  obtain rfl : c = -(X1 * d) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * X1) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(X1 * d) + X2 ^ 2) + -1 * d = D1 at *
  generalize eD2 : (-(X1 * d) + X2 ^ 2) + d * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule37_fractional_real : rule37.HoldsF .real := rule37_reduction Laws.real .real

theorem rule37_fractional_complex : rule37.HoldsF .complex := rule37_reduction Laws.complex .complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule28_source_reduction [CharZero 𝕜] (L : Laws I P) (W2 : CosecantEdge I) :
    AntiderivRecHoldsF I P "x" rule28_source.conditions rule28_source.body rule28_source.result rule28_source.integrals := by
  refine L.reduction_near (derivative% rule28_source) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule28_source, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H2, H4, H8⟩ := hc
  obtain ⟨H9, ⟨⟨H10, H11⟩, H12⟩, H13⟩ := hF
  have hn1 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => W2.ne_zero_or L.fn a b e f x H4 hn3 (L.fn.csc_ne _ H9)
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2.1.1.2) (by linear_combination 1 * h)
  have hn5 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  refine ⟨⟨⟨H12, ⟨H12, H11⟩, (L.root_ne H11 hn5)⟩, H12, ⟨⟨H12, H11⟩, H12⟩, H13⟩, ⟨H8, H8⟩, ?_⟩
  have hx1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne H11 hn5)
  have hn7 : c + I.fn .csc (e + f * x) * d ≠ 0 := fun h => H13 (by linear_combination I.root (a + b * I.fn .csc (e + f * x)) 2 * h)
  have hn8 : c + d * I.fn .csc (e + f * x) ≠ 0 := fun h => hn7 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule28_source_fractional_real : rule28_source.HoldsF .real := rule28_source_reduction Laws.real .real

theorem rule28_source_fractional_complex : rule28_source.HoldsF .complex := rule28_source_reduction Laws.complex .complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule36_source_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule36_source.conditions rule36_source.body rule36_source.result rule36_source.integrals := by
  refine L.reduction (derivative% rule36_source) rfl (by decide) fun env hc x hF => ?_
  simp only [rule36_source, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have H4 := hc
  obtain ⟨H7, ⟨⟨H8, H9⟩, H10, H11⟩, H12⟩ := hF
  have hn1 : I.root (c + d * I.fn .csc (e + f * x)) 2 ≠ 0 := fun h => H12 (by linear_combination I.root (a + b * I.fn .csc (e + f * x)) 2 * h)
  refine ⟨⟨⟨H10, ⟨⟨H10, H9⟩, H10, H11⟩, H12⟩, ⟨H10, H10, H9⟩, ⟨H10, H11⟩, hn1⟩, ⟨H4, H4⟩, ?_⟩
  have hn3 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := fun h => H12 (by linear_combination I.root (c + d * I.fn .csc (e + f * x)) 2 * h)
  have hs1 := L.root_sq _ H9
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (c + d * X1) 2 = X3 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  field_simp
  ring

theorem rule36_source_fractional_real : rule36_source.HoldsF .real := rule36_source_reduction Laws.real

theorem rule36_source_fractional_complex : rule36_source.HoldsF .complex := rule36_source_reduction Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule32_source_reduction [CharZero 𝕜] (L : Laws I P) (W2 : CosecantEdge I) :
    AntiderivRecHoldsF I P "x" rule32_source.conditions rule32_source.body rule32_source.result rule32_source.integrals := by
  refine L.reduction_near (derivative% rule32_source) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule32_source, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H2, H3, H7⟩ := hc
  obtain ⟨⟨H8, H9, H10⟩, ⟨H11, H12⟩, H13⟩ := hF
  have hn1 := L.of_root_ne H12 H13
  have hn2 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn3 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn4 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn2) (hn3)
  have hn5 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => W2.ne_zero_or L.fn a b e f x H3 hn4 (L.fn.csc_ne _ H8)
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2.2) (by linear_combination 1 * h)
  have hn6 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (c + d * I.fn .csc (e + f * x)) 2 ≠ 0 := by
    rw [show I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (c + d * I.fn .csc (e + f * x)) 2 = I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (c + d * I.fn .csc (e + f * x)) 2 by ring]
    exact mul_ne_zero ((L.root_ne H10 hn6)) (H13)
  refine ⟨⟨⟨H11, ⟨⟨H11, H10⟩, H11, H12⟩, hn7⟩, ⟨H11, H11, H12⟩, ⟨H11, H10⟩, (L.root_ne H10 hn6)⟩, ⟨H7, H7⟩, ?_⟩
  have hx1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne H10 hn6)
  have hs1 := L.root_sq _ H10
  have hs2 := L.root_sq _ H12
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (c + d * X1) 2 = X3 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : c = -(X1 * d) + X3 ^ 2 := by linear_combination -hs2
  field_simp
  ring

theorem rule32_source_fractional_real : rule32_source.HoldsF .real := rule32_source_reduction Laws.real .real

theorem rule32_source_fractional_complex : rule32_source.HoldsF .complex := rule32_source_reduction Laws.complex .complex

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 500000

theorem rule32_source_real : rule32_source.Holds .real := by
  apply Toolkit.holds_of_two_local_residuals rule32_source.body (rule32_source.integrals[0]!).2 (rule32_source.integrals[1]!).2 (Toolkit.firstCoeff rule32_source.result) (Toolkit.secondCoeff rule32_source.result) (by decide) (by decide)
  intro env guards t source
  have g1 := guards _ (show rule32_source.conditions[0]! ∈ rule32_source.conditions by simp [rule32_source])
  have g2 := guards _ (show rule32_source.conditions[2]! ∈ rule32_source.conditions by simp [rule32_source])
  have g3 := guards _ (show rule32_source.conditions[1]! ∈ rule32_source.conditions by simp [rule32_source])
  clear guards
  have hn : ∀ᶠ w in 𝓝 t, 0 ≤ env "a" + env "b" * (Real.sin (env "e" + env "f"*w))⁻¹ := by
    filter_upwards [source] with w hw
    norm_num [rule32_source, Defined, eval, Interp.real,Fn.csc] at hw
    tauto
  have hw := source.self_of_nhds
  clear source
  norm_num [rule32_source, rule32_source, Toolkit.firstCoeff, Toolkit.secondCoeff, Cond.Holds, Defined, eval, Interp.real, Fn.csc, _root_.OSR.Handoff.Lp37TrigRepairs.Helpers.extra] at g1 g2 g3 hw ⊢
  try casesm* _ ∧ _
  have hp := S4_5.radical_pos g1 g3 (by assumption) hn
  clear hn
  generalize Real.sin (env "e" + env "f"*t) = sn at *
  generalize sn⁻¹ = s at *
  generalize env "a" = a at *
  generalize env "b" = b at *
  generalize env "c" = c at *
  generalize env "d" = d at *
  have hu := Real.sqrt_ne_zero'.2 hp
  have su := Real.sq_sqrt hp.le
  generalize Real.sqrt (a + b*s) = u at *
  have sv := Real.sq_sqrt (show 0 ≤ c + d*s by assumption)
  generalize Real.sqrt (c + d*s) = v at *
  have hd : d ≠ 0 := g2
  repeat' apply And.intro
  all_goals first | assumption | (field_simp [*]; grobner)



end

end OSR.Rubi.S4_5_2_2

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S4_5_2_2.rule39_fractional_complex : OSR.Rubi.S4_5_2_2.rule39.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_5_2_2.rule39_nondegenerate) rfl [(.ne (.pow (.var "g") (.app2 .add (.var "m") (.var "n"))) (.int 0))]
    (by simp [OSR.Rubi.S4_5_2_2.rule39, OSR.Rubi.S4_5_2_2.rule39_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [OSR.Rubi.S4_5_2_2.rule39])
      have h1 := h (.int (.var "n")) (by simp [OSR.Rubi.S4_5_2_2.rule39])
      have h2 := h (.ne (.var "g") (.int 0)) (by simp [OSR.Rubi.S4_5_2_2.rule39])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_5_2_2.rule39])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_5_2_2.rule39])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (OSR.intValue?_eq _ _).1 h0
      norm_num [OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (OSR.intValue?_eq _ _).1 h1
      norm_num [OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h1
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, OSR.Calculus.exists_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, h1, OSR.Interp.complex] at h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact Or.inr ⟨by assumption, n0 + n1, by push_cast; rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_5_2_2.rule39_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_5_2_2.rule39_fractional_real : OSR.Rubi.S4_5_2_2.rule39.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_5_2_2.rule39_nondegenerate) rfl [(.ne (.pow (.var "g") (.app2 .add (.var "m") (.var "n"))) (.int 0))]
    (by simp [OSR.Rubi.S4_5_2_2.rule39, OSR.Rubi.S4_5_2_2.rule39_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [OSR.Rubi.S4_5_2_2.rule39])
      have h1 := h (.int (.var "n")) (by simp [OSR.Rubi.S4_5_2_2.rule39])
      have h2 := h (.ne (.var "g") (.int 0)) (by simp [OSR.Rubi.S4_5_2_2.rule39])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_5_2_2.rule39])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_5_2_2.rule39])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (OSR.intValue?_eq _ _).1 h0
      norm_num [OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (OSR.intValue?_eq _ _).1 h1
      norm_num [OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h1
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, OSR.Calculus.exists_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, h1, OSR.Interp.real] at h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact Or.inr ⟨by assumption, n0 + n1, by push_cast; rfl⟩
        | (rw [← Int.cast_add, Real.rpow_intCast]; exact zpow_ne_zero _ (by assumption))
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_5_2_2.rule39_nondegenerate_fractional_real

theorem OSR.Rubi.S4_5_2_2.rule39_real : OSR.Rubi.S4_5_2_2.rule39.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_5_2_2.rule39_nondegenerate) rfl [(.ne (.pow (.var "g") (.app2 .add (.var "m") (.var "n"))) (.int 0))]
    (by simp [OSR.Rubi.S4_5_2_2.rule39, OSR.Rubi.S4_5_2_2.rule39_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [OSR.Rubi.S4_5_2_2.rule39])
      have h1 := h (.int (.var "n")) (by simp [OSR.Rubi.S4_5_2_2.rule39])
      have h2 := h (.ne (.var "g") (.int 0)) (by simp [OSR.Rubi.S4_5_2_2.rule39])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_5_2_2.rule39])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S4_5_2_2.rule39])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (OSR.intValue?_eq _ _).1 h0
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (OSR.intValue?_eq _ _).1 h1
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h1
      have hs : OSR.intValue? ((n0 : ℝ) + n1) = some (n0 + n1) := (OSR.intValue?_eq _ _).2 (by push_cast; rfl)
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, OSR.Calculus.exists_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, h1, hs, OSR.Interp.real] at h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_5_2_2.rule39_nondegenerate_real

