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
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C4.S4.Lemmas
public import OSR.Rubi.C4.S4_1.Lemmas
public import OSR.Rubi.C4.S4_1_2.Lemmas
public import OSR.Rubi.C4.S4_1_2_1.Stated
public import OSR.Rubi.C4.S4_1_2_2.Stated
public import OSR.Rubi.C4.S4_1_2_3.Stated
public import OSR.Rubi.C4.S4_1_6.Proofs2
public import OSR.Rubi.C6.S6_7_8.Proofs2
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RealTrigRule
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
       all_goals first | (apply _root_.OSR.Rubi.S6_7_8.nearNonzero; fun_prop; norm_num) | filter_upwards with w; simp))

end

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
       all_goals first | (apply _root_.OSR.Rubi.S4_1_6.nearNonzero; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem rule8_source_real : rule8_source.Holds .real := by
  let r := rule8_source
  intro env guards t source
  have g0 := guards _ (show r.conditions[0]! ∈ r.conditions by simp [r,rule8_source])
  have g1 := guards _ (show r.conditions[1]! ∈ r.conditions by simp [r,rule8_source])
  norm_num [r,rule8_source,Cond.Holds, Defined, eval, Interp.real] at g0 g1
  have domains : ∀ᶠ w in 𝓝 t, True ∧ S4_1_2.prodRad env w ≠ 0 ∧ Real.cos (Toolkit.lp37TrigSineChart_phase env w) ≠ 0 ∧
      (Real.cos (Toolkit.lp37TrigSineChart_phase env w) * (S4_1_2.prodRad env w)⁻¹)^2 = (env "a" * env "c")⁻¹ := by
    filter_upwards [source] with w hw
    norm_num [rule8_source, Defined, eval, Interp.real] at hw
    obtain ⟨sn,hu,hv,hp⟩ : True ∧
        0 ≤ env "a" + env "b" * Real.sin (Toolkit.lp37TrigSineChart_phase env w) ∧
        0 ≤ env "c" + env "d" * Real.sin (Toolkit.lp37TrigSineChart_phase env w) ∧ S4_1_2.prodRad env w ≠ 0 := by
      unfold S4_1_2.prodRad Toolkit.lp37TrigSineChart_phase
      simp only [ne_eq,mul_eq_zero,not_or]
      tauto
    exact ⟨sn,hp,S4_1_2.point g1 g0 (Real.sin_sq_add_cos_sq _) (Real.sq_sqrt hu) (Real.sq_sqrt hv) hp⟩
  obtain ⟨sn,pn,cn,_⟩ := domains.self_of_nhds
  have ct : ContinuousAt (fun w => Real.cos (Toolkit.lp37TrigSineChart_phase env w) * (S4_1_2.prodRad env w)⁻¹) t := by
    apply ContinuousAt.mul
    · unfold Toolkit.lp37TrigSineChart_phase; fun_prop
    · apply ContinuousAt.inv₀ _ pn
      unfold S4_1_2.prodRad Toolkit.lp37TrigSineChart_phase; fun_prop
  have eq := S4.locallyConstantOfSquare ct (mul_ne_zero cn (inv_ne_zero pn)) (domains.mono fun _ h => h.2.2.2)
  constructor
  · intro j hj
    simp only [rule8_source, List.mem_cons, List.not_mem_nil, or_false] at hj
    subst j
    filter_upwards [domains] with w hw
    obtain ⟨hs,_,hc,_⟩ := hw
    norm_num [rule8_source,Defined,eval,Interp.real,Toolkit.lp37TrigSineChart_phase] at hs hc ⊢
    tauto
  · intro Φ hΦ
    have dΦ := hΦ r.integrals[0]! (by simp [r,rule8_source])
    norm_num [r,rule8_source,eval,Interp.real] at dΦ
    constructor
    · filter_upwards [source] with w hw
      norm_num [rule8_source,Defined,eval,Interp.real,recEnv] at hw ⊢
      tauto
    · have hC : HasDerivAt (Φ "osrIntegral1") ((Real.cos (Toolkit.lp37TrigSineChart_phase env t))⁻¹) t := by simpa [Toolkit.lp37TrigSineChart_phase,mul_inv_rev] using dΦ
      have h := hC.const_mul (Real.cos (Toolkit.lp37TrigSineChart_phase env t) * (S4_1_2.prodRad env t)⁻¹)
      have hd : (Real.cos (Toolkit.lp37TrigSineChart_phase env t) * (S4_1_2.prodRad env t)⁻¹)*((Real.cos (Toolkit.lp37TrigSineChart_phase env t))⁻¹) = (S4_1_2.prodRad env t)⁻¹ := by field_simp [cn]
      rw [hd] at h
      have feq : eval Interp.real (Function.update env rule8_source.x t) rule8_source.body = (S4_1_2.prodRad env t)⁻¹ := by
        norm_num [rule8_source,eval,Interp.real,S4_1_2.prodRad,Toolkit.lp37TrigSineChart_phase,mul_inv_rev]
      rw [feq]
      apply h.congr_of_eventuallyEq
      filter_upwards [eq] with w hw
      norm_num [rule8_source,eval,Interp.real,recEnv,S4_1_2.prodRad,Toolkit.lp37TrigSineChart_phase,mul_inv_rev] at hw ⊢
      exact Or.inl hw

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_2_1_r19 with non-degeneracy conditions (numerically checked) -/
def rule19_nondegenerate : CRule where
  id := "integration.rubi_4_1_2_1_r19_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 12875
  description := "RUBI 4.1.2.1 #19"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:19" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#19"

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.SymDeriv Filter Topology

set_option maxHeartbeats 3000000 in
/-- RUBI rule19_nondegenerate: explicit term by the symbolic derivative. -/
theorem rule19_nondegenerate_complex : rule19_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule19_nondegenerate.conditions rule19_nondegenerate.body rule19_nondegenerate.result rule19_nondegenerate.integrals
  have hm1 : Interp.complex.toInt? (-1 : ℂ) = some (-1) := by simpa using Interp.toInt?_cast Interp.complex (-1)
  have hm2 : Interp.complex.toInt? (-2 : ℂ) = some (-2) := by simpa using Interp.toInt?_cast Interp.complex (-2)
  have h2 : Interp.complex.toInt? (2 : ℂ) = some 2 := by simpa using Interp.toInt?_cast Interp.complex 2
  have hm11 : Interp.complex.toInt? (-1 + -1 : ℂ) = some (-2) := by
    rw [show (-1 + -1 : ℂ) = -2 by norm_num]; exact hm2
  have hn1 : Interp.complex.toInt? (1 : ℂ) = some 1 := by simpa using Interp.toInt?_cast Interp.complex 1
  have hn3 : Interp.complex.toInt? (3 : ℂ) = some 3 := by simpa using Interp.toInt?_cast Interp.complex 3
  have hn21 : Interp.complex.toInt? (2 + -1 : ℂ) = some 1 := by rw [show (2 + -1 : ℂ) = 1 by norm_num]; exact hn1
  have hn31 : Interp.complex.toInt? (3 + -1 : ℂ) = some 2 := by rw [show (3 + -1 : ℂ) = 2 by norm_num]; exact h2
  have hn32 : Interp.complex.toInt? (3 + -2 : ℂ) = some 1 := by rw [show (3 + -2 : ℂ) = 1 by norm_num]; exact hn1
  have hn10 : Interp.complex.toInt? (1 + -1 : ℂ) = some 0 := by simpa using Interp.toInt?_cast Interp.complex 0
  have hn4 : Interp.complex.toInt? (4 : ℂ) = some 4 := by simpa using Interp.toInt?_cast Interp.complex 4
  have hn5 : Interp.complex.toInt? (5 : ℂ) = some 5 := by simpa using Interp.toInt?_cast Interp.complex 5
  have hn6 : Interp.complex.toInt? (6 : ℂ) = some 6 := by simpa using Interp.toInt?_cast Interp.complex 6
  have hn7 : Interp.complex.toInt? (7 : ℂ) = some 7 := by simpa using Interp.toInt?_cast Interp.complex 7
  have hn8 : Interp.complex.toInt? (8 : ℂ) = some 8 := by simpa using Interp.toInt?_cast Interp.complex 8
  have hmm3 : Interp.complex.toInt? (-3 : ℂ) = some (-3) := by simpa using Interp.toInt?_cast Interp.complex (-3)
  have hmm4 : Interp.complex.toInt? (-4 : ℂ) = some (-4) := by simpa using Interp.toInt?_cast Interp.complex (-4)
  have hmm5 : Interp.complex.toInt? (-5 : ℂ) = some (-5) := by simpa using Interp.toInt?_cast Interp.complex (-5)
  have hmm6 : Interp.complex.toInt? (-6 : ℂ) = some (-6) := by simpa using Interp.toInt?_cast Interp.complex (-6)
  have dln : ∀ z : ℂ, Interp.complex.lnDefined z ↔ z ≠ 0 := fun _ => Iff.rfl
  have dtan : ∀ z : ℂ, Interp.complex.tanDefined z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  have dsec : ∀ z : ℂ, Interp.complex.fnDefined .sec z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  have dcsc : ∀ z : ℂ, Interp.complex.fnDefined .csc z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcot : ∀ z : ℂ, Interp.complex.fnDefined .cot z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcsch : ∀ z : ℂ, Interp.complex.fnDefined .csch z ↔ Complex.sinh z ≠ 0 := fun _ => Iff.rfl
  have dtanh : ∀ z : ℂ, Interp.complex.fnDefined .tanh z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have dsech : ∀ z : ℂ, Interp.complex.fnDefined .sech z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have fsec : ∀ z : ℂ, Interp.complex.fn .sec z = 1 / Complex.cos z := fun _ => rfl
  have fcsc : ∀ z : ℂ, Interp.complex.fn .csc z = 1 / Complex.sin z := fun _ => rfl
  have fcot : ∀ z : ℂ, Interp.complex.fn .cot z = Complex.cos z / Complex.sin z := fun z => Complex.cot_eq_cos_div_sin z
  have ftanh : ∀ z : ℂ, Interp.complex.fn .tanh z = Complex.sinh z / Complex.cosh z := fun z => Complex.tanh_eq_sinh_div_cosh z
  have fsech : ∀ z : ℂ, Interp.complex.fn .sech z = 1 / Complex.cosh z := fun _ => rfl
  have fcsch : ∀ z : ℂ, Interp.complex.fn .csch z = 1 / Complex.sinh z := fun _ => rfl
  have fsinh : ∀ z : ℂ, Interp.complex.fn .sinh z = Complex.sinh z := fun _ => rfl
  have fcosh : ∀ z : ℂ, Interp.complex.fn .cosh z = Complex.cosh z := fun _ => rfl
  have ftan : ∀ z : ℂ, Interp.complex.tan z = Complex.sin z / Complex.cos z := fun z => Complex.tan_eq_sin_div_cos z
  have fsin : ∀ z : ℂ, Interp.complex.sin z = Complex.sin z := fun _ => rfl
  have fcos : ∀ z : ℂ, Interp.complex.cos z = Complex.cos z := fun _ => rfl
  have fexp : ∀ z : ℂ, Interp.complex.exp z = Complex.exp z := fun _ => rfl
  have drootC : ∀ z n : ℂ, Interp.complex.root z n = FnC.sqrt z := fun _ _ => rfl
  have drootDC : ∀ z n : ℂ, Interp.complex.rootDefined z n ↔
      intValue? n = some 2 ∧ (z ∈ Complex.slitPlane ∨ z = 0) := fun _ _ => Iff.rfl
  have hiv2 : intValue? (2 : ℂ) = some 2 := by simpa using intValue?_intCast (α := ℂ) 2
  have fsq : ∀ z : ℂ, FnC.sqrt z ^ 2 = z := fun z => Complex.cpow_ofNat_inv_pow z 2
  have fsqZ : ∀ z : ℂ, FnC.sqrt z ^ (2 : ℤ) = z := fun z => by
    rw [zpow_ofNat]; exact Complex.cpow_ofNat_inv_pow z 2
  have fsqz : ∀ z : ℂ, FnC.sqrt z = 0 ↔ z = 0 := by
    intro z
    constructor
    · intro h
      have h2 := Complex.cpow_ofNat_inv_pow z 2
      simp only [FnC.sqrt] at h
      rw [h] at h2
      simpa using h2.symm
    · intro h
      subst h
      exact Complex.zero_cpow (by norm_num)
  refine antiderivRec_lin2 Calc.complex _ ((rule19_nondegenerate.integrals[0]!).2) ((rule19_nondegenerate.integrals[1]!).2) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule19_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule19_nondegenerate])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc0
  have hc1 := hcs (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule19_nondegenerate])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc1
  have hc2 := hcs (.ne (.var "b") (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule19_nondegenerate])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule19_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule19_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule19_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule19_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule19_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule19_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule19_nondegenerate, eval, d, hm1, hm2, h2, hm11, hn1, hn3, hn21, hn31, hn32, hn10, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (linear_combination (norm := skip) (((-1) * env "d") / ((Real.sqrt (env "a" + (env "b" * (Complex.sin (env "e" + (env "f" * t)))))) * env "b")) * (Real.sq_sqrt (show (0 : ℂ) ≤ (env "a" + (env "b" * (Complex.sin (env "e" + (env "f" * t))))) by first | positivity | assumption | exact le_of_lt (by assumption))); field_simp; ring1)
    | (field_simp
       grind)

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

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_2_1_r1 with non-degeneracy conditions (numerically checked) -/
def rule1_nondegenerate : CRule where
  id := "integration.rubi_4_1_2_1_r1_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:1"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .mul (.var "b") (.var "d"))) (.var "x")) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.var "f") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.int 2) (.var "f")) (.int (-1)))))
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 13105
  description := "RUBI 4.1.2.1 #1"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:1" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#1"

/-- integration.rubi_4_1_2_1_r13 with non-degeneracy conditions (numerically checked) -/
def rule13_nondegenerate : CRule where
  id := "integration.rubi_4_1_2_1_r13_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "d") (.var "f")) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "d")))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .mul (.var "d") (.var "f")) (.int 0)]
  priority := 12874
  description := "RUBI 4.1.2.1 #13"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:13" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#13"

/-- integration.rubi_4_1_2_1_r15 with non-degeneracy conditions (numerically checked) -/
def rule15_nondegenerate : CRule where
  id := "integration.rubi_4_1_2_1_r15_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.var "c") (.var "I1")) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m"))),
    ("I2", (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int 1))))]
  independent := ["b", "c", "d", "e", "f", "m"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 12735
  description := "RUBI 4.1.2.1 #15"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:15" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#15"

/-- integration.rubi_4_1_2_1_r16 with non-degeneracy conditions (numerically checked) -/
def rule16_nondegenerate : CRule where
  id := "integration.rubi_4_1_2_1_r16_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:16"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "m")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "m") (.int 1)))) (.int 0),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 13016
  description := "RUBI 4.1.2.1 #16"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:16" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#16"

/-- integration.rubi_4_1_2_1_r17 with non-degeneracy conditions (numerically checked) -/
def rule17_nondegenerate : CRule where
  id := "integration.rubi_4_1_2_1_r17_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "m")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))))]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m"),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0)]
  priority := 13107
  description := "RUBI 4.1.2.1 #17"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:17" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#17"

/-- integration.rubi_4_1_2_1_r18 with non-degeneracy conditions (numerically checked) -/
def rule18_nondegenerate : CRule where
  id := "integration.rubi_4_1_2_1_r18_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "m")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ge (.var "m") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 18041
  description := "RUBI 4.1.2.1 #18"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:18" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#18"

/-- integration.rubi_4_1_2_1_r2 with non-degeneracy conditions (numerically checked) -/
def rule2_nondegenerate : CRule where
  id := "integration.rubi_4_1_2_1_r2_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "d") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 12873
  description := "RUBI 4.1.2.1 #2"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:2" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#2"

/-- integration.rubi_4_1_2_1_r23 with non-degeneracy conditions (numerically checked) -/
def rule23_nondegenerate : CRule where
  id := "integration.rubi_4_1_2_1_r23_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))),
    ("I2", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))))]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 13017
  description := "RUBI 4.1.2.1 #23"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:23" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#23"

/-- integration.rubi_4_1_2_1_r25 with non-degeneracy conditions (numerically checked) -/
def rule25_nondegenerate : CRule where
  id := "integration.rubi_4_1_2_1_r25_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .mul (.var "a") (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "e", "f", "m"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m"),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0)]
  priority := 13108
  description := "RUBI 4.1.2.1 #25"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:25" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#25"

/-- integration.rubi_4_1_2_1_r9 with non-degeneracy conditions (numerically checked) -/
def rule9_nondegenerate : CRule where
  id := "integration.rubi_4_1_2_1_r9_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:9"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0),
    .ne (.var "m") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0)]
  priority := 13106
  description := "RUBI 4.1.2.1 #9"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:9" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#9"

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
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule14_real : rule14.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule14.conditions rule14.body rule14.result rule14.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rule14, Defined, eval, Interp.real, i2, im1, Cond.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule14, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule14, Defined, eval, Interp.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rule14, Defined, eval, recEnv, Interp.real, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rule14, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rule14, eval, recEnv, Interp.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).sub (hΦ2.const_mul _)
        | exact (hΦ1.mul_const _).add (hΦ2.mul_const _)
        | (trace_state; sorry)) ?_
    first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | (rw [Real.sin_add (env "c")] <;> ring1)
      | (rw [Real.cos_add (env "c")] <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2)
           | linear_combination (mul_inv_cancel₀ hc.2.1)
           | linear_combination (mul_inv_cancel₀ hc.2.2))
      | (trace_state; sorry)

theorem rule14_complex : rule14.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule14.conditions rule14.body rule14.result rule14.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rule14, Defined, eval, Interp.complex, i2, im1, Cond.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule14, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule14, Defined, eval, Interp.complex, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rule14, Defined, eval, recEnv, Interp.complex, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rule14, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rule14, eval, recEnv, Interp.complex, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).sub (hΦ2.const_mul _)
        | exact (hΦ1.mul_const _).add (hΦ2.mul_const _)
        | (trace_state; sorry)) ?_
    first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Complex.cot_eq_cos_div_sin, Complex.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | (rw [Complex.sin_add (env "c")] <;> ring1)
      | (rw [Complex.cos_add (env "c")] <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2)
           | linear_combination (mul_inv_cancel₀ hc.2.1)
           | linear_combination (mul_inv_cancel₀ hc.2.2))
      | (trace_state; sorry)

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

theorem rule1_nondegenerate_real : rule1_nondegenerate.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule1_nondegenerate.conditions rule1_nondegenerate.body
    rule1_nondegenerate.result
  intro env hc t _
  have hf : env "f" ≠ 0 := by
    have h := hc (.ne (.var "f") (.int 0)) (by simp [rule1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  refine ⟨?_, ?_⟩
  · filter_upwards with w
    simp [rule1_nondegenerate, Defined, eval, Interp.real, Toolkit.intValue_real_neg_one, hf]
  · have hfun : (fun w => eval Interp.real (Function.update env "x" w) rule1_nondegenerate.result) =
        fun w => (2 * env "a" * env "c" + env "b" * env "d") * w * 2⁻¹ +
          (-(env "b" * env "c" + env "a" * env "d")) * Real.cos (env "e" + env "f" * w) *
            (env "f")⁻¹ +
          (-(env "b" * env "d")) * Real.cos (env "e" + env "f" * w) *
            Real.sin (env "e" + env "f" * w) * (2 * env "f")⁻¹ := by
      funext w; simp [rule1_nondegenerate, eval, Interp.real, Toolkit.intValue_real_neg_one]
    have hE : eval Interp.real (Function.update env "x" t) rule1_nondegenerate.body =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) *
          (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) := by
      simp [rule1_nondegenerate, eval, Interp.real]
    rw [hfun, hE]
    have hl := Toolkit.hasDerivAt_linear_of (env "e") (env "f") t
    refine ((((hasDerivAt_id t).const_mul _).mul_const _).add
      ((((Real.hasDerivAt_cos _).comp t hl).const_mul _).mul_const _) |>.add
      (((((Real.hasDerivAt_cos _).comp t hl).const_mul _).mul
        ((Real.hasDerivAt_sin _).comp t hl)).mul_const _)).congr_deriv ?_
    have hSC := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    simp only [Function.comp_apply]
    generalize Real.sin (env "e" + env "f" * t) = S at hSC ⊢
    generalize Real.cos (env "e" + env "f" * t) = C at hSC ⊢
    field_simp
    linear_combination (-(env "b" * env "d")) * hSC

theorem rule1_nondegenerate_complex : rule1_nondegenerate.Holds .complex := by
  show AntiderivHoldsUnder Interp.complex "x" rule1_nondegenerate.conditions rule1_nondegenerate.body
    rule1_nondegenerate.result
  intro env hc t _
  have hf : env "f" ≠ 0 := by
    have h := hc (.ne (.var "f") (.int 0)) (by simp [rule1_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  refine ⟨?_, ?_⟩
  · filter_upwards with w
    simp [rule1_nondegenerate, Defined, eval, Interp.complex, Toolkit.intValue_complex_neg_one, hf]
  · have hfun : (fun w => eval Interp.complex (Function.update env "x" w)
        rule1_nondegenerate.result) =
        fun w => (2 * env "a" * env "c" + env "b" * env "d") * w * 2⁻¹ +
          (-(env "b" * env "c" + env "a" * env "d")) * Complex.cos (env "e" + env "f" * w) *
            (env "f")⁻¹ +
          (-(env "b" * env "d")) * Complex.cos (env "e" + env "f" * w) *
            Complex.sin (env "e" + env "f" * w) * (2 * env "f")⁻¹ := by
      funext w; simp [rule1_nondegenerate, eval, Interp.complex, Toolkit.intValue_complex_neg_one]
    have hE : eval Interp.complex (Function.update env "x" t) rule1_nondegenerate.body =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) *
          (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) := by
      simp [rule1_nondegenerate, eval, Interp.complex]
    rw [hfun, hE]
    have hl := Toolkit.hasDerivAt_linear_of (env "e") (env "f") t
    refine ((((hasDerivAt_id t).const_mul _).mul_const _).add
      ((((Complex.hasDerivAt_cos _).comp t hl).const_mul _).mul_const _) |>.add
      (((((Complex.hasDerivAt_cos _).comp t hl).const_mul _).mul
        ((Complex.hasDerivAt_sin _).comp t hl)).mul_const _)).congr_deriv ?_
    have hSC := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    simp only [Function.comp_apply]
    generalize Complex.sin (env "e" + env "f" * t) = S at hSC ⊢
    generalize Complex.cos (env "e" + env "f" * t) = C at hSC ⊢
    field_simp
    linear_combination (-(env "b" * env "d")) * hSC

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule15_nondegenerate_real : rule15_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule15_nondegenerate.conditions rule15_nondegenerate.body
    rule15_nondegenerate.result rule15_nondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rule15_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule15_nondegenerate, Defined, eval, Interp.real, hkm] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule15_nondegenerate.body →
      (m < 0 → env "b" * Real.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rule15_nondegenerate, Defined, eval, Interp.real, hkm] at h
    simp only [ne_eq, mul_eq_zero, not_or]
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule15_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp only [ne_eq, mul_eq_zero, not_or] at h
      simp [Defined, eval, Interp.real, hkm]
      exact h
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp only [ne_eq, mul_eq_zero, not_or] at h
      simp [Defined, eval, Interp.real, em1]
      exact fun h' => h (by omega)
  · filter_upwards with w
    simp [rule15_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hb]
  · simp only [rule15_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "b" * Real.sin (env "e" + env "f" * t)) ^ m) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, hkm]
    have hΦ2' : HasDerivAt (Φ "I2")
        ((env "b" * Real.sin (env "e" + env "f" * t)) ^ (m + 1)) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, em1]
    have hfun : (fun w => eval Interp.real (recEnv env (rule15_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule15_nondegenerate.result) =
        fun w => env "c" * Φ "I1" w + env "d" * (env "b")⁻¹ * Φ "I2" w := by
      funext w
      simp [rule15_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one]
    have hEF : eval Interp.real (Function.update env "x" t) rule15_nondegenerate.body =
        (env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
          (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) := by
      simp [rule15_nondegenerate, eval, Interp.real, hkm]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have e1 : (env "b" * Real.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
          (env "b" * Real.sin (env "e" + env "f" * t)) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ (hD t hF.self_of_nhds hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    rw [e1]
    generalize (env "b" * Real.sin (env "e" + env "f" * t)) ^ m = P
    field_simp

theorem rule15_nondegenerate_complex : rule15_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule15_nondegenerate.conditions rule15_nondegenerate.body
    rule15_nondegenerate.result rule15_nondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rule15_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule15_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule15_nondegenerate.body →
      (m < 0 → env "b" * Complex.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rule15_nondegenerate, Defined, eval, Interp.complex, hkm] at h
    simp only [ne_eq, mul_eq_zero, not_or]
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule15_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp only [ne_eq, mul_eq_zero, not_or] at h
      simp [Defined, eval, Interp.complex, hkm]
      exact h
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp only [ne_eq, mul_eq_zero, not_or] at h
      simp [Defined, eval, Interp.complex, em1]
      exact fun h' => h (by omega)
  · filter_upwards with w
    simp [rule15_nondegenerate, Defined, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, hb]
  · simp only [rule15_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "b" * Complex.sin (env "e" + env "f" * t)) ^ m) t := by
      convert hΦ1 using 1
      simp [eval, Interp.complex, hkm]
    have hΦ2' : HasDerivAt (Φ "I2")
        ((env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m + 1)) t := by
      convert hΦ2 using 1
      simp [eval, Interp.complex, em1]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule15_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule15_nondegenerate.result) =
        fun w => env "c" * Φ "I1" w + env "d" * (env "b")⁻¹ * Φ "I2" w := by
      funext w
      simp [rule15_nondegenerate, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one]
    have hEF : eval Interp.complex (Function.update env "x" t) rule15_nondegenerate.body =
        (env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
          (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) := by
      simp [rule15_nondegenerate, eval, Interp.complex, hkm]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have e1 : (env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
          (env "b" * Complex.sin (env "e" + env "f" * t)) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ (hD t hF.self_of_nhds hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    rw [e1]
    generalize (env "b" * Complex.sin (env "e" + env "f" * t)) ^ m = P
    field_simp

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule23_nondegenerate_real : rule23_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule23_nondegenerate.conditions rule23_nondegenerate.body
    rule23_nondegenerate.result rule23_nondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rule23_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule23_nondegenerate, Defined, eval, Interp.real, hkm] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule23_nondegenerate.body →
      (m < 0 → env "a" + env "b" * Real.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rule23_nondegenerate, Defined, eval, Interp.real, hkm] at h
    simp only [ne_eq]
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule23_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp only [ne_eq] at h
      simp [Defined, eval, Interp.real, hkm]
      exact h
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp only [ne_eq] at h
      simp [Defined, eval, Interp.real, em1]
      exact fun h' => h (by omega)
  · filter_upwards with w
    simp [rule23_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hb]
  · simp only [rule23_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "a" + env "b" *
        Real.sin (env "e" + env "f" * t)) ^ m) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, hkm]
    have hΦ2' : HasDerivAt (Φ "I2")
        ((env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m + 1)) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, em1]
    have hfun : (fun w => eval Interp.real (recEnv env (rule23_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule23_nondegenerate.result) =
        fun w => (env "b" * env "c" - env "a" * env "d") * (env "b")⁻¹ * Φ "I1" w +
          env "d" * (env "b")⁻¹ * Φ "I2" w := by
      funext w
      simp [rule23_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
      ring
    have hEF : eval Interp.real (Function.update env "x" t) rule23_nondegenerate.body =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
          (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) := by
      simp [rule23_nondegenerate, eval, Interp.real, hkm]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have e1 : (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
          (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ (hD t hF.self_of_nhds hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    rw [e1]
    generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m = P
    field_simp
    ring

theorem rule23_nondegenerate_complex : rule23_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule23_nondegenerate.conditions rule23_nondegenerate.body
    rule23_nondegenerate.result rule23_nondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rule23_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule23_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule23_nondegenerate.body →
      (m < 0 → env "a" + env "b" * Complex.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rule23_nondegenerate, Defined, eval, Interp.complex, hkm] at h
    simp only [ne_eq]
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule23_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp only [ne_eq] at h
      simp [Defined, eval, Interp.complex, hkm]
      exact h
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp only [ne_eq] at h
      simp [Defined, eval, Interp.complex, em1]
      exact fun h' => h (by omega)
  · filter_upwards with w
    simp [rule23_nondegenerate, Defined, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, hb]
  · simp only [rule23_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "a" + env "b" *
        Complex.sin (env "e" + env "f" * t)) ^ m) t := by
      convert hΦ1 using 1
      simp [eval, Interp.complex, hkm]
    have hΦ2' : HasDerivAt (Φ "I2")
        ((env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m + 1)) t := by
      convert hΦ2 using 1
      simp [eval, Interp.complex, em1]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule23_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule23_nondegenerate.result) =
        fun w => (env "b" * env "c" - env "a" * env "d") * (env "b")⁻¹ * Φ "I1" w +
          env "d" * (env "b")⁻¹ * Φ "I2" w := by
      funext w
      simp [rule23_nondegenerate, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
      ring
    have hEF : eval Interp.complex (Function.update env "x" t) rule23_nondegenerate.body =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
          (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) := by
      simp [rule23_nondegenerate, eval, Interp.complex, hkm]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have e1 : (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
          (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ (hD t hF.self_of_nhds hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    rw [e1]
    generalize (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m = P
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule2_nondegenerate_real : rule2_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule2_nondegenerate.conditions rule2_nondegenerate.body
    rule2_nondegenerate.result rule2_nondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rule2_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule2_nondegenerate.body →
      env "c" + env "d" * Real.sin (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rule2_nondegenerate, Defined, eval, Interp.real, Toolkit.intValue_real_neg_one] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, Toolkit.intValue_real_neg_one] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule2_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one] at h ⊢
    try tauto
  · simp only [rule2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval Interp.real (recEnv env (rule2_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule2_nondegenerate.result) = fun w => env "b" * w * (env "d")⁻¹ +
            -((env "b" * env "c" - env "a" * env "d") * (env "d")⁻¹) * Φ "I1" w := by
      funext w
      simp [rule2_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    refine ((((hasDerivAt_id t).const_mul _).mul_const _).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rule2_nondegenerate, eval, Interp.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    generalize hE : env "c" + env "d" * Real.sin (env "e" + env "f" * t) = Dz at h0 ⊢
    field_simp
    rw [← hE]
    ring

theorem rule2_nondegenerate_complex : rule2_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule2_nondegenerate.conditions rule2_nondegenerate.body
    rule2_nondegenerate.result rule2_nondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rule2_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule2_nondegenerate.body →
      env "c" + env "d" * Complex.sin (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rule2_nondegenerate, Defined, eval, Interp.complex, Toolkit.intValue_complex_neg_one] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, Toolkit.intValue_complex_neg_one] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule2_nondegenerate, Defined, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one] at h ⊢
    try tauto
  · simp only [rule2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval Interp.complex (recEnv env (rule2_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule2_nondegenerate.result) = fun w => env "b" * w * (env "d")⁻¹ +
            -((env "b" * env "c" - env "a" * env "d") * (env "d")⁻¹) * Φ "I1" w := by
      funext w
      simp [rule2_nondegenerate, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    refine ((((hasDerivAt_id t).const_mul _).mul_const _).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rule2_nondegenerate, eval, Interp.complex, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    generalize hE : env "c" + env "d" * Complex.sin (env "e" + env "f" * t) = Dz at h0 ⊢
    field_simp
    rw [← hE]
    ring

theorem rule13_nondegenerate_real : rule13_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule13_nondegenerate.conditions rule13_nondegenerate.body
    rule13_nondegenerate.result rule13_nondegenerate.integrals
  intro env hc t hF
  have hdf := hc (.ne (.app2 .mul (.var "d") (.var "f")) (.int 0)) (by simp [rule13_nondegenerate])
  have hd : env "d" ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at hdf
  have hf : env "f" ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at hdf
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule13_nondegenerate.body →
      env "c" + env "d" * Real.sin (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rule13_nondegenerate, Defined, eval, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule13_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule13_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h ⊢
    try tauto
  · simp only [rule13_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval Interp.real (recEnv env (rule13_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule13_nondegenerate.result) = fun w => -(env "b" ^ 2) *
            Real.cos (env "e" + env "f" * w) * (env "d" * env "f")⁻¹ + (env "d")⁻¹ * Φ "I1" w := by
      funext w
      simp [rule13_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hCd := (Real.hasDerivAt_cos _).comp t (Toolkit.hasDerivAt_linear_of (env "e") (env "f") t)
    refine (((hCd.const_mul _).mul_const _).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rule13_nondegenerate, eval, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    generalize hE : env "c" + env "d" * Real.sin (env "e" + env "f" * t) = Dz at h0 ⊢
    field_simp
    rw [← hE]
    ring

theorem rule13_nondegenerate_complex : rule13_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule13_nondegenerate.conditions rule13_nondegenerate.body
    rule13_nondegenerate.result rule13_nondegenerate.integrals
  intro env hc t hF
  have hdf := hc (.ne (.app2 .mul (.var "d") (.var "f")) (.int 0)) (by simp [rule13_nondegenerate])
  have hd : env "d" ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at hdf
  have hf : env "f" ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at hdf
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule13_nondegenerate.body →
      env "c" + env "d" * Complex.sin (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rule13_nondegenerate, Defined, eval, Interp.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule13_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule13_nondegenerate, Defined, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  · simp only [rule13_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval Interp.complex (recEnv env (rule13_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule13_nondegenerate.result) = fun w => -(env "b" ^ 2) *
            Complex.cos (env "e" + env "f" * w) * (env "d" * env "f")⁻¹ + (env "d")⁻¹ * Φ "I1" w :=
            by
      funext w
      simp [rule13_nondegenerate, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hCd := (Complex.hasDerivAt_cos _).comp t (Toolkit.hasDerivAt_linear_of (env "e") (env "f") t)
    refine (((hCd.const_mul _).mul_const _).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rule13_nondegenerate, eval, Interp.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    generalize hE : env "c" + env "d" * Complex.sin (env "e" + env "f" * t) = Dz at h0 ⊢
    field_simp
    rw [← hE]
    ring

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule17_nondegenerate_real : rule17_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule17_nondegenerate.conditions rule17_nondegenerate.body
    rule17_nondegenerate.result rule17_nondegenerate.integrals
  intro env hc t hF
  have hafm :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2)
    (.var "m")) (.int 1))) (.int 0)) (by simp [rule17_nondegenerate])
  have ha : env "a" ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at hafm
  have hf : env "f" ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at hafm
  have h2m : 2 * env "m" + 1 ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at hafm
  have hab : env "a" ^ 2 - env "b" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b")
      (.int 2)))) (.int 0)) (by simp [rule17_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, sub_eq_add_neg] using h
  have hb : env "b" ≠ 0 := by
    intro h0
    have : env "a" ^ 2 = 0 := by rw [h0] at hab; linear_combination hab
    exact ha ((pow_eq_zero_iff two_ne_zero).1 this)
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule17_nondegenerate, Defined, eval, Interp.real, hkm] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hmneg : m < 0 := by
    have h := hc (.gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")) (by simp [rule17_nondegenerate])
    have h' : env "m" < 0 := by
      simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_neg_one] at h
      linarith
    rw [(intValue?_eq _ _).1 hkm] at h'
    exact_mod_cast h'
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule17_nondegenerate.body →
      (m < 0 → env "a" + env "b" * Real.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rule17_nondegenerate, Defined, eval, Interp.real, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule17_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, em1] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule17_nondegenerate, Defined, eval, recEnv, Interp.real, hkm, Toolkit.intValue_real_neg_one, ha, hb, hf, h2m] at h ⊢
    tauto
  · simp only [rule17_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m +
        1)) t := by
      convert hΦ using 1
      simp [eval, Interp.real, em1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule17_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule17_nondegenerate.result) = fun w => (env "b" * env "c" - env "a" * env "d") *
            Real.cos (env "e" + env "f" * w) *
            (env "a" + env "b" * Real.sin (env "e" + env "f" * w)) ^ m *
            (env "a" * env "f" * (2 * env "m" + 1))⁻¹ +
            (env "a" * env "d" * env "m" + env "b" * env "c" * (env "m" + 1)) *
            (env "a" * env "b" * (2 * env "m" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rule17_nondegenerate, eval, recEnv, Interp.real, hkm, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    have hEF : eval Interp.real (Function.update env "x" t) rule17_nondegenerate.body =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
        (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) := by
      simp [rule17_nondegenerate, eval, Interp.real, hkm]
    rw [hfun, hEF]
    have hAne : env "a" + env "b" * Real.sin (env "e" + env "f" * t) ≠ 0 :=
        hD t hF.self_of_nhds hmneg
    have hS := (Real.hasDerivAt_sin _).comp t (Toolkit.hasDerivAt_linear_of (env "e") (env "f") t)
    have hCd := (Real.hasDerivAt_cos _).comp t (Toolkit.hasDerivAt_linear_of (env "e") (env "f") t)
    have hA := (hS.const_mul (env "b")).const_add (env "a")
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow m _ (Or.inl hAne)) hA
    refine ((((hCd.const_mul _).mul hAp).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def]
    have eA : (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m - 1) *
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) := by
      have := Toolkit.zpow_add_natCast_of (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) (m - 1) 1 (Or.inl hAne)
      rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring, pow_one] at this
    have eA2 : (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m - 1) *
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ 2 := by
      have := Toolkit.zpow_add_natCast_of (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) (m - 1) 2 (Or.inl hAne)
      rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
    rw [eA2, eA]
    have h2mc : 2 * ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact h2m
    have h2mc' : ((m : ℤ) : ℝ) * 2 + 1 ≠ 0 := by rw [mul_comm]; exact h2mc
    rw [(intValue?_eq _ _).1 hkm] at *
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m - 1) = P
    generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
    generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
    field_simp
    linear_combination (-env "a"*env "b"^2*env "d"*P*((m : ℤ) : ℝ) +
        env "b"^3*env "c"*P*((m : ℤ) : ℝ)) * hP +
        (env "a"*env "d"*P*((m : ℤ) : ℝ) - env "b"*env "c"*P*((m : ℤ) : ℝ)) * hab

theorem rule17_nondegenerate_complex : rule17_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule17_nondegenerate.conditions rule17_nondegenerate.body
    rule17_nondegenerate.result rule17_nondegenerate.integrals
  intro env hc t hF
  have hafm :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2)
    (.var "m")) (.int 1))) (.int 0)) (by simp [rule17_nondegenerate])
  have ha : env "a" ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at hafm
  have hf : env "f" ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at hafm
  have h2m : 2 * env "m" + 1 ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at hafm
  have hab : env "a" ^ 2 - env "b" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b")
      (.int 2)))) (.int 0)) (by simp [rule17_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, sub_eq_add_neg] using h
  have hb : env "b" ≠ 0 := by
    intro h0
    have : env "a" ^ 2 = 0 := by rw [h0] at hab; linear_combination hab
    exact ha ((pow_eq_zero_iff two_ne_zero).1 this)
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule17_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hmneg : m < 0 := by
    have h := hc (.gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")) (by simp [rule17_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_neg_one] at h
    have h' := h.2
    rw [(intValue?_eq _ _).1 hkm] at h'
    have h'' : (m : ℝ) < 0 := by
      norm_num at h'
      linarith
    exact_mod_cast h''
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule17_nondegenerate.body →
      (m < 0 → env "a" + env "b" * Complex.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rule17_nondegenerate, Defined, eval, Interp.complex, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule17_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, em1] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule17_nondegenerate, Defined, eval, recEnv, Interp.complex, hkm, Toolkit.intValue_complex_neg_one, ha, hb, hf,
        h2m] at h ⊢
    tauto
  · simp only [rule17_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" *
        Complex.sin (env "e" + env "f" * t)) ^ (m + 1)) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, em1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule17_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule17_nondegenerate.result) = fun w => (env "b" * env "c" - env "a" * env "d") *
            Complex.cos (env "e" + env "f" * w) *
            (env "a" + env "b" * Complex.sin (env "e" + env "f" * w)) ^ m *
            (env "a" * env "f" * (2 * env "m" + 1))⁻¹ +
            (env "a" * env "d" * env "m" + env "b" * env "c" * (env "m" + 1)) *
            (env "a" * env "b" * (2 * env "m" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rule17_nondegenerate, eval, recEnv, Interp.complex, hkm, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    have hEF : eval Interp.complex (Function.update env "x" t) rule17_nondegenerate.body =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
        (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) := by
      simp [rule17_nondegenerate, eval, Interp.complex, hkm]
    rw [hfun, hEF]
    have hAne : env "a" + env "b" * Complex.sin (env "e" + env "f" * t) ≠ 0 :=
        hD t hF.self_of_nhds hmneg
    have hS := (Complex.hasDerivAt_sin _).comp t (Toolkit.hasDerivAt_linear_of (env "e") (env "f") t)
    have hCd := (Complex.hasDerivAt_cos _).comp t (Toolkit.hasDerivAt_linear_of (env "e") (env "f") t)
    have hA := (hS.const_mul (env "b")).const_add (env "a")
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow m _ (Or.inl hAne)) hA
    refine ((((hCd.const_mul _).mul hAp).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def]
    have eA : (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m - 1) *
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) := by
      have := Toolkit.zpow_add_natCast_of (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) (m -
          1) 1 (Or.inl hAne)
      rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring, pow_one] at this
    have eA2 : (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m - 1) *
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ 2 := by
      have := Toolkit.zpow_add_natCast_of (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) (m -
          1) 2 (Or.inl hAne)
      rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
    rw [eA2, eA]
    have h2mc : 2 * ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact h2m
    have h2mc' : ((m : ℤ) : ℂ) * 2 + 1 ≠ 0 := by rw [mul_comm]; exact h2mc
    rw [(intValue?_eq _ _).1 hkm] at *
    have hP := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    generalize (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m - 1) = P
    generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
    generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
    field_simp
    linear_combination (-env "a"*env "b"^2*env "d"*P*((m : ℤ) : ℂ) +
        env "b"^3*env "c"*P*((m : ℤ) : ℂ)) * hP +
        (env "a"*env "d"*P*((m : ℤ) : ℂ) - env "b"*env "c"*P*((m : ℤ) : ℂ)) * hab

theorem rule25_nondegenerate_real : rule25_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule25_nondegenerate.conditions rule25_nondegenerate.body
    rule25_nondegenerate.result rule25_nondegenerate.integrals
  intro env hc t hF
  have hafm :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2)
    (.var "m")) (.int 1))) (.int 0)) (by simp [rule25_nondegenerate])
  have ha : env "a" ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at hafm
  have hf : env "f" ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at hafm
  have h2m : 2 * env "m" + 1 ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at hafm
  have hab : env "a" ^ 2 - env "b" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b")
      (.int 2)))) (.int 0)) (by simp [rule25_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, sub_eq_add_neg] using h
  have hb : env "b" ≠ 0 := by
    intro h0
    have : env "a" ^ 2 = 0 := by rw [h0] at hab; linear_combination hab
    exact ha ((pow_eq_zero_iff two_ne_zero).1 this)
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule25_nondegenerate, Defined, eval, Interp.real, hkm, Toolkit.intValue_real_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hmneg : m < 0 := by
    have h := hc (.gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")) (by simp [rule25_nondegenerate])
    have h' : env "m" < 0 := by
      simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_neg_one] at h
      linarith
    rw [(intValue?_eq _ _).1 hkm] at h'
    exact_mod_cast h'
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule25_nondegenerate.body →
      (m < 0 → env "a" + env "b" * Real.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rule25_nondegenerate, Defined, eval, Interp.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule25_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, em1] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule25_nondegenerate, Defined, eval, recEnv, Interp.real, hkm, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, ha, hf,
        h2m] at h ⊢
    tauto
  · simp only [rule25_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m +
        1) * (env "a" * env "m" - env "b" * (2 * env "m" + 1) *
        Real.sin (env "e" + env "f" * t))) t := by
      convert hΦ using 1
      simp [eval, Interp.real, em1, sub_eq_add_neg, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule25_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule25_nondegenerate.result) = fun w => env "b" * Real.cos (env "e" + env "f" * w) *
            (env "a" + env "b" * Real.sin (env "e" + env "f" * w)) ^ m *
            (env "a" * env "f" * (2 * env "m" + 1))⁻¹ + -(env "a" ^ 2 * (2 * env "m" + 1))⁻¹ *
            Φ "I1" w := by
      funext w
      simp [rule25_nondegenerate, eval, recEnv, Interp.real, hkm, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule25_nondegenerate.body =
        (Real.sin (env "e" + env "f" * t)) ^ 2 *
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m := by
      simp [rule25_nondegenerate, eval, Interp.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hAne : env "a" + env "b" * Real.sin (env "e" + env "f" * t) ≠ 0 :=
        hD t hF.self_of_nhds hmneg
    have hS := (Real.hasDerivAt_sin _).comp t (Toolkit.hasDerivAt_linear_of (env "e") (env "f") t)
    have hCd := (Real.hasDerivAt_cos _).comp t (Toolkit.hasDerivAt_linear_of (env "e") (env "f") t)
    have hA := (hS.const_mul (env "b")).const_add (env "a")
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow m _ (Or.inl hAne)) hA
    refine ((((hCd.const_mul _).mul hAp).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def]
    have eA : (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m - 1) *
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) := by
      have := Toolkit.zpow_add_natCast_of (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) (m - 1) 1 (Or.inl hAne)
      rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring, pow_one] at this
    have eA2 : (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m - 1) *
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ 2 := by
      have := Toolkit.zpow_add_natCast_of (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) (m - 1) 2 (Or.inl hAne)
      rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
    rw [eA2, eA]
    have h2mc : 2 * ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact h2m
    have h2mc' : ((m : ℤ) : ℝ) * 2 + 1 ≠ 0 := by rw [mul_comm]; exact h2mc
    rw [(intValue?_eq _ _).1 hkm] at *
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m - 1) = P
    generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
    generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
    field_simp
    linear_combination (env "a"*env "b"^2*P*((m : ℤ) : ℝ)) * hP +
        (-2*env "a"*P*S^2*((m : ℤ) : ℝ) - env "a"*P*S^2 - env "a"*P*((m : ℤ) : ℝ) -
        2*env "b"*P*S^3*((m : ℤ) : ℝ) - env "b"*P*S^3) * hab

theorem rule25_nondegenerate_complex : rule25_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule25_nondegenerate.conditions rule25_nondegenerate.body
    rule25_nondegenerate.result rule25_nondegenerate.integrals
  intro env hc t hF
  have hafm :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2)
    (.var "m")) (.int 1))) (.int 0)) (by simp [rule25_nondegenerate])
  have ha : env "a" ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at hafm
  have hf : env "f" ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at hafm
  have h2m : 2 * env "m" + 1 ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at hafm
  have hab : env "a" ^ 2 - env "b" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b")
      (.int 2)))) (.int 0)) (by simp [rule25_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, sub_eq_add_neg] using h
  have hb : env "b" ≠ 0 := by
    intro h0
    have : env "a" ^ 2 = 0 := by rw [h0] at hab; linear_combination hab
    exact ha ((pow_eq_zero_iff two_ne_zero).1 this)
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule25_nondegenerate, Defined, eval, Interp.complex, hkm, Toolkit.intValue_complex_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hmneg : m < 0 := by
    have h := hc (.gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")) (by simp [rule25_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_neg_one] at h
    have h' := h.2
    rw [(intValue?_eq _ _).1 hkm] at h'
    have h'' : (m : ℝ) < 0 := by
      norm_num at h'
      linarith
    exact_mod_cast h''
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule25_nondegenerate.body →
      (m < 0 → env "a" + env "b" * Complex.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rule25_nondegenerate, Defined, eval, Interp.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule25_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, em1] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule25_nondegenerate, Defined, eval, recEnv, Interp.complex, hkm, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, ha, hf,
        h2m] at h ⊢
    tauto
  · simp only [rule25_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" *
        Complex.sin (env "e" + env "f" * t)) ^ (m + 1) *
        (env "a" * env "m" - env "b" * (2 * env "m" + 1) *
        Complex.sin (env "e" + env "f" * t))) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, em1, sub_eq_add_neg, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule25_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule25_nondegenerate.result) = fun w => env "b" * Complex.cos (env "e" + env "f" * w) *
            (env "a" + env "b" * Complex.sin (env "e" + env "f" * w)) ^ m *
            (env "a" * env "f" * (2 * env "m" + 1))⁻¹ + -(env "a" ^ 2 * (2 * env "m" + 1))⁻¹ *
            Φ "I1" w := by
      funext w
      simp [rule25_nondegenerate, eval, recEnv, Interp.complex, hkm, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule25_nondegenerate.body =
        (Complex.sin (env "e" + env "f" * t)) ^ 2 *
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m := by
      simp [rule25_nondegenerate, eval, Interp.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    have hAne : env "a" + env "b" * Complex.sin (env "e" + env "f" * t) ≠ 0 :=
        hD t hF.self_of_nhds hmneg
    have hS := (Complex.hasDerivAt_sin _).comp t (Toolkit.hasDerivAt_linear_of (env "e") (env "f") t)
    have hCd := (Complex.hasDerivAt_cos _).comp t (Toolkit.hasDerivAt_linear_of (env "e") (env "f") t)
    have hA := (hS.const_mul (env "b")).const_add (env "a")
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow m _ (Or.inl hAne)) hA
    refine ((((hCd.const_mul _).mul hAp).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def]
    have eA : (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m - 1) *
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) := by
      have := Toolkit.zpow_add_natCast_of (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) (m -
          1) 1 (Or.inl hAne)
      rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring, pow_one] at this
    have eA2 : (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m - 1) *
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ 2 := by
      have := Toolkit.zpow_add_natCast_of (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) (m -
          1) 2 (Or.inl hAne)
      rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
    rw [eA2, eA]
    have h2mc : 2 * ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact h2m
    have h2mc' : ((m : ℤ) : ℂ) * 2 + 1 ≠ 0 := by rw [mul_comm]; exact h2mc
    rw [(intValue?_eq _ _).1 hkm] at *
    have hP := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    generalize (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m - 1) = P
    generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
    generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
    field_simp
    linear_combination (env "a"*env "b"^2*P*((m : ℤ) : ℂ)) * hP +
        (-2*env "a"*P*S^2*((m : ℤ) : ℂ) - env "a"*P*S^2 - env "a"*P*((m : ℤ) : ℂ) -
        2*env "b"*P*S^3*((m : ℤ) : ℂ) - env "b"*P*S^3) * hab

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1000000 in
theorem rule16_nondegenerate_real : rule16_nondegenerate.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule16_nondegenerate.conditions rule16_nondegenerate.body
    rule16_nondegenerate.result
  intro env hc t hF
  have hn0 : (env "b" * env "c") + (((-1) * env "a") * env "d") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule16_nondegenerate])
  have hn0v : (env "b" * env "c") + (-env "a" * env "d") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule16_nondegenerate])
  have hr1 : (env "a") ^ 2 + ((-1) * (env "b") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rule16_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] at h
    linear_combination h
  have hr2 : ((env "a" * env "d") * env "m") + ((env "b" * env "c") * (env "m" + 1)) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "m")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "m") (.int 1)))) (.int 0)) (by simp [rule16_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hc3 :=
      hc (.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule16_nondegenerate])
  have hn3_0 : env "f" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hda : env "a" ≠ 0 := by
    intro hza
    have hzb : env "b" = 0 := by
      have h2 : env "b" ^ 2 = 0 := by linear_combination (-1) * hr1 - (-env "a") * hza
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn0 (by linear_combination (-env "d") * hza + (env "c") * hzb)
  have hdb : env "b" ≠ 0 := by
    intro hzb
    have hza : env "a" = 0 := by
      have h2 : env "a" ^ 2 = 0 := by linear_combination (1) * hr1 - (-env "b") * hzb
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn0 (by linear_combination (env "c") * hzb + (-env "d") * hza)
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule16_nondegenerate, Defined, eval, Interp.real, hkm] at h
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule16_nondegenerate.body →
      (m < 0 → (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w))))) ≠ 0) := by
    intro w h
    simp [rule16_nondegenerate, Defined, eval, Interp.real, hkm] at h ⊢
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule16_nondegenerate, Defined, eval, Interp.real, hkm, Toolkit.intValue_real_neg_one] at h hn0 hn3_0 hn3_1 hda hdb ⊢
    tauto
  · have hfun : (fun w => eval Interp.real (Function.update env "x" w)
        rule16_nondegenerate.result) =
            fun w => (((((-1) * env "d") * Real.cos ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w)))))) ^ (m)) *
            ((env "f" * (env "m" + 1)))⁻¹) := by
      funext w
      simp [rule16_nondegenerate, eval, Interp.real, hkm, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule16_nondegenerate.body =
        ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t))))) := by
      simp [rule16_nondegenerate, eval, Interp.real, hkm]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine ((((hasDerivAt_const t (((-1) *
        env "d"))).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t (((env "f" * (env "m" + 1)))⁻¹))).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply]
    have hr2c : ((env "a" * env "d") * ((m : ℤ) : ℝ)) +
        ((env "b" * env "c") * (((m : ℤ) : ℝ) + 1)) - (0) = 0 :=
        by rw [← (intValue?_eq _ _).1 hkm]; exact hr2
    have hn3_1c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn3_1
    rw [(intValue?_eq _ _).1 hkm] at *
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
          add_zero]
      generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      refine mul_left_cancel₀ hdb ?_
      linear_combination (0) * hP + (0) * hr1 + (-1) * hr2c
    · have hdmm : (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have e0m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ m =
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m - 1) 1 hdmm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m - 1) 2 hdmm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m - 1) 3 hdmm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0m]
      generalize ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = Pm
      generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      refine mul_left_cancel₀ hda ?_
      linear_combination (-env "a"*env "b"*env "d"*env "f"*Pm*((m : ℤ) : ℝ)) * hP +
          (-env "c"*env "f"*Pm*((m : ℤ) : ℝ) - env "c"*env "f"*Pm) * hr1 +
          (-env "a"*env "f"*Pm*S - env "b"*env "f"*Pm) * hr2c

set_option maxHeartbeats 1000000 in
theorem rule16_nondegenerate_complex : rule16_nondegenerate.Holds .complex := by
  show AntiderivHoldsUnder Interp.complex "x" rule16_nondegenerate.conditions rule16_nondegenerate.body
    rule16_nondegenerate.result
  intro env hc t hF
  have hn0 : (env "b" * env "c") + (((-1) * env "a") * env "d") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule16_nondegenerate])
  have hn0v : (env "b" * env "c") + (-env "a" * env "d") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule16_nondegenerate])
  have hr1 : (env "a") ^ 2 + ((-1) * (env "b") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rule16_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  have hr2 : ((env "a" * env "d") * env "m") + ((env "b" * env "c") * (env "m" + 1)) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "m")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "m") (.int 1)))) (.int 0)) (by simp [rule16_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hc3 :=
      hc (.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule16_nondegenerate])
  have hn3_0 : env "f" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hda : env "a" ≠ 0 := by
    intro hza
    have hzb : env "b" = 0 := by
      have h2 : env "b" ^ 2 = 0 := by linear_combination (-1) * hr1 - (-env "a") * hza
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn0 (by linear_combination (-env "d") * hza + (env "c") * hzb)
  have hdb : env "b" ≠ 0 := by
    intro hzb
    have hza : env "a" = 0 := by
      have h2 : env "a" ^ 2 = 0 := by linear_combination (1) * hr1 - (-env "b") * hzb
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn0 (by linear_combination (env "c") * hzb + (-env "d") * hza)
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule16_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule16_nondegenerate.body →
      (m < 0 → (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * w))))) ≠ 0) := by
    intro w h
    simp [rule16_nondegenerate, Defined, eval, Interp.complex, hkm] at h ⊢
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule16_nondegenerate, Defined, eval, Interp.complex, hkm,
        Toolkit.intValue_complex_neg_one] at h hn0 hn3_0 hn3_1 hda hdb ⊢
    tauto
  · have hfun : (fun w => eval Interp.complex (Function.update env "x" w)
        rule16_nondegenerate.result) =
            fun w => (((((-1) * env "d") * Complex.cos ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * w)))))) ^ (m)) *
            ((env "f" * (env "m" + 1)))⁻¹) := by
      funext w
      simp [rule16_nondegenerate, eval, Interp.complex, hkm, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule16_nondegenerate.body =
        ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t))))) := by
      simp [rule16_nondegenerate, eval, Interp.complex, hkm]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine ((((hasDerivAt_const t (((-1) *
        env "d"))).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t (((env "f" * (env "m" + 1)))⁻¹))).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply]
    have hr2c : ((env "a" * env "d") * ((m : ℤ) : ℂ)) +
        ((env "b" * env "c") * (((m : ℤ) : ℂ) + 1)) - (0) = 0 :=
        by rw [← (intValue?_eq _ _).1 hkm]; exact hr2
    have hn3_1c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn3_1
    rw [(intValue?_eq _ _).1 hkm] at *
    have hP := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
          add_zero]
      generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      refine mul_left_cancel₀ hdb ?_
      linear_combination (0) * hP + (0) * hr1 + (-1) * hr2c
    · have hdmm : (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m -
        1 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have e0m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ m =
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
            1) 1 hdmm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
            1) 2 hdmm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
            1) 3 hdmm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0m]
      generalize ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = Pm
      generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      refine mul_left_cancel₀ hda ?_
      linear_combination (-env "a"*env "b"*env "d"*env "f"*Pm*((m : ℤ) : ℂ)) * hP +
          (-env "c"*env "f"*Pm*((m : ℤ) : ℂ) - env "c"*env "f"*Pm) * hr1 +
          (-env "a"*env "f"*Pm*S - env "b"*env "f"*Pm) * hr2c

set_option maxHeartbeats 1000000 in
theorem rule18_nondegenerate_real : rule18_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule18_nondegenerate.conditions rule18_nondegenerate.body
    rule18_nondegenerate.result rule18_nondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "b" * env "c") + (((-1) * env "a") * env "d") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule18_nondegenerate])
  have hn0v : (env "b" * env "c") + (-env "a" * env "d") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule18_nondegenerate])
  have hr1 : (env "a") ^ 2 + ((-1) * (env "b") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rule18_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] at h
    linear_combination h
  have hc3 :=
      hc (.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule18_nondegenerate])
  have hn3_0 : env "f" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hda : env "a" ≠ 0 := by
    intro hza
    have hzb : env "b" = 0 := by
      have h2 : env "b" ^ 2 = 0 := by linear_combination (-1) * hr1 - (-env "a") * hza
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn0 (by linear_combination (-env "d") * hza + (env "c") * hzb)
  have hdb : env "b" ≠ 0 := by
    intro hzb
    have hza : env "a" = 0 := by
      have h2 : env "a" ^ 2 = 0 := by linear_combination (1) * hr1 - (-env "b") * hzb
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn0 (by linear_combination (env "c") * hzb + (-env "d") * hza)
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule18_nondegenerate, Defined, eval, Interp.real, hkm] at h
  have hb2 : -1 < m := by
    have h := hc (.ge (.var "m") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1))))) (by simp [rule18_nondegenerate])
    have h' : (-1 : ℝ) < ((m : ℤ) : ℝ) := by
      rw [← (intValue?_eq _ _).1 hkm]
      simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_neg_one] at h
      rcases h with h | h <;> linarith
    exact_mod_cast h'
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule18_nondegenerate.body →
      (m < 0 → (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w))))) ≠ 0) := by
    intro w h
    simp [rule18_nondegenerate, Defined, eval, Interp.real, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule18_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, hkm] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule18_nondegenerate, Defined, eval, recEnv, Interp.real, hkm,
        Toolkit.intValue_real_neg_one] at h hn0 hn3_0 hn3_1 hda hdb ⊢
    tauto
  · simp only [rule18_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m)) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkm, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule18_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule18_nondegenerate.result) =
            fun w => (((((-1) * env "d") * Real.cos ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w)))))) ^ (m)) *
            ((env "f" * (env "m" + 1)))⁻¹) +
            ((((env "a" * env "d") * env "m") + ((env "b" * env "c") * (env "m" + 1))) *
            ((env "b" * (env "m" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rule18_nondegenerate, eval, recEnv, Interp.real, hkm, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule18_nondegenerate.body =
        ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t))))) := by
      simp [rule18_nondegenerate, eval, Interp.real, hkm]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (((-1) *
        env "d"))).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t (((env "f" * (env "m" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply]
    have hn3_1c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn3_1
    rw [(intValue?_eq _ _).1 hkm] at *
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
          add_zero]
      generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      ring
    · have hdmm : (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have e0m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ m =
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m - 1) 1 hdmm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m - 1) 2 hdmm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m - 1) 3 hdmm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0m]
      generalize ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = Pm
      generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "b"^2*env "d"*env "f"*Pm*((m : ℤ) : ℝ)) * hP +
          (env "d"*env "f"*Pm*((m : ℤ) : ℝ)) * hr1

set_option maxHeartbeats 1000000 in
theorem rule18_nondegenerate_complex : rule18_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule18_nondegenerate.conditions rule18_nondegenerate.body
    rule18_nondegenerate.result rule18_nondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "b" * env "c") + (((-1) * env "a") * env "d") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule18_nondegenerate])
  have hn0v : (env "b" * env "c") + (-env "a" * env "d") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule18_nondegenerate])
  have hr1 : (env "a") ^ 2 + ((-1) * (env "b") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rule18_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  have hc3 :=
      hc (.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule18_nondegenerate])
  have hn3_0 : env "f" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc3
  have hda : env "a" ≠ 0 := by
    intro hza
    have hzb : env "b" = 0 := by
      have h2 : env "b" ^ 2 = 0 := by linear_combination (-1) * hr1 - (-env "a") * hza
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn0 (by linear_combination (-env "d") * hza + (env "c") * hzb)
  have hdb : env "b" ≠ 0 := by
    intro hzb
    have hza : env "a" = 0 := by
      have h2 : env "a" ^ 2 = 0 := by linear_combination (1) * hr1 - (-env "b") * hzb
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn0 (by linear_combination (env "c") * hzb + (-env "d") * hza)
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule18_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  have hb2 : -1 < m := by
    have h := hc (.ge (.var "m") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1))))) (by simp [rule18_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_neg_one, (intValue?_eq _ _).1 hkm,
        Complex.ext_iff] at h
    have h' : (-1 : ℝ) < ((m : ℤ) : ℝ) := by
      rcases h with h | h <;> linarith
    exact_mod_cast h'
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule18_nondegenerate.body →
      (m < 0 → (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * w))))) ≠ 0) := by
    intro w h
    simp [rule18_nondegenerate, Defined, eval, Interp.complex, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule18_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, hkm] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule18_nondegenerate, Defined, eval, recEnv, Interp.complex, hkm,
        Toolkit.intValue_complex_neg_one] at h hn0 hn3_0 hn3_1 hda hdb ⊢
    tauto
  · simp only [rule18_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m)) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, hkm, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule18_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule18_nondegenerate.result) =
            fun w => (((((-1) * env "d") * Complex.cos ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * w)))))) ^ (m)) *
            ((env "f" * (env "m" + 1)))⁻¹) +
            ((((env "a" * env "d") * env "m") + ((env "b" * env "c") * (env "m" + 1))) *
            ((env "b" * (env "m" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rule18_nondegenerate, eval, recEnv, Interp.complex, hkm, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule18_nondegenerate.body =
        ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t))))) := by
      simp [rule18_nondegenerate, eval, Interp.complex, hkm]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (((-1) *
        env "d"))).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t (((env "f" * (env "m" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply]
    have hn3_1c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn3_1
    rw [(intValue?_eq _ _).1 hkm] at *
    have hP := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
          add_zero]
      generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      ring
    · have hdmm : (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m -
        1 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have e0m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ m =
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
            1) 1 hdmm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
            1) 2 hdmm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
            1) 3 hdmm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0m]
      generalize ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = Pm
      generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "b"^2*env "d"*env "f"*Pm*((m : ℤ) : ℂ)) * hP +
          (env "d"*env "f"*Pm*((m : ℤ) : ℂ)) * hr1

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1000000 in
theorem rule9_nondegenerate_real : rule9_nondegenerate.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule9_nondegenerate.conditions rule9_nondegenerate.body
    rule9_nondegenerate.result
  intro env hc t hF
  have hr0 : (env "b" * env "c") + (env "a" * env "d") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)) (by simp [rule9_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hr1 : (env "a") ^ 2 + ((-1) * (env "b") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rule9_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] at h
    linear_combination h
  have hr2 : (env "m" + env "n") + 1 - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)) (by simp [rule9_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hc4 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0)) (by simp [rule9_nondegenerate])
  have hn4_0 : env "a" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc4
  have hn4_1 : env "f" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc4
  have hn4_2 : (2 * env "m") + 1 ≠ 0 := by
    have h := hc4
    simp [Cond.Holds, Defined, eval] at h
    tauto
  have hdb : env "b" ≠ 0 := by
    intro hzb
    have hza : env "a" = 0 := by
      have h2 : env "a" ^ 2 = 0 := by linear_combination (1) * hr1 - (-env "b") * hzb
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn4_0 (by linear_combination (1) * hza)
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule9_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule9_nondegenerate, Defined, eval, Interp.real, hkm, hkk] at h
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "n" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "n" + -2) = some (k - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule9_nondegenerate.body →
      (m < 0 → (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w))))) ≠ 0) ∧
          (k < 0 → (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * w))))) ≠ 0) := by
    intro w h
    simp [rule9_nondegenerate, Defined, eval, Interp.real, hkm, hkk] at h ⊢
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule9_nondegenerate, Defined, eval, Interp.real, hkm, hkk,
        Toolkit.intValue_real_neg_one] at h hn4_0 hn4_1 hn4_2 hdb ⊢
    tauto
  · have hfun : (fun w => eval Interp.real (Function.update env "x" w)
        rule9_nondegenerate.result) =
            fun w => ((((env "b" * Real.cos ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w)))))) ^ (m)) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * w)))))) ^ (k)) *
            (((env "a" * env "f") * ((2 * env "m") + 1)))⁻¹) := by
      funext w
      simp [rule9_nondegenerate, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule9_nondegenerate.body =
        ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k) := by
      simp [rule9_nondegenerate, eval, Interp.real, hkm, hkk]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k) _ (hdzk (k) (by omega))) ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "a" * env "f") * ((2 * env "m") + 1)))⁻¹))).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply]
    have hr2c : (((m : ℤ) : ℝ) + ((k : ℤ) : ℝ)) + 1 - (0) = 0 :=
        by rw [← (intValue?_eq _ _).1 hkm, ← (intValue?_eq _ _).1 hkk]; exact hr2
    have hn4_2c : (2 * ((m : ℤ) : ℝ)) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn4_2
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        subst hk0
        simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (0) * hP + (0) * hr0 + (0) * hr1 + (-env "a" - env "b"*S) * hr2c
      · subst hm0
        simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ k - 1 :=
            by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ k =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k + 1) =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k + 2) =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k]
        generalize ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) = Pk
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        refine mul_left_cancel₀ hn4_0 ?_
        linear_combination (env "a"*env "b"*env "d"*Pk*((k : ℤ) : ℝ)) * hP +
            (-env "a"*Pk*S - env "b"*Pk*S^2*((k : ℤ) : ℝ) - env "b"*Pk*S^2 +
            env "b"*Pk*((k : ℤ) : ℝ)) * hr0 + (-env "c"*Pk) * hr1 +
            (env "b"^2*env "c"*Pk*S^2 - env "b"^2*env "c"*Pk) * hr2c
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m - 1 :=
            by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ m =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        generalize ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = Pm
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        have hden : ((m : ℤ) : ℝ) * 2 + 1 ≠ 0 := fun h0 => hn4_2c (by linear_combination (1) * h0)
        rw [div_eq_iff hden]
        linear_combination (env "b"^2*Pm*((m : ℤ) : ℝ)) * hP + (0) * hr0 +
            (-2*Pm*((m : ℤ) : ℝ) - Pm) * hr1 +
            (-2*env "a"*env "b"*Pm*S - env "b"^2*Pm*S^2 - env "b"^2*Pm) * hr2c
      · have hdmm : (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m - 1 :=
          by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ m =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        have hdmk : (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ k - 1 :=
            by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ k =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k + 1) =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k + 2) =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k]
        generalize ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = Pm
        generalize ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) = Pk
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        have hdn0 : ((m : ℤ) : ℝ) * 2 + 1 ≠ 0 := fun h0 => hn4_2c (by linear_combination (1) * h0)
        field_simp
        linear_combination (env "a"*env "b"*env "d"*env "f"*Pk*Pm*((k : ℤ) : ℝ) +
            env "b"^2*env "c"*env "f"*Pk*Pm*((m : ℤ) : ℝ) +
            env "b"^2*env "d"*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) +
            env "b"^2*env "d"*env "f"*Pk*Pm*S*((m : ℤ) : ℝ)) * hP +
            (-2*env "a"*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) - 2*env "a"*env "f"*Pk*Pm*S -
            env "b"*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) - env "b"*env "f"*Pk*Pm*S^2 -
            env "b"*env "f"*Pk*Pm*((m : ℤ) : ℝ) - env "b"*env "f"*Pk*Pm) * hr0 +
            (-2*env "c"*env "f"*Pk*Pm*((m : ℤ) : ℝ) - env "c"*env "f"*Pk*Pm +
            env "d"*env "f"*Pk*Pm*S) * hr1 +
            (-env "a"*env "b"*env "d"*env "f"*Pk*Pm*S^2 + env "a"*env "b"*env "d"*env "f"*Pk*Pm -
            env "b"^2*env "d"*env "f"*Pk*Pm*S^3 + env "b"^2*env "d"*env "f"*Pk*Pm*S) * hr2c

set_option maxHeartbeats 1000000 in
theorem rule9_nondegenerate_complex : rule9_nondegenerate.Holds .complex := by
  show AntiderivHoldsUnder Interp.complex "x" rule9_nondegenerate.conditions rule9_nondegenerate.body
    rule9_nondegenerate.result
  intro env hc t hF
  have hr0 : (env "b" * env "c") + (env "a" * env "d") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)) (by simp [rule9_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hr1 : (env "a") ^ 2 + ((-1) * (env "b") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rule9_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  have hr2 : (env "m" + env "n") + 1 - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)) (by simp [rule9_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hc4 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0)) (by simp [rule9_nondegenerate])
  have hn4_0 : env "a" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc4
  have hn4_1 : env "f" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc4
  have hn4_2 : (2 * env "m") + 1 ≠ 0 := by
    have h := hc4
    simp [Cond.Holds, Defined, eval] at h
    tauto
  have hdb : env "b" ≠ 0 := by
    intro hzb
    have hza : env "a" = 0 := by
      have h2 : env "a" ^ 2 = 0 := by linear_combination (1) * hr1 - (-env "b") * hzb
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn4_0 (by linear_combination (1) * hza)
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule9_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule9_nondegenerate, Defined, eval, Interp.complex, hkm, hkk] at h
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "n" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "n" + -2) = some (k - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule9_nondegenerate.body →
      (m < 0 → (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * w))))) ≠ 0) ∧
          (k < 0 → (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * w))))) ≠ 0) := by
    intro w h
    simp [rule9_nondegenerate, Defined, eval, Interp.complex, hkm, hkk] at h ⊢
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule9_nondegenerate, Defined, eval, Interp.complex, hkm, hkk,
        Toolkit.intValue_complex_neg_one] at h hn4_0 hn4_1 hn4_2 hdb ⊢
    tauto
  · have hfun : (fun w => eval Interp.complex (Function.update env "x" w)
        rule9_nondegenerate.result) =
            fun w => ((((env "b" * Complex.cos ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * w)))))) ^ (m)) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * w)))))) ^ (k)) *
            (((env "a" * env "f") * ((2 * env "m") + 1)))⁻¹) := by
      funext w
      simp [rule9_nondegenerate, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule9_nondegenerate.body =
        ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k) := by
      simp [rule9_nondegenerate, eval, Interp.complex, hkm, hkk]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k) _ (hdzk (k) (by omega))) ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "a" * env "f") * ((2 * env "m") + 1)))⁻¹))).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply]
    have hr2c : (((m : ℤ) : ℂ) + ((k : ℤ) : ℂ)) + 1 - (0) = 0 :=
        by rw [← (intValue?_eq _ _).1 hkm, ← (intValue?_eq _ _).1 hkk]; exact hr2
    have hn4_2c : (2 * ((m : ℤ) : ℂ)) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn4_2
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    have hP := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        subst hk0
        simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (0) * hP + (0) * hr0 + (0) * hr1 + (-env "a" - env "b"*S) * hr2c
      · subst hm0
        simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ k -
            1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ k =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k + 1) =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k + 2) =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k]
        generalize ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) = Pk
        generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        refine mul_left_cancel₀ hn4_0 ?_
        linear_combination (env "a"*env "b"*env "d"*Pk*((k : ℤ) : ℂ)) * hP +
            (-env "a"*Pk*S - env "b"*Pk*S^2*((k : ℤ) : ℂ) - env "b"*Pk*S^2 +
            env "b"*Pk*((k : ℤ) : ℂ)) * hr0 + (-env "c"*Pk) * hr1 +
            (env "b"^2*env "c"*Pk*S^2 - env "b"^2*env "c"*Pk) * hr2c
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m -
            1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ m =
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
              1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
              1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
              1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        generalize ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = Pm
        generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        have hden : ((m : ℤ) : ℂ) * 2 + 1 ≠ 0 := fun h0 => hn4_2c (by linear_combination (1) * h0)
        rw [div_eq_iff hden]
        linear_combination (env "b"^2*Pm*((m : ℤ) : ℂ)) * hP + (0) * hr0 +
            (-2*Pm*((m : ℤ) : ℂ) - Pm) * hr1 +
            (-2*env "a"*env "b"*Pm*S - env "b"^2*Pm*S^2 - env "b"^2*Pm) * hr2c
      · have hdmm : (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m -
          1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ m =
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
              1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
              1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
              1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        have hdmk : (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ k -
            1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ k =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k + 1) =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k + 2) =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k]
        generalize ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = Pm
        generalize ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) = Pk
        generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
        have hdn0 : ((m : ℤ) : ℂ) * 2 + 1 ≠ 0 := fun h0 => hn4_2c (by linear_combination (1) * h0)
        field_simp
        linear_combination (env "a"*env "b"*env "d"*env "f"*Pk*Pm*((k : ℤ) : ℂ) +
            env "b"^2*env "c"*env "f"*Pk*Pm*((m : ℤ) : ℂ) +
            env "b"^2*env "d"*env "f"*Pk*Pm*S*((k : ℤ) : ℂ) +
            env "b"^2*env "d"*env "f"*Pk*Pm*S*((m : ℤ) : ℂ)) * hP +
            (-2*env "a"*env "f"*Pk*Pm*S*((m : ℤ) : ℂ) - 2*env "a"*env "f"*Pk*Pm*S -
            env "b"*env "f"*Pk*Pm*S^2*((m : ℤ) : ℂ) - env "b"*env "f"*Pk*Pm*S^2 -
            env "b"*env "f"*Pk*Pm*((m : ℤ) : ℂ) - env "b"*env "f"*Pk*Pm) * hr0 +
            (-2*env "c"*env "f"*Pk*Pm*((m : ℤ) : ℂ) - env "c"*env "f"*Pk*Pm +
            env "d"*env "f"*Pk*Pm*S) * hr1 +
            (-env "a"*env "b"*env "d"*env "f"*Pk*Pm*S^2 + env "a"*env "b"*env "d"*env "f"*Pk*Pm -
            env "b"^2*env "d"*env "f"*Pk*Pm*S^3 + env "b"^2*env "d"*env "f"*Pk*Pm*S) * hr2c

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- RUBI rule19_nondegenerate: explicit term by the symbolic derivative. -/
theorem rule19_nondegenerate_real : rule19_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule19_nondegenerate.conditions rule19_nondegenerate.body rule19_nondegenerate.result rule19_nondegenerate.integrals
  have hm1 : Interp.real.toInt? (-1 : ℝ) = some (-1) := by simpa using Interp.toInt?_cast Interp.real (-1)
  have hm2 : Interp.real.toInt? (-2 : ℝ) = some (-2) := by simpa using Interp.toInt?_cast Interp.real (-2)
  have h2 : Interp.real.toInt? (2 : ℝ) = some 2 := by simpa using Interp.toInt?_cast Interp.real 2
  have hm11 : Interp.real.toInt? (-1 + -1 : ℝ) = some (-2) := by
    rw [show (-1 + -1 : ℝ) = -2 by norm_num]; exact hm2
  have hn1 : Interp.real.toInt? (1 : ℝ) = some 1 := by simpa using Interp.toInt?_cast Interp.real 1
  have hn3 : Interp.real.toInt? (3 : ℝ) = some 3 := by simpa using Interp.toInt?_cast Interp.real 3
  have hn21 : Interp.real.toInt? (2 + -1 : ℝ) = some 1 := by rw [show (2 + -1 : ℝ) = 1 by norm_num]; exact hn1
  have hn31 : Interp.real.toInt? (3 + -1 : ℝ) = some 2 := by rw [show (3 + -1 : ℝ) = 2 by norm_num]; exact h2
  have hn32 : Interp.real.toInt? (3 + -2 : ℝ) = some 1 := by rw [show (3 + -2 : ℝ) = 1 by norm_num]; exact hn1
  have hn10 : Interp.real.toInt? (1 + -1 : ℝ) = some 0 := by simpa using Interp.toInt?_cast Interp.real 0
  have dln : ∀ z : ℝ, Interp.real.lnDefined z ↔ 0 < z := fun _ => Iff.rfl
  have dtan : ∀ z : ℝ, Interp.real.tanDefined z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dasin : ∀ z : ℝ, Interp.real.fnDefined .arcsin z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have dacos : ∀ z : ℝ, Interp.real.fnDefined .arccos z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have droot : ∀ z n : ℝ, Interp.real.root z n = Real.sqrt z := fun _ _ => rfl
  refine antiderivRec_lin2 Calc.real _ ((rule19_nondegenerate.integrals[0]!).2) ((rule19_nondegenerate.integrals[1]!).2) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [droot, Real.sqrt_eq_zero', rule19_nondegenerate, Defined, eval, hm1] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule19_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc0
  have hc1 := hcs (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rule19_nondegenerate])
  simp [Cond.Holds, Defined, eval, h2] at hc1
  have hc2 := hcs (.ne (.var "b") (.int 0)) (by simp [rule19_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc2]
  · simp [Defined, eval, hm1, hc2]
  · simp [Calc.real, droot, Real.sqrt_eq_zero', rule19_nondegenerate, eval, Ok, Expr.varList, hm1, h2]
    assumption
  · simp [droot, Real.sqrt_eq_zero', rule19_nondegenerate, Defined, eval, hm1]
    simp_all
  · simp [Calc.real, rule19_nondegenerate, eval, Ok, Expr.varList, h2]
    assumption
  · simp [rule19_nondegenerate, Defined, eval]
    assumption
  · simp [droot, rule19_nondegenerate, eval, hm1]
    field_simp
    grind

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

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- 4.1.2.1 #3: `(a + b sin) (c + d sin) = a c cos²`. -/
theorem rubi4121r3_holdsF [CharZero 𝕜] (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule3.conditions
      rule3.body rule3.result
      rule3.integrals := by
  intro env hcs t hF
  simp [rule3, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  obtain ⟨q1, q2, ⟨M, hM⟩, -⟩ := hcs
  have hM := (I.toInt?_eq _ _).1 hM
  subst hM
  obtain ⟨h1, h2⟩ := hF
  have i1 : 2 * (M : 𝕜) = ((2 * M : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [K.pow_two] at q2
  simp only [i1, K.pow_int]
  have ha : a ≠ 0 := by
    rintro rfl
    have hb : b = 0 := by simpa using q2
    exact K.ne_zero _ _ h1.self_of_nhds (by rw [hb]; ring)
  have hbd : b * d = -(a * c) := by
    apply mul_left_cancel₀ ha
    linear_combination b * q1 + c * q2
  have e1 : ∀ x, (a + b * I.sin (e + f * x)) * (c + d * I.sin (e + f * x)) = (a * c) * I.cos
    (e + f * x) ^ 2 := by
    intro x
    linear_combination I.sin (e + f * x) ^ 2 * hbd + I.sin (e + f * x) * q1 - a * c * fc.sq
      (e + f * x)
  have hc : c ≠ 0 := by
    intro h0
    have h := mul_ne_zero (K.ne_zero _ _ h1.self_of_nhds) (K.ne_zero _ _ h2.self_of_nhds)
    rw [e1 t, h0] at h
    simp at h
  have hv : ∀ᶠ x in 𝓝 t, I.cos (e + f * x) ≠ 0 := by
    filter_upwards [h1, h2] with x h1 h2 h0
    have h := mul_ne_zero (K.ne_zero _ _ h1) (K.ne_zero _ _ h2)
    rw [e1 x, h0] at h
    simp at h
  refine ⟨⟨hv.mono fun x h => K.int_defined _ _ h, h2.mono fun x h => K.defined_of_eq (-M) h
    (by push_cast; ring)⟩, fun Φ h => ⟨⟨K.int_defined _ _ ha, K.int_defined _ _ hc⟩, ?_⟩⟩
  refine (h.const_mul _).congr_deriv ?_
  have v0 := hv.self_of_nhds
  have b1 := K.ne_zero _ _ h1.self_of_nhds
  have b2 := K.ne_zero _ _ h2.self_of_nhds
  have e2 := congrArg (· ^ M) (e1 t)
  simp only [mul_zpow] at e2
  rw [K.pow_eq (-M) b2 (show n + -(M : 𝕜) = n + ((-M : ℤ) : 𝕜) by push_cast; ring), zpow_neg,
    zpow_mul]
  have b3 := zpow_ne_zero M b2
  field_simp
  first
    | linear_combination -P.pow (c + d * I.sin (e + f * t)) n * e2
    | linear_combination P.pow (c + d * I.sin (e + f * t)) n * e2
    | grind

theorem rule3_fractional_real : rule3.HoldsF .real :=
  rubi4121r3_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule3_fractional_complex : rule3.HoldsF .complex :=
  rubi4121r3_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi4121r21` with the condition `f ≠ 0`. -/
def rule21_nondegenerate : CRule :=
  { rule21 with
    id := rule21.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .int (.app2 .mul (.int 2) (.var "m"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.2.1 #21: raising `m` by 1. -/
theorem rubi4121r21Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule21_nondegenerate.conditions
      rule21_nondegenerate.body
        rule21_nondegenerate.result
      rule21_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule21_nondegenerate, rule21, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hba := hF
  obtain ⟨hn1, hn2, hl1, hi1, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((chain (f := fun v => e + f * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v)) hd1.self_of_nhds
    (((chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + 1) = P.pow (a + b * I.sin (e + f * t)) m *
    (a + b * I.sin (e + f * t)) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hd1 h1 hp1
  generalize P.pow (a + b * I.sin (e + f * t)) (m + 1) = W1 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : a + b * sn1 = z1 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1
  grind

theorem rule21_nondegenerate_fractional_real : rule21_nondegenerate.HoldsF .real
  :=
  rubi4121r21Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule21_nondegenerate_fractional_complex : rule21_nondegenerate.HoldsF
  .complex :=
  rubi4121r21Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi4121r11` with the condition `f ≠ 0`. -/
def rule11_nondegenerate : CRule :=
  { rule11 with
    id := rule11.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .or (.ge (.var "m") (.var "n")) (.ge (.var "n") (.int (-1))),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.2.1 #11: raising `m` by 1. -/
theorem rubi4121r11Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule11_nondegenerate.conditions
      rule11_nondegenerate.body
        rule11_nondegenerate.result
      rule11_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule11_nondegenerate, rule11, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, he2, hl1, -, hi1, hi2, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬2 * m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((chain (f := fun v => e + f * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v)) hba.self_of_nhds
    (((chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp'
    (f := fun v => c + d * I.sin (e + f * v)) hbb.self_of_nhds
    (((chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + 1) = P.pow (a + b * I.sin (e + f * t)) m *
    (a + b * I.sin (e + f * t)) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  generalize P.pow (a + b * I.sin (e + f * t)) (m + 1) = W1 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W2 at *
  generalize P.pow (c + d * I.sin (e + f * t)) n = W3 at *
  have hsc3 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : a + b * sn1 = z1 at *
  generalize hz2 : c + d * sn1 = z2 at *
  generalize hw1 : 2 * m + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rule11_nondegenerate_fractional_real : rule11_nondegenerate.HoldsF .real
  :=
  rubi4121r11Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule11_nondegenerate_fractional_complex : rule11_nondegenerate.HoldsF
  .complex :=
  rubi4121r11Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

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

/-- 4.1.2.1 #9: closed form. -/
theorem rubi4121r9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivHoldsUnderF I P "x" rule9_nondegenerate.conditions
      rule9_nondegenerate.body
      rule9_nondegenerate.result := by
  intro env hcs t hF
  simp [rule9_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, he2, he3, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  refine ⟨by tauto, ?_⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v)) hb2.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).congr_deriv ?_
  simp only [Pi.mul_apply]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : 2 * m + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he2)
  · field_simp
    subst hw1 hz1 hz2
    clear hn1 hn2 hn3 hn4 hb10 hb20
    grind
  · field_simp
    subst hw1 hz1 hz2
    clear hn1 hn2 hn3 hn4 hb10 hb20
    grind

theorem rule9_nondegenerate_fractional_real : rule9_nondegenerate.HoldsF .real :=
  rubi4121r9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives

theorem rule9_nondegenerate_fractional_complex : rule9_nondegenerate.HoldsF .complex :=
  rubi4121r9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives

omit [CharZero 𝕜] in
/-- 4.1.2.1 #15: splitting into two integrals. -/
theorem rubi4121r15Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" rule15_nondegenerate.conditions
      rule15_nondegenerate.body
      rule15_nondegenerate.result rule15_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule15_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_neg_one] at *
  have hb1 := hF
  have hn1 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb10]
  generalize P.pow (b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : b * sn = z1 at *
  clear trig
  field_simp
  subst hz1
  clear hn1 hb10
  grind

theorem rule15_nondegenerate_fractional_real : rule15_nondegenerate.HoldsF .real :=
  rubi4121r15Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives

theorem rule15_nondegenerate_fractional_complex : rule15_nondegenerate.HoldsF .complex :=
  rubi4121r15Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives

/-- 4.1.2.1 #16: closed form. -/
theorem rubi4121r16Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivHoldsUnderF I P "x" rule16_nondegenerate.conditions
      rule16_nondegenerate.body
      rule16_nondegenerate.result := by
  intro env hcs t hF
  simp [rule16_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, he1, he2, hn2, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  refine ⟨by tauto, ?_⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).neg).congr_deriv ?_
  try simp only [Pi.mul_apply]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hz1
    clear hn1 hn2 hn3 hb10
    grind
  · field_simp
    subst hw1 hw2 hz1
    clear hn1 hn2 hn3 hb10
    grind

theorem rule16_nondegenerate_fractional_real : rule16_nondegenerate.HoldsF .real :=
  rubi4121r16Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives

theorem rule16_nondegenerate_fractional_complex : rule16_nondegenerate.HoldsF .complex :=
  rubi4121r16Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives

/-- 4.1.2.1 #17: raising `m` by 1. -/
theorem rubi4121r17Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" rule17_nondegenerate.conditions
      rule17_nondegenerate.body
      rule17_nondegenerate.result rule17_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule17_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, he1, -, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : 2 * m + 1 = w2 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hz1
    clear hn1 hn2 hn3 hn4 hg1 hb10
    grind
  · field_simp
    subst hw1 hw2 hz1
    clear hn1 hn2 hn3 hn4 hg1 hb10
    grind

theorem rule17_nondegenerate_fractional_real : rule17_nondegenerate.HoldsF .real :=
  rubi4121r17Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives

theorem rule17_nondegenerate_fractional_complex : rule17_nondegenerate.HoldsF .complex :=
  rubi4121r17Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives

/-- 4.1.2.1 #18: rewriting as another integral. -/
theorem rubi4121r18Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" rule18_nondegenerate.conditions
      rule18_nondegenerate.body
      rule18_nondegenerate.result rule18_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule18_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, he1, -, hn2, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hz1
    clear hn1 hn2 hn3 hg1 hb10
    grind
  · field_simp
    subst hw1 hw2 hz1
    clear hn1 hn2 hn3 hg1 hb10
    grind

theorem rule18_nondegenerate_fractional_real : rule18_nondegenerate.HoldsF .real :=
  rubi4121r18Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives

theorem rule18_nondegenerate_fractional_complex : rule18_nondegenerate.HoldsF .complex :=
  rubi4121r18Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives

omit [CharZero 𝕜] in
/-- 4.1.2.1 #23: splitting into two integrals. -/
theorem rubi4121r23Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" rule23_nondegenerate.conditions
      rule23_nondegenerate.body
      rule23_nondegenerate.result rule23_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule23_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  clear hn1 hn2 hn3 hb10
  grind

theorem rule23_nondegenerate_fractional_real : rule23_nondegenerate.HoldsF .real :=
  rubi4121r23Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives

theorem rule23_nondegenerate_fractional_complex : rule23_nondegenerate.HoldsF .complex :=
  rubi4121r23Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives

/-- 4.1.2.1 #25: raising `m` by 1. -/
theorem rubi4121r25Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" rule25_nondegenerate.conditions
      rule25_nondegenerate.body
      rule25_nondegenerate.result rule25_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule25_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, -, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬a ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).add
    ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : 2 * m + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz1
    clear hn1 hn2 hn3 hg1 hb10
    grind
  · field_simp
    subst hw1 hz1
    clear hn1 hn2 hn3 hg1 hb10
    grind

theorem rule25_nondegenerate_fractional_real : rule25_nondegenerate.HoldsF .real :=
  rubi4121r25Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives

theorem rule25_nondegenerate_fractional_complex : rule25_nondegenerate.HoldsF .complex :=
  rubi4121r25Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule22_v2fractional_real : CRule.HoldsFX rule22.heads rule22 .real :=
  ⟨by simp [Supported, rule22.heads], fun E _ => trig_away_withExt (a := "e") (b := "f") E .cos (by decide) (by decide) (by decide) (by decide)
    fun env H₀ => by
    have hf₀ : env "f" ≠ 0 := value_ne_zero (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 6)
      rfl))
    have hc₀ : env "c" ≠ 0 := value_ne_zero (e := .var "c") (H₀ _ (List.mem_of_getElem? (i := 8)
      rfl))
    have hq : env "c" ^ 2 + -1 * env "d" ^ 2 = 0 := by
      simpa [CondF, evalF, DefinedF, RealRule.pow_eq] using (H₀ _ (List.mem_of_getElem? (i := 3)
        rfl))
    refine ⟨hf₀, fun σ => env "c" * (env "f")⁻¹ * σ, fun v => Real.sin (env "e" + env "f" * v), fun
      v hc hF => ?_⟩
    dsimp only [rule22, TrigPoint] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_nat, RealRule.def_quarter, RealRule.def_root,
      RealRule.def_funs, RealRule.def_ratios, RealRule.def_pow, evalF, RealRule.casts,
      RealRule.pow_eq, RealRule.evals, RealRule.eval_ratios, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
    have hD := RealRule.hasStrictDerivAt_sin_line (env "e") (env "f") v
    obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign hc
    have hc' := abs_pos.2 hc
    have hf₁ : Real.cos (env "e" + env "f" * v) * env "f" ≠ 0 := mul_ne_zero hc hf₀
    obtain ⟨u₁, u₂, u₃⟩ := RealRule.unit_pos hc hsc
    have r := RealRule.sqrt_pair u₁ u₃
    have r₀ : √(1 + Real.sin (env "e" + env "f" * v)) * √(1 + -1 * Real.sin (env "e" + env "f" * v))
      ≠ 0 := r ▸ hc'.ne'
    obtain ⟨w₁, w₂, w₃⟩ := RealRule.ratio_pos hc hsc hc₀ hq
    have t₁ := Real.sqrt_pos.2 w₁
    have t₂ := Real.sqrt_pos.2 w₂
    have t := RealRule.sqrt_pair w₁ w₃
    have t₃ := Real.mul_self_sqrt w₁.le
    have eX : env "c" + env "d" * Real.sin (env "e" + env "f" * v) = env "c" * (√(1 + env "d" * (env
      "c")⁻¹ * Real.sin (env "e" + env "f" * v)) * √(1 + env "d" * (env "c")⁻¹ * Real.sin (env "e" +
      env "f" * v))) := by
      rw [t₃]
      field_simp
    rw [s₀, eX]
    refine ⟨fun E hE hx => ?_, by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), _, hD, hf₁, ?_⟩
    · rw [hx, hE "c" (by decide) (by decide), hE "e" (by decide) (by decide), hE "f" (by decide) (by
      decide)]
      refine ⟨by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), ?_⟩
      rw [mul_assoc (env "f"), r]
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
    · skip
      generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v)) ^ env "m" = T at *
      generalize √(1 + env "d" * (env "c")⁻¹ * Real.sin (env "e" + env "f" * v)) = X at *
      generalize √(1 + -1 * env "d" * (env "c")⁻¹ * Real.sin (env "e" + env "f" * v)) = Y at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      rw [← t]
      field_simp
      linear_combination -T * s₂⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule2_listRule2_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule2_listRule2.conditions rule2_listRule2.body
        rule2_listRule2.result rule2_listRule2.integrals := by
  refine L.reduction (derivative% rule2_listRule2) rfl (by decide) fun env hc x hF => ?_
  simp only [rule2_listRule2, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  refine ⟨hF, ⟨H4, H4⟩, ?_⟩
  generalize I.sin (e + f * x) = X1 at *
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule2_listRule2_fractional_real : rule2_listRule2.HoldsF .real :=
    rule2_listRule2_reduction Laws.real

theorem rule2_listRule2_fractional_complex : rule2_listRule2.HoldsF .complex :=
    rule2_listRule2_reduction Laws.complex

theorem rule6_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule6.conditions rule6.body rule6.result rule6.integrals := by
  refine L.reduction (derivative% rule6) rfl (by decide) fun env hc x hF => ?_
  simp only [rule6, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨hq1, hq2, ⟨k1, hi1⟩, Hg1, Ho1, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = (k1 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H2)).2 (by linear_combination hq1)
  obtain ⟨H7, H8⟩ := hF
  have hr1 := L.root_of_half _ _ (k1 + 1) H7 (by push_cast; ring)
  have hb1 : (a + b * I.sin (e + f * x)) ^ k1 = (a + b * I.sin (e + f * x)) ^ k1 := rfl
  have hp1 := L.half_pow (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) + 1 / 2) (r := I.root
      (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x)) ^ k1) k1 H7
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz1 : (a + b * I.sin (e + f * x)) ^ (k1 - 1) = (a + b * I.sin (e + f * x)) ^ k1 *
      (a + b * I.sin (e + f * x))⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (a + b * I.sin (e + f * x)) ^ (k1 - 1) = (a + b * I.sin (e + f * x)) ^ k1 *
      (a + b * I.sin (e + f * x))⁻¹ := hz1
  have hp2 := L.half_pow (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) + 1 / 2 + -1 * 1) (r :=
      I.root (a + b * I.sin (e + f * x)) 2 * ((a + b * I.sin (e + f * x)) ^ k1 * (a + b * I.sin
      (e + f * x))⁻¹)) (k1 - 1) (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz2 : (a + b * I.sin (e + f * x)) ^ (k1 - 2) = (a + b * I.sin (e + f * x)) ^ k1 *
      ((a + b * I.sin (e + f * x)) ^ 2)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-2)
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb3 : (a + b * I.sin (e + f * x)) ^ (k1 - 2) = (a + b * I.sin (e + f * x)) ^ k1 *
      ((a + b * I.sin (e + f * x)) ^ 2)⁻¹ := hz2
  have hp3 := L.half_pow (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) + 1 / 2 + -1 * 1 + -1)
      (r := I.root (a + b * I.sin (e + f * x)) 2 * ((a + b * I.sin (e + f * x)) ^ k1 *
      ((a + b * I.sin (e + f * x)) ^ 2)⁻¹)) (k1 - 2) (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by
          rw [hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + -1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n * (-(a * d) / b + d * I.sin (e + f * x))⁻¹) 1
      (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n * (-(a * d) / b + d * I.sin (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn1 : 2 * n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 1 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : f * (2 * n + 1) ≠ 0 := by
    rw [show f * (2 * n + 1) = f * (2 * n + 1) by ring]
    exact mul_ne_zero (H3) (hn1)
  have hn3 : d * (2 * n + 1) ≠ 0 := by
    rw [show d * (2 * n + 1) = d * (2 * n + 1) by ring]
    exact mul_ne_zero (H6) (hn1)
  refine ⟨⟨hp2.1, hp5.1⟩, ⟨⟨⟨hp2.1, H8⟩, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_relation ((P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * (a + b * I.sin
      (e + f * x)) ^ k1 * b ^ 2 * I.root (a + b * I.sin (e + f * x)) 2 * (2 * a * n - 2 * a *
      (k1 : 𝕜) + a + 2 * b * n * I.sin (e + f * x) + 2 * b * I.sin (e + f * x) *
      (k1 : 𝕜) - b * I.sin (e + f * x))) / ((2 * n + 1) * (a - b * I.sin (e + f * x)) *
      (a + b * I.sin (e + f * x)) ^ 2)) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_relation ((-(P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * (a + b * I.sin
      (e + f * x)) ^ k1 * I.root (a + b * I.sin (e + f * x)) 2 * (2 * a * n - 2 * a *
      (k1 : 𝕜) + a + 2 * b * n * I.sin (e + f * x) + 2 * b * I.sin (e + f * x) *
      (k1 : 𝕜) - b * I.sin (e + f * x)))) / ((2 * n + 1) * (a - b * I.sin (e + f * x)) *
      (a + b * I.sin (e + f * x)) ^ 2)) hq2 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx2 : -(a * d) / b + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn4 : 2 * n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn5 : a - b * I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by
    rw [show -(a * d) / b + d * I.sin (e + f * x) = (a - b * I.sin (e + f * x)) * (-d / b) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn6 : a - b * I.sin (e + f * x) ≠ 0 := fun h => hn5 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (-(a * d) / b + d * X1) n = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize (a + b * X1) ^ k1 = X4 at *
  generalize I.cos (e + f * x) = X5 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : -(a * d) / b + d * X1 = D2 at *
  generalize eD3 : 2 * n + 1 = D3 at *
  generalize eD4 : a - b * X1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rule6_fractional_real : rule6.HoldsF .real := rule6_reduction Laws.real .real

theorem rule6_fractional_complex : rule6.HoldsF .complex := rule6_reduction Laws.complex .complex

theorem rule10_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule10.conditions rule10.body rule10.result rule10.integrals := by
  refine L.reduction (derivative% rule10) rfl (by decide) fun env hc x hF => ?_
  simp only [rule10, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨hq1, hq2, ⟨k1, hi1⟩, Ho1, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : m = -n + (k1 : 𝕜) - 1 := by linear_combination hi1
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H3)).2 (by linear_combination hq1)
  obtain ⟨H9, H10⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := -n + (k1 : 𝕜) - 1 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) (-n + (k1 : 𝕜) - 1) * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + -1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n * (-(a * d) / b + d * I.sin (e + f * x))⁻¹) 1
      (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := -n + (k1 : 𝕜) - 1 + 1) (r := P.pow
      (a + b * I.sin (e + f * x)) (-n + (k1 : 𝕜) - 1) * (a + b * I.sin (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : 2 * n - 2 * (k1 : 𝕜) + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by
      linear_combination (-1 / 2) * h)
  have hn2 : a * f * (2 * (-n + (k1 : 𝕜) - 1) + 1) ≠ 0 := by
    rw [show a * f * (2 * (-n + (k1 : 𝕜) - 1) + 1) = (-1) * a * f * (2 * n - 2 *
        (k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H4)) (hn1)
  have hn3 : a * (2 * (-n + (k1 : 𝕜) - 1) + 1) ≠ 0 := by
    rw [show a * (2 * (-n + (k1 : 𝕜) - 1) + 1) = (-1) * a * (2 * n - 2 * (k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (hn1)
  refine ⟨⟨hp3.1, H10⟩, ⟨⟨⟨H9, H10⟩, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_relation ((P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) (-n + (k1 : 𝕜) - 1) * b ^ 2 * (2 * a * n - a * (k1 : 𝕜) + a + b * I.sin
      (e + f * x) * (k1 : 𝕜) - b * I.sin (e + f * x))) / (a * (2 * n - 2 * (k1 : 𝕜) + 1) *
      (a - b * I.sin (e + f * x)) * (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_relation ((-(P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) (-n + (k1 : 𝕜) - 1) * (2 * a * n - a * (k1 : 𝕜) + a + b * I.sin (e + f * x) *
      (k1 : 𝕜) - b * I.sin (e + f * x)))) / (a * (2 * n - 2 * (k1 : 𝕜) + 1) * (a - b * I.sin
      (e + f * x)) * (a + b * I.sin (e + f * x)))) hq2 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx2 : -(a * d) / b + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn4 : 2 * (-n + (k1 : 𝕜) - 1) + 1 ≠ 0 := fun h => hn1 (by linear_combination -h)
  rw [show 2 * n - 2 * (k1 : 𝕜) + 1 = -1 * (2 * (-n + (k1 : 𝕜) - 1) + 1) by ring]
  have hn5 : a - b * I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by
    rw [show -(a * d) / b + d * I.sin (e + f * x) = (a - b * I.sin (e + f * x)) * (-d / b) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn6 : a - b * I.sin (e + f * x) ≠ 0 := fun h => hn5 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (-(a * d) / b + d * X1) n = X2 at *
  generalize P.pow (a + b * X1) (-n + (k1 : 𝕜) - 1) = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : -(a * d) / b + d * X1 = D2 at *
  generalize eD3 : 2 * (-n + (k1 : 𝕜) - 1) + 1 = D3 at *
  generalize eD4 : a - b * X1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rule10_fractional_real : rule10.HoldsF .real := rule10_reduction Laws.real

theorem rule10_fractional_complex : rule10.HoldsF .complex := rule10_reduction Laws.complex

theorem rule20_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule20.conditions rule20.body rule20.result rule20.integrals := by
  refine L.reduction (derivative% rule20) rfl (by decide) fun env hc x hF => ?_
  simp only [rule20, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d at *
  obtain ⟨H1, H2, Hg1, ⟨k1, hi1⟩, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : (k1 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 2 (by decide) Hg1 Hg1
      (by push_cast; linear_combination h)
  have hn2 : f * ((k1 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show f * ((k1 : 𝕜) / 2 + 1) = (1 / 2) * f * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (hn1)
  have hn3 : (k1 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + 1 = (1 / 2) * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn1)
  refine ⟨hp2.1, ⟨⟨hF, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * b * d * (k1 : 𝕜))) /
      (((k1 : 𝕜) + 2) * (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ hF)
  rw [show (k1 : 𝕜) + 2 = 2 * ((k1 : 𝕜) / 2 + 1) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize I.cos (e + f * x) = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : (k1 : 𝕜) / 2 + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule20_fractional_real : rule20.HoldsF .real := rule20_reduction Laws.real .real

theorem rule20_fractional_complex : rule20.HoldsF .complex := rule20_reduction Laws.complex .complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule5_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule5.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
          (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int
          (-1)))) rule5.body)
      rule5.result rule5.integrals := by
  refine L.reduction (derivative% rule5) rfl (by decide) fun env hc x hF => ?_
  simp only [rule5, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d,
      env "n" = n at *
  obtain ⟨hq1, hq2, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H3)).2 (by linear_combination hq1)
  obtain ⟨H8, H9, H10⟩ := hF
  have hp1 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + -1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n * (-(a * d) / b + d * I.sin (e + f * x))⁻¹) 1
      (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : 2 * n + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination (1 / 2) * h)
  have hn2 : f * (2 * n + 1) * I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show f * (2 * n + 1) * I.root (a + b * I.sin (e + f * x)) 2 = f * I.root (a + b * I.sin
        (e + f * x)) 2 * (2 * n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H4) ((L.root_ne H9 H8))) (hn1)
  refine ⟨⟨⟨H10, H9, hn2⟩, fun _ => H8⟩, ?_⟩
  refine eq_of_relation ((P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * b ^ 2 *
      (2 * a * n + a + 2 * b * n * I.sin (e + f * x) - b * I.sin (e + f * x))) / (I.root
      (a + b * I.sin (e + f * x)) 2 * (2 * n + 1) * (a - b * I.sin (e + f * x)) * (a + b * I.sin
      (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hs1 := L.root_sq _ H9
  refine eq_of_relation ((-P.pow (-(a * d) / b + d * I.sin (e + f * x)) n) / I.root (a + b * I.sin
      (e + f * x)) 2) hs1 ?_
  refine eq_of_relation ((-(P.pow (-(a * d) / b + d * I.sin (e + f * x)) n *
      (2 * a * n + a + 2 * b * n * I.sin (e + f * x) - b * I.sin (e + f * x)))) / (I.root
      (a + b * I.sin (e + f * x)) 2 * (2 * n + 1) * (a - b * I.sin (e + f * x)) * (a + b * I.sin
      (e + f * x)))) hq2 ?_
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne H9 H8)
  have hx2 : -(a * d) / b + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn3 : 2 * n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn4 : a - b * I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by
    rw [show -(a * d) / b + d * I.sin (e + f * x) = (a - b * I.sin (e + f * x)) * (-d / b) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn5 : a - b * I.sin (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (-(a * d) / b + d * X1) n = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : -(a * d) / b + d * X1 = D1 at *
  generalize eD2 : 2 * n + 1 = D2 at *
  generalize eD3 : a + b * X1 = D3 at *
  generalize eD4 : a - b * X1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rule5_v2fractional_real : CRule.HoldsFX rule5.heads rule5 .real :=
  ⟨by
      simp [Supported, rule5.heads], fun E _ => ⟨excludedIsolatedF_sine_sum (FunCalc.realWith E)
        (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 4) rfl)),
      ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 5) rfl))⟩,
    ((rule5_reduction (Laws.realWith E)).away_one _).noIntegrals⟩⟩

theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  ⟨by
      simp [Supported, rule5.heads], fun E _ => ⟨excludedIsolatedF_sine_sum (FunCalc.complexWith E)
        (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 4) rfl)),
      ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 5) rfl))⟩,
    ((rule5_reduction (Laws.complexWith E)).away_one _).noIntegrals⟩⟩

end

end OSR.Rubi.S4_1_2_1

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S4_1_2_1.rule1_complex : OSR.Rubi.S4_1_2_1.rule1.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_2_1.rule1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_2_1.rule1, OSR.Rubi.S4_1_2_1.rule1_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_2_1.rule1_nondegenerate_complex

theorem OSR.Rubi.S4_1_2_1.rule1_real : OSR.Rubi.S4_1_2_1.rule1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_2_1.rule1_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_2_1.rule1, OSR.Rubi.S4_1_2_1.rule1_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_2_1.rule1_nondegenerate_real

theorem OSR.Rubi.S4_1_2_1.rule11_fractional_complex : OSR.Rubi.S4_1_2_1.rule11.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_2_1.rule11_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_2_1.rule11, OSR.Rubi.S4_1_2_1.rule11_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_2_1.rule11_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_2_1.rule11_fractional_real : OSR.Rubi.S4_1_2_1.rule11.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_2_1.rule11_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_2_1.rule11, OSR.Rubi.S4_1_2_1.rule11_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_2_1.rule11_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_2_1.rule13_complex : OSR.Rubi.S4_1_2_1.rule13.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_2_1.rule13_nondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.var "f")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_2_1.rule13, OSR.Rubi.S4_1_2_1.rule13_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule13])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule13])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule13])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_2_1.rule13_nondegenerate_complex

theorem OSR.Rubi.S4_1_2_1.rule13_real : OSR.Rubi.S4_1_2_1.rule13.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_2_1.rule13_nondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.var "f")) (.int 0))]
    (by simp [OSR.Rubi.S4_1_2_1.rule13, OSR.Rubi.S4_1_2_1.rule13_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule13])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule13])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule13])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_2_1.rule13_nondegenerate_real

theorem OSR.Rubi.S4_1_2_1.rule15_complex : OSR.Rubi.S4_1_2_1.rule15.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_2_1.rule15_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_2_1.rule15, OSR.Rubi.S4_1_2_1.rule15_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_2_1.rule15_nondegenerate_complex

theorem OSR.Rubi.S4_1_2_1.rule15_fractional_complex : OSR.Rubi.S4_1_2_1.rule15.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_2_1.rule15_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_2_1.rule15, OSR.Rubi.S4_1_2_1.rule15_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_2_1.rule15_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_2_1.rule15_fractional_real : OSR.Rubi.S4_1_2_1.rule15.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_2_1.rule15_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_2_1.rule15, OSR.Rubi.S4_1_2_1.rule15_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_2_1.rule15_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_2_1.rule15_real : OSR.Rubi.S4_1_2_1.rule15.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_2_1.rule15_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_2_1.rule15, OSR.Rubi.S4_1_2_1.rule15_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_2_1.rule15_nondegenerate_real

theorem OSR.Rubi.S4_1_2_1.rule17_complex : OSR.Rubi.S4_1_2_1.rule17.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_2_1.rule17_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_2_1.rule17, OSR.Rubi.S4_1_2_1.rule17_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule17])
      have h1 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule17])
      have h2 := h (.gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")) (by simp [OSR.Rubi.S4_1_2_1.rule17])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule17])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule17])
      have h5 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule17])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_2_1.rule17_nondegenerate_complex

theorem OSR.Rubi.S4_1_2_1.rule17_fractional_complex : OSR.Rubi.S4_1_2_1.rule17.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_2_1.rule17_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_2_1.rule17, OSR.Rubi.S4_1_2_1.rule17_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule17])
      have h1 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule17])
      have h2 := h (.gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")) (by simp [OSR.Rubi.S4_1_2_1.rule17])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule17])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule17])
      have h5 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule17])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_2_1.rule17_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_2_1.rule17_fractional_real : OSR.Rubi.S4_1_2_1.rule17.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_2_1.rule17_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_2_1.rule17, OSR.Rubi.S4_1_2_1.rule17_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule17])
      have h1 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule17])
      have h2 := h (.gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")) (by simp [OSR.Rubi.S4_1_2_1.rule17])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule17])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule17])
      have h5 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule17])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_2_1.rule17_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_2_1.rule17_real : OSR.Rubi.S4_1_2_1.rule17.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_2_1.rule17_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_2_1.rule17, OSR.Rubi.S4_1_2_1.rule17_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule17])
      have h1 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule17])
      have h2 := h (.gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")) (by simp [OSR.Rubi.S4_1_2_1.rule17])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule17])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule17])
      have h5 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule17])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_2_1.rule17_nondegenerate_real

theorem OSR.Rubi.S4_1_2_1.rule18_complex : OSR.Rubi.S4_1_2_1.rule18.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_2_1.rule18_nondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_2_1.rule18, OSR.Rubi.S4_1_2_1.rule18_nondegenerate]) (by
      intro env h
      have h0 := h (.ge (.var "m") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S4_1_2_1.rule18])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule18])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule18])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_2_1.rule18_nondegenerate_complex

theorem OSR.Rubi.S4_1_2_1.rule18_fractional_complex : OSR.Rubi.S4_1_2_1.rule18.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_2_1.rule18_nondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_2_1.rule18, OSR.Rubi.S4_1_2_1.rule18_nondegenerate]) (by
      intro env h
      have h0 := h (.ge (.var "m") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S4_1_2_1.rule18])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule18])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule18])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_2_1.rule18_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_2_1.rule18_fractional_real : OSR.Rubi.S4_1_2_1.rule18.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_2_1.rule18_nondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_2_1.rule18, OSR.Rubi.S4_1_2_1.rule18_nondegenerate]) (by
      intro env h
      have h0 := h (.ge (.var "m") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S4_1_2_1.rule18])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule18])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule18])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_2_1.rule18_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_2_1.rule18_real : OSR.Rubi.S4_1_2_1.rule18.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_2_1.rule18_nondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_2_1.rule18, OSR.Rubi.S4_1_2_1.rule18_nondegenerate]) (by
      intro env h
      have h0 := h (.ge (.var "m") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S4_1_2_1.rule18])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule18])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule18])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_2_1.rule18_nondegenerate_real

theorem OSR.Rubi.S4_1_2_1.rule19_complex : OSR.Rubi.S4_1_2_1.rule19.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_2_1.rule19_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_2_1.rule19, OSR.Rubi.S4_1_2_1.rule19_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_2_1.rule19_nondegenerate_complex

theorem OSR.Rubi.S4_1_2_1.rule19_real : OSR.Rubi.S4_1_2_1.rule19.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_2_1.rule19_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_2_1.rule19, OSR.Rubi.S4_1_2_1.rule19_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_2_1.rule19_nondegenerate_real

theorem OSR.Rubi.S4_1_2_1.rule2_listRule2_complex : OSR.Rubi.S4_1_2_1.rule2_listRule2.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_2_1.rule2_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_2_1.rule2_listRule2, OSR.Rubi.S4_1_2_1.rule2_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_2_1.rule2_nondegenerate_complex

theorem OSR.Rubi.S4_1_2_1.rule2_listRule2_real : OSR.Rubi.S4_1_2_1.rule2_listRule2.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_2_1.rule2_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_2_1.rule2_listRule2, OSR.Rubi.S4_1_2_1.rule2_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_2_1.rule2_nondegenerate_real

theorem OSR.Rubi.S4_1_2_1.rule21_fractional_complex : OSR.Rubi.S4_1_2_1.rule21.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_2_1.rule21_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_2_1.rule21, OSR.Rubi.S4_1_2_1.rule21_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_2_1.rule21_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_2_1.rule21_fractional_real : OSR.Rubi.S4_1_2_1.rule21.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_2_1.rule21_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_2_1.rule21, OSR.Rubi.S4_1_2_1.rule21_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_2_1.rule21_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_2_1.rule23_complex : OSR.Rubi.S4_1_2_1.rule23.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_2_1.rule23_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_2_1.rule23, OSR.Rubi.S4_1_2_1.rule23_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_2_1.rule23_nondegenerate_complex

theorem OSR.Rubi.S4_1_2_1.rule23_fractional_complex : OSR.Rubi.S4_1_2_1.rule23.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_2_1.rule23_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_2_1.rule23, OSR.Rubi.S4_1_2_1.rule23_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_2_1.rule23_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_2_1.rule23_fractional_real : OSR.Rubi.S4_1_2_1.rule23.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_2_1.rule23_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_2_1.rule23, OSR.Rubi.S4_1_2_1.rule23_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_2_1.rule23_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_2_1.rule23_real : OSR.Rubi.S4_1_2_1.rule23.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_2_1.rule23_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_1_2_1.rule23, OSR.Rubi.S4_1_2_1.rule23_nondegenerate]) (by simp)
    OSR.Rubi.S4_1_2_1.rule23_nondegenerate_real

theorem OSR.Rubi.S4_1_2_1.rule25_listRule25_complex : OSR.Rubi.S4_1_2_1.rule25_listRule25.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_2_1.rule25_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_2_1.rule25_listRule25, OSR.Rubi.S4_1_2_1.rule25_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule25_listRule25])
      have h1 := h (.gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")) (by simp [OSR.Rubi.S4_1_2_1.rule25_listRule25])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule25_listRule25])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule25_listRule25])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule25_listRule25])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_2_1.rule25_nondegenerate_complex

theorem OSR.Rubi.S4_1_2_1.rule25_listRule25_fractional_complex : OSR.Rubi.S4_1_2_1.rule25_listRule25.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_2_1.rule25_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_2_1.rule25_listRule25, OSR.Rubi.S4_1_2_1.rule25_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule25_listRule25])
      have h1 := h (.gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")) (by simp [OSR.Rubi.S4_1_2_1.rule25_listRule25])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule25_listRule25])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule25_listRule25])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule25_listRule25])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_2_1.rule25_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_2_1.rule25_listRule25_fractional_real : OSR.Rubi.S4_1_2_1.rule25_listRule25.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_2_1.rule25_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_2_1.rule25_listRule25, OSR.Rubi.S4_1_2_1.rule25_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule25_listRule25])
      have h1 := h (.gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")) (by simp [OSR.Rubi.S4_1_2_1.rule25_listRule25])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule25_listRule25])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule25_listRule25])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule25_listRule25])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_2_1.rule25_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_2_1.rule25_listRule25_real : OSR.Rubi.S4_1_2_1.rule25_listRule25.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_2_1.rule25_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_2_1.rule25_listRule25, OSR.Rubi.S4_1_2_1.rule25_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule25_listRule25])
      have h1 := h (.gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")) (by simp [OSR.Rubi.S4_1_2_1.rule25_listRule25])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule25_listRule25])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule25_listRule25])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule25_listRule25])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_2_1.rule25_nondegenerate_real

theorem OSR.Rubi.S4_1_2_1.rule9_complex : OSR.Rubi.S4_1_2_1.rule9.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_2_1.rule9_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_2_1.rule9, OSR.Rubi.S4_1_2_1.rule9_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule9])
      have h1 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule9])
      have h2 := h (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule9])
      have h3 := h (.ne (.var "m") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S4_1_2_1.rule9])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule9])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule9])
      have h6 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule9])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_2_1.rule9_nondegenerate_complex

theorem OSR.Rubi.S4_1_2_1.rule9_fractional_complex : OSR.Rubi.S4_1_2_1.rule9.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_2_1.rule9_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_2_1.rule9, OSR.Rubi.S4_1_2_1.rule9_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule9])
      have h1 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule9])
      have h2 := h (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule9])
      have h3 := h (.ne (.var "m") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S4_1_2_1.rule9])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule9])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule9])
      have h6 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule9])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_2_1.rule9_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_2_1.rule9_fractional_real : OSR.Rubi.S4_1_2_1.rule9.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_2_1.rule9_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_2_1.rule9, OSR.Rubi.S4_1_2_1.rule9_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule9])
      have h1 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule9])
      have h2 := h (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule9])
      have h3 := h (.ne (.var "m") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S4_1_2_1.rule9])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule9])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule9])
      have h6 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule9])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_2_1.rule9_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_2_1.rule9_real : OSR.Rubi.S4_1_2_1.rule9.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_2_1.rule9_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_2_1.rule9, OSR.Rubi.S4_1_2_1.rule9_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule9])
      have h1 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule9])
      have h2 := h (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule9])
      have h3 := h (.ne (.var "m") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S4_1_2_1.rule9])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule9])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule9])
      have h6 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_1_2_1.rule9])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_2_1.rule9_nondegenerate_real
