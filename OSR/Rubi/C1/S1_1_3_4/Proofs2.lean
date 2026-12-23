module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.LinearCombination
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_3_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_4

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem pfMonoBinomPair_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule42.conditions rule42.body
      rule42.result rule42.integrals := by
  intro env hc t hF
  have hK := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul
    (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule42])
  have hKv : env "b" * env "c" + -(env "a" * env "d") ≠ 0 := by simpa [eval] using hK.2.2
  rcases hkm : I.toInt? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule42, Defined, eval, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rule42, Defined, eval, hkn] at h
  have hD : ∀ w, Defined I (Function.update env "x" w) rule42.body →
      (m < 0 → env "e" ≠ 0 ∧ w ≠ 0) ∧ (n < 0 → w ≠ 0) ∧ env "a" + env "b" * w ^ n ≠ 0 ∧
        env "c" + env "d" * w ^ n ≠ 0 := by
    intro w h
    simp [rule42, Defined, eval, hkm, hkn, Toolkit.toInt_neg_one] at h
    exact h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule42, List.mem_cons, List.not_mem_nil, or_false] at hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hD w hw
    rcases hi with rfl | rfl <;> simp [Defined, eval, hkm, hkn, Toolkit.toInt_neg_one]
    · exact ⟨h1, h2, h3⟩
    · exact ⟨h1, h2, h4⟩
  · exact Eventually.of_forall fun _ => by
      simp [rule42, Defined, eval, recEnv, Toolkit.toInt_neg_one, hKv]
  · simp only [rule42, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule42.integrals.map (·.1)) Φ "x" w)
        rule42.result) = fun w =>
          env "b" * (env "b" * env "c" + -(env "a" * env "d"))⁻¹ * Φ "I1" w +
            -env "d" * (env "b" * env "c" + -(env "a" * env "d"))⁻¹ * Φ "I2" w := by
      funext w
      simp [rule42, eval, recEnv, Toolkit.toInt_neg_one]
    rw [hfun]
    refine ((hΦ.1.const_mul _).add (hΦ.2.const_mul _)).congr_deriv ?_
    obtain ⟨-, -, h3, h4⟩ := hD t hF.self_of_nhds
    simp [rule42, eval, hkm, hkn, Toolkit.toInt_neg_one]
    field_simp
    ring

theorem rule42_real : rule42.Holds .real := pfMonoBinomPair_holds Interp.real

theorem rule42_complex : rule42.Holds .complex :=
  pfMonoBinomPair_holds Interp.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.3.4 #44: splitting into two integrals. -/
theorem rubi1134r44_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule41.conditions
      rule41.body rule41.result
      rule41.integrals := by
  intro env hcs t hF
  simp [rule41, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hn1, hi1, ho1, -, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbi : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) n :=
    hba.mono fun x h => K.defined_toInt (K.ne_zero _ _ h) hi1
  have hbi0 := hba0
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-n)) :=
    (hba.and hbi).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-1) (0) (m + (-n)) h h2
      (by push_cast; ring)).1
  have hmi : (∃ k : ℤ, n = k) ∨ I.lt 0 e :=
    Or.inl <| Exists.imp (fun k hk => (I.toInt?_eq _ _).1 hk) hi1
  obtain ⟨hme, hmp⟩ := al.mul_base e t n hmi hbi.self_of_nhds hbb.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hmew := al.ne_zero _ _ hme
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬a + b * P.pow x (n) = 0 ∨ P.powDefined (a + b * P.pow x n) (-1) := by
    filter_upwards [hba, hbb, hbc, hbi] with x hba hbb hbc hbi
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := hbc.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbi0 := K.ne_zero _ _ hbi
    have hbbw := al.ne_zero _ _ hbb
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬c + d * P.pow x (n) = 0 ∨ P.powDefined (c + d * P.pow x n) (-1) := by
    filter_upwards [hba, hbb, hbc, hbi] with x hba hbb hbc hbi
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := hbc.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbi0 := K.ne_zero _ _ hbi
    have hbbw := al.ne_zero _ _ hbb
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hbiw := al.ne_zero _ _ hbi.self_of_nhds
  have hp1 : P.pow (e * t) (m + (-n)) = P.pow (e * t) m * (P.pow (e * t) n)⁻¹ := by
    have h := (PowerAlg.combo K al (1) (-1) (0) (m + (-n)) hba.self_of_nhds hbi.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1]
  simp only [hmp]
  clear hba hbb hbc hbi hd1 h1 h2 hp1
  generalize P.pow (e * t) (m + (-n)) = W1 at *
  generalize P.pow (e * t) m = W2 at *
  generalize P.pow t n = W3 at *
  generalize P.pow e n = W4 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz4 : a + b * W3 = z4 at *
  generalize hz5 : c + d * W3 = z5 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz4 hz5
  grind

theorem rule41_fractional_real : rule41.HoldsF .real :=
  rubi1134r44_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real OrdCalc.real

theorem rule41_fractional_complex : rule41.HoldsF .complex :=
  rubi1134r44_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex
    OrdCalc.complex

end

end OSR.Rubi.S1_1_3_4

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_3_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- RUBI 1.1.3.4 #80, with d c^(-1) > 0. -/
def rule48_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_4_r80_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:80"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "x") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .mul (.int 4) (.var "b")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.int 12) (.var "b")) (.int (-1)))) (.var "I2"))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 12) (.var "b")) (.var "c")) (.int (-1)))) (.var "I3")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.int 8) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 3)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.var "x"))) (.pow (.app2 .mul (.app2 .add (.int 2) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x"))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1))))),
    ("I3", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "d")) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.int 4) (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x"))) (.app2 .mul (.pow (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 8) (.var "b")) (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .gt (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 0)]
  priority := 201238
  description := "RUBI 1.1.3.4 #80"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:80" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#80"

theorem rule48_nondegenerate_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule48_nondegenerate.conditions rule48_nondegenerate.body rule48_nondegenerate.result rule48_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule48_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨-, hq, ha, hb, hc0, hd, -, hdc⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h3 := L.pow_of_pos (p := 3⁻¹) hdc
  have h4 := L.pow_root h3 3 (by norm_num)
  have h7 := L.pow_ne h3
  generalize P.pow (d * c⁻¹) 3⁻¹ = q at *
  obtain rfl : d = c * q ^ 3 := by rw [h4]; field_simp
  obtain rfl : a = -(8 * b) / q ^ 3 := (eq_div_iff (pow_ne_zero 3 h7)).2 (mul_left_cancel₀ hc0 (by linear_combination hq))
  generalize I.root (c + c * q ^ 3 * x ^ 3) 2 = X at *
  obtain ⟨h8, h9⟩ := mul_ne_zero_iff.1 h2
  have e1 : -(8 * b) / q ^ 3 + b * x ^ 3 =
      -b * ((2 + -1 * q * x) * (4 + 2 * q * x + q ^ 2 * x ^ 2)) / q ^ 3 := by field_simp; ring
  rw [e1] at h8
  have h10 := (div_ne_zero_iff.1 h8).1
  obtain ⟨-, h11⟩ := mul_ne_zero_iff.1 h10
  obtain ⟨h12, h13⟩ := mul_ne_zero_iff.1 h11
  have e2 : 8 * c + -1 * (c * q ^ 3) * x ^ 3 =
      c * ((2 + -1 * q * x) * (4 + 2 * q * x + q ^ 2 * x ^ 2)) := by ring
  have h4b : (4 : 𝕜) * b ≠ 0 := mul_ne_zero (by norm_num) hb
  have h12b : (12 : 𝕜) * b ≠ 0 := mul_ne_zero (by norm_num) hb
  refine ⟨⟨⟨h1, mul_ne_zero (e2 ▸ mul_ne_zero hc0 h11) h9⟩, ⟨⟨hc0, Or.inr h3⟩, ⟨⟨hc0, Or.inr h3⟩,
      h1⟩, mul_ne_zero h12 h9⟩,
    ⟨⟨hc0, Or.inr h3⟩, hc0, Or.inr h3⟩, ⟨⟨⟨hc0, Or.inr h3⟩, hc0, Or.inr h3⟩, h1⟩,
        mul_ne_zero h13 h9⟩,
    ⟨⟨⟨⟨hc0, Or.inr h3⟩, h4b⟩, ⟨hc0, Or.inr h3⟩, h12b⟩, mul_ne_zero h12b hc0⟩, ?_⟩
  rw [e1, e2]
  generalize eA : 2 + -1 * q * x = A at *
  generalize eB : 4 + 2 * q * x + q ^ 2 * x ^ 2 = B at *
  field_simp
  subst eA eB
  ring


theorem rule48_nondegenerate_fractional_real : rule48_nondegenerate.HoldsF .real := rule48_nondegenerate_linear NearLaws.real

theorem rule48_nondegenerate_fractional_complex : rule48_nondegenerate.HoldsF .complex := rule48_nondegenerate_linear NearLaws.complex

end

end OSR.Rubi.S1_1_3_4

namespace OSR.Rubi.S1_1_3_4
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule42_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule42.conditions rule42.body
      rule42.result rule42.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule42, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "d" = d at *
  obtain ⟨H1, H2, H3⟩ := hF
  have hA := left_ne_zero_of_mul H3
  have hB := right_ne_zero_of_mul H3
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow x n = W at *
  field_simp
  ring

theorem rule42_fractional_real : rule42.HoldsF .real := rule42_linear Laws.real

theorem rule42_fractional_complex : rule42.HoldsF .complex := rule42_linear Laws.complex

end
end OSR.Rubi.S1_1_3_4
