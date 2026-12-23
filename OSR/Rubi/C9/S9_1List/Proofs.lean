module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Basic.Real.Sign
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.QuadraticToolkit
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.IntegrationRec172
public import OSR.Interp
public import OSR.RecLin
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_2_1.Proofs1
public import OSR.Rubi.C9.S9_1List.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Provenance
public import OSR.Toolkit.Statements
public import OSR.Toolkit.WeakerConditions
public import OSR.Toolkit.WeightedIntegral
public import OSR.TrinomialPrimitive

@[expose] public section
noncomputable section

/-! # Rubi section 9.1List: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S9_1List

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationRec172 OSR.IntegrationFindings Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 9.1 #9 when 2 c ≠ 0 -/
def listRule9_constantTimesLinearNondegenerate : CRule where
  id := "integration.constant_times_linear_nondegenerate"; legacyId := some "rubi:9 Miscellaneous/9.1 Integrand simplification rules:9"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.var "a") (.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x"))))
  result := (.app2 .mul (.app2 .mul (.var "a") (.pow (.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1))))
  independent := ["a", "b", "c"]
  conditions := [.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 7010
  description := "RUBI 9.1 #9 when 2 c ≠ 0"
  provenance := Toolkit.Helpers.integrationRec37_migrated "rubi:9 Miscellaneous/9.1 Integrand simplification rules:9" "9 Miscellaneous/9.1 Integrand simplification rules.m#9"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **9.1 #9** with `2 c ≠ 0`. -/
theorem constTimesLinearNondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" listRule9_constantTimesLinearNondegenerate.conditions listRule9_constantTimesLinearNondegenerate.body
      listRule9_constantTimesLinearNondegenerate.result := by
  intro env hc t hF
  have hc2 : (2 : 𝕜) * env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))
      (by simp [listRule9_constantTimesLinearNondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hE : ∀ w, eval I (Function.update env "x" w) listRule9_constantTimesLinearNondegenerate.result =
      env "a" * (env "b" + env "c" * w) ^ 2 * (2 * env "c")⁻¹ := by
    intro w
    simp [listRule9_constantTimesLinearNondegenerate, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one]
  refine ⟨Eventually.of_forall fun w => ?_, ?_⟩
  · simp [listRule9_constantTimesLinearNondegenerate, Defined, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one, hc2]
  · rw [show (fun w => eval I (Function.update env "x" w) listRule9_constantTimesLinearNondegenerate.result) =
        fun w => env "a" * (env "b" + env "c" * w) ^ 2 * (2 * env "c")⁻¹ from funext hE]
    refine ((((((hasDerivAt_id' t).const_mul (env "c")).const_add (env "b")).pow 2).const_mul
      (env "a")).mul_const _).congr_deriv ?_
    have hc0 : env "c" ≠ 0 := right_ne_zero_of_mul hc2
    have h20 : (2 : 𝕜) ≠ 0 := left_ne_zero_of_mul hc2
    simp [listRule9_constantTimesLinearNondegenerate, eval]
    field_simp

theorem listRule9_constantTimesLinearNondegenerate_real : listRule9_constantTimesLinearNondegenerate.Holds .real :=
  constTimesLinearNondeg_holds Interp.real

theorem listRule9_constantTimesLinearNondegenerate_complex : listRule9_constantTimesLinearNondegenerate.Holds .complex :=
  constTimesLinearNondeg_holds Interp.complex

end

end OSR.Rubi.S9_1List

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S9_1List.listRule9_constantTimesLinear_complex : OSR.Rubi.S9_1List.listRule9_constantTimesLinear.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S9_1List.listRule9_constantTimesLinearNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S9_1List.listRule9_constantTimesLinear, OSR.Rubi.S9_1List.listRule9_constantTimesLinearNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S9_1List.listRule9_constantTimesLinear])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S9_1List.listRule9_constantTimesLinearNondegenerate_complex

theorem OSR.Rubi.S9_1List.listRule9_constantTimesLinear_real : OSR.Rubi.S9_1List.listRule9_constantTimesLinear.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S9_1List.listRule9_constantTimesLinearNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S9_1List.listRule9_constantTimesLinear, OSR.Rubi.S9_1List.listRule9_constantTimesLinearNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S9_1List.listRule9_constantTimesLinear])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S9_1List.listRule9_constantTimesLinearNondegenerate_real

theorem OSR.Rubi.S9_1List.listRule27_complex : OSR.Rubi.S9_1List.listRule27.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_2_1.rule3_nondegenerate) rfl [(.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0)))]
    (by simp [OSR.Rubi.S9_1List.listRule27, OSR.Rubi.S1_2_2_1.rule3_nondegenerate, OSR.Rubi.S1_2_2_1.rule3]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S9_1List.listRule27])
      have h1 := h (.int (.var "p")) (by simp [OSR.Rubi.S9_1List.listRule27])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S9_1List.listRule27])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S9_1List.listRule27])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_2_1.rule3_nondegenerate_complex

theorem OSR.Rubi.S9_1List.listRule27_real : OSR.Rubi.S9_1List.listRule27.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_2_1.rule3_nondegenerate) rfl [(.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0)))]
    (by simp [OSR.Rubi.S9_1List.listRule27, OSR.Rubi.S1_2_2_1.rule3_nondegenerate, OSR.Rubi.S1_2_2_1.rule3]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S9_1List.listRule27])
      have h1 := h (.int (.var "p")) (by simp [OSR.Rubi.S9_1List.listRule27])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S9_1List.listRule27])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S9_1List.listRule27])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_2_1.rule3_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S9_1List

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule25_linear [CharZero 𝕜] (L : LnLaws I P) :
    AntiderivRecHoldsF I P "x" listRule25.conditions listRule25.body listRule25.result listRule25.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule25, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "b" = b, env "n" = n, env "m" = m, env "c" = c,
      env "d" = d, env "j" = j, env "p" = p at *
  obtain ⟨hj, hp, hq, ha, hd, -, hb, -⟩ := hc
  subst hj hp
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  have hd0 : d ≠ 0 := fun h => (L.root_of_pos _ (L.lt_neg _ hd)).2 (by rw [h, neg_zero])
  have p1 := L.shift (e := 2 * n) 2 0 h1 rfl (by push_cast; ring) rfl
  have he : I.lt 0 (-d * (b * b)⁻¹) :=
    L.lt_mul _ _ (L.lt_neg _ hd) (L.lt_inv _ (L.mul_self_pos b hb))
  have h5 : c + d * P.pow x (2 * n) =
      -d * (b * b)⁻¹ * ((a + b * P.pow x n) * (a + -1 * b * P.pow x n)) := by
    rw [p1.2, zpow_zero, mul_one, zpow_ofNat]
    field_simp
    linear_combination hq
  rw [h5] at h4 ⊢
  obtain ⟨h6, h7, h8⟩ := L.scale _ _ _ (.inr he) h4
  have h9 := L.conj (a + b * P.pow x n) (a + -1 * b * P.pow x n) a a (-1 * m) (.inr ⟨ha,
      ha⟩) (by ring)
  obtain ⟨-, h10⟩ := h9.1.1 h7
  obtain ⟨h11, h12⟩ := L.pow_inv_base he (L.pow_of_pos (p := m) he)
  have p2 := L.shift (e := -1 * m) (-1) 0 h2 rfl (by push_cast; ring) rfl
  have p3 := L.shift (e := -1 * m) (-1) 0 (L.pow_of_pos (p := m) he) rfl (by push_cast; ring) rfl
  have h13 := L.pow_ne h2
  have h14 := L.pow_ne (L.pow_of_pos (p := m) he)
  rw [h8, h9.2 h7, p2.2, p3.2, show -1 * b ^ 2 * d⁻¹ = (-d * (b * b)⁻¹)⁻¹ by field_simp, h12]
  refine ⟨⟨h1, h10⟩, ⟨hd0, h11⟩, ?_⟩
  rw [zpow_zero, zpow_zero, mul_one, mul_one, zpow_neg_one, zpow_neg_one]
  field_simp

theorem listRule25_fractional_real : listRule25.HoldsF .real := listRule25_linear LnLaws.real

theorem listRule26_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule26.conditions listRule26.body listRule26.result listRule26.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule26, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, H1, H2, H3, H4, H5⟩ := hc
  have hn1 : (-1) * 4 * c ≠ 0 := by
    rw [show (-1) * 4 * c = (-4) * c by ring]
    exact mul_ne_zero (by norm_num) (H4)
  obtain rfl : a = -b ^ 2 / ((-1) * 4 * c) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  have hn2 : b + 2 * c * x ≠ 0 := fun h => (L.pow.ne_zero _ _ hF) (by
    rw [show -b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2 = (b + 2 * c * x) * ((b + 2 * c
        * x) / (4 * c)) by (field_simp; ring), h, zero_mul])
  have hz1 : (b + 2 * c * x) ^ (2 * k1) = ((b + 2 * c
      * x) ^ k1) ^ 2 := zpow_shift (n := k1) hn2 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero,
      mul_one])
  have hz2 : (2 : 𝕜) ^ (-(2
      * k1)) = (((2 : 𝕜) ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) (by norm_num) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hz3 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_shift (n := k1) H4 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp1 := L.int_pow (v := -b ^ 2 / ((-1) * 4 * c) + b * x + c
      * x ^ 2) (e := (k1 : 𝕜)) (r := ((b + 2 * c * x) ^ k1) ^ 2 * (((2 : 𝕜) ^ k1) ^ 2)⁻¹
      * (c ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ hF)
      (by ring) (by
      rw [show -b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2 = (b + 2 * c * x) ^ (2 : ℤ)
          * (2 : 𝕜) ^ (-2 : ℤ) * c ^ (-1 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow,
          ← zpow_mul (b + 2 * c * x), ← zpow_mul (2 : 𝕜), ← zpow_mul c,
          show (2 : ℤ) * k1 = 2 * k1 by ring, show (-2 : ℤ) * k1 = -(2 * k1) by ring,
          show (-1 : ℤ) * k1 = -k1 by ring, hz1, hz2, hz3])
  have hn3 : b * 2⁻¹ + c * x ≠ 0 := by
    rw [show b * 2⁻¹ + c * x = (1 / 2) * (b + 2 * c * x) by ring]
    exact mul_ne_zero (by norm_num) (hn2)
  have hp2 := L.int_pow (v := b * 2⁻¹ + c * x) (e := 2 * (k1 : 𝕜)) (r := ((b + 2 * c
      * x) ^ k1) ^ 2 * (((2 : 𝕜) ^ k1) ^ 2)⁻¹) (2 * k1) (hn3)
      (by push_cast; ring) (by
      rw [show b * 2⁻¹ + c * x = (b + 2 * c * x) * (2 : 𝕜) ^ (-1 : ℤ) by (field_simp), mul_zpow,
          ← zpow_mul (2 : 𝕜), show (-1 : ℤ) * (2 * k1) = -(2 * k1) by ring, hz1, hz2])
  have hp3 := L.int_pow (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H4)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  exact ⟨hp2.1, hp3.1, (zpow_ne_zero k1 H4)⟩

theorem listRule26_fractional_real : listRule26.HoldsF .real := listRule26_linear Laws.real

theorem listRule26_fractional_complex : listRule26.HoldsF .complex := listRule26_linear Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule27_weight [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule27.conditions listRule27.body listRule27.result
        listRule27.integrals := by
  refine antiderivRecHoldsF_weight (by decide) (by decide) fun env hc x hF => ?_
  have hq := (L.cond env _).1 (hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul
      (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by
      simp [listRule27]))
  have hp := (L.cond env _).1 (hc (.int (.var "p")) (by simp [listRule27]))
  have h0 := (L.cond env _).1 (hc (.ne (.var "c") (.int 0)) (by simp [listRule27]))
  have hn := (L.cond env _).1 (hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by
      simp [listRule27]))
  simp only [listRule27, L.read] at hF ⊢
  simp [Dom, val, CondVal, Expr.closed] at hq hp h0 hn hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "n2" = n2, env "p" = p,
      env "u" = u at *
  obtain ⟨k, rfl⟩ := hp
  subst hn
  obtain ⟨⟨h1, h3⟩, h2⟩ := hF
  have hz := (L.alg.mul_int _ _ 2 h1).2
  rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at hz
  rw [hz] at h2 ⊢
  generalize P.pow x n = y at *
  have e : a + b * y + c * y ^ (2 : ℤ) = c⁻¹ * (b * 2⁻¹ + c * y) ^ 2 := by
    field_simp; norm_cast; linear_combination -hq
  have h4 := L.pow.ne_zero _ _ h2
  rw [e] at h4
  have h5 : b * 2⁻¹ + c * y ≠ 0 := fun h => h4 (by rw [h]; simp)
  have h6 : P.pow (b * 2⁻¹ + c * y) (2 * k) = ((b * 2⁻¹ + c * y) ^ 2) ^ k := by
    rw [show (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) by push_cast; rfl, L.pow.pow_int, zpow_mul]; norm_cast
  have h7 : P.powDefined (b * 2⁻¹ + c * y) (2 * k) :=
    L.pow.defined_of_eq k (L.pow.int_defined _ k h5) (by ring)
  have h8 := zpow_ne_zero k h0
  refine ⟨⟨L.pow.int_defined _ k h0, by rwa [L.pow.pow_int]⟩, ⟨h1, h7⟩, ?_, hasDerivAt_const _ _⟩
  rw [e, h6, L.pow.pow_int, L.pow.pow_int, mul_zpow, inv_zpow]
  field_simp

theorem listRule27_fractional_real : listRule27.HoldsF .real := listRule27_weight Laws.real

theorem listRule27_fractional_complex : listRule27.HoldsF .complex := listRule27_weight Laws.complex

end

end OSR.Rubi.S9_1List
