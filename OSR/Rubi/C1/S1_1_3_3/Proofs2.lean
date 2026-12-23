module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.WeakerConditions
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
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.QuadraticToolkit
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.IntegrationRec172
public import OSR.Interp
public import OSR.RecLin
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1.Lemmas
public import OSR.Rubi.C1.S1_1_3_3.Lemmas
public import OSR.Rubi.C1.S1_1_3_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.TrinomialPrimitive
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.Statements
public import OSRTest.Calculus
public import OSR.Toolkit.LiteralSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_3

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- rubi_1_1_3_3_r15 with NeQ[Multiply[b, Add[Multiply[n, Add[p, 1]], 1]], 0] (numerically checked) -/
def listRule15_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_3_r15_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))))) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))]
  independent := ["a", "b", "c", "d", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)) (.int 0),
    .ne (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.int 0)]
  priority := 9006
  description := "rubi_1_1_3_3_r15 with NeQ[Multiply[b, Add[Multiply[n, Add[p, 1]], 1]], 0] (numerically checked)"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:15" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#15"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi_1_1_3_3_r15_nondegenerate` in the extension, for any domain satisfying `FractionalPower.PowerCalc`. -/
theorem binomial_rubi1133r15Nondeg_holds (I : Interp 𝕜) (P : FractionalPower.PowerExt I) (K : FractionalPower.PowerCalc I P) :
    FractionalPower.AntiderivRecHoldsF I P "x" listRule15_nondegenerate.conditions listRule15_nondegenerate.body
      listRule15_nondegenerate.result listRule15_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule15_nondegenerate, FractionalPower.CondF, FractionalPower.DefinedF, FractionalPower.evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  obtain ⟨-, -, hb, hN⟩ := hcs
  obtain ⟨⟨hX, hA⟩, -⟩ := hF
  refine ⟨⟨hX, hA⟩, fun Φ h1 => ⟨⟨⟨hX, hA.mono fun v hv => K.defined_add_one hv⟩, Or.inl ⟨hb, hN⟩⟩, ?_⟩⟩
  have hX0 := hX.self_of_nhds; have hA0 := hA.self_of_nhds
  have hTn := K.ne_zero _ _ hX0; have hAn := K.ne_zero _ _ hA0
  have hi := K.mul_pow_neg_one (mul_ne_zero hb hN)
  have hB := K.hasDerivAt_binomial1 hX0 (K.defined_add_one hA0)
  convert ((((hasDerivAt_id' t).const_mul d).mul hB).mul_const (P.pow (b * (n * (p + 1) + 1)) (-1))).add
    (h1.const_mul ((b * c * (n * (p + 1) + 1) + -(a * d)) * P.pow (b * (n * (p + 1) + 1)) (-1))) using 1
  generalize P.pow (b * (n * (p + 1) + 1)) (-1) = D at hi ⊢
  simp only [add_sub_cancel_right]
  rw [K.pow_add_one p hAn]
  generalize P.pow (a + b * P.pow t n) p = X
  rw [K.pow_eq_sub_one_mul n hTn]
  generalize P.pow t (n - 1) = Y
  linear_combination (-(X * (c + d * (Y * t)))) * hi

theorem listRule15_nondegenerate_fractional_real : listRule15_nondegenerate.HoldsF .real :=
  binomial_rubi1133r15Nondeg_holds Interp.real FractionalPower.PowerExt.real FractionalPower.PowerCalc.real

theorem listRule15_nondegenerate_fractional_complex : listRule15_nondegenerate.HoldsF .complex :=
  binomial_rubi1133r15Nondeg_holds Interp.complex FractionalPower.PowerExt.complex FractionalPower.PowerCalc.complex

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
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem pureTransfer_holds (C : Calc I) : listRule15_transfer.HoldsIn I := by
  show AntiderivRecHolds I "x" listRule15_transfer.conditions listRule15_transfer.body
    listRule15_transfer.result listRule15_transfer.integrals
  refine antiderivRec_lin2 C _ (Toolkit.Statements.factor "a" "b" (.var "p")) (Toolkit.Statements.factor "a" "b" (Toolkit.Statements.increment "p"))
    (Toolkit.Statements.offset "a" "b" "c" "d") (Toolkit.Statements.ratio "b" "d") (by decide) (by decide) ?_
  intro env hcs t hF
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [listRule15_transfer])
  norm_num [Cond.Holds, Defined, eval] at hb
  have h0 := hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [listRule15_transfer, Toolkit.Statements.factor, Toolkit.Statements.monomial, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [listRule15_transfer, Toolkit.Statements.factor, Toolkit.Statements.monomial, Defined, eval, hp] at h0
  norm_num [listRule15_transfer, Toolkit.Statements.factor, Toolkit.Statements.monomial, Defined, eval, hn, hp] at h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [listRule15_transfer, Toolkit.Statements.factor, Toolkit.Statements.monomial, Toolkit.Statements.offset, Toolkit.Statements.ratio, Toolkit.Statements.increment,
    Defined, Ok, eval, Expr.varList, hn, hp, Toolkit.affineTransfer_readNext hp, Toolkit.toInt_neg_one, hb]
  all_goals try solve | grind -ring
  rw [Toolkit.raisePower _ p (by grind), Toolkit.exchange (env "a") _ (env "c") (env "d") (t^n) hb]
  ring

theorem listRule15_transfer_real : listRule15_transfer.Holds .real :=
  pureTransfer_holds Calc.real

theorem listRule15_transfer_complex : listRule15_transfer.Holds .complex :=
  pureTransfer_holds Calc.complex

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
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.3.3 #15** with `b (n (p + 1) + 1) ≠ 0`. -/
theorem integrationRec49_rubi1133r15Nondeg_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" listRule15_nondegenerate.conditions listRule15_nondegenerate.body listRule15_nondegenerate.result listRule15_nondegenerate.integrals := by
  intro env hc t hF
  have hW : (env "b" * (env "n" * (env "p" + 1) + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.int 0)) (by simp [listRule15_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkn : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule15_nondegenerate, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule15_nondegenerate, Defined, eval, hkp] at h
  have hn : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) listRule15_nondegenerate.body →
      (j < 0 → w ≠ 0) ∧ (q < 0 → (env "a" + env "b" * w ^ j) ≠ 0) := by
    intro w h
    simp [listRule15_nondegenerate, Defined, eval, hkn, hkp] at h
    tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule15_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1', h2'⟩ := hD w hw
    simp [Defined, eval, hkn, hkp]
    exact ⟨h1', h2'⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1', h2'⟩ := hD w hw
    simp [listRule15_nondegenerate, Defined, eval, recEnv, hkn, hkp1, Toolkit.toInt_neg_one]
    exact ⟨⟨h1', fun h => h2' (by omega)⟩, left_ne_zero_of_mul hW, right_ne_zero_of_mul hW⟩
  · simp only [listRule15_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * t ^ j) ^ q) t := by
      convert hΦ using 1
      simp [eval, hkn, hkp]
    have hEF : eval I (Function.update env "x" t) listRule15_nondegenerate.body =
        (env "a" + env "b" * t ^ j) ^ q * (env "c" + env "d" * t ^ j) := by
      simp [listRule15_nondegenerate, eval, hkn, hkp]
    have hfun : (fun w => eval I (recEnv env (listRule15_nondegenerate.integrals.map (·.1)) Φ "x" w) listRule15_nondegenerate.result) =
        fun w => env "d" * w * (env "a" + env "b" * w ^ j) ^ (q + 1) * (env "b" * (env "n" * (env "p" + 1) + 1))⁻¹ + -1 * (env "a" * env "d" + -1 * env "b" * env "c" * (env "n" * (env "p" + 1) + 1)) * (env "b" * (env "n" * (env "p" + 1) + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [listRule15_nondegenerate, eval, recEnv, hkn, hkp1, Toolkit.toInt_neg_one]
    rw [hfun, hEF]
    have hx : t ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hu : (env "a" + env "b" * t ^ j) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2 (by omega))
      · exact Or.inr (by omega)
    have hu0 : (env "a" + env "b" * t ^ j) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    have key : (j : 𝕜) * t ^ (j - 1) * t = (j : 𝕜) * t ^ j := by
      rcases em (j = 0) with h0 | h0
      · subst h0; simp
      · have h' : t ≠ 0 ∨ 0 ≤ j - 1 := by
          by_cases h : j < 0
          · exact Or.inl (ht.1 h)
          · exact Or.inr (by omega)
        rw [show t ^ j = t ^ (j - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    have hin : HasDerivAt (fun w => env "a" + env "b" * w ^ j) (env "b" * ((j : 𝕜) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t hx).const_mul (env "b")).const_add (env "a")
    refine (((((hasDerivAt_id' t).const_mul (env "d")).mul (HasDerivAt.comp t
      (hasDerivAt_zpow (q + 1) _ hu) hin)).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hu0]
    generalize (env "a" + env "b" * t ^ j) ^ q = Y
    generalize t ^ (j - 1) = R at key ⊢
    generalize t ^ j = T at key ⊢
    simp only [hn, hp] at hW ⊢
    set u := (env "b" * ((j : 𝕜) * ((q : 𝕜) + 1) + 1))⁻¹ with hu_def
    have hU : env "b" * ((j : 𝕜) * ((q : 𝕜) + 1) + 1) * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    push_cast
    linear_combination (Y * (env "c" + env "d" * T)) * hU + (u * Y * env "d" * ((q : 𝕜) + 1) * env "b") * key

theorem listRule15_nondegenerate_real : listRule15_nondegenerate.Holds .real :=
  integrationRec49_rubi1133r15Nondeg_holds Interp.real

theorem listRule15_nondegenerate_complex : listRule15_nondegenerate.Holds .complex :=
  integrationRec49_rubi1133r15Nondeg_holds Interp.complex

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
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.3.3 #31: splitting into two integrals. -/
theorem rubi1133r31_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" rule42.conditions
      rule42.body rule42.result
      rule42.integrals := by
  intro env hcs t hF
  simp [rule42, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [K.pow_neg_one] at *
  simp only [Toolkit.noInt_3_4 I, Toolkit.noInt_4 I, false_or] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  have hn1 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 4) (4⁻¹) :=
    hba.mono fun x h => (PowerAlg.combo K al (-1) (0) (1) (4⁻¹) h h (by push_cast; ring)).1
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬P.pow (a + b * x ^ 4) (3 * 4⁻¹) = 0 ∨ P.powDefined
    (P.pow (a + b * x ^ 4) (3 * 4⁻¹)) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbaw := al.ne_zero _ _ hba
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬c + d * x ^ 4 = 0 ∨ P.powDefined (c + d * x ^ 4) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hp1 : P.pow (a + b * t ^ 4) (4⁻¹) = (P.pow (a + b * t ^ 4) (3 * 4⁻¹))⁻¹ * (a + b * t ^ 4) :=
    by
    have h := (PowerAlg.combo K al (-1) (0) (1) (4⁻¹) hba.self_of_nhds hba.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + b * t ^ 4) (3 * 4⁻¹) = W1 at *
  generalize P.pow (a + b * t ^ 4) (4⁻¹) = W2 at *
  generalize hz1 : a + b * t ^ 4 = z1 at *
  generalize hz4 : c + d * t ^ 4 = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1 hz4
  grind

theorem rule42_fractional_real : rule42.HoldsF .real :=
  rubi1133r31_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real

theorem rule42_fractional_complex : rule42.HoldsF .complex :=
  rubi1133r31_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex

/-- 1.1.3.3 #32: splitting into two integrals. -/
theorem rubi1133r32_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" rule44.conditions
      rule44.body rule44.result
      rule44.integrals := by
  intro env hcs t hF
  simp [rule44, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [K.pow_neg_one] at *
  simp only [Toolkit.noInt_2_3 I, Toolkit.noInt_3 I, false_or] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, he1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 3) (3⁻¹) :=
    hba.mono fun x h => (PowerAlg.combo K al (-1) (0) (1) (3⁻¹) h h (by push_cast; ring)).1
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬P.pow (a + b * x ^ 3) (2 * 3⁻¹) = 0 ∨ P.powDefined
    (P.pow (a + b * x ^ 3) (2 * 3⁻¹)) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbaw := al.ne_zero _ _ hba
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬c + d * x ^ 3 = 0 ∨ P.powDefined (c + d * x ^ 3) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hp1 : P.pow (a + b * t ^ 3) (3⁻¹) = (P.pow (a + b * t ^ 3) (2 * 3⁻¹))⁻¹ * (a + b * t ^ 3) :=
    by
    have h := (PowerAlg.combo K al (-1) (0) (1) (3⁻¹) hba.self_of_nhds hba.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + b * t ^ 3) (2 * 3⁻¹) = W1 at *
  generalize P.pow (a + b * t ^ 3) (3⁻¹) = W2 at *
  generalize hz1 : a + b * t ^ 3 = z1 at *
  generalize hz4 : c + d * t ^ 3 = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1 hz4
  grind

theorem rule44_fractional_real : rule44.HoldsF .real :=
  rubi1133r32_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real

theorem rule44_fractional_complex : rule44.HoldsF .complex :=
  rubi1133r32_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex

omit [CharZero 𝕜] in
/-- 1.1.3.3 #37: rewriting as the same integral. -/
theorem rubi1133r37_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule50.conditions
      rule50.body rule50.result
      rule50.integrals := by
  intro env hcs t hF
  simp [rule50, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule50_fractional_real : rule50.HoldsF .real :=
  rubi1133r37_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule50_fractional_complex : rule50.HoldsF .complex :=
  rubi1133r37_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.3.3 #50: rewriting as the same integral. -/
theorem rubi1133r50_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule64.conditions
      rule64.body rule64.result
      rule64.integrals := by
  intro env hcs t hF
  simp [rule64, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule64_fractional_real : rule64.HoldsF .real :=
  rubi1133r50_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule64_fractional_complex : rule64.HoldsF .complex :=
  rubi1133r50_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem rule72_linear {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule72.conditions rule72.body rule72.result rule72.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule72, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "mn" = mn, env "q" = q at *
  obtain ⟨rfl, k, rfl⟩ := hc
  obtain ⟨⟨hn, hA⟩, -, hC⟩ := hF
  have hC0 := L.pow.ne_zero _ _ hC
  have en : -1 * n = -n := by ring
  rw [en, L.pow_neg hn] at hC0
  have hX := L.pow_ne hn
  have he : d + c * P.pow x n = P.pow x n * (c + d * (P.pow x n)⁻¹) := by field_simp; ring
  have hY : d + c * P.pow x n ≠ 0 := he ▸ mul_ne_zero hX hC0
  obtain ⟨m1, m2⟩ := L.alg.mul_int x n k hn
  refine ⟨⟨⟨⟨hn, hA⟩, hn, (L.dom_int k).2 hY⟩, m1, by rw [m2]; exact zpow_ne_zero k hX⟩, ?_⟩
  rw [en, L.pow_neg hn, he, L.pow_int, L.pow_int, m2, mul_zpow]
  have hZ := zpow_ne_zero k hX
  field_simp

theorem rule72_fractional_real : rule72.HoldsF .real := rule72_linear Laws.real

theorem rule72_fractional_complex : rule72.HoldsF .complex := rule72_linear Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.Statements.ratio _root_.OSR.Toolkit.Statements.offset _root_.OSR.Toolkit.Statements.combine
  _root_.OSR.Toolkit.Statements.increment _root_.OSR.Toolkit.Statements.monomial _root_.OSR.Toolkit.Statements.factor
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #15: `c + d x^n = (c - a d / b) + (d / b) (a + b x^n)`. -/
theorem pureTransfer_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule15_transfer.conditions
      listRule15_transfer.body
      listRule15_transfer.result listRule15_transfer.integrals := by
  intro env hcs t hF
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [listRule15_transfer])
  simp [CondF, DefinedF, evalF] at hb
  simp [listRule15_transfer, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hN, hA⟩, -⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (c - a * (d * b⁻¹))).add (h2.const_mul (d * b⁻¹)) using 1
  rw [K.pow_add_one p hA0]
  field_simp
  ring

theorem listRule15_transfer_fractional_real : listRule15_transfer.HoldsF .real :=
  pureTransfer_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule15_transfer_fractional_complex : listRule15_transfer.HoldsF .complex :=
  pureTransfer_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule68_fractional_real : CRule.HoldsF rule68 .real :=
  antiderivSubstHoldsF_linear PowerCalc.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rule68_fractional_complex : CRule.HoldsF rule68 .complex :=
  antiderivSubstHoldsF_linear PowerCalc.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end

end OSR.Rubi.S1_1_3_3

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_1_3_3.listRule15_complex : OSR.Rubi.S1_1_3_3.listRule15.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_1_3_3.listRule15_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_3.listRule15, OSR.Rubi.S1_1_3_3.listRule15_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.listRule15])
      have h1 := h (.ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.listRule15])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.listRule15])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.listRule15])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.listRule15])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_3_3.listRule15_nondegenerate_complex

theorem OSR.Rubi.S1_1_3_3.listRule15_fractional_complex : OSR.Rubi.S1_1_3_3.listRule15.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_3_3.listRule15_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_3.listRule15, OSR.Rubi.S1_1_3_3.listRule15_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.listRule15])
      have h1 := h (.ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.listRule15])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.listRule15])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.listRule15])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.listRule15])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_3_3.listRule15_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_3_3.listRule15_fractional_real : OSR.Rubi.S1_1_3_3.listRule15.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_3_3.listRule15_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_3.listRule15, OSR.Rubi.S1_1_3_3.listRule15_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.listRule15])
      have h1 := h (.ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.listRule15])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.listRule15])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.listRule15])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.listRule15])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_3_3.listRule15_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_3_3.listRule15_real : OSR.Rubi.S1_1_3_3.listRule15.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_3_3.listRule15_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_3.listRule15, OSR.Rubi.S1_1_3_3.listRule15_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.listRule15])
      have h1 := h (.ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.listRule15])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.listRule15])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.listRule15])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.listRule15])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_3_3.listRule15_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_3_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule40_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule40.conditions rule40.body rule40.result rule40.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule40, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  replace H6 := H6.resolve_left (Laws.not_int 5 4 (by decide) (by norm_num))
  have hp1 := L.shift (v := a + b * x ^ 4) (e := 1 * 4⁻¹) (r := P.pow (a + b * x ^ 4) (5 * 4⁻¹)
      * (a + b * x ^ 4)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨Or.inr hp1.1, Or.inr hp1.1, H7⟩, ⟨H5, H5⟩, ?_⟩
  have hx1 : a + b * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (a + b * x ^ 4) (5 * 4⁻¹) = X1 at *
  generalize eD1 : a + b * x ^ 4 = D1 at *
  generalize eD2 : c + d * x ^ 4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule40_fractional_real : rule40.HoldsF .real := rule40_linear Laws.real

theorem rule40_fractional_complex : rule40.HoldsF .complex := rule40_linear Laws.complex

theorem rule38_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule38.conditions rule38.body rule38.result rule38.integrals := by
  refine L.linear_near [] (by decide) fun env hc x hN => ?_
  simp only [rule38, Away, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨H6, H7⟩ := hF
  have hr1 : a + b * x ^ 4 ≠ 0 := L.radicand_pow (a := a) (b := b) 3 (f := fun y => a + b * y ^ 4)
      (hN.mono fun y hy => by
      obtain ⟨H, _⟩ := hy
      exact H) (fun y => by ring) H2 H3
  have hn2 : I.root (a + b * x ^ 4) 2 * (c + d * x ^ 4) ≠ 0 := by
    rw [show I.root (a + b * x ^ 4) 2 * (c + d * x ^ 4) = I.root (a + b * x ^ 4) 2 * (c + d
        * x ^ 4) by ring]
    exact mul_ne_zero ((L.root_ne H6 hr1)) (H7)
  refine ⟨⟨⟨H6, (L.root_ne H6 hr1)⟩, H6, hn2⟩, ⟨H5, H5⟩, ?_⟩
  have hx1 : I.root (a + b * x ^ 4) 2 ≠ 0 := (L.root_ne H6 hr1)
  have hs1 := L.root_sq _ H6
  generalize I.root (a + b * x ^ 4) 2 = X1 at *
  obtain rfl : a = -(b * x ^ 4) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : c + d * x ^ 4 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule38_fractional_real : rule38.HoldsF .real := rule38_linear NearLaws.real

theorem rule38_fractional_complex : rule38.HoldsF .complex := rule38_linear NearLaws.complex

theorem rule38_listRule27_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule38_listRule27.conditions rule38_listRule27.body rule38_listRule27.result rule38_listRule27.integrals := by
  refine L.linear_near [] (by decide) fun env hc x hN => ?_
  simp only [rule38_listRule27, Away, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨H6, H7⟩ := hF
  have hr1 : a + b * x ^ 4 ≠ 0 := L.radicand_pow (a := a) (b := b) 3 (f := fun y => a + b * y ^ 4)
      (hN.mono fun y hy => by
      obtain ⟨H, _⟩ := hy
      exact H) (fun y => by ring) H2 H3
  have hn2 : I.root (a + b * x ^ 4) 2 * (c + d * x ^ 4) ≠ 0 := by
    rw [show I.root (a + b * x ^ 4) 2 * (c + d * x ^ 4) = I.root (a + b * x ^ 4) 2 * (c + d
        * x ^ 4) by ring]
    exact mul_ne_zero ((L.root_ne H6 hr1)) (H7)
  refine ⟨⟨⟨H6, (L.root_ne H6 hr1)⟩, H6, hn2⟩, ⟨H5, H5⟩, ?_⟩
  have hx1 : I.root (a + b * x ^ 4) 2 ≠ 0 := (L.root_ne H6 hr1)
  have hs1 := L.root_sq _ H6
  generalize I.root (a + b * x ^ 4) 2 = X1 at *
  obtain rfl : a = -(b * x ^ 4) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : c + d * x ^ 4 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule38_listRule27_fractional_real : rule38_listRule27.HoldsF .real := rule38_listRule27_linear NearLaws.real

theorem rule38_listRule27_fractional_complex : rule38_listRule27.HoldsF .complex := rule38_listRule27_linear NearLaws.complex

/-- RUBI 1.1.3.3 #30, with -d c^(-1) ≥ 0. -/
def rule41_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_3_r30_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int 2)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 4))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int 2)) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (.int 2))) (.pow (.var "x") (.int 2))))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int 2)) (.app2 .add (.int 1) (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (.int 2)) (.pow (.var "x") (.int 2))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ge (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (.int 0)]
  priority := 201173
  description := "RUBI 1.1.3.3 #30"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:30" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#30"

theorem rule41_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule41_nondegenerate.conditions rule41_nondegenerate.body rule41_nondegenerate.result rule41_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule41_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, Hg1⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hq_1 : c * I.root (-1 * d * c⁻¹) 2 ^ 2 = -d := by
    rw [L.root_sq _ (L.root_of_nonneg _ Hg1)]; field_simp
  have hn1 : I.root (a + b * x ^ 4) 2 ≠ 0 := fun h => H8 (by
    linear_combination -(c * (x ^ 2 * I.root (-1 * d * c⁻¹) 2 - 1) * (x ^ 2 * I.root (-1 * d
        * c⁻¹) 2 + 1)) * h + (x ^ 4 * I.root (a + b * x ^ 4) 2) * hq_1)
  have hn2 : x ^ 2 * I.root (-1 * d * c⁻¹) 2 - 1 ≠ 0 := fun h => H8 (by
    linear_combination -(c * I.root (a + b * x ^ 4) 2 * (x ^ 2 * I.root (-1 * d * c⁻¹) 2 + 1))
        * h + (x ^ 4 * I.root (a + b * x ^ 4) 2) * hq_1)
  have hn3 : I.root (a + b * x ^ 4) 2 * (1 + -1 * I.root (-1 * d * c⁻¹) 2 * x ^ 2) ≠ 0 := by
    rw [show I.root (a + b * x ^ 4) 2 * (1 + -1 * I.root (-1 * d * c⁻¹) 2 * x ^ 2) = (-1)
        * I.root (a + b * x ^ 4) 2 * (x ^ 2 * I.root (-1 * d * c⁻¹) 2 - 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hn4 : x ^ 2 * I.root (-1 * d * c⁻¹) 2 + 1 ≠ 0 := fun h => H8 (by
    linear_combination -(c * I.root (a + b * x ^ 4) 2 * (x ^ 2 * I.root (-1 * d * c⁻¹) 2 - 1))
        * h + (x ^ 4 * I.root (a + b * x ^ 4) 2) * hq_1)
  have hn5 : I.root (a + b * x ^ 4) 2 * (1 + I.root (-1 * d * c⁻¹) 2 * x ^ 2) ≠ 0 := by
    rw [show I.root (a + b * x ^ 4) 2 * (1 + I.root (-1 * d * c⁻¹) 2 * x ^ 2) = I.root (a + b
        * x ^ 4) 2 * (x ^ 2 * I.root (-1 * d * c⁻¹) 2 + 1) by ring]
    exact mul_ne_zero (hn1) (hn4)
  refine ⟨⟨⟨⟨H7, H4, (L.root_of_nonneg _ Hg1)⟩, hn3⟩, ⟨H7, H4, (L.root_of_nonneg _ Hg1)⟩, hn5⟩,
      ⟨mul_ne_zero (by norm_num) (H4), mul_ne_zero (by norm_num) (H4)⟩, ?_⟩
  have hx1 : I.root (-1 * d
      * c⁻¹) 2 ≠ 0 := (L.root_ne (L.root_of_nonneg _ Hg1) (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (inv_ne_zero (H4))))
  have hn6 : 1 + -1 * I.root (-1 * d * c⁻¹) 2 * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn7 : 1 + I.root (-1 * d * c⁻¹) 2 * x ^ 2 ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn8 : c + d * x ^ 4 ≠ 0 := fun h => H8 (by linear_combination I.root (a + b * x ^ 4) 2 * h)
  have hn9 : c + d * x ^ 4 ≠ 0 := fun h => hn8 (by linear_combination h)
  have hs1 : c * I.root (-1 * d * c⁻¹) 2 ^ 2 = -d := by
    rw [L.root_sq _ (L.root_of_nonneg _ Hg1)]; field_simp
  generalize I.root (a + b * x ^ 4) 2 = X1 at *
  generalize I.root (-1 * d * c⁻¹) 2 = X2 at *
  obtain rfl : d = -(c * X2 ^ 2) := by linear_combination hs1
  generalize eD1 : 1 + -1 * X2 * x ^ 2 = D1 at *
  generalize eD2 : 1 + X2 * x ^ 2 = D2 at *
  generalize eD3 : c + (-(c * X2 ^ 2)) * x ^ 4 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule41_nondegenerate_fractional_real : rule41_nondegenerate.HoldsF .real := rule41_nondegenerate_linear Laws.real

theorem rule41_nondegenerate_fractional_complex : rule41_nondegenerate.HoldsF .complex := rule41_nondegenerate_linear Laws.complex

end

end OSR.Rubi.S1_1_3_3
