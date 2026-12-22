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
public import OSR.Rubi.C1.S1_2_1_4List.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.Statements
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.4List: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_1_4List

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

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
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.1.4 #38: rewriting as the same integral. -/
theorem rubi1214r38_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule38.conditions
      listRule38.body listRule38.result
      listRule38.integrals := by
  intro env hcs t hF
  simp [listRule38, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem listRule38_fractional_real : listRule38.HoldsF .real :=
  rubi1214r38_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule38_fractional_complex : listRule38.HoldsF .complex :=
  rubi1214r38_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.4 #40: rewriting as the same integral. -/
theorem rubi1214r40_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule40.conditions
      listRule40.body listRule40.result
      listRule40.integrals := by
  intro env hcs t hF
  simp [listRule40, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem listRule40_fractional_real : listRule40.HoldsF .real :=
  rubi1214r40_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule40_fractional_complex : listRule40.HoldsF .complex :=
  rubi1214r40_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.4 #41: rewriting as another integral. -/
theorem rubi1214r41_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" listRule41.conditions
      listRule41.body listRule41.result
      listRule41.integrals := by
  intro env hcs t hF
  simp [listRule41, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, hn2, he1, -, he2, hi1, ho1, hi2, ho2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * t + c * t ^ 2) p = W1 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize P.pow (f + g * t) n = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : f + g * t = z2 at *
  generalize hz3 : a + b * t + c * t ^ 2 = z3 at *
  generalize hw1 : e * f + -(d * g) = w1 at *
  generalize hw2 : b ^ 2 + -(4 * a * c) = w2 at *
  field_simp

theorem listRule41_fractional_real : listRule41.HoldsF .real :=
  rubi1214r41_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem listRule41_fractional_complex : listRule41.HoldsF .complex :=
  rubi1214r41_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.4 #42: rewriting as another integral. -/
theorem rubi1214r42_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" listRule42.conditions
      listRule42.body listRule42.result
      listRule42.integrals := by
  intro env hcs t hF
  simp [listRule42, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, he1, -, he2, hi1, ho1, hi2, ho2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + c * t ^ 2) p = W1 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize P.pow (f + g * t) n = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : f + g * t = z2 at *
  generalize hz3 : a + c * t ^ 2 = z3 at *
  generalize hw1 : e * f + -(d * g) = w1 at *
  field_simp

theorem listRule42_fractional_real : listRule42.HoldsF .real :=
  rubi1214r42_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem listRule42_fractional_complex : listRule42.HoldsF .complex :=
  rubi1214r42_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.4 #47: rewriting as the same integral. -/
theorem rubi1214r47_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule47.conditions
      listRule47.body listRule47.result
      listRule47.integrals := by
  intro env hcs t hF
  simp [listRule47, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem listRule47_fractional_real : listRule47.HoldsF .real :=
  rubi1214r47_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule47_fractional_complex : listRule47.HoldsF .complex :=
  rubi1214r47_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.4 #48: rewriting as the same integral. -/
theorem rubi1214r48_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule48.conditions
      listRule48.body listRule48.result
      listRule48.integrals := by
  intro env hcs t hF
  simp [listRule48, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem listRule48_fractional_real : listRule48.HoldsF .real :=
  rubi1214r48_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule48_fractional_complex : listRule48.HoldsF .complex :=
  rubi1214r48_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1214r49` with the condition `e ≠ 0`. -/
def listRule49_nondegenerate : CRule :=
  { listRule49 with
    id := listRule49.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .rat (.var "p"),
    .nint (.var "p"),
    .gt (.var "p") (.int 0)] ++ [.ne (.var "e") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.1.4 #49: splitting into two integrals. -/
theorem rubi1214r49Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" listRule49_nondegenerate.conditions
      listRule49_nondegenerate.body
        listRule49_nondegenerate.result
      listRule49_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule49_nondegenerate, listRule49, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hn3, -, -, ho1, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + (-1)) :=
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
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + (-1)) = P.pow (a + b * t + c * t ^ 2) p /
    (a + b * t + c * t ^ 2) ^ 1 := by
    rw [K.pow_shift hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + b * t + c * t ^ 2) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W2 at *
  generalize hz1 : a + b * t + c * t ^ 2 = z1 at *
  generalize hz3 : d + e * t = z3 at *
  generalize hz4 : f + g * t = z4 at *
  generalize hw1 : e * f + -(d * g) = w1 at *
  generalize hw2 : b ^ 2 + -(4 * a * c) = w2 at *
  generalize hw3 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz3 hz4
  grind

theorem listRule49_nondegenerate_fractional_real : listRule49_nondegenerate.HoldsF .real
  :=
  rubi1214r49Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem listRule49_nondegenerate_fractional_complex : listRule49_nondegenerate.HoldsF
  .complex :=
  rubi1214r49Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1214r50` with the condition `e ≠ 0`. -/
def listRule50_nondegenerate : CRule :=
  { listRule50 with
    id := listRule50.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .rat (.var "p"),
    .nint (.var "p"),
    .gt (.var "p") (.int 0)] ++ [.ne (.var "e") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.1.4 #50: splitting into two integrals. -/
theorem rubi1214r50Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" listRule50_nondegenerate.conditions
      listRule50_nondegenerate.body
        listRule50_nondegenerate.result
      listRule50_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule50_nondegenerate, listRule50, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, -, -, ho1, hn3⟩ := hcs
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
  generalize hw2 : c * d ^ 2 + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz3 hz4
  grind

theorem listRule50_nondegenerate_fractional_real : listRule50_nondegenerate.HoldsF .real
  :=
  rubi1214r50Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem listRule50_nondegenerate_fractional_complex : listRule50_nondegenerate.HoldsF
  .complex :=
  rubi1214r50Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

end OSR.Rubi.S1_2_1_4List

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_2_1_4List.listRule49_fractional_complex : OSR.Rubi.S1_2_1_4List.listRule49.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_1_4List.listRule49_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_4List.listRule49, OSR.Rubi.S1_2_1_4List.listRule49_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_4List.listRule49_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_1_4List.listRule49_fractional_real : OSR.Rubi.S1_2_1_4List.listRule49.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_1_4List.listRule49_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_4List.listRule49, OSR.Rubi.S1_2_1_4List.listRule49_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_4List.listRule49_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_1_4List.listRule50_fractional_complex : OSR.Rubi.S1_2_1_4List.listRule50.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_1_4List.listRule50_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_4List.listRule50, OSR.Rubi.S1_2_1_4List.listRule50_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_4List.listRule50_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_1_4List.listRule50_fractional_real : OSR.Rubi.S1_2_1_4List.listRule50.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_1_4List.listRule50_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_4List.listRule50, OSR.Rubi.S1_2_1_4List.listRule50_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_4List.listRule50_nondegenerate_fractional_real
