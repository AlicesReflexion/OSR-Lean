module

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
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_2.Lemmas
public import OSR.Rubi.C1.S1_2_1_4.Proofs2
public import OSR.Rubi.C1.S1_2_1_4List.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrinomialProducts

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.4List: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_1_4List

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_2_1_4_r90 with non-degeneracy conditions (numerically checked) -/
def listRule90_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_4_r90_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:90"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.pow (.var "e") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.pow (.var "e") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 11941
  description := "RUBI 1.2.1.4 #90"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:90" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#90"

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology

set_option maxHeartbeats 3000000 in
/-- RUBI listRule90_nondegenerate: explicit term by the symbolic derivative. -/
theorem listRule90_nondegenerate_complex : listRule90_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" listRule90_nondegenerate.conditions listRule90_nondegenerate.body listRule90_nondegenerate.result listRule90_nondegenerate.integrals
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
  refine antiderivRec_lin2 Calc.complex _ ((listRule90_nondegenerate.integrals[0]!).2) ((listRule90_nondegenerate.integrals[1]!).2) (.app2 .mul (.var "g") (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.pow (.var "e") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule90_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule90_nondegenerate])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc0
  have hc1 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule90_nondegenerate])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc1
  have hc2 := hcs (.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule90_nondegenerate])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc2
  have hc3 := hcs (.ne (.var "e") (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule90_nondegenerate])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc3
  have hsl0 : eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) ∈ Complex.slitPlane := by
    refine Toolkit.slitPlane_of_eventually_defined (u := fun v => eval Interp.complex (Function.update env "x" v) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (hasStrictDerivAt_eval Calc.complex "x" env t (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (by first | (simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule90_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast]; done) | (simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule90_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] <;> simp_all))) ?_ ?_
    · filter_upwards [hF] with v hv
      simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule90_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hv ⊢
      tauto
    · intro hz hd
      simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule90_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hz hd
      first | grind | ((try ring_nf at *); grind) | (simp_all; done) | (simp_all; grind)
  have hnz0 := Complex.slitPlane_ne_zero hsl0
  have hsq0 := fsq (eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))
  have hsn0 : FnC.sqrt (eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) ≠ 0 := (fsqz _).not.mpr hnz0
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule90_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hsl0 hnz0
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, listRule90_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hsq0 hsn0
  obtain ⟨s0, hS0⟩ : ∃ s, FnC.sqrt (eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) = s := ⟨_, rfl⟩
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, listRule90_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hS0
  simp only [hS0] at hsq0 hsn0
  have hsl1 : eval Interp.complex (Function.update env "x" t) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) ∈ Complex.slitPlane := by
    refine Toolkit.slitPlane_of_eventually_defined (u := fun v => eval Interp.complex (Function.update env "x" v) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (hasStrictDerivAt_eval Calc.complex "x" env t (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (by first | (simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule90_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast]; done) | (simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule90_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] <;> simp_all))) ?_ ?_
    · filter_upwards [hF] with v hv
      simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule90_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hv ⊢
      tauto
    · intro hz hd
      simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule90_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hz hd
      first | grind | ((try ring_nf at *); grind) | (simp_all; done) | (simp_all; grind)
  have hnz1 := Complex.slitPlane_ne_zero hsl1
  have hsq1 := fsq (eval Interp.complex (Function.update env "x" t) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))
  have hsn1 : FnC.sqrt (eval Interp.complex (Function.update env "x" t) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) ≠ 0 := (fsqz _).not.mpr hnz1
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule90_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hsl1 hnz1
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, listRule90_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hsq1 hsn1
  obtain ⟨s1, hS1⟩ : ∃ s, FnC.sqrt (eval Interp.complex (Function.update env "x" t) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) = s := ⟨_, rfl⟩
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, listRule90_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hS1
  simp only [hS1] at hsq1 hsn1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hS0, hS1, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule90_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, Interp.toInt?_cast]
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
  · simp [hS0, hS1, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule90_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, Interp.toInt?_cast]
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
  · simp [hS0, hS1, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule90_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, Interp.toInt?_cast]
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
  · simp [hS0, hS1, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule90_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, Interp.toInt?_cast]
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
  · simp [hS0, hS1, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule90_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, Interp.toInt?_cast]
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
  · simp [hS0, hS1, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule90_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, Interp.toInt?_cast]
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
  · simp [hS0, hS1, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule90_nondegenerate, eval, d, hm1, hm2, h2, hm11, hn1, hn3, hn21, hn31, hn32, hn10, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, Interp.toInt?_cast]
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (linear_combination (norm := skip) (env "e" / ((FnC.sqrt (env "f" + (env "g" * t))) * (FnC.sqrt ((env "a" + (env "b" * t)) + (env "c" * (t ^ 2)))) * env "e" * (env "d" + (env "e" * t)))) * (fsq (env "f" + (env "g" * t))); field_simp; ring1)
    | (field_simp
       first | grind | (try ring_nf at *); grind)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_2_1_4_r91 with non-degeneracy conditions (numerically checked) -/
def listRule91_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_4_r91_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:91"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.pow (.var "e") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.pow (.var "e") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "c", "d", "e", "f", "g"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 11943
  description := "RUBI 1.2.1.4 #91"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:91" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#91"

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology

set_option maxHeartbeats 3000000 in
/-- RUBI listRule91_nondegenerate: explicit term by the symbolic derivative. -/
theorem listRule91_nondegenerate_complex : listRule91_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" listRule91_nondegenerate.conditions listRule91_nondegenerate.body listRule91_nondegenerate.result listRule91_nondegenerate.integrals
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
  refine antiderivRec_lin2 Calc.complex _ ((listRule91_nondegenerate.integrals[0]!).2) ((listRule91_nondegenerate.integrals[1]!).2) (.app2 .mul (.var "g") (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.pow (.var "e") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule91_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule91_nondegenerate])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc0
  have hc1 := hcs (.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule91_nondegenerate])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc1
  have hc2 := hcs (.ne (.var "e") (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule91_nondegenerate])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc2
  have hsl0 : eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) ∈ Complex.slitPlane := by
    refine Toolkit.slitPlane_of_eventually_defined (u := fun v => eval Interp.complex (Function.update env "x" v) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (hasStrictDerivAt_eval Calc.complex "x" env t (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (by first | (simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule91_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast]; done) | (simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule91_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] <;> simp_all))) ?_ ?_
    · filter_upwards [hF] with v hv
      simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule91_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hv ⊢
      tauto
    · intro hz hd
      simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule91_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hz hd
      first | grind | ((try ring_nf at *); grind) | (simp_all; done) | (simp_all; grind)
  have hnz0 := Complex.slitPlane_ne_zero hsl0
  have hsq0 := fsq (eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))
  have hsn0 : FnC.sqrt (eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) ≠ 0 := (fsqz _).not.mpr hnz0
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule91_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hsl0 hnz0
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, listRule91_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hsq0 hsn0
  obtain ⟨s0, hS0⟩ : ∃ s, FnC.sqrt (eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) = s := ⟨_, rfl⟩
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, listRule91_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hS0
  simp only [hS0] at hsq0 hsn0
  have hsl1 : eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) ∈ Complex.slitPlane := by
    refine Toolkit.slitPlane_of_eventually_defined (u := fun v => eval Interp.complex (Function.update env "x" v) (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (hasStrictDerivAt_eval Calc.complex "x" env t (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (by first | (simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule91_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast]; done) | (simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule91_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] <;> simp_all))) ?_ ?_
    · filter_upwards [hF] with v hv
      simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule91_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hv ⊢
      tauto
    · intro hz hd
      simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule91_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hz hd
      first | grind | ((try ring_nf at *); grind) | (simp_all; done) | (simp_all; grind)
  have hnz1 := Complex.slitPlane_ne_zero hsl1
  have hsq1 := fsq (eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))
  have hsn1 : FnC.sqrt (eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) ≠ 0 := (fsqz _).not.mpr hnz1
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule91_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hsl1 hnz1
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, listRule91_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hsq1 hsn1
  obtain ⟨s1, hS1⟩ : ∃ s, FnC.sqrt (eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) = s := ⟨_, rfl⟩
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, listRule91_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hS1
  simp only [hS1] at hsq1 hsn1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hS0, hS1, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule91_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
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
  · simp [hS0, hS1, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule91_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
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
  · simp [hS0, hS1, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule91_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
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
  · simp [hS0, hS1, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule91_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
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
  · simp [hS0, hS1, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule91_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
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
  · simp [hS0, hS1, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule91_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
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
  · simp [hS0, hS1, Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, listRule91_nondegenerate, eval, d, hm1, hm2, h2, hm11, hn1, hn3, hn21, hn31, hn32, hn10, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, Interp.toInt?_cast]
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (linear_combination (norm := skip) (env "e" / ((FnC.sqrt (env "a" + (env "c" * (t ^ 2)))) * (FnC.sqrt (env "f" + (env "g" * t))) * env "e" * (env "d" + (env "e" * t)))) * (fsq (env "f" + (env "g" * t))); field_simp; ring1)
    | (field_simp
       first | grind | (try ring_nf at *); grind)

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
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one

theorem listRule90_nondegenerate_real : listRule90_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" listRule90_nondegenerate.conditions listRule90_nondegenerate.body listRule90_nondegenerate.result listRule90_nondegenerate.integrals
  refine antiderivRec_lin2 Calc.real _ ((listRule90_nondegenerate.integrals[0]!).2) ((listRule90_nondegenerate.integrals[1]!).2) (.app2 .mul (.var "g") (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.pow (.var "e") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have hc0 := hcs (.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0)) (by simp [listRule90_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc0
  have hc1 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [listRule90_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc1
  have hc2 := hcs (.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [listRule90_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc2
  have hc3 := hcs (.ne (.var "e") (.int 0)) (by simp [listRule90_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc3
  have h0 := hF.self_of_nhds
  simp [listRule90_nondegenerate, Defined, eval, Interp.real] at h0
  have hp : 0 < env "f" + env "g" * t := by
    apply Toolkit.affine_radicand_pos (d := env "d") (e := env "e") (by convert hc0 using 1; ring)
    filter_upwards [hF] with x hx
    simp [listRule90_nondegenerate, Defined, eval, Interp.real] at hx
    tauto
  repeat' casesm* _ ∧ _
  have hs := Real.sq_sqrt hp.le
  have hs0 := (Real.sqrt_pos.mpr hp).ne'
  have hp2 : 0 < env "a" + env "b" * t + env "c" * t ^ 2 := by grind
  have hs2 := (Real.sqrt_pos.mpr hp2).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [listRule90_nondegenerate, Ok, Calc.real, Expr.varList, Defined, eval, Interp.real]
  all_goals first | tauto | grind (splits := 0) (ematch := 0)

theorem listRule91_nondegenerate_real : listRule91_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" listRule91_nondegenerate.conditions listRule91_nondegenerate.body listRule91_nondegenerate.result listRule91_nondegenerate.integrals
  refine antiderivRec_lin2 Calc.real _ ((listRule91_nondegenerate.integrals[0]!).2) ((listRule91_nondegenerate.integrals[1]!).2) (.app2 .mul (.var "g") (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.pow (.var "e") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have hc0 := hcs (.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0)) (by simp [listRule91_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc0
  have hc1 := hcs (.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [listRule91_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real] at hc1
  have hc2 := hcs (.ne (.var "e") (.int 0)) (by simp [listRule91_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc2
  have h0 := hF.self_of_nhds
  simp [listRule91_nondegenerate, Defined, eval, Interp.real] at h0
  have hp : 0 < env "f" + env "g" * t := by
    apply Toolkit.affine_radicand_pos (d := env "d") (e := env "e") (by convert hc0 using 1; ring)
    filter_upwards [hF] with x hx
    simp [listRule91_nondegenerate, Defined, eval, Interp.real] at hx
    tauto
  repeat' casesm* _ ∧ _
  have hs := Real.sq_sqrt hp.le
  have hs0 := (Real.sqrt_pos.mpr hp).ne'
  have hp2 : 0 < env "a" + env "c"*t^2 := by grind
  have hs2 := (Real.sqrt_pos.mpr hp2).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [listRule91_nondegenerate, Ok, Calc.real, Expr.varList, Defined, eval, Interp.real]
  all_goals first | tauto | grind (splits := 0) (ematch := 0)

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

omit [CharZero 𝕜] in
/-- 1.2.1.4 #94: rewriting as the same integral. -/
theorem rubi1214r94_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule94.conditions
      listRule94.body listRule94.result
      listRule94.integrals := by
  intro env hcs t hF
  simp [listRule94, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem listRule94_fractional_real : listRule94.HoldsF .real :=
  rubi1214r94_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule94_fractional_complex : listRule94.HoldsF .complex :=
  rubi1214r94_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.4 #95: rewriting as the same integral. -/
theorem rubi1214r95_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule95.conditions
      listRule95.body listRule95.result
      listRule95.integrals := by
  intro env hcs t hF
  simp [listRule95, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem listRule95_fractional_real : listRule95.HoldsF .real :=
  rubi1214r95_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule95_fractional_complex : listRule95.HoldsF .complex :=
  rubi1214r95_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.2.1.4 #100: splitting into two integrals. -/
theorem rubi1214r100_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" listRule100.conditions
      listRule100.body listRule100.result
      listRule100.integrals := by
  intro env hcs t hF
  simp [listRule100, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, hn2, hn3, -, -, hl1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f + g * x) (n + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f + g * t) (n + (-1)) = P.pow (f + g * t) n / (f + g * t) ^ 1 := by
    rw [K.pow_shift hba0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W2 at *
  generalize P.pow (f + g * t) (n + (-1)) = W3 at *
  generalize P.pow (f + g * t) n = W4 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  generalize hz3 : d + e * t = z3 at *
  generalize hw1 : e * f + -(d * g) = w1 at *
  generalize hw2 : b ^ 2 + -(4 * a * c) = w2 at *
  generalize hw3 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2 hz3
  grind

theorem listRule100_fractional_real : listRule100.HoldsF .real :=
  rubi1214r100_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem listRule100_fractional_complex : listRule100.HoldsF .complex :=
  rubi1214r100_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi1214r98` with the condition `e ≠ 0`. -/
def listRule98_nondegenerate : CRule :=
  { listRule98 with
    id := listRule98.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .nint (.var "n"),
    .nint (.var "p"),
    .gt (.var "p") (.int 0),
    .gt (.int (-1)) (.var "n")] ++ [.ne (.var "e") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.1.4 #98: splitting into two integrals. -/
theorem rubi1214r98Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" listRule98_nondegenerate.conditions
      listRule98_nondegenerate.body
        listRule98_nondegenerate.result
      listRule98_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule98_nondegenerate, listRule98, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, hn2, hn3, -, -, ho1, hl1, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f + g * x) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + (-1)) = P.pow (a + b * t + c * t ^ 2) p /
    (a + b * t + c * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f + g * t) (n + 1) = P.pow (f + g * t) n * (f + g * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W2 at *
  generalize P.pow (f + g * t) (n + 1) = W3 at *
  generalize P.pow (f + g * t) n = W4 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  generalize hz3 : d + e * t = z3 at *
  generalize hw1 : e * f + -(d * g) = w1 at *
  generalize hw2 : b ^ 2 + -(4 * a * c) = w2 at *
  generalize hw3 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2 hz3
  grind

theorem listRule98_nondegenerate_fractional_real : listRule98_nondegenerate.HoldsF .real
  :=
  rubi1214r98Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem listRule98_nondegenerate_fractional_complex : listRule98_nondegenerate.HoldsF
  .complex :=
  rubi1214r98Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi1214r99` with the condition `e ≠ 0`. -/
def listRule99_nondegenerate : CRule :=
  { listRule99 with
    id := listRule99.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .nint (.var "n"),
    .nint (.var "p"),
    .gt (.var "p") (.int 0),
    .gt (.int (-1)) (.var "n")] ++ [.ne (.var "e") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.1.4 #99: splitting into two integrals. -/
theorem rubi1214r99Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" listRule99_nondegenerate.conditions
      listRule99_nondegenerate.body
        listRule99_nondegenerate.result
      listRule99_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule99_nondegenerate, listRule99, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, hn2, -, -, ho1, hl1, hn3⟩ := hcs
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
  generalize hw2 : c * d ^ 2 + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2 hz3
  grind

theorem listRule99_nondegenerate_fractional_real : listRule99_nondegenerate.HoldsF .real
  :=
  rubi1214r99Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem listRule99_nondegenerate_fractional_complex : listRule99_nondegenerate.HoldsF
  .complex :=
  rubi1214r99Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex
    Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- A nonzero base of the power `-1`. -/
theorem section1_2_1_4StatedRecurrence_ne_of {u : ℝ} {q : Prop} (hq : q → u ≠ 0)
    (h : q ∨ (0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k)) : u ≠ 0 :=
  h.elim hq fun h => h.elim (fun h => h.ne') fun h => h.1

theorem quad_pos {a b c t : ℝ} (hd : ¬b ^ 2 + -(4 * a * c) = 0)
    (h : ∀ᶠ x in 𝓝 t, 0 ≤ a + b * x + c * x ^ 2) : ∀ᶠ x in 𝓝 t, 0 < a + b * x + c * x ^ 2 := by
  refine h.eventually_nhds.mono fun x hx => lt_of_le_of_ne hx.self_of_nhds fun h0 => hd ?_
  have h1 := Toolkit.deriv_of_min hx h0.symm (Toolkit.quad_deriv a b c x)
  linear_combination (b + 2 * c * x) * h1 + 4 * c * h0

theorem lin_pos {d e f g t : ℝ} (hd : ¬e * f + -(d * g) = 0)
    (h : ∀ᶠ x in 𝓝 t, 0 ≤ f + g * x) : ∀ᶠ x in 𝓝 t, 0 < f + g * x := by
  refine h.eventually_nhds.mono fun x hx => lt_of_le_of_ne hx.self_of_nhds fun h0 => hd ?_
  have h1 := Toolkit.deriv_of_min hx h0.symm (Toolkit.hasDerivAt_real_linear f g x)
  linear_combination (-d - e * x) * h1 - e * h0

theorem def_succ {u m : ℝ} (h : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, m = k) :
    0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, m + 1 = k :=
  h.imp_right fun ⟨h0, k, hk⟩ => ⟨h0, k + 1, by rw [hk]; push_cast; ring⟩

theorem rec_deriv {d e f g m t q' : ℝ} {q : ℝ → ℝ}
    (hu : 0 < d + e * t ∨ d + e * t ≠ 0 ∧ ∃ k : ℤ, m = k) (hf : 0 < f + g * t) (hq : 0 < q t)
    (h : HasDerivAt q q' t) :
    HasDerivAt (fun v => PowerExt.real.pow (d + e * v) (m + 1) * √(f + g * v) * √(q v))
      (PowerExt.real.pow (d + e * t) m * (√(f + g * t) * √(q t))⁻¹ * 2⁻¹ *
        (2 * (m + 1) * e * (f + g * t) * q t +
          (d + e * t) * (g * q t + (f + g * t) * q'))) t := by
  have u0 : d + e * t ≠ 0 := hu.elim (fun h => h.ne') fun h => h.1
  have hp : HasDerivAt (fun v => PowerExt.real.pow (d + e * v) (m + 1))
      ((m + 1) * PowerExt.real.pow (d + e * t) m * e) t := by
    have h1 : HasDerivAt (fun v : ℝ => (d + e * v) ^ (m + 1))
        (e * (m + 1) * (d + e * t) ^ (m + 1 - 1)) t :=
      (Toolkit.hasDerivAt_real_linear d e t).rpow_const (Or.inl u0)
    refine h1.congr_deriv ?_
    rw [add_sub_cancel_right]
    change _ = (m + 1) * (d + e * t) ^ m * e
    ring
  refine ((hp.fun_mul ((Toolkit.hasDerivAt_real_linear f g t).sqrt hf.ne')).fun_mul (h.sqrt hq.ne')).congr_deriv ?_
  rw [Toolkit.pow_succ_r m u0]
  have hS := Real.sq_sqrt hf.le
  have hR := Real.sq_sqrt hq.le
  have s0 := (Real.sqrt_pos.2 hf).ne'
  have r0 := (Real.sqrt_pos.2 hq).ne'
  generalize √(f + g * t) = S at *
  generalize √(q t) = R at *
  rw [← hS, ← hR]
  field_simp
  ring

/-- The base of the power `3/2` is positive where the power is defined. -/
theorem pos_of_threehalf {u : ℝ} {r : ℤ → Prop}
    (h : (∃ n, Interp.real.toInt? (3 * 2⁻¹) = some n ∧ r n) ∨
      (0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, (3 * 2⁻¹ : ℝ) = k)) : 0 < u := by
  have hn : ∀ n : ℤ, (3 * 2⁻¹ : ℝ) ≠ n := by
    intro n hn
    have h2 : (3 : ℝ) = 2 * n := by linarith
    have h3 : (3 : ℤ) = 2 * n := by exact_mod_cast h2
    omega
  rcases h with ⟨n, h, -⟩ | h | ⟨-, k, hk⟩
  · exact absurd ((Interp.real.toInt?_eq _ _).1 h) (hn n)
  · exact h
  · exact absurd hk (hn k)

theorem threehalf {u : ℝ} (h : 0 < u) :
    PowerExt.real.pow u (3 * 2⁻¹) = u * √u := by
  change u ^ (3 * 2⁻¹ : ℝ) = u * √u
  rw [show (3 * 2⁻¹ : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h, Real.rpow_one,
    Real.sqrt_eq_rpow]

/-- 1.2.1.4 #84: partial fractions in the linear factors. -/
theorem listRule84_fractional_real : listRule84.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    listRule84.conditions
    listRule84.body listRule84.result
      listRule84.integrals
  intro env hcs t hF
  simp [listRule84, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_powDefined_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hF
  obtain ⟨hX, -, -⟩ := hcs
  have hu : ∀ᶠ x in 𝓝 t, 0 < d + e * x := h1.mono fun x h => pos_of_threehalf h
  have hn := h4.mono fun x h => mul_ne_zero_iff.1 (section1_2_1_4StatedRecurrence_ne_of
    (fun h => mul_ne_zero (mul_ne_zero h.1.1 h.1.2) h.2) h)
  refine ⟨⟨⟨⟨⟨hu.mono fun x h => h.le, h2⟩, h3⟩, ?_⟩, h2, ⟨h1, h3⟩, hn.mono fun x h =>
    Or.inl ⟨(mul_ne_zero_iff.1 h.1).1, h.2⟩⟩, fun Φ i1 i2 => ⟨Or.inl hX, ?_⟩⟩
  · filter_upwards [hu, hn] with x h h'
    exact Or.inl ⟨⟨(Real.sqrt_pos.2 h).ne', (mul_ne_zero_iff.1 h'.1).2⟩, h'.2⟩
  refine ((i1.const_mul _).fun_neg.fun_add (i2.const_mul _)).congr_deriv ?_
  have u0 := hu.self_of_nhds
  have t0 := (Real.sqrt_pos.2 u0).ne'
  obtain ⟨n1, r0⟩ := hn.self_of_nhds
  have s0 := (mul_ne_zero_iff.1 n1).2
  have hS := Real.sq_sqrt h2.self_of_nhds
  rw [threehalf u0]
  have u1 := u0.ne'
  generalize hY : e * f + -(d * g) = Y at *
  have hk : Y = e * √(f + g * t) ^ 2 - g * (d + e * t) := by
    rw [hS]
    linear_combination -hY
  generalize √(f + g * t) = S at *
  generalize √(d + e * t) = V at *
  generalize √(a + b * t + c * t ^ 2) = R at *
  generalize d + e * t = U at *
  field_simp
  linear_combination -hk

/-- 1.2.1.4 #85: partial fractions in the linear factors. -/
theorem listRule85_fractional_real : listRule85.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    listRule85.conditions
    listRule85.body listRule85.result
      listRule85.integrals
  intro env hcs t hF
  simp [listRule85, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_powDefined_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hF
  obtain ⟨hX, -⟩ := hcs
  have hu : ∀ᶠ x in 𝓝 t, 0 < d + e * x := h1.mono fun x h => pos_of_threehalf h
  have hn := h4.mono fun x h => mul_ne_zero_iff.1 (section1_2_1_4StatedRecurrence_ne_of
    (fun h => mul_ne_zero (mul_ne_zero h.1.1 h.1.2) h.2) h)
  refine ⟨⟨⟨⟨⟨hu.mono fun x h => h.le, h2⟩, h3⟩, ?_⟩, h2, ⟨h1, h3⟩, hn.mono fun x h =>
    Or.inl ⟨(mul_ne_zero_iff.1 h.1).1, h.2⟩⟩, fun Φ i1 i2 => ⟨Or.inl hX, ?_⟩⟩
  · filter_upwards [hu, hn] with x h h'
    exact Or.inl ⟨⟨(Real.sqrt_pos.2 h).ne', (mul_ne_zero_iff.1 h'.1).2⟩, h'.2⟩
  refine ((i1.const_mul _).fun_neg.fun_add (i2.const_mul _)).congr_deriv ?_
  have u0 := hu.self_of_nhds
  have t0 := (Real.sqrt_pos.2 u0).ne'
  obtain ⟨n1, r0⟩ := hn.self_of_nhds
  have s0 := (mul_ne_zero_iff.1 n1).2
  have hS := Real.sq_sqrt h2.self_of_nhds
  rw [threehalf u0]
  have u1 := u0.ne'
  generalize hY : e * f + -(d * g) = Y at *
  have hk : Y = e * √(f + g * t) ^ 2 - g * (d + e * t) := by
    rw [hS]
    linear_combination -hY
  generalize √(f + g * t) = S at *
  generalize √(d + e * t) = V at *
  generalize √(a + c * t ^ 2) = R at *
  generalize d + e * t = U at *
  field_simp
  linear_combination -hk

/-- 1.2.1.4 #76: lowering the power of the linear factor. -/
theorem listRule76_fractional_real : listRule76.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    listRule76.conditions
    listRule76.body listRule76.result
      listRule76.integrals
  intro env hcs t hF
  simp [listRule76, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_powDefined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  obtain ⟨hX, hD, -, -, hm⟩ := hcs
  have m0 : m + 1 ≠ 0 := by
    intro h
    linarith
  have hF : ∀ᶠ x in 𝓝 t, 0 < f + g * x := h3.mp (h4.mono fun x h h' =>
    lt_of_le_of_ne h' fun h0 => section1_2_1_4StatedRecurrence_ne_of id h (by rw [← h0, Real.sqrt_zero]))
  have hQ := quad_pos hD h2
  have hu' := h1.mono fun x h => def_succ h
  have hp := hF.and hQ
  refine ⟨⟨hu', ⟨hF.mono fun x h => h.le, hQ.mono fun x h => h.le⟩, hp.mono fun x h =>
    Or.inl ⟨(Real.sqrt_pos.2 h.1).ne', (Real.sqrt_pos.2 h.2).ne'⟩⟩, fun Φ i =>
    ⟨⟨⟨⟨⟨hu', hF.mono fun x h => h.le⟩, hQ.mono fun x h => h.le⟩, Or.inl ⟨m0, hX⟩⟩, Or.inl
      ⟨m0, hX⟩⟩, ?_⟩⟩
  have f0 := hF.self_of_nhds
  have q0 := hQ.self_of_nhds
  have hu := h1.self_of_nhds
  have u0 : d + e * t ≠ 0 := hu.elim (fun h => h.ne') fun h => h.1
  have hd := rec_deriv hu f0 q0 (Toolkit.quad_deriv a b c t)
  refine ((hd.mul_const _).fun_add (i.const_mul _).fun_neg).congr_deriv ?_
  rw [Toolkit.pow_succ_r m u0]
  have y0 := mul_ne_zero m0 hX
  have key : 1 * (2 * (m + 1) * e * (f + g * t) * (a + b * t + c * t ^ 2) +
      (d + e * t) * (g * (a + b * t + c * t ^ 2) + (f + g * t) * (b + 2 * c * t))) - (d + e * t) *
        (b * f + a * g * (2 * m + 3) + 2 * (c * f + b * g * (m + 2)) * t + c * g * (2 * m + 5) * t
        ^ 2) =
      2 * ((m + 1) * (e * f + -(d * g))) * (a + b * t + c * t ^ 2) := by
    ring
  have hS := Real.sq_sqrt f0.le
  have hR := Real.sq_sqrt q0.le
  have s0 := (Real.sqrt_pos.2 f0).ne'
  have r0 := (Real.sqrt_pos.2 q0).ne'
  have hy : 2 * (m + 1) * (e * f + -(d * g)) = 2 * ((m + 1) * (e * f + -(d * g))) := by ring
  rw [hy]
  clear hd i hy
  generalize (m + 1) * (e * f + -(d * g)) = z at *
  generalize √(f + g * t) = S at *
  generalize √(a + b * t + c * t ^ 2) = R at *
  trans PowerExt.real.pow (d + e * t) m * (S * R)⁻¹ * (2 * z)⁻¹ *
    (1 * (2 * (m + 1) * e * (f + g * t) * (a + b * t + c * t ^ 2) +
      (d + e * t) * (g * (a + b * t + c * t ^ 2) + (f + g * t) * (b + 2 * c * t))) - (d + e * t) *
        (b * f + a * g * (2 * m + 3) + 2 * (c * f + b * g * (m + 2)) * t + c * g * (2 * m + 5) * t
        ^ 2))
  · ring
  rw [key]
  rw [← hR]
  field_simp

/-- 1.2.1.4 #92: lowering the power of the linear factor. -/
theorem listRule92_fractional_real : listRule92.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    listRule92.conditions
    listRule92.body listRule92.result
      listRule92.integrals
  intro env hcs t hF
  simp [listRule92, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_powDefined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨⟨h1, h3⟩, h2, h4⟩ := hF
  obtain ⟨hX, -, hN, -, hm⟩ := hcs
  have m0 : m + 1 ≠ 0 := by
    intro h
    rcases hm with hm | hm <;> linarith
  have hF := lin_pos hX h3
  have hQ : ∀ᶠ x in 𝓝 t, 0 < a + b * x + c * x ^ 2 := h4.mono fun x h => Real.sqrt_pos.1
    (lt_of_le_of_ne (Real.sqrt_nonneg _) (section1_2_1_4StatedRecurrence_ne_of id h).symm)
  have hu' := h1.mono fun x h => def_succ h
  have hp := hF.and hQ
  refine ⟨⟨hu', ⟨hF.mono fun x h => h.le, hQ.mono fun x h => h.le⟩, hp.mono fun x h =>
    Or.inl ⟨(Real.sqrt_pos.2 h.1).ne', (Real.sqrt_pos.2 h.2).ne'⟩⟩, fun Φ i =>
    ⟨⟨⟨⟨⟨hu', hF.mono fun x h => h.le⟩, hQ.mono fun x h => h.le⟩, Or.inl ⟨m0, hN⟩⟩, Or.inl
      ⟨m0, hN⟩⟩, ?_⟩⟩
  have f0 := hF.self_of_nhds
  have q0 := hQ.self_of_nhds
  have hu := h1.self_of_nhds
  have u0 : d + e * t ≠ 0 := hu.elim (fun h => h.ne') fun h => h.1
  have hd := rec_deriv hu f0 q0 (Toolkit.quad_deriv a b c t)
  refine HasDerivAt.congr_of_eventuallyEq ((((hd.const_mul e).mul_const
    ((m + 1) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2))⁻¹).fun_add
    (i.const_mul (2 * (m + 1) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2))⁻¹)).congr_deriv ?_)
      (.of_forall fun v => by ring)
  rw [Toolkit.pow_succ_r m u0]
  have y0 := mul_ne_zero m0 hN
  have key : e * (2 * (m + 1) * e * (f + g * t) * (a + b * t + c * t ^ 2) +
      (d + e * t) * (g * (a + b * t + c * t ^ 2) + (f + g * t) * (b + 2 * c * t))) + (d + e * t) *
        (2 * c * d * f * (m + 1) + -(e * (a * g + b * f * (2 * m + 3))) +
        -(2 * (b * e * g * (2 + m) + -(c * (d * g * (m + 1) + -(e * f * (m + 2))))) * t) +
        -(c * e * g * (2 * m + 5) * t ^ 2)) =
      2 * ((m + 1) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2)) * (f + g * t) := by
    ring
  have hS := Real.sq_sqrt f0.le
  have hR := Real.sq_sqrt q0.le
  have s0 := (Real.sqrt_pos.2 f0).ne'
  have r0 := (Real.sqrt_pos.2 q0).ne'
  have hy : 2 * (m + 1) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2) = 2 *
    ((m + 1) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2)) := by ring
  rw [hy]
  clear hd i hy
  generalize (m + 1) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2) = z at *
  generalize √(f + g * t) = S at *
  generalize √(a + b * t + c * t ^ 2) = R at *
  trans PowerExt.real.pow (d + e * t) m * (S * R)⁻¹ * (2 * z)⁻¹ *
    (e * (2 * (m + 1) * e * (f + g * t) * (a + b * t + c * t ^ 2) +
      (d + e * t) * (g * (a + b * t + c * t ^ 2) + (f + g * t) * (b + 2 * c * t))) + (d + e * t) *
        (2 * c * d * f * (m + 1) + -(e * (a * g + b * f * (2 * m + 3))) +
        -(2 * (b * e * g * (2 + m) + -(c * (d * g * (m + 1) + -(e * f * (m + 2))))) * t) +
        -(c * e * g * (2 * m + 5) * t ^ 2)))
  · ring
  rw [key]
  rw [← hS]
  field_simp

/-- 1.2.1.4 #93: lowering the power of the linear factor. -/
theorem listRule93_fractional_real : listRule93.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    listRule93.conditions
    listRule93.body listRule93.result
      listRule93.integrals
  intro env hcs t hF
  simp [listRule93, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_powDefined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨⟨h1, h3⟩, h2, h4⟩ := hF
  obtain ⟨hX, hN, -, hm⟩ := hcs
  have m0 : m + 1 ≠ 0 := by
    intro h
    rcases hm with hm | hm <;> linarith
  have hF := lin_pos hX h3
  have hQ : ∀ᶠ x in 𝓝 t, 0 < a + c * x ^ 2 := h4.mono fun x h => Real.sqrt_pos.1
    (lt_of_le_of_ne (Real.sqrt_nonneg _) (section1_2_1_4StatedRecurrence_ne_of id h).symm)
  have hu' := h1.mono fun x h => def_succ h
  have hp := hF.and hQ
  refine ⟨⟨hu', ⟨hF.mono fun x h => h.le, hQ.mono fun x h => h.le⟩, hp.mono fun x h =>
    Or.inl ⟨(Real.sqrt_pos.2 h.1).ne', (Real.sqrt_pos.2 h.2).ne'⟩⟩, fun Φ i =>
    ⟨⟨⟨⟨⟨hu', hF.mono fun x h => h.le⟩, hQ.mono fun x h => h.le⟩, Or.inl ⟨m0, hN⟩⟩, Or.inl
      ⟨m0, hN⟩⟩, ?_⟩⟩
  have f0 := hF.self_of_nhds
  have q0 := hQ.self_of_nhds
  have hu := h1.self_of_nhds
  have u0 : d + e * t ≠ 0 := hu.elim (fun h => h.ne') fun h => h.1
  have hd := rec_deriv hu f0 q0 (Toolkit.hasDerivAt_real_even_quadratic a c t)
  refine HasDerivAt.congr_of_eventuallyEq ((((hd.const_mul e).mul_const
    ((m + 1) * (c * d ^ 2 + a * e ^ 2))⁻¹).fun_add
    (i.const_mul (2 * (m + 1) * (c * d ^ 2 + a * e ^ 2))⁻¹)).congr_deriv ?_)
      (.of_forall fun v => by ring)
  rw [Toolkit.pow_succ_r m u0]
  have y0 := mul_ne_zero m0 hN
  have key : e * (2 * (m + 1) * e * (f + g * t) * (a + c * t ^ 2) +
      (d + e * t) * (g * (a + c * t ^ 2) + (f + g * t) * (2 * c * t))) + (d + e * t) *
        (2 * c * d * f * (m + 1) + -(e * a * g) + 2 * c * (d * g * (m + 1) + -(e * f * (m + 2))) *
        t + -(c * e * g * (2 * m + 5) * t ^ 2)) =
      2 * ((m + 1) * (c * d ^ 2 + a * e ^ 2)) * (f + g * t) := by
    ring
  have hS := Real.sq_sqrt f0.le
  have hR := Real.sq_sqrt q0.le
  have s0 := (Real.sqrt_pos.2 f0).ne'
  have r0 := (Real.sqrt_pos.2 q0).ne'
  have hy : 2 * (m + 1) * (c * d ^ 2 + a * e ^ 2) = 2 * ((m + 1) * (c * d ^ 2 + a * e ^ 2)) := by
    ring
  rw [hy]
  clear hd i hy
  generalize (m + 1) * (c * d ^ 2 + a * e ^ 2) = z at *
  generalize √(f + g * t) = S at *
  generalize √(a + c * t ^ 2) = R at *
  trans PowerExt.real.pow (d + e * t) m * (S * R)⁻¹ * (2 * z)⁻¹ *
    (e * (2 * (m + 1) * e * (f + g * t) * (a + c * t ^ 2) +
      (d + e * t) * (g * (a + c * t ^ 2) + (f + g * t) * (2 * c * t))) + (d + e * t) *
        (2 * c * d * f * (m + 1) + -(e * a * g) + 2 * c * (d * g * (m + 1) + -(e * f * (m + 2))) *
        t + -(c * e * g * (2 * m + 5) * t ^ 2)))
  · ring
  rw [key]
  rw [← hS]
  field_simp

/-- 1.2.1.4 #86: lowering the power of the linear factor. -/
theorem listRule86_fractional_real : listRule86.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    listRule86.conditions
    listRule86.body listRule86.result
      listRule86.integrals
  intro env hcs t hF
  simp [listRule86, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_powDefined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨h1, ⟨h3, h2⟩, h4⟩ := hF
  obtain ⟨hX, -, hN, -, hm⟩ := hcs
  have m0 : m + 1 ≠ 0 := by
    intro h
    rcases hm with hm | hm <;> linarith
  have hn := h4.mono fun x h => mul_ne_zero_iff.1 (section1_2_1_4StatedRecurrence_ne_of (fun h => mul_ne_zero h.1 h.2) h)
  have hF : ∀ᶠ x in 𝓝 t, 0 < f + g * x := hn.mono fun x h => Real.sqrt_pos.1
    (lt_of_le_of_ne (Real.sqrt_nonneg _) h.1.symm)
  have hQ : ∀ᶠ x in 𝓝 t, 0 < a + b * x + c * x ^ 2 := hn.mono fun x h => Real.sqrt_pos.1
    (lt_of_le_of_ne (Real.sqrt_nonneg _) h.2.symm)
  have hu' := h1.mono fun x h => def_succ h
  have hp := hF.and hQ
  refine ⟨⟨hu', ⟨hF.mono fun x h => h.le, hQ.mono fun x h => h.le⟩, hp.mono fun x h =>
    Or.inl ⟨(Real.sqrt_pos.2 h.1).ne', (Real.sqrt_pos.2 h.2).ne'⟩⟩, fun Φ i =>
    ⟨⟨⟨⟨⟨hu', hF.mono fun x h => h.le⟩, hQ.mono fun x h => h.le⟩, Or.inl ⟨⟨m0, hX⟩, hN⟩⟩, Or.inl
      ⟨⟨m0, hX⟩, hN⟩⟩, ?_⟩⟩
  have f0 := hF.self_of_nhds
  have q0 := hQ.self_of_nhds
  have hu := h1.self_of_nhds
  have u0 : d + e * t ≠ 0 := hu.elim (fun h => h.ne') fun h => h.1
  have hd := rec_deriv hu f0 q0 (Toolkit.quad_deriv a b c t)
  refine HasDerivAt.congr_of_eventuallyEq ((((hd.const_mul (e ^ 2)).mul_const
    ((m + 1) * (e * f + -(d * g)) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2))⁻¹).fun_add
    (i.const_mul (2 * (m + 1) * (e * f + -(d * g)) * (c * d ^ 2 + -(b * d * e) + a * e ^
      2))⁻¹)).congr_deriv ?_) (.of_forall fun v => by ring)
  rw [Toolkit.pow_succ_r m u0]
  have y0 := mul_ne_zero (mul_ne_zero m0 hX) hN
  have key : e ^ 2 * (2 * (m + 1) * e * (f + g * t) * (a + b * t + c * t ^ 2) +
      (d + e * t) * (g * (a + b * t + c * t ^ 2) + (f + g * t) * (b + 2 * c * t))) + (d + e * t) *
        (2 * d * (c * e * f + -(c * d * g) + b * e * g) * (m + 1) +
        -(e ^ 2 * (b * f + a * g) * (2 * m + 3)) + 2 * e *
        (c * d * g * (m + 1) + -(e * (c * f + b * g) * (m + 2))) * t +
        -(c * e ^ 2 * g * (2 * m + 5) * t ^ 2)) =
      2 * ((m + 1) * (e * f + -(d * g)) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2)) * (1) := by
    ring
  have hS := Real.sq_sqrt f0.le
  have hR := Real.sq_sqrt q0.le
  have s0 := (Real.sqrt_pos.2 f0).ne'
  have r0 := (Real.sqrt_pos.2 q0).ne'
  have hy : 2 * (m + 1) * (e * f + -(d * g)) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2) = 2 *
    ((m + 1) * (e * f + -(d * g)) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2)) := by ring
  rw [hy]
  clear hd i hy
  generalize (m + 1) * (e * f + -(d * g)) * (c * d ^ 2 + -(b * d * e) + a * e ^ 2) = z at *
  generalize √(f + g * t) = S at *
  generalize √(a + b * t + c * t ^ 2) = R at *
  trans PowerExt.real.pow (d + e * t) m * (S * R)⁻¹ * (2 * z)⁻¹ *
    (e ^ 2 * (2 * (m + 1) * e * (f + g * t) * (a + b * t + c * t ^ 2) +
      (d + e * t) * (g * (a + b * t + c * t ^ 2) + (f + g * t) * (b + 2 * c * t))) + (d + e * t) *
        (2 * d * (c * e * f + -(c * d * g) + b * e * g) * (m + 1) +
        -(e ^ 2 * (b * f + a * g) * (2 * m + 3)) + 2 * e *
        (c * d * g * (m + 1) + -(e * (c * f + b * g) * (m + 2))) * t +
        -(c * e ^ 2 * g * (2 * m + 5) * t ^ 2)))
  · ring
  rw [key]
  field_simp

/-- 1.2.1.4 #87: lowering the power of the linear factor. -/
theorem listRule87_fractional_real : listRule87.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    listRule87.conditions
    listRule87.body listRule87.result
      listRule87.integrals
  intro env hcs t hF
  simp [listRule87, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_powDefined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨h1, ⟨h3, h2⟩, h4⟩ := hF
  obtain ⟨hX, hN, -, hm⟩ := hcs
  have m0 : m + 1 ≠ 0 := by
    intro h
    rcases hm with hm | hm <;> linarith
  have hn := h4.mono fun x h => mul_ne_zero_iff.1 (section1_2_1_4StatedRecurrence_ne_of (fun h => mul_ne_zero h.1 h.2) h)
  have hF : ∀ᶠ x in 𝓝 t, 0 < f + g * x := hn.mono fun x h => Real.sqrt_pos.1
    (lt_of_le_of_ne (Real.sqrt_nonneg _) h.1.symm)
  have hQ : ∀ᶠ x in 𝓝 t, 0 < a + c * x ^ 2 := hn.mono fun x h => Real.sqrt_pos.1
    (lt_of_le_of_ne (Real.sqrt_nonneg _) h.2.symm)
  have hu' := h1.mono fun x h => def_succ h
  have hp := hF.and hQ
  refine ⟨⟨hu', ⟨hF.mono fun x h => h.le, hQ.mono fun x h => h.le⟩, hp.mono fun x h =>
    Or.inl ⟨(Real.sqrt_pos.2 h.1).ne', (Real.sqrt_pos.2 h.2).ne'⟩⟩, fun Φ i =>
    ⟨⟨⟨⟨⟨hu', hF.mono fun x h => h.le⟩, hQ.mono fun x h => h.le⟩, Or.inl ⟨⟨m0, hX⟩, hN⟩⟩, Or.inl
      ⟨⟨m0, hX⟩, hN⟩⟩, ?_⟩⟩
  have f0 := hF.self_of_nhds
  have q0 := hQ.self_of_nhds
  have hu := h1.self_of_nhds
  have u0 : d + e * t ≠ 0 := hu.elim (fun h => h.ne') fun h => h.1
  have hd := rec_deriv hu f0 q0 (Toolkit.hasDerivAt_real_even_quadratic a c t)
  refine HasDerivAt.congr_of_eventuallyEq ((((hd.const_mul (e ^ 2)).mul_const
    ((m + 1) * (e * f + -(d * g)) * (c * d ^ 2 + a * e ^ 2))⁻¹).fun_add
    (i.const_mul (2 * (m + 1) * (e * f + -(d * g)) * (c * d ^ 2 + a * e ^ 2))⁻¹)).congr_deriv ?_)
      (.of_forall fun v => by ring)
  rw [Toolkit.pow_succ_r m u0]
  have y0 := mul_ne_zero (mul_ne_zero m0 hX) hN
  have key : e ^ 2 * (2 * (m + 1) * e * (f + g * t) * (a + c * t ^ 2) +
      (d + e * t) * (g * (a + c * t ^ 2) + (f + g * t) * (2 * c * t))) + (d + e * t) *
        (2 * d * (c * e * f + -(c * d * g)) * (m + 1) + -(a * e ^ 2 * g * (2 * m + 3)) + 2 * e *
        (c * d * g * (m + 1) + -(c * e * f * (m + 2))) * t +
        -(c * e ^ 2 * g * (2 * m + 5) * t ^ 2)) =
      2 * ((m + 1) * (e * f + -(d * g)) * (c * d ^ 2 + a * e ^ 2)) * (1) := by
    ring
  have hS := Real.sq_sqrt f0.le
  have hR := Real.sq_sqrt q0.le
  have s0 := (Real.sqrt_pos.2 f0).ne'
  have r0 := (Real.sqrt_pos.2 q0).ne'
  have hy : 2 * (m + 1) * (e * f + -(d * g)) * (c * d ^ 2 + a * e ^ 2) = 2 *
    ((m + 1) * (e * f + -(d * g)) * (c * d ^ 2 + a * e ^ 2)) := by ring
  rw [hy]
  clear hd i hy
  generalize (m + 1) * (e * f + -(d * g)) * (c * d ^ 2 + a * e ^ 2) = z at *
  generalize √(f + g * t) = S at *
  generalize √(a + c * t ^ 2) = R at *
  trans PowerExt.real.pow (d + e * t) m * (S * R)⁻¹ * (2 * z)⁻¹ *
    (e ^ 2 * (2 * (m + 1) * e * (f + g * t) * (a + c * t ^ 2) +
      (d + e * t) * (g * (a + c * t ^ 2) + (f + g * t) * (2 * c * t))) + (d + e * t) *
        (2 * d * (c * e * f + -(c * d * g)) * (m + 1) + -(a * e ^ 2 * g * (2 * m + 3)) + 2 * e *
        (c * d * g * (m + 1) + -(c * e * f * (m + 2))) * t +
        -(c * e ^ 2 * g * (2 * m + 5) * t ^ 2)))
  · ring
  rw [key]
  field_simp

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule88_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" listRule88.conditions listRule88.body listRule88.result
        listRule88.integrals := by
  refine L.reduction_near (derivative% listRule88) rfl (by decide) fun env hc x hF hN => ?_
  simp only [listRule88, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a,
      env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3, ⟨k1, hi1⟩, Ho1, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow (d + e
      * x) ((k1 : 𝕜) / 2) * (d + e * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := (k1 : 𝕜) / 2 + -1 * 1 + -1) (r := P.pow (d + e
      * x) ((k1 : 𝕜) / 2) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := (k1 : 𝕜) / 2 + -1 * 2) (r := P.pow (d + e
      * x) ((k1 : 𝕜) / 2) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : g ^ 2 - 4 * f * 0 ≠ 0 := by
    rw [show g ^ 2 - 4 * f * 0 = g ^ 2 by ring]
    exact pow_ne_zero _ H5
  have hn2 : f + g * x ≠ 0 := fun h => E.quadratic f g 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn1
          (by linear_combination 1 * h)
  have hn3 : f + g * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + b * x + c * x ^ 2) 2 = I.root (a + b * x + c
        * x ^ 2) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero (H11) ((L.root_ne H9 hn3))
  have hn5 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 3 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn6 : c * (2 * ((k1 : 𝕜) / 2) + 1) ≠ 0 := by
    rw [show c * (2 * ((k1 : 𝕜) / 2) + 1) = c * ((k1 : 𝕜) + 1) by (field_simp)]
    exact mul_ne_zero (H7) (hn5)
  have hn7 := L.of_root_ne H10 H11
  have hn8 : a + b * x + c * x ^ 2 ≠ 0 := fun h => hn7 (by linear_combination h)
  refine ⟨⟨hp3.1, ⟨H9, H10⟩, hn4⟩, ⟨⟨⟨⟨⟨hp1.1, H9⟩, H10⟩, hn6⟩, hn6⟩, fun _ => hn3, fun _ => hn8⟩,
      ?_⟩
  have hx1 : I.root (f + g * x) 2 ≠ 0 := (L.root_ne H9 hn3)
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn9 : 2 * ((k1 : 𝕜) / 2) + 1 ≠ 0 := fun h => hn5 (by linear_combination h)
  have hs1 := L.root_sq _ H9
  have hs2 := L.root_sq _ H10
  generalize P.pow (d + e * x) ((k1 : 𝕜) / 2) = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + b * x + c * x ^ 2) 2 = X3 at *
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x) - c * x ^ 2 + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : (-(g * x) + X2 ^ 2) + g * x = D2 at *
  generalize eD3 : (-(b * x) - c * x ^ 2 + X3 ^ 2) + b * x + c * x ^ 2 = D3 at *
  generalize eD4 : 2 * ((k1 : 𝕜) / 2) + 1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem listRule88_fractional_real : listRule88.HoldsF .real :=
    listRule88_reduction Laws.real .real .real

theorem listRule88_fractional_complex : listRule88.HoldsF .complex :=
    listRule88_reduction Laws.complex .complex .complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule77_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" listRule77.conditions listRule77.body listRule77.result
        listRule77.integrals := by
  refine L.reduction_near (derivative% listRule77) rfl (by decide) fun env hc x hF hN => ?_
  simp only [listRule77, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "f" = f,
      env "g" = g at *
  obtain ⟨H1, H2, ⟨k1, hi1⟩, Ho1, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (d + e
      * x) ((k1 : 𝕜) / 2) * (d + e * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (d + e
      * x) ((k1 : 𝕜) / 2)) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : 0 ^ 2 - 4 * a * c ≠ 0 := by
    rw [show 0 ^ 2 - 4 * a * c = (-4) * a * c by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5)
  have hn2 : a + c * x ^ 2 ≠ 0 := fun h => E.quadratic a 0 c x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn1
          (by linear_combination 1 * h)
  have hn3 : a + c * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 = I.root (a + c * x ^ 2) 2
        * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne H8 hn3)) (H10)
  have hn5 : (k1 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn6 : d * g - e * f ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn7 : ((k1 : 𝕜) / 2 + 1) * (e * f + -1 * d * g) ≠ 0 := by
    rw [show ((k1 : 𝕜) / 2 + 1) * (e * f + -1 * d * g) = (-1 / 2) * ((k1 : 𝕜) + 2) * (d * g - e
        * f) by (field_simp; ring)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hn8 : 2 * ((k1 : 𝕜) / 2 + 1) * (e * f + -1 * d * g) ≠ 0 := by
    rw [show 2 * ((k1 : 𝕜) / 2 + 1) * (e * f + -1 * d * g) = (-1) * ((k1 : 𝕜) + 2) * (d * g - e
        * f) by (field_simp; ring)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hn9 := L.of_root_ne H9 H10
  have hn10 : f + g * x ≠ 0 := fun h => hn9 (by linear_combination h)
  refine ⟨⟨hp1.1, ⟨H9, H8⟩, hn4⟩, ⟨⟨⟨⟨⟨hp1.1, H9⟩, H8⟩, hn7⟩, hn8⟩, fun _ => hn10, fun _ => hn3⟩,
      ?_⟩
  have hx1 : I.root (a + c * x ^ 2) 2 ≠ 0 := (L.root_ne H8 hn3)
  have hn11 : (k1 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + 1 = (1 / 2) * ((k1 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (by norm_num) (hn5)
  have hs1 := L.root_sq _ H8
  have hs2 := L.root_sq _ H9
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

theorem listRule77_fractional_real : listRule77.HoldsF .real :=
    listRule77_reduction Laws.real .real .real

theorem listRule77_fractional_complex : listRule77.HoldsF .complex :=
    listRule77_reduction Laws.complex .complex .complex

theorem listRule80_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" listRule80.conditions listRule80.body listRule80.result
        listRule80.integrals := by
  refine L.reduction (derivative% listRule80) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule80, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a,
      env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3, ⟨k1, hi1⟩, Ho1, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H8, ⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (k1 : 𝕜) / 2 + -1 * 2) (r := P.pow (d + e
      * x) ((k1 : 𝕜) / 2) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := (k1 : 𝕜) / 2 + -1 * 2 + -1) (r := P.pow (d + e
      * x) ((k1 : 𝕜) / 2) * ((d + e * x) ^ 3)⁻¹) 1 (-3) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := (k1 : 𝕜) / 2 + -1 * 3) (r := P.pow (d + e
      * x) ((k1 : 𝕜) / 2) * ((d + e * x) ^ 3)⁻¹) 1 (-3) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : (k1 : 𝕜) - 1 ≠ 0 := fun h0 => Ho1.elim (fun Ho1' => O.combination _ _ _ _ 2 0 3
      (by decide) Ho1' Ho1' (by push_cast; linear_combination (1) * h0)) (fun Ho1' =>
      (by norm_num : (3 : 𝕜) ≠ 0) (by linear_combination h0 - (2) * Ho1'))
  have hn2 : c * g * (2 * ((k1 : 𝕜) / 2) + -1 * 1) ≠ 0 := by
    rw [show c * g * (2 * ((k1 : 𝕜) / 2) + -1 * 1) = ((k1 : 𝕜) - 1) * c * g by (field_simp; ring)]
    exact mul_ne_zero (mul_ne_zero (hn1) (H7)) (H5)
  have hn3 : I.root (f + g
      * x) 2 ≠ 0 := fun h => H11 (by linear_combination I.root (a + b * x + c * x ^ 2) 2 * h)
  have hn4 := L.of_root_ne H9 hn3
  have hn5 : f + g * x ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : I.root (a + b * x + c
      * x ^ 2) 2 ≠ 0 := fun h => H11 (by linear_combination I.root (f + g * x) 2 * h)
  have hn7 := L.of_root_ne H10 hn6
  have hn8 : a + b * x + c * x ^ 2 ≠ 0 := fun h => hn7 (by linear_combination h)
  refine ⟨⟨hp3.1, ⟨H9, H10⟩, H11⟩, ⟨⟨⟨⟨⟨hp1.1, H9⟩, H10⟩, hn2⟩, hn2⟩, fun _ => hn5, fun _ => hn8⟩,
      ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn9 : 2 * ((k1 : 𝕜) / 2) + -1 * 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hs1 := L.root_sq _ H9
  have hs2 := L.root_sq _ H10
  generalize P.pow (d + e * x) ((k1 : 𝕜) / 2) = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + b * x + c * x ^ 2) 2 = X3 at *
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x) - c * x ^ 2 + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : (-(g * x) + X2 ^ 2) + g * x = D2 at *
  generalize eD3 : (-(b * x) - c * x ^ 2 + X3 ^ 2) + b * x + c * x ^ 2 = D3 at *
  generalize eD4 : 2 * ((k1 : 𝕜) / 2) + -1 * 1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem listRule80_fractional_real : listRule80.HoldsF .real := listRule80_reduction Laws.real .real

theorem listRule80_fractional_complex : listRule80.HoldsF .complex :=
    listRule80_reduction Laws.complex .complex

theorem listRule81_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" listRule81.conditions listRule81.body listRule81.result
        listRule81.integrals := by
  refine L.reduction (derivative% listRule81) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule81, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a,
      env "c" = c at *
  obtain ⟨H1, H2, ⟨k1, hi1⟩, Ho1, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (k1 : 𝕜) / 2 + -1 * 2) (r := P.pow (d + e
      * x) ((k1 : 𝕜) / 2) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := (k1 : 𝕜) / 2 + -1 * 2 + -1) (r := P.pow (d + e
      * x) ((k1 : 𝕜) / 2) * ((d + e * x) ^ 3)⁻¹) 1 (-3) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := (k1 : 𝕜) / 2 + -1 * 3) (r := P.pow (d + e
      * x) ((k1 : 𝕜) / 2) * ((d + e * x) ^ 3)⁻¹) 1 (-3) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : (k1 : 𝕜) - 1 ≠ 0 := fun h0 => Ho1.elim (fun Ho1' => O.combination _ _ _ _ 2 0 3
      (by decide) Ho1' Ho1' (by push_cast; linear_combination (1) * h0)) (fun Ho1' =>
      (by norm_num : (3 : 𝕜) ≠ 0) (by linear_combination h0 - (2) * Ho1'))
  have hn2 : c * g * (2 * ((k1 : 𝕜) / 2) + -1 * 1) ≠ 0 := by
    rw [show c * g * (2 * ((k1 : 𝕜) / 2) + -1 * 1) = ((k1 : 𝕜) - 1) * c * g by (field_simp; ring)]
    exact mul_ne_zero (mul_ne_zero (hn1) (H6)) (H4)
  have hn3 : I.root (f + g
      * x) 2 ≠ 0 := fun h => H10 (by linear_combination I.root (a + c * x ^ 2) 2 * h)
  have hn4 := L.of_root_ne H8 hn3
  have hn5 : f + g * x ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : I.root (a + c
      * x ^ 2) 2 ≠ 0 := fun h => H10 (by linear_combination I.root (f + g * x) 2 * h)
  have hn7 := L.of_root_ne H9 hn6
  have hn8 : a + c * x ^ 2 ≠ 0 := fun h => hn7 (by linear_combination h)
  refine ⟨⟨hp3.1, ⟨H8, H9⟩, H10⟩, ⟨⟨⟨⟨⟨hp1.1, H8⟩, H9⟩, hn2⟩, hn2⟩, fun _ => hn5, fun _ => hn8⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn9 : 2 * ((k1 : 𝕜) / 2) + -1 * 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hs1 := L.root_sq _ H8
  have hs2 := L.root_sq _ H9
  generalize P.pow (d + e * x) ((k1 : 𝕜) / 2) = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + c * x ^ 2) 2 = X3 at *
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(c * x ^ 2) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : (-(g * x) + X2 ^ 2) + g * x = D2 at *
  generalize eD3 : (-(c * x ^ 2) + X3 ^ 2) + c * x ^ 2 = D3 at *
  generalize eD4 : 2 * ((k1 : 𝕜) / 2) + -1 * 1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem listRule81_fractional_real : listRule81.HoldsF .real := listRule81_reduction Laws.real .real

theorem listRule81_fractional_complex : listRule81.HoldsF .complex :=
    listRule81_reduction Laws.complex .complex

theorem listRule89_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) (E : RootEdge I) :
    AntiderivRecHoldsF I P "x" listRule89.conditions listRule89.body listRule89.result
        listRule89.integrals := by
  refine L.reduction_near (derivative% listRule89) rfl (by decide) fun env hc x hF hN => ?_
  simp only [listRule89, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a,
      env "c" = c at *
  obtain ⟨H1, H2, ⟨k1, hi1⟩, Ho1, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow (d + e
      * x) ((k1 : 𝕜) / 2) * (d + e * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := (k1 : 𝕜) / 2 + -1 * 1 + -1) (r := P.pow (d + e
      * x) ((k1 : 𝕜) / 2) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := (k1 : 𝕜) / 2 + -1 * 2) (r := P.pow (d + e
      * x) ((k1 : 𝕜) / 2) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : g ^ 2 - 4 * f * 0 ≠ 0 := by
    rw [show g ^ 2 - 4 * f * 0 = g ^ 2 by ring]
    exact pow_ne_zero _ H4
  have hn2 : f + g * x ≠ 0 := fun h => E.quadratic f g 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn1
          (by linear_combination 1 * h)
  have hn3 : f + g * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (f + g * x) 2 * I.root (a + c * x ^ 2) 2 = I.root (a + c * x ^ 2) 2
        * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero (H10) ((L.root_ne H8 hn3))
  have hn5 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 3 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn6 : c * (2 * ((k1 : 𝕜) / 2) + 1) ≠ 0 := by
    rw [show c * (2 * ((k1 : 𝕜) / 2) + 1) = c * ((k1 : 𝕜) + 1) by (field_simp)]
    exact mul_ne_zero (H6) (hn5)
  have hn7 := L.of_root_ne H9 H10
  have hn8 : a + c * x ^ 2 ≠ 0 := fun h => hn7 (by linear_combination h)
  refine ⟨⟨hp3.1, ⟨H8, H9⟩, hn4⟩, ⟨⟨⟨⟨⟨hp1.1, H8⟩, H9⟩, hn6⟩, hn6⟩, fun _ => hn3, fun _ => hn8⟩, ?_⟩
  have hx1 : I.root (f + g * x) 2 ≠ 0 := (L.root_ne H8 hn3)
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn9 : 2 * ((k1 : 𝕜) / 2) + 1 ≠ 0 := fun h => hn5 (by linear_combination h)
  have hs1 := L.root_sq _ H8
  have hs2 := L.root_sq _ H9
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

theorem listRule89_fractional_real : listRule89.HoldsF .real :=
    listRule89_reduction Laws.real .real .real

theorem listRule89_fractional_complex : listRule89.HoldsF .complex :=
    listRule89_reduction Laws.complex .complex .complex

theorem listRule96_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule96.conditions listRule96.body listRule96.result
        listRule96.integrals := by
  refine L.reduction (derivative% listRule96) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule96, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, H2, H3, ⟨k1, rfl⟩, Hg1, H4, -, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain ⟨⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.int_pow (v := a + b * x + c * x ^ 2) (e := (k1 : 𝕜)) (r := (a + b * x + c
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H13)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H10)
      (by ring) (rfl)
  have hz1 : (d + e * x) ^ (2 * k1) = ((d + e
      * x) ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow.ne_zero _ _ H11) 2 0 (by ring)
          (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hb1 : (d + e * x) ^ (2 * k1) = ((d + e * x) ^ k1) ^ 2 := hz1
  have hp3 := L.shift (v := d + e * x) (e := m + 2 * (k1 : 𝕜)) (r := P.pow (d + e * x) m
      * ((d + e * x) ^ k1) ^ 2) 1 (2 * k1) H11 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g
      * x)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz2 : e ^ (2 * k1) = (e ^ k1) ^ 2 := zpow_shift (n := k1) H5 2 0 (by ring)
      (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp5 := L.int_pow (v := e) (e := 2 * (k1 : 𝕜)) (r := (e ^ k1) ^ 2) (2 * k1) (H5)
      (by push_cast; ring) (hz2)
  have hz3 : (d + e * x) ^ (2 * k1 - 1) = ((d + e * x) ^ k1) ^ 2 * (d + e
      * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H11) 2 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb2 : (d + e * x) ^ (2 * k1 - 1) = ((d + e * x) ^ k1) ^ 2 * (d + e * x)⁻¹ := hz3
  have hp6 := L.shift (v := d + e * x) (e := m + 2 * (k1 : 𝕜) + -1) (r := P.pow (d + e * x) m
      * (((d + e * x) ^ k1) ^ 2 * (d + e * x)⁻¹)) 1 (2 * k1 - 1) H11 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := f + g * x) (e := n + 1 + -1) (r := P.pow (f + g * x) n) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.int_pow (v := d + e * x) (e := 2 * (k1 : 𝕜)) (r := ((d + e * x) ^ k1) ^ 2) (2
      * k1) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (hz1)
  have hp9 := L.int_pow (v := d + e * x) (e := 2 * (k1 : 𝕜) + -1 * 1) (r := ((d + e
      * x) ^ k1) ^ 2 * (d + e * x)⁻¹) (2 * k1 - 1) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2]
  refine ⟨⟨⟨H11, H12⟩, ⟨⟨hp5.1, hp1.1⟩, hp2.1, hp8.1⟩, hp2.1, hp9.1⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, hp4.1⟩,
      hp5.1, mul_ne_zero (mul_ne_zero (H7) (pow_ne_zero _ ((zpow_ne_zero k1 H5)))) (H4)⟩, hp5.1,
      mul_ne_zero (mul_ne_zero (H7) (pow_ne_zero _ ((zpow_ne_zero k1 H5)))) (H4)⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H5)
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H11)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize (a + b * x + c * x ^ 2) ^ k1 = X3 at *
  generalize c ^ k1 = X4 at *
  generalize (d + e * x) ^ k1 = X5 at *
  generalize e ^ k1 = X6 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + n + 2 * (k1 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem listRule96_fractional_real : listRule96.HoldsF .real := listRule96_reduction Laws.real

theorem listRule96_fractional_complex : listRule96.HoldsF .complex :=
    listRule96_reduction Laws.complex

theorem listRule97_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule97.conditions listRule97.body listRule97.result
        listRule97.integrals := by
  refine L.reduction (derivative% listRule97) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule97, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, H2, ⟨k1, rfl⟩, Hg1, H3, -, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.int_pow (v := a + c * x ^ 2) (e := (k1 : 𝕜)) (r := (a + c
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H9)
      (by ring) (rfl)
  have hz1 : (d + e * x) ^ (2 * k1) = ((d + e
      * x) ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 2 0 (by ring)
          (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hb1 : (d + e * x) ^ (2 * k1) = ((d + e * x) ^ k1) ^ 2 := hz1
  have hp3 := L.shift (v := d + e * x) (e := m + 2 * (k1 : 𝕜)) (r := P.pow (d + e * x) m
      * ((d + e * x) ^ k1) ^ 2) 1 (2 * k1) H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g
      * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz2 : e ^ (2 * k1) = (e ^ k1) ^ 2 := zpow_shift (n := k1) H4 2 0 (by ring)
      (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp5 := L.int_pow (v := e) (e := 2 * (k1 : 𝕜)) (r := (e ^ k1) ^ 2) (2 * k1) (H4)
      (by push_cast; ring) (hz2)
  have hz3 : (d + e * x) ^ (2 * k1 - 1) = ((d + e * x) ^ k1) ^ 2 * (d + e
      * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 2 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb2 : (d + e * x) ^ (2 * k1 - 1) = ((d + e * x) ^ k1) ^ 2 * (d + e * x)⁻¹ := hz3
  have hp6 := L.shift (v := d + e * x) (e := m + 2 * (k1 : 𝕜) + -1) (r := P.pow (d + e * x) m
      * (((d + e * x) ^ k1) ^ 2 * (d + e * x)⁻¹)) 1 (2 * k1 - 1) H10 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := f + g * x) (e := n + 1 + -1) (r := P.pow (f + g * x) n) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.int_pow (v := d + e * x) (e := 2 * (k1 : 𝕜)) (r := ((d + e * x) ^ k1) ^ 2) (2
      * k1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz1)
  have hp9 := L.int_pow (v := d + e * x) (e := 2 * (k1 : 𝕜) + -1 * 1) (r := ((d + e
      * x) ^ k1) ^ 2 * (d + e * x)⁻¹) (2 * k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2]
  refine ⟨⟨⟨H10, H11⟩, ⟨⟨hp5.1, hp1.1⟩, hp2.1, hp8.1⟩, hp2.1, hp9.1⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, hp4.1⟩,
      hp5.1, mul_ne_zero (mul_ne_zero (H6) (pow_ne_zero _ ((zpow_ne_zero k1 H4)))) (H3)⟩, hp5.1,
      mul_ne_zero (mul_ne_zero (H6) (pow_ne_zero _ ((zpow_ne_zero k1 H4)))) (H3)⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize (a + c * x ^ 2) ^ k1 = X3 at *
  generalize c ^ k1 = X4 at *
  generalize (d + e * x) ^ k1 = X5 at *
  generalize e ^ k1 = X6 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + n + 2 * (k1 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem listRule97_fractional_real : listRule97.HoldsF .real := listRule97_reduction Laws.real

theorem listRule97_fractional_complex : listRule97.HoldsF .complex :=
    listRule97_reduction Laws.complex

end

end OSR.Rubi.S1_2_1_4List

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_2_1_4List.listRule90_complex : OSR.Rubi.S1_2_1_4List.listRule90.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_1_4List.listRule90_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_4List.listRule90, OSR.Rubi.S1_2_1_4List.listRule90_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_4List.listRule90_nondegenerate_complex

theorem OSR.Rubi.S1_2_1_4List.listRule90_real : OSR.Rubi.S1_2_1_4List.listRule90.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_1_4List.listRule90_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_4List.listRule90, OSR.Rubi.S1_2_1_4List.listRule90_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_4List.listRule90_nondegenerate_real

theorem OSR.Rubi.S1_2_1_4List.listRule91_complex : OSR.Rubi.S1_2_1_4List.listRule91.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_1_4List.listRule91_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_4List.listRule91, OSR.Rubi.S1_2_1_4List.listRule91_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_4List.listRule91_nondegenerate_complex

theorem OSR.Rubi.S1_2_1_4List.listRule91_real : OSR.Rubi.S1_2_1_4List.listRule91.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_1_4List.listRule91_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_4List.listRule91, OSR.Rubi.S1_2_1_4List.listRule91_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_4List.listRule91_nondegenerate_real

theorem OSR.Rubi.S1_2_1_4List.listRule98_fractional_complex : OSR.Rubi.S1_2_1_4List.listRule98.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_1_4List.listRule98_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_4List.listRule98, OSR.Rubi.S1_2_1_4List.listRule98_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_4List.listRule98_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_1_4List.listRule98_fractional_real : OSR.Rubi.S1_2_1_4List.listRule98.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_1_4List.listRule98_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_4List.listRule98, OSR.Rubi.S1_2_1_4List.listRule98_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_4List.listRule98_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_1_4List.listRule99_fractional_complex : OSR.Rubi.S1_2_1_4List.listRule99.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_1_4List.listRule99_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_4List.listRule99, OSR.Rubi.S1_2_1_4List.listRule99_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_4List.listRule99_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_1_4List.listRule99_fractional_real : OSR.Rubi.S1_2_1_4List.listRule99.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_1_4List.listRule99_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_4List.listRule99, OSR.Rubi.S1_2_1_4List.listRule99_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_4List.listRule99_nondegenerate_fractional_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_1_4List

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule78_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule78.conditions listRule78.body listRule78.result listRule78.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule78, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, ⟨H9, H10⟩, H11⟩ := hF
  replace H8 := H8.resolve_left (Laws.not_int 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H8 (by push_cast; ring)
  have hp1 := L.half_pow (v := d + e * x) (e := 3 * 2⁻¹) (r := I.root (d + e * x) 2 * (d + e
      * x)) 1 H8
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn1 : I.root (a + b * x + c
      * x ^ 2) 2 ≠ 0 := fun h => H11 (by linear_combination I.root (f + g * x) 2 * h)
  have hn2 := L.of_root_ne H10 hn1
  have hn3 : -a - b * x - c * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn4 : I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := fun h => hn3 (by
    linear_combination -I.root (a + b * x + c * x ^ 2) 2 * h + 1 * L.root_sq _ H10)
  refine ⟨⟨⟨⟨hr1, H9⟩, H10, hn4⟩, hr1, ⟨H9, H10⟩, H11⟩, ⟨H5, H5⟩, ?_⟩
  have hx1 : I.root (d + e * x) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H8))
  have hn6 : I.root (f + g
      * x) 2 ≠ 0 := fun h => H11 (by linear_combination I.root (a + b * x + c * x ^ 2) 2 * h)
  have hn7 := L.of_root_ne H9 hn6
  have hn8 : -f - g * x ≠ 0 := fun h => hn7 (by linear_combination -h)
  have hn9 : I.root (f + g * x) 2 ≠ 0 := fun h => hn8 (by
    linear_combination -I.root (f + g * x) 2 * h + 1 * L.root_sq _ H9)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H9
  generalize I.root (d + e * x) 2 = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + b * x + c * x ^ 2) 2 = X3 at *
  obtain rfl : d = -(e * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs2
  field_simp
  ring

theorem listRule78_fractional_real : listRule78.HoldsF .real := listRule78_linear Laws.real

theorem listRule78_fractional_complex : listRule78.HoldsF .complex := listRule78_linear Laws.complex

theorem listRule79_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule79.conditions listRule79.body listRule79.result listRule79.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule79, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  replace H7 := H7.resolve_left (Laws.not_int 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H7 (by push_cast; ring)
  have hp1 := L.half_pow (v := d + e * x) (e := 3 * 2⁻¹) (r := I.root (d + e * x) 2 * (d + e
      * x)) 1 H7
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn1 : I.root (a + c
      * x ^ 2) 2 ≠ 0 := fun h => H10 (by linear_combination I.root (f + g * x) 2 * h)
  have hn2 := L.of_root_ne H9 hn1
  have hn3 : -a - c * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn4 : I.root (a + c * x ^ 2) 2 ≠ 0 := fun h => hn3 (by
    linear_combination -I.root (a + c * x ^ 2) 2 * h + 1 * L.root_sq _ H9)
  refine ⟨⟨⟨⟨hr1, H8⟩, H9, hn4⟩, hr1, ⟨H8, H9⟩, H10⟩, ⟨H4, H4⟩, ?_⟩
  have hx1 : I.root (d + e * x) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H7))
  have hn6 : I.root (f + g
      * x) 2 ≠ 0 := fun h => H10 (by linear_combination I.root (a + c * x ^ 2) 2 * h)
  have hn7 := L.of_root_ne H8 hn6
  have hn8 : -f - g * x ≠ 0 := fun h => hn7 (by linear_combination -h)
  have hn9 : I.root (f + g * x) 2 ≠ 0 := fun h => hn8 (by
    linear_combination -I.root (f + g * x) 2 * h + 1 * L.root_sq _ H8)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H8
  generalize I.root (d + e * x) 2 = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + c * x ^ 2) 2 = X3 at *
  obtain rfl : d = -(e * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs2
  field_simp
  ring

theorem listRule79_fractional_real : listRule79.HoldsF .real := listRule79_linear Laws.real

theorem listRule79_fractional_complex : listRule79.HoldsF .complex := listRule79_linear Laws.complex

end

end OSR.Rubi.S1_2_1_4List
