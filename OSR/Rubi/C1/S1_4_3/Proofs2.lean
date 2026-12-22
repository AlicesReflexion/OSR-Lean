module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_4_3.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.MiscellaneousAlgebraic
public import OSR.Toolkit.Statements
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.4.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_4_3

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_3_3_r23 with non-degeneracy conditions (numerically checked) -/
def rule30_nondegenerate : CRule where
  id := "integration.rubi_1_3_3_r23_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:23"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.int 2))) (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)))) (.int 2)) (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.var "a") (.int (-1))))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .add (.app2 .mul (.var "a") (.var "x")) (.app2 .mul (.var "b") (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.var "a")) (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 19393
  description := "RUBI 1.3.3 #23"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:23" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#23"

end

section
open OSR OSR.Calculus OSR.FinalSubst OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rule30_nondegenerate_real : rule30_nondegenerate.Holds .real := by
  apply chain rule30_nondegenerate.body (rule30_nondegenerate.integrals[0]!).2 (rule30_nondegenerate.substs[0]!).2
    (coefficient rule30_nondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  have i3 : intValue? (3:ℝ) = some (3) := (intValue?_eq _ _).mpr (by norm_num)
  have g0 := hc _ (show rule30_nondegenerate.conditions[0]! ∈ rule30_nondegenerate.conditions by simp [rule30_nondegenerate])
  rnorm [rule30_nondegenerate,Cond.Holds,Defined,eval,Interp.real,im,i2,i3] at g0
  have g1 := hc _ (show rule30_nondegenerate.conditions[1]! ∈ rule30_nondegenerate.conditions by simp [rule30_nondegenerate])
  rnorm [rule30_nondegenerate,Cond.Holds,Defined,eval,Interp.real,im,i2,i3] at g1
  have g2 := hc _ (show rule30_nondegenerate.conditions[2]! ∈ rule30_nondegenerate.conditions by simp [rule30_nondegenerate])
  rnorm [rule30_nondegenerate,Cond.Holds,Defined,eval,Interp.real,im,i2,i3] at g2
  have hPoint := hF.self_of_nhds
  rnorm [rule30_nondegenerate,coefficient,Defined,eval,Interp.real,im,i2,i3] at hPoint hF ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let d := env "d"
  let M := c+d*t^2
  let S := Real.sqrt M
  let U := a*t+b*S
  let Q := a*t^2+b*t*S
  let H (u : ℝ) := 1+u^2*a⁻¹
  change a^2+ -(b^2*d)=0 at g0
  change b^2*c+a=0 at g1
  change a≠0 at g2
  have bn : b ≠ 0 := by intro hz; simp [hz,g2] at g1
  have sn : S ≠ 0 := hPoint.2.2.2
  have tn : t ≠ 0 := hPoint.2.2.1
  have sqS : S^2=M := Real.sq_sqrt hPoint.1.1
  have un : U ≠ 0 := by
    have idU : U*(a*t-b*S) = a := by
      dsimp only [U]
      change S^2 = c+d*t^2 at sqS
      clear * - g0 g1 sqS
      grobner
    intro hz
    simp [hz] at idU
    exact g2 idU.symm
  have factor : t*U = Q := by dsimp only [U,Q]; ring
  have qp : 0<Q := lt_of_le_of_ne hPoint.1.2 (by rw [← factor]; exact Ne.symm (mul_ne_zero tn un))
  have idH : H U = 2*Q := by
    dsimp only [H,U,Q]
    field_simp [g2]
    change S ^ 2 = c+d*t^2 at sqS
    clear * - g0 g1 sqS
    grobner
  have posH : 0<H U := by rw [idH]; positivity
  have nearH : ∀ᶠ u in 𝓝 U, 0<H u :=
    (show Continuous H by dsimp [H]; fun_prop).continuousAt.eventually (lt_mem_nhds posH)
  have mp : 0<M := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm sn))
  have derivative : HasDerivAt (fun x : ℝ => c+d*x^2) (d*(2*t)) t := by
    simpa using (((hasDerivAt_pow 2 t).const_mul d).const_add c)
  have du := ((hasDerivAt_id' t).const_mul a).add ((derivative.sqrt mp.ne').const_mul b)
  have slope : a+b*(d*(2*t)/(2*S)) = a*U/(b*S) := by
    dsimp only [U]
    field_simp [bn,sn]
    clear * - g0
    grobner
  have hs : Real.sqrt (H U)=Real.sqrt 2 * Real.sqrt Q := by
    rw [idH,Real.sqrt_mul (by norm_num : 0≤(2:ℝ))]
  refine ⟨g2,hF.1.1,⟨⟨g2,nearH.mono fun _ hu => hu.le⟩,
    nearH.mono fun _ hu => (Real.sqrt_pos.mpr hu).ne'⟩, _, du, ?_⟩
  simp only [mul_one]
  change Real.sqrt Q*(S⁻¹*t⁻¹) = Real.sqrt 2*b*a⁻¹*(Real.sqrt (H U))⁻¹*(a+b*(d*(2*t)/(2*S)))
  rw [slope,hs]
  have sqQ := Real.sq_sqrt qp.le
  field_simp [g2,bn,sn,tn,(Real.sqrt_pos.mpr qp).ne',show Real.sqrt 2≠0 by positivity]
  clear * - sqQ factor
  grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_3_3_r27 with non-degeneracy conditions (numerically checked) -/
def rule34_nondegenerate : CRule where
  id := "integration.rubi_1_3_3_r27_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.int 3) (.var "c")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 3) (.var "c")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "d")) (.var "x"))) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.pow (.var "d") (.int 3)))) (.int 0),
    .ne (.app2 .mul (.int 3) (.var "c")) (.int 0)]
  priority := 12176
  description := "RUBI 1.3.3 #27"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:27" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#27"

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology

set_option maxHeartbeats 3000000 in
/-- RUBI rule34_nondegenerate: explicit term by the symbolic derivative. -/
theorem rule34_nondegenerate_complex : rule34_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule34_nondegenerate.conditions rule34_nondegenerate.body rule34_nondegenerate.result rule34_nondegenerate.integrals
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
  refine antiderivRec_lin2 Calc.complex _ ((rule34_nondegenerate.integrals[0]!).2) ((rule34_nondegenerate.integrals[1]!).2) (.app2 .mul (.int 2) (.pow (.app2 .mul (.int 3) (.var "c")) (.int (-1)))) (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 3) (.var "c")) (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule34_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.pow (.var "d") (.int 3)))) (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule34_nondegenerate])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc0
  have hc1 := hcs (.ne (.app2 .mul (.int 3) (.var "c")) (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule34_nondegenerate])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc1
  have hsl0 : eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) ∈ Complex.slitPlane := by
    refine Toolkit.slitPlane_of_eventually_defined (u := fun v => eval Interp.complex (Function.update env "x" v) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3))))) (hasStrictDerivAt_eval Calc.complex "x" env t (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (by first | (simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule34_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast]; done) | (simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule34_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] <;> simp_all))) ?_ ?_
    · filter_upwards [hF] with v hv
      simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule34_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hv ⊢
      tauto
    · intro hz hd
      simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule34_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hz hd
      first | grind | ((try ring_nf at *); grind) | (simp_all; done) | (simp_all; grind)
  have hnz0 := Complex.slitPlane_ne_zero hsl0
  have hsq0 := fsq (eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))))
  have hsn0 : FnC.sqrt (eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3))))) ≠ 0 := (fsqz _).not.mpr hnz0
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule34_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hsl0 hnz0
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, rule34_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hsq0 hsn0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule34_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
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
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule34_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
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
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule34_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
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
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule34_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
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
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule34_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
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
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule34_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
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
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule34_nondegenerate, eval, d, hm1, hm2, h2, hm11, hn1, hn3, hn21, hn31, hn32, hn10, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (field_simp
       first | grind | (try ring_nf at *); grind)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_3_3_r28 with non-degeneracy conditions (numerically checked) -/
def rule35_nondegenerate : CRule where
  id := "integration.rubi_1_3_3_r28_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-6)) (.var "a")) (.pow (.var "d") (.int 3))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 28)) (.var "a")) (.pow (.var "d") (.int 3))))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 28)) (.var "a")) (.pow (.var "d") (.int 3))))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 22)) (.var "a")) (.pow (.var "d") (.int 3))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.pow (.var "d") (.int 4))) (.var "x"))) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 6))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 20)) (.var "a")) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 8)) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 6)))) (.int 0),
    .ne (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 28)) (.var "a")) (.pow (.var "d") (.int 3))))) (.int 0)]
  priority := 12154
  description := "RUBI 1.3.3 #28"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:28" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#28"

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology

set_option maxHeartbeats 3000000 in
/-- RUBI rubi537r17Nondeg: explicit term by the symbolic derivative. -/
theorem rule35_nondegenerate_complex : rule35_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule35_nondegenerate.conditions rule35_nondegenerate.body rule35_nondegenerate.result rule35_nondegenerate.integrals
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
  refine antiderivRec_lin2 Calc.complex _ ((rule35_nondegenerate.integrals[0]!).2) ((rule35_nondegenerate.integrals[1]!).2) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-6)) (.var "a")) (.pow (.var "d") (.int 3))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 28)) (.var "a")) (.pow (.var "d") (.int 3))))) (.int (-1)))) (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 28)) (.var "a")) (.pow (.var "d") (.int 3))))) (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule35_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.eq (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 6))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 20)) (.var "a")) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 8)) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 6)))) (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule35_nondegenerate])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc0
  have hc1 := hcs (.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 28)) (.var "a")) (.pow (.var "d") (.int 3))))) (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule35_nondegenerate])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc1
  have hsl0 : eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) ∈ Complex.slitPlane := by
    refine Toolkit.slitPlane_of_eventually_defined (u := fun v => eval Interp.complex (Function.update env "x" v) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3))))) (hasStrictDerivAt_eval Calc.complex "x" env t (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (by first | (simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule35_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast]; done) | (simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule35_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] <;> simp_all))) ?_ ?_
    · filter_upwards [hF] with v hv
      simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule35_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hv ⊢
      tauto
    · intro hz hd
      simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule35_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hz hd
      first | grind | ((try ring_nf at *); grind) | (simp_all; done) | (simp_all; grind)
  have hnz0 := Complex.slitPlane_ne_zero hsl0
  have hsq0 := fsq (eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))))
  have hsn0 : FnC.sqrt (eval Interp.complex (Function.update env "x" t) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3))))) ≠ 0 := (fsqz _).not.mpr hnz0
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule35_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hsl0 hnz0
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, rule35_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, Interp.toInt?_cast] at hsq0 hsn0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule35_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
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
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule35_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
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
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule35_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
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
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule35_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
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
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule35_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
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
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule35_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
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
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule35_nondegenerate, eval, d, hm1, hm2, h2, hm11, hn1, hn3, hn21, hn31, hn32, hn10, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, Interp.toInt?_cast]
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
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
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_3_3_r36 with non-degeneracy conditions (numerically checked) -/
def rule49_nondegenerate : CRule where
  id := "integration.rubi_1_3_3_r36_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.pow (.var "d") (.int 3)) (.int (-1)))) (.var "I2"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "d") (.int 3))))) (.pow (.pow (.var "d") (.int 3)) (.int (-1)))) (.var "I3")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))),
    ("I3", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "d") (.int 3)))) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 11912
  description := "RUBI 1.3.3 #36"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:36" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#36"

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

theorem rule31_real : rule31.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule31.conditions rule31.body rule31.result rule31.integrals
  intro env hc t hF
  have i0 : intValue? (0 : ℝ) = some 0 := (intValue?_eq _ _).2 (by norm_num)
  have i1 : intValue? (1 : ℝ) = some 1 := (intValue?_eq _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have i3 : intValue? (3 : ℝ) = some 3 := (intValue?_eq _ _).2 (by norm_num)
  have i4 : intValue? (4 : ℝ) = some 4 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have im2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have hd : ∀ w : ℝ, env "e" * w * (env "a" * w + env "b" * √(env "c" + env "d" * w ^ 2)) =
      env "a" * env "e" * w ^ 2 + env "b" * env "e" * w * √(env "c" + env "d" * w ^ 2) := fun w => by ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule31, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule31, Defined, eval, Interp.real, i0, i1, i2, i3, i4, im1, im2] at hw ⊢
    first | (simp only [hd] at hw; tauto) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule31, Defined, eval, recEnv]
  · simp only [rule31, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    simp [rule31, eval, recEnv, Interp.real, i0, i1, i2, i3, i4, im1, im2] at hΦ ⊢
    first | (simp only [hd]; exact hΦ) | (rw [hd]; exact hΦ) | (trace_state; sorry)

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

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- RUBI rule34_nondegenerate: explicit term by the symbolic derivative. -/
theorem rule34_nondegenerate_real : rule34_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule34_nondegenerate.conditions rule34_nondegenerate.body rule34_nondegenerate.result rule34_nondegenerate.integrals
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
  refine antiderivRec_lin2 Calc.real _ ((rule34_nondegenerate.integrals[0]!).2) ((rule34_nondegenerate.integrals[1]!).2) (.app2 .mul (.int 2) (.pow (.app2 .mul (.int 3) (.var "c")) (.int (-1)))) (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 3) (.var "c")) (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [droot, Real.sqrt_eq_zero', rule34_nondegenerate, Defined, eval, hm1] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.pow (.var "d") (.int 3)))) (.int 0)) (by simp [rule34_nondegenerate])
  simp [Cond.Holds, Defined, eval, hn3] at hc0
  have hc1 := hcs (.ne (.app2 .mul (.int 3) (.var "c")) (.int 0)) (by simp [rule34_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc1]
  · simp [Defined, eval, hm1, hc1]
  · simp [Calc.real, droot, Real.sqrt_eq_zero', rule34_nondegenerate, eval, Ok, Expr.varList, hm1, h2]
    simp_all
  · simp [droot, Real.sqrt_eq_zero', rule34_nondegenerate, Defined, eval, hm1]
    simp_all
  · simp [Calc.real, droot, Real.sqrt_eq_zero', rule34_nondegenerate, eval, Ok, Expr.varList, hm1, h2]
    simp_all
  · simp [droot, Real.sqrt_eq_zero', rule34_nondegenerate, Defined, eval, hm1]
    simp_all
  · simp [droot, rule34_nondegenerate, eval, hm1, hn3]
    field_simp
    grind

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- RUBI rule35_nondegenerate: explicit term by the symbolic derivative. -/
theorem rule35_nondegenerate_real : rule35_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule35_nondegenerate.conditions rule35_nondegenerate.body rule35_nondegenerate.result rule35_nondegenerate.integrals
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
  have hn4 : Interp.real.toInt? (4 : ℝ) = some 4 := by simpa using Interp.toInt?_cast Interp.real 4
  have hn5 : Interp.real.toInt? (5 : ℝ) = some 5 := by simpa using Interp.toInt?_cast Interp.real 5
  have hn6 : Interp.real.toInt? (6 : ℝ) = some 6 := by simpa using Interp.toInt?_cast Interp.real 6
  have hn7 : Interp.real.toInt? (7 : ℝ) = some 7 := by simpa using Interp.toInt?_cast Interp.real 7
  have hn8 : Interp.real.toInt? (8 : ℝ) = some 8 := by simpa using Interp.toInt?_cast Interp.real 8
  have hmm3 : Interp.real.toInt? (-3 : ℝ) = some (-3) := by simpa using Interp.toInt?_cast Interp.real (-3)
  have hmm4 : Interp.real.toInt? (-4 : ℝ) = some (-4) := by simpa using Interp.toInt?_cast Interp.real (-4)
  have hmm5 : Interp.real.toInt? (-5 : ℝ) = some (-5) := by simpa using Interp.toInt?_cast Interp.real (-5)
  have hmm6 : Interp.real.toInt? (-6 : ℝ) = some (-6) := by simpa using Interp.toInt?_cast Interp.real (-6)
  have dln : ∀ z : ℝ, Interp.real.lnDefined z ↔ 0 < z := fun _ => Iff.rfl
  have dtan : ∀ z : ℝ, Interp.real.tanDefined z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dasin : ∀ z : ℝ, Interp.real.fnDefined .arcsin z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have dacos : ∀ z : ℝ, Interp.real.fnDefined .arccos z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have droot : ∀ z n : ℝ, Interp.real.root z n = Real.sqrt z := fun _ _ => rfl
  refine antiderivRec_lin2 Calc.real _ ((rule35_nondegenerate.integrals[0]!).2) ((rule35_nondegenerate.integrals[1]!).2) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-6)) (.var "a")) (.pow (.var "d") (.int 3))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 28)) (.var "a")) (.pow (.var "d") (.int 3))))) (.int (-1)))) (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 28)) (.var "a")) (.pow (.var "d") (.int 3))))) (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [droot, Real.sqrt_eq_zero', rule35_nondegenerate, Defined, eval, hm1, hn3] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.eq (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 6))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 20)) (.var "a")) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 8)) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 6)))) (.int 0)) (by simp [rule35_nondegenerate])
  simp [Cond.Holds, Defined, eval, h2, hn3] at hc0
  have hc1 := hcs (.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 28)) (.var "a")) (.pow (.var "d") (.int 3))))) (.int 0)) (by simp [rule35_nondegenerate])
  simp [Cond.Holds, Defined, eval, hn3] at hc1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hn3, hc1]
  · simp [Defined, eval, hm1, hn3, hc1]
  · simp [Calc.real, droot, Real.sqrt_eq_zero', rule35_nondegenerate, eval, Ok, Expr.varList, hm1, h2, hn3]
    assumption
  · simp [droot, Real.sqrt_eq_zero', rule35_nondegenerate, Defined, eval, hm1, hn3]
    simp_all
  · simp [Calc.real, droot, Real.sqrt_eq_zero', rule35_nondegenerate, eval, Ok, Expr.varList, hm1, h2, hn3, hn4, hc1]
    simp_all
  · simp [droot, Real.sqrt_eq_zero', rule35_nondegenerate, Defined, eval, hm1, hn3, hn4, hc1]
    simp_all
  · simp [droot, rule35_nondegenerate, eval, hm1, hn3, hn4]
    try casesm* _ ∧ _
    field_simp
    grind

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule49_nondegenerate_real : rule49_nondegenerate.Holds .real := by
  change AntiderivRecHolds Interp.real "x" _ _ _ _
  intro env hc t hF
  have h2 : intValue? (2 : ℝ) = some 2 := by simpa using intValue?_intCast (α := ℝ) 2
  have h3 : intValue? (3 : ℝ) = some 3 := by simpa using intValue?_intCast (α := ℝ) 3
  have hm : intValue? (-1 : ℝ) = some (-1) := by simpa using intValue?_intCast (α := ℝ) (-1)
  have hh := hc
  simp [rule49_nondegenerate, Cond.Holds, Defined, eval, Interp.real, h3] at hh
  obtain ⟨hn, hd⟩ := hh
  simp [rule49_nondegenerate, Defined, eval, Interp.real, hm, h2, h3] at hF
  have hpos := Toolkit.cubic_radicand_pos (c := env "c") (d := env "d") (by simpa [sub_eq_add_neg] using hn)
    hF.1
  have hposN : ∀ᶠ w in 𝓝 t, 0 < env "a" + env "b" * w^3 :=
    (isOpen_lt continuous_const (continuous_const.add (continuous_const.mul (continuous_id.pow 3)))).mem_nhds hpos
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule49_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> filter_upwards [hF.2, hposN] with w hw hp <;>
      simp [Defined, eval, Interp.real, hm, h2, h3, hw, hp.le, Real.sqrt_ne_zero'.mpr hp]
  · exact Eventually.of_forall fun w => by
      simp [rule49_nondegenerate, Defined, eval, Interp.real, recEnv, h3, hm, hd]
  · simp only [rule49_nondegenerate, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2', h3'⟩ := hΦ
    simp [rule49_nondegenerate, eval, Interp.real, recEnv, h2, h3, hm] at h1 h2' h3' ⊢
    apply (((h1.const_mul _).add (h2'.const_mul _)).add (h3'.const_mul _)).congr_deriv
    have hL := hF.2.self_of_nhds
    have hS := Real.sq_sqrt hpos.le
    field_simp [hd, hL, Real.sqrt_ne_zero'.mpr hpos]
    linear_combination (norm := ring1) -(env "d"^3) * hS

end

section
open Calculus

/-- RUBI 1.4.3, Toolkit.Statements.Helpers.integrationRecovered_source rule 29 (OSR legacy ID). -/
def rule29_source : CRule := { rule29 with
  id := "integration.source_1_4_3_r29"
  legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:29"
  priority := 102595
  description := "RUBI 1.4.3, source rule 29 (OSR legacy ID)"
  provenance := Toolkit.Statements.Helpers.integrationRecovered_source "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:29"
    "1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m#29" "61e9c18ea248061cd83c67882f7c91a73cef912d",
  conditions := OSR.Rubi.S1_4_3.rule29.conditions ++
    [.ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0)] }

/-- RUBI 1.4.3, Toolkit.Statements.Helpers.integrationRecovered_source rule 31 (OSR legacy ID). -/
def rule31_source : CRule := { rule31 with
  id := "integration.source_1_4_3_r31"
  legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:31"
  priority := 102597
  description := "RUBI 1.4.3, source rule 31 (OSR legacy ID)"
  provenance := Toolkit.Statements.Helpers.integrationRecovered_source "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:31"
    "1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m#31" "61e9c18ea248061cd83c67882f7c91a73cef912d" }

theorem rule31_source_real : rule31_source.Holds .real :=
  rule31_real

end

end OSR.Rubi.S1_4_3

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_4_3.rule30_real : OSR.Rubi.S1_4_3.rule30.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_4_3.rule30_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_4_3.rule30, OSR.Rubi.S1_4_3.rule30_nondegenerate]) (by simp)
    OSR.Rubi.S1_4_3.rule30_nondegenerate_real

theorem OSR.Rubi.S1_4_3.rule34_complex : OSR.Rubi.S1_4_3.rule34.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_4_3.rule34_nondegenerate) rfl [(.ne (.app2 .mul (.int 3) (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S1_4_3.rule34, OSR.Rubi.S1_4_3.rule34_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.pow (.var "d") (.int 3)))) (.int 0)) (by simp [OSR.Rubi.S1_4_3.rule34])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_4_3.rule34])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_4_3.rule34_nondegenerate_complex

theorem OSR.Rubi.S1_4_3.rule34_real : OSR.Rubi.S1_4_3.rule34.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_4_3.rule34_nondegenerate) rfl [(.ne (.app2 .mul (.int 3) (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S1_4_3.rule34, OSR.Rubi.S1_4_3.rule34_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.pow (.var "d") (.int 3)))) (.int 0)) (by simp [OSR.Rubi.S1_4_3.rule34])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_4_3.rule34])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_4_3.rule34_nondegenerate_real

theorem OSR.Rubi.S1_4_3.rule49_real : OSR.Rubi.S1_4_3.rule49.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_4_3.rule49_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_4_3.rule49, OSR.Rubi.S1_4_3.rule49_nondegenerate]) (by simp)
    OSR.Rubi.S1_4_3.rule49_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_4_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule39_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule39.conditions rule39.body rule39.result rule39.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule39, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨H1, -, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hn1 : I.root (a + b * x ^ 3) 2 ≠ 0 := fun h => H9 (by linear_combination (c + d * x) * h)
  refine ⟨⟨⟨H8, hn1⟩, H8, H9⟩, ⟨mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5),
      mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5)⟩, ?_⟩
  have hn3 : c + d * x ≠ 0 := fun h => H9 (by linear_combination I.root (a + b * x ^ 3) 2 * h)
  have hn4 : c + d * x ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.root (a + b * x ^ 3) 2 = X1 at *
  generalize eD1 : c + d * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rule39_fractional_real : rule39.HoldsF .real := rule39_linear Laws.real

theorem rule39_fractional_complex : rule39.HoldsF .complex := rule39_linear Laws.complex

theorem rule51_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule51.conditions rule51.body rule51.result rule51.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule51, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨hq1, H1, H2, H3, H4⟩ := hc
  have hn1 : -d ^ 3 ≠ 0 := by
    rw [show -d ^ 3 = (-1) * d ^ 3 by ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ H2)
  obtain rfl : a = (-1) * 2 * b * c ^ 3 / -d ^ 3 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H5, H6⟩ := hF
  replace H5 := H5.resolve_left (Laws.not_int 1 3 (by decide) (by norm_num))
  refine ⟨⟨⟨Or.inr H5, (L.pow_ne H5)⟩, Or.inr H5, H6⟩, ⟨mul_ne_zero (by norm_num) (H1),
      mul_ne_zero (by norm_num) (H1)⟩, ?_⟩
  have hx1 : P.pow ((-1) * 2 * b * c ^ 3 / -d ^ 3 + b * x ^ 3) (1 * 3⁻¹) ≠ 0 := (L.pow_ne H5)
  have hn2 : c + d * x ≠ 0 := fun h => H6 (by linear_combination P.pow ((-1) * 2 * b * c ^ 3 / -d ^ 3 + b * x ^ 3) (1 * 3⁻¹) * h)
  have hn3 : c + d * x ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow ((-1) * 2 * b * c ^ 3 / -d ^ 3 + b * x ^ 3) (1 * 3⁻¹) = X1 at *
  generalize eD1 : c + d * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rule51_fractional_real : rule51.HoldsF .real := rule51_linear Laws.real

theorem rule51_fractional_complex : rule51.HoldsF .complex := rule51_linear Laws.complex

theorem rule53_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule53.conditions rule53.body rule53.result rule53.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule53, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  replace H5 := H5.resolve_left (Laws.not_int 1 3 (by decide) (by norm_num))
  refine ⟨⟨⟨Or.inr H5, (L.pow_ne H5)⟩, Or.inr H5, H6⟩, ⟨H2, H2⟩, ?_⟩
  have hx1 : P.pow (a + b * x ^ 3) (1 * 3⁻¹) ≠ 0 := (L.pow_ne H5)
  have hn1 : c + d * x ≠ 0 := fun h => H6 (by linear_combination P.pow (a + b * x ^ 3) (1 * 3⁻¹)
      * h)
  have hn2 : c + d * x ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (a + b * x ^ 3) (1 * 3⁻¹) = X1 at *
  generalize eD1 : c + d * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rule53_fractional_real : rule53.HoldsF .real := rule53_linear Laws.real

theorem rule53_fractional_complex : rule53.HoldsF .complex := rule53_linear Laws.complex

/-- RUBI 1.4.3 #83, with b a^(-1) > 0. -/
def rule36_nondegenerate : CRule where
  id := "integration.rubi_1_4_3_r83_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:83"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.var "x"))) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.ne (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 6))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 20)) (.var "a")) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 8)) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 6)))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .gt (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 0)]
  priority := 203264
  description := "RUBI 1.4.3 #83"
  provenance := migratedList "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:83" "1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m#83"

theorem rule36_nondegenerate_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule36_nondegenerate.conditions rule36_nondegenerate.body rule36_nondegenerate.result rule36_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule36_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5, H6, Hg1⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hq_1 : a * P.pow (b * a⁻¹) 3⁻¹ ^ 3 = b := by
    rw [L.pow_root (p := 3⁻¹) (L.pow_of_pos Hg1) 3 (by norm_num)]; field_simp
  have hn1 : I.root (a + b * x ^ 3) 2 ≠ 0 := fun h => H8 (by linear_combination (c + d * x) * h)
  have hn2 := L.of_root_ne H7 hn1
  have hn3 : -a - b * x ^ 3 ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn4 : I.root (a + b * x ^ 3) 2 ≠ 0 := fun h => hn3 (by
    linear_combination -I.root (a + b * x ^ 3) 2 * h + 1 * L.root_sq _ H7)
  have hn6 : P.pow (b * a⁻¹) 3⁻¹ ^ 2 * c ^ 2 - 2 * P.pow (b * a⁻¹) 3⁻¹ * c * d - 2
      * d ^ 2 ≠ 0 := fun h => H1 (by
    linear_combination ((b * x ^ 3 - I.root (a + b * x ^ 3) 2 ^ 2) ^ 2 * (P.pow (b * a⁻¹) 3⁻¹ ^ 4
        * c ^ 4 + 2 * P.pow (b * a⁻¹) 3⁻¹ ^ 3 * c ^ 3 * d + 6 * P.pow (b * a⁻¹) 3⁻¹ ^ 2 * c ^ 2
        * d ^ 2 - 4 * P.pow (b * a⁻¹) 3⁻¹ * c * d ^ 3 + 4 * d ^ 4)) * h + -(c ^ 3 * (P.pow (b
        * a⁻¹) 3⁻¹ ^ 3 * a * c ^ 3 - 20 * a * d ^ 3 + b * c ^ 3)) * hq_1 + ((-a + b
        * x ^ 3 - I.root (a + b * x ^ 3) 2 ^ 2) * (P.pow (b * a⁻¹) 3⁻¹ ^ 2 * c ^ 2 - 2 * P.pow (b
        * a⁻¹) 3⁻¹ * c * d - 2 * d ^ 2) * (P.pow (b * a⁻¹) 3⁻¹ ^ 4 * c ^ 4 + 2 * P.pow (b
        * a⁻¹) 3⁻¹ ^ 3 * c ^ 3 * d + 6 * P.pow (b * a⁻¹) 3⁻¹ ^ 2 * c ^ 2 * d ^ 2 - 4 * P.pow (b
        * a⁻¹) 3⁻¹ * c * d ^ 3 + 4 * d ^ 4)) * L.root_sq _ H7)
  have hn7 : P.pow (b * a⁻¹) 3⁻¹ ^ 2 * c ^ 2 - 2 * P.pow (b * a⁻¹) 3⁻¹ * c * d - 2
      * d ^ 2 ≠ 0 := fun h => hn6 (by linear_combination h)
  have hn8 : P.pow (b * a⁻¹) 3⁻¹ * c - d * I.root 3 2 - d ≠ 0 := fun h => hn7 (by
    linear_combination (P.pow (b * a⁻¹) 3⁻¹ * c + d * I.root 3 2 - d) * h + d ^ 2
        * L.root_sq _ (L.root_ofNat 3))
  have hn9 : (1 + I.root 3 2) * d + -1 * c * P.pow (b
      * a⁻¹) 3⁻¹ ≠ 0 := fun h => hn8 (by linear_combination -h)
  refine ⟨⟨⟨H7, hn4⟩, ⟨(L.root_ofNat 3), H4, Or.inr (L.pow_of_pos Hg1)⟩, H7, H8⟩, ⟨⟨⟨H4,
      Or.inr (L.pow_of_pos Hg1)⟩, ⟨(L.root_ofNat 3), H4, Or.inr (L.pow_of_pos Hg1)⟩, hn9⟩,
      ⟨(L.root_ofNat 3), H4, Or.inr (L.pow_of_pos Hg1)⟩, hn9⟩, ?_⟩
  have hn10 : c + d * x ≠ 0 := fun h => H8 (by linear_combination I.root (a + b * x ^ 3) 2 * h)
  have hn11 : c + d * x ≠ 0 := fun h => hn10 (by linear_combination h)
  generalize I.root (a + b * x ^ 3) 2 = X1 at *
  generalize P.pow (b * a⁻¹) 3⁻¹ = X2 at *
  generalize I.root 3 2 = X3 at *
  generalize eD1 : (1 + X3) * d + -1 * c * X2 = D1 at *
  generalize eD2 : c + d * x = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule36_nondegenerate_fractional_real : rule36_nondegenerate.HoldsF .real := rule36_nondegenerate_linear NearLaws.real

theorem rule36_nondegenerate_fractional_complex : rule36_nondegenerate.HoldsF .complex := rule36_nondegenerate_linear NearLaws.complex

/-- RUBI 1.4.3 #91, with b a^(-1) > 0. -/
def rule45_nondegenerate : CRule where
  id := "integration.rubi_1_4_3_r91_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:91"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))))) (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.var "x"))) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1)))))]
  independent := ["e", "f", "c", "d", "a", "b"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 6))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 20)) (.var "a")) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 8)) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 6)))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "e") (.int 6))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 20)) (.var "a")) (.var "b")) (.pow (.var "e") (.int 3))) (.pow (.var "f") (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 8)) (.pow (.var "a") (.int 2))) (.pow (.var "f") (.int 6)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .gt (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 0)]
  priority := 203272
  description := "RUBI 1.4.3 #91"
  provenance := migratedList "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:91" "1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m#91"

theorem rule45_nondegenerate_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule45_nondegenerate.conditions rule45_nondegenerate.body rule45_nondegenerate.result rule45_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule45_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, Hg1⟩ := hc
  obtain ⟨H10, H11⟩ := hF
  have hq_1 : a * P.pow (b * a⁻¹) 3⁻¹ ^ 3 = b := by
    rw [L.pow_root (p := 3⁻¹) (L.pow_of_pos Hg1) 3 (by norm_num)]; field_simp
  have hn1 : I.root (a + b * x ^ 3) 2 ≠ 0 := fun h => H11 (by linear_combination (c + d * x) * h)
  have hn2 := L.of_root_ne H10 hn1
  have hn3 : -a - b * x ^ 3 ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn4 : I.root (a + b * x ^ 3) 2 ≠ 0 := fun h => hn3 (by
    linear_combination -I.root (a + b * x ^ 3) 2 * h + 1 * L.root_sq _ H10)
  have hn6 : P.pow (b * a⁻¹) 3⁻¹ ^ 2 * c ^ 2 - 2 * P.pow (b * a⁻¹) 3⁻¹ * c * d - 2
      * d ^ 2 ≠ 0 := fun h => H2 (by
    linear_combination ((b * x ^ 3 - I.root (a + b * x ^ 3) 2 ^ 2) ^ 2 * (P.pow (b * a⁻¹) 3⁻¹ ^ 4
        * c ^ 4 + 2 * P.pow (b * a⁻¹) 3⁻¹ ^ 3 * c ^ 3 * d + 6 * P.pow (b * a⁻¹) 3⁻¹ ^ 2 * c ^ 2
        * d ^ 2 - 4 * P.pow (b * a⁻¹) 3⁻¹ * c * d ^ 3 + 4 * d ^ 4)) * h + -(c ^ 3 * (P.pow (b
        * a⁻¹) 3⁻¹ ^ 3 * a * c ^ 3 - 20 * a * d ^ 3 + b * c ^ 3)) * hq_1 + ((-a + b
        * x ^ 3 - I.root (a + b * x ^ 3) 2 ^ 2) * (P.pow (b * a⁻¹) 3⁻¹ ^ 2 * c ^ 2 - 2 * P.pow (b
        * a⁻¹) 3⁻¹ * c * d - 2 * d ^ 2) * (P.pow (b * a⁻¹) 3⁻¹ ^ 4 * c ^ 4 + 2 * P.pow (b
        * a⁻¹) 3⁻¹ ^ 3 * c ^ 3 * d + 6 * P.pow (b * a⁻¹) 3⁻¹ ^ 2 * c ^ 2 * d ^ 2 - 4 * P.pow (b
        * a⁻¹) 3⁻¹ * c * d ^ 3 + 4 * d ^ 4)) * L.root_sq _ H10)
  have hn7 : P.pow (b * a⁻¹) 3⁻¹ ^ 2 * c ^ 2 - 2 * P.pow (b * a⁻¹) 3⁻¹ * c * d - 2
      * d ^ 2 ≠ 0 := fun h => hn6 (by linear_combination h)
  have hn8 : P.pow (b * a⁻¹) 3⁻¹ * c - d * I.root 3 2 - d ≠ 0 := fun h => hn7 (by
    linear_combination (P.pow (b * a⁻¹) 3⁻¹ * c + d * I.root 3 2 - d) * h + d ^ 2
        * L.root_sq _ (L.root_ofNat 3))
  have hn9 : (1 + I.root 3 2) * d + -1 * c * P.pow (b
      * a⁻¹) 3⁻¹ ≠ 0 := fun h => hn8 (by linear_combination -h)
  refine ⟨⟨⟨H10, hn4⟩, ⟨(L.root_ofNat 3), H7, Or.inr (L.pow_of_pos Hg1)⟩, H10, H11⟩,
      ⟨⟨⟨(L.root_ofNat 3), H7, Or.inr (L.pow_of_pos Hg1)⟩, ⟨(L.root_ofNat 3), H7,
      Or.inr (L.pow_of_pos Hg1)⟩, hn9⟩, ⟨(L.root_ofNat 3), H7, Or.inr (L.pow_of_pos Hg1)⟩, hn9⟩, ?_⟩
  have hn10 : c + d * x ≠ 0 := fun h => H11 (by linear_combination I.root (a + b * x ^ 3) 2 * h)
  have hn11 : c + d * x ≠ 0 := fun h => hn10 (by linear_combination h)
  generalize I.root (a + b * x ^ 3) 2 = X1 at *
  generalize P.pow (b * a⁻¹) 3⁻¹ = X2 at *
  generalize I.root 3 2 = X3 at *
  generalize eD1 : (1 + X3) * d + -1 * c * X2 = D1 at *
  generalize eD2 : c + d * x = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule45_nondegenerate_fractional_real : rule45_nondegenerate.HoldsF .real := rule45_nondegenerate_linear NearLaws.real

theorem rule45_nondegenerate_fractional_complex : rule45_nondegenerate.HoldsF .complex := rule45_nondegenerate_linear NearLaws.complex

theorem rule48_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule48.conditions rule48.body rule48.result rule48.integrals := by
  refine L.linear_near [] (by decide) fun env hc x hN => ?_
  simp only [rule48, Away, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hq1, H1, H2, H3, H4⟩ := hc
  have hn1 : c ^ 3 ≠ 0 := by
    rw [show c ^ 3 = c ^ 3 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : b = a * d ^ 3 / c ^ 3 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  have hF := hN.self_of_nhds
  obtain ⟨H5, H6⟩ := hF
  have hr1 : a + a * d ^ 3 / c ^ 3 * x ^ 3 ≠ 0 := L.radicand_pow (a := a) (b := a
      * d ^ 3 / c ^ 3) 2 (f := fun y => a + a * d ^ 3 / c ^ 3 * y ^ 3)
      (hN.mono fun y hy => by
      obtain ⟨H, _⟩ := hy
      exact H) (fun y => by ring) H1 H2
  refine ⟨⟨⟨H5, (L.root_ne H5 hr1)⟩, H5, (L.root_ne H5 hr1)⟩, ⟨H4, pow_ne_zero _ (H4)⟩, ?_⟩
  have hx1 : I.root (a + a * d ^ 3 / c ^ 3 * x ^ 3) 2 ≠ 0 := (L.root_ne H5 hr1)
  have hs1 : c ^ 3 * I.root (a + a * d ^ 3 / c ^ 3 * x ^ 3) 2 ^ 2 = a * (c + d * x) * (c ^ 2 - c
      * d * x + d ^ 2 * x ^ 2) := by
    rw [L.root_sq _ H5]; field_simp; ring
  have hn4 : c ^ 2 - c * d * x + d ^ 2 * x ^ 2 ≠ 0 := fun h => hr1 (by
    rw [show a + a * d ^ 3 / c ^ 3 * x ^ 3 = (c ^ 2 - c * d * x + d ^ 2 * x ^ 2) * (a * (c + d
        * x) / c ^ 3) by (field_simp; ring), h, zero_mul])
  have hn5 : (c ^ 3 + d ^ 3 * x ^ 3) ≠ 0 := by
    rw [show (c ^ 3 + d ^ 3 * x ^ 3) = (c + d * x) * (c ^ 2 - c * d * x + d ^ 2 * x ^ 2) by ring]
    exact mul_ne_zero (H6) (hn4)
  have hd1 : (c ^ 3 + d ^ 3 * x ^ 3) ≠ 0 := hn5
  generalize I.root (a + a * d ^ 3 / c ^ 3 * x ^ 3) 2 = X1 at *
  obtain rfl : a = c ^ 3 * X1 ^ 2 / (c ^ 3 + d ^ 3
      * x ^ 3) := (eq_div_iff hd1).2 (by linear_combination -hs1)
  have hv_hs1 := (div_ne_zero_iff.1 H1).1
  generalize eD1 : c + d * x = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rule48_fractional_real : rule48.HoldsF .real := rule48_linear NearLaws.real

theorem rule48_fractional_complex : rule48.HoldsF .complex := rule48_linear NearLaws.complex

theorem rule41_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule41.conditions rule41.body rule41.result rule41.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule41, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨-, hq, -, -, hc0, hd, ha, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h3 : b * c ^ 3 + -1 * 28 * a * d ^ 3 ≠ 0 := fun h =>
    mul_ne_zero (by norm_num : (216 : 𝕜) ≠ 0) (pow_ne_zero 2 (mul_ne_zero ha (pow_ne_zero 3 hd)))
      (by linear_combination hq - (b * c ^ 3 + 8 * a * d ^ 3) * h)
  have h4 := mul_ne_zero (mul_ne_zero hc0 hd) h3
  obtain ⟨h5, h6⟩ := mul_ne_zero_iff.1 h2
  refine ⟨⟨⟨h1, h6⟩, h1, h2⟩, ⟨h4, h4⟩, ?_⟩
  generalize I.root (a + b * x ^ 3) 2 = X at *
  generalize eA : c + d * x = A at *
  generalize eB : b * c ^ 3 + -1 * 28 * a * d ^ 3 = B at *
  field_simp
  subst eA eB
  ring

theorem rule41_fractional_real : rule41.HoldsF .real := rule41_linear NearLaws.real

theorem rule41_fractional_complex : rule41.HoldsF .complex := rule41_linear NearLaws.complex

end

end OSR.Rubi.S1_4_3
