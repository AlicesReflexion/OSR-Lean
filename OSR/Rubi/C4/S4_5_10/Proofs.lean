module

public import OSR.Toolkit.WeakerConditions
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
public import OSR.Rewrite
public import OSR.Rubi.C4.S4.Lemmas
public import OSR.Rubi.C4.S4_5.Lemmas
public import OSR.Rubi.C4.S4_5_10.Stated
public import OSR.Rubi.C4.S4_5_11.Stated
public import OSR.Rubi.C4.S4_5_1_1.Stated
public import OSR.Rubi.C4.S4_5_1_2.Stated
public import OSR.Rubi.C4.S4_5_1_3.Stated
public import OSR.Rubi.C4.S4_5_1_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.Secant
public import OSR.Toolkit.Syntax
public import OSR.Toolkit.Trigonometric
public import OSR.Toolkit.TrigonometricValues

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.10: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_5_10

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

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.SymDeriv Filter Topology

/-- Over ℂ, a square root defined near `t` (radicand off the negative reals or zero) has its
radicand off the cut at `t` unless the radicand has a double zero there: a radicand with a
simple zero at `t` takes negative real values arbitrarily close to `t`. -/
theorem slitPlane_of_eventually {u : ℂ → ℂ} {u' t : ℂ} (hu : HasStrictDerivAt u u' t)
    (h : ∀ᶠ v in 𝓝 t, u v ∈ Complex.slitPlane ∨ u v = 0) (h0 : u t = 0 → u' ≠ 0) :
    u t ∈ Complex.slitPlane := by
  rcases h.self_of_nhds with hs | hz
  · exact hs
  · exfalso
    have hmap := hu.map_nhds_eq (h0 hz)
    have h' : ∀ᶠ w in 𝓝 (u t), w ∈ Complex.slitPlane ∨ w = 0 := by
      rw [← hmap]; exact Filter.eventually_map.2 h
    rw [hz] at h'
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h'
    have hw := hball (y := ((-(ε / 2) : ℝ) : ℂ)) (by
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
      linarith)
    rcases hw with hw | hw
    · rw [Complex.mem_slitPlane_iff] at hw
      simp at hw
      linarith
    · have : (-(ε / 2) : ℝ) = 0 := by exact_mod_cast hw
      linarith

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_5_10_r5 with non-degeneracy conditions (numerically checked) -/
def rule5_nondegenerate : CRule where
  id := "integration.rubi_4_5_10_r5_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.var "f") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.var "f") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  independent := ["c", "d", "e", "f", "m"]
  conditions := [.gt (.var "m") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 13605
  description := "RUBI 4.5.10 #5"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:5" "4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n.m#5"

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.SymDeriv Filter Topology

set_option maxHeartbeats 3000000 in
/-- RUBI rule5_nondegenerate: explicit term by the symbolic derivative. -/
theorem rule5_nondegenerate_complex : rule5_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule5_nondegenerate.conditions rule5_nondegenerate.body rule5_nondegenerate.result rule5_nondegenerate.integrals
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
  refine antiderivRec_open Calc.complex _ (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.var "f") (.int (-1)))) (rule5_nondegenerate.integrals.head!.2) (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.var "f") (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : Interp.complex.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule5_nondegenerate, Defined, eval, hkm, hm1, h2] at h0
  have hem : env "m" = (km : ℂ) := (Interp.complex.toInt?_eq _ _).1 hkm
  have hom1 : Interp.complex.toInt? ((-1 : ℂ) + (km : ℂ)) = some (-1 + km) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm1 : Interp.complex.toInt? ((km : ℂ) + (-1 : ℂ)) = some (km + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom2 : Interp.complex.toInt? ((1 : ℂ) + (km : ℂ)) = some (1 + km) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm2 : Interp.complex.toInt? ((km : ℂ) + (1 : ℂ)) = some (km + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom3 : Interp.complex.toInt? ((-2 : ℂ) + (km : ℂ)) = some (-2 + km) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm3 : Interp.complex.toInt? ((km : ℂ) + (-2 : ℂ)) = some (km + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom4 : Interp.complex.toInt? ((2 : ℂ) + (km : ℂ)) = some (2 + km) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm4 : Interp.complex.toInt? ((km : ℂ) + (2 : ℂ)) = some (km + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm1 : Interp.complex.toInt? ((km : ℂ) - 1) = some (km - 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm2 : Interp.complex.toInt? ((km : ℂ) - 2) = some (km - 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm1 : Interp.complex.toInt? (-(km : ℂ) - 1) = some (-km - 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm1 : Interp.complex.toInt? (-(km : ℂ) + 1) = some (-km + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm2 : Interp.complex.toInt? (-(km : ℂ) - 2) = some (-km - 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm2 : Interp.complex.toInt? (-(km : ℂ) + 2) = some (-km + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm3 : Interp.complex.toInt? (-(km : ℂ) - 3) = some (-km - 3) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm3 : Interp.complex.toInt? (-(km : ℂ) + 3) = some (-km + 3) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm2 : Interp.complex.toInt? ((2 : ℂ) * (km : ℂ)) = some (2 * km) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm2 : Interp.complex.toInt? ((km : ℂ) * 2) = some (km * 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm3 : Interp.complex.toInt? ((3 : ℂ) * (km : ℂ)) = some (3 * km) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm3 : Interp.complex.toInt? ((km : ℂ) * 3) = some (km * 3) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm4 : Interp.complex.toInt? ((4 : ℂ) * (km : ℂ)) = some (4 * km) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm4 : Interp.complex.toInt? ((km : ℂ) * 4) = some (km * 4) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hneg0m : Interp.complex.toInt? (-(km : ℂ)) = some (-km) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm00 : Interp.complex.toInt? ((km : ℂ) + -2 + -2) = some (km + -2 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm01 : Interp.complex.toInt? ((km : ℂ) + -2 + -1) = some (km + -2 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm02 : Interp.complex.toInt? ((km : ℂ) + -2 + 1) = some (km + -2 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm03 : Interp.complex.toInt? ((km : ℂ) + -2 + 2) = some (km + -2 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm10 : Interp.complex.toInt? ((km : ℂ) + -1 + -2) = some (km + -1 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm11 : Interp.complex.toInt? ((km : ℂ) + -1 + -1) = some (km + -1 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm12 : Interp.complex.toInt? ((km : ℂ) + -1 + 1) = some (km + -1 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm13 : Interp.complex.toInt? ((km : ℂ) + -1 + 2) = some (km + -1 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm20 : Interp.complex.toInt? ((km : ℂ) + 1 + -2) = some (km + 1 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm21 : Interp.complex.toInt? ((km : ℂ) + 1 + -1) = some (km + 1 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm22 : Interp.complex.toInt? ((km : ℂ) + 1 + 1) = some (km + 1 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm23 : Interp.complex.toInt? ((km : ℂ) + 1 + 2) = some (km + 1 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm30 : Interp.complex.toInt? ((km : ℂ) + 2 + -2) = some (km + 2 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm31 : Interp.complex.toInt? ((km : ℂ) + 2 + -1) = some (km + 2 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm32 : Interp.complex.toInt? ((km : ℂ) + 2 + 1) = some (km + 2 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm33 : Interp.complex.toInt? ((km : ℂ) + 2 + 2) = some (km + 2 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hkmp1 : Interp.complex.toInt? (env "m" + 1) = some (km + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmp2 : Interp.complex.toInt? (env "m" + 2) = some (km + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm1 : Interp.complex.toInt? (env "m" + -1) = some (km + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm2 : Interp.complex.toInt? (env "m" + -2) = some (km + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hbm0gt : 0 < km := by
    have h := hcs (.gt (.var "m") (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule5_nondegenerate])
    simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, Interp.complex, hem, Complex.ext_iff] at h
    first
    | exact_mod_cast h
    | exact_mod_cast h.2.2
    | exact_mod_cast h.2
    | (obtain ⟨-, -, h⟩ := h; exact_mod_cast h)
    | (rcases h with h | h <;> first | exact_mod_cast h.le | exact_mod_cast h.ge | exact_mod_cast h.2.2.le | exact_mod_cast h.symm.le | exact_mod_cast h.symm.ge)
  have h0 := hF.self_of_nhds
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule5_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, Interp.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc1 := hcs (.ne (.var "f") (.int 0)) (by simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule5_nondegenerate])
  simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Cond.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc1
  try simp only [hem, Int.cast_eq_zero, ne_eq] at hc1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule5_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc1, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule5_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc1, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule5_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc1, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule5_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc1, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule5_nondegenerate, Defined, eval, d, Ok, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc1, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, Interp.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [Calc.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rule5_nondegenerate, eval, d, hm1, hm2, h2, hm11, hn1, hn3, hn21, hn31, hn32, hn10, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc1, hem, hsm1, hsm2, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hwm00, hwm01, hwm02, hwm03, hwm10, hwm11, hwm12, hwm13, hwm20, hwm21, hwm22, hwm23, hwm30, hwm31, hwm32, hwm33, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, Interp.toInt?_cast]
    try have hqmm30 : (km : ℂ) - 3 ≠ 0 := by exact_mod_cast (show km - 3 ≠ 0 by omega)
    try have hqmm31 : -3 + (km : ℂ) ≠ 0 := by exact_mod_cast (show km - 3 ≠ 0 by omega)
    try have hqmm20 : (km : ℂ) - 2 ≠ 0 := by exact_mod_cast (show km - 2 ≠ 0 by omega)
    try have hqmm21 : -2 + (km : ℂ) ≠ 0 := by exact_mod_cast (show km - 2 ≠ 0 by omega)
    try have hqmm10 : (km : ℂ) - 1 ≠ 0 := by exact_mod_cast (show km - 1 ≠ 0 by omega)
    try have hqmm11 : -1 + (km : ℂ) ≠ 0 := by exact_mod_cast (show km - 1 ≠ 0 by omega)
    try have hqmp00 : (km : ℂ) ≠ 0 := by exact_mod_cast (show km ≠ 0 by omega)
    try have hqmp10 : (km : ℂ) + 1 ≠ 0 := by exact_mod_cast (show km + 1 ≠ 0 by omega)
    try have hqmp11 : 1 + (km : ℂ) ≠ 0 := by exact_mod_cast (show km + 1 ≠ 0 by omega)
    try have hqmp20 : (km : ℂ) + 2 ≠ 0 := by exact_mod_cast (show km + 2 ≠ 0 by omega)
    try have hqmp21 : 2 + (km : ℂ) ≠ 0 := by exact_mod_cast (show km + 2 ≠ 0 by omega)
    try have hqmp30 : (km : ℂ) + 3 ≠ 0 := by exact_mod_cast (show km + 3 ≠ 0 by omega)
    try have hqmp31 : 3 + (km : ℂ) ≠ 0 := by exact_mod_cast (show km + 3 ≠ 0 by omega)
    try rw [show (-1 + km : ℤ) = km + -1 by ring]
    try rw [show (km - 1 : ℤ) = km + -1 by ring]
    try rw [show (-1 + km : ℤ) = km + -1 by ring]
    try rw [show (km + -2 + 1 : ℤ) = km + -1 by ring]
    try rw [show (km + 1 + -2 : ℤ) = km + -1 by ring]
    try rw [show (-2 + (km + 1) : ℤ) = km + -1 by ring]
    try rw [show (1 + (km + -2) : ℤ) = km + -1 by ring]
    try rw [show (km + -2 + 2 : ℤ) = km by ring]
    try rw [show (km + -1 + 1 : ℤ) = km by ring]
    try rw [show (km + 1 + -1 : ℤ) = km by ring]
    try rw [show (km + 2 + -2 : ℤ) = km by ring]
    try rw [show (-2 + (km + 2) : ℤ) = km by ring]
    try rw [show (-1 + (km + 1) : ℤ) = km by ring]
    try rw [show (1 + (km + -1) : ℤ) = km by ring]
    try rw [show (2 + (km + -2) : ℤ) = km by ring]
    first
    | (have hz0 : (env "c" + (env "d" * t)) ≠ 0 ∨ 0 ≤ km + -1 := by
        first
        | exact Or.inr (by omega)
        | (rcases lt_or_ge (km + -1) 0 with hzz | hzz
           · left; first | assumption | (simp_all; done) | tauto
           · exact Or.inr hzz))
    | (rcases ne_or_eq ((env "c" + (env "d" * t))) 0 with hb0 | hb0
       on_goal 2 =>
         first
         | (simp only [hb0, zero_zpow_eq] at *
            split_ifs <;> first | (exfalso; omega) | (field_simp; ring1) | (simp_all; done) | grind)
         | grind
       have hz0 : (env "c" + (env "d" * t)) ≠ 0 ∨ 0 ≤ km + -1 := Or.inl hb0)
    try rw [show (env "c" + (env "d" * t)) ^ (km) = (env "c" + (env "d" * t)) ^ (km + -1) * (env "c" + (env "d" * t)) ^ 1 from by
      have := Toolkit.zpow_add_natCast_of_divisionRing ((env "c" + (env "d" * t))) (km + -1) 1 hz0
      rwa [show km + -1 + ((1 : ℕ) : ℤ) = km by push_cast; ring] at this]
    set P0 := (env "c" + (env "d" * t)) ^ (km + -1) with hP0
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (linear_combination (norm := skip) ((((-1) * env "f" * P0 * (env "c" ^ 2)) + ((-1) * env "f" * P0 * (env "d" ^ 2) * (t ^ 2)) + ((-2) * env "c" * env "d" * env "f" * t * P0)) / (env "f" * ((Complex.sin (env "e" + (env "f" * t))) ^ 2) * (env "c" + (env "d" * t)))) * (Complex.sin_sq_add_cos_sq (env "e" + (env "f" * t))); field_simp; ring1)
    | (field_simp
       first | grind | grind [Complex.sin_sq_add_cos_sq] | (try ring_nf at *); grind)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_5_10_r6 with non-degeneracy conditions (numerically checked) -/
def rule6_nondegenerate : CRule where
  id := "integration.rubi_4_5_10_r6_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "d")) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["b", "c", "d", "e", "f", "n"]
  conditions := [.gt (.var "n") (.int 1),
    .ne (.var "n") (.int 2),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)]
  priority := 13752
  description := "RUBI 4.5.10 #6"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:6" "4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n.m#6"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1750000 in
theorem rule6_nondegenerate_real : rule6_nondegenerate.Holds .real := by
  refine antiderivRec_open Calc.real rule6_nondegenerate.body (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "d")) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))) (.int (-1))))) (rule6_nondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rule6_nondegenerate, Interp.real, Defined, eval, hn] at h
  have en := (intValue?_eq _ _).mp hn
  have idx0 : intValue? ((((n:ℝ) + (-1*2)) + -1) : ℝ) = some (n - 3) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx1 : intValue? (((n:ℝ) + (-1*2)) : ℝ) = some (n - 2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx2 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx3 : intValue? ((2 + -1) : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx4 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx5 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx6 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx7 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx8 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx9 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx10 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10
  have guard0 := hcs (rule6_nondegenerate.conditions[0]!) (by simp [rule6_nondegenerate])
  norm_num [rule6_nondegenerate, Cond.Holds, Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard0
  have bound0 : 1 < n := by nextBound guard0
  have guard1 := hcs (rule6_nondegenerate.conditions[1]!) (by simp [rule6_nondegenerate])
  norm_num [rule6_nondegenerate, Cond.Holds, Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard1
  have guard2 := hcs (rule6_nondegenerate.conditions[2]!) (by simp [rule6_nondegenerate])
  norm_num [rule6_nondegenerate, Cond.Holds, Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard2
  have intGuard1 : (n : ℤ) ≠ 2 := by exact_mod_cast guard1
  have h0 := hF.self_of_nhds
  norm_num [rule6_nondegenerate, Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rule6_nondegenerate, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "b" * (Fn.csc (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ (n + (-3)) := by nextDom
  have power0_1 : (env "b" * (Fn.csc (env "e" + (env "f" * t))))^(n + (-2)) = (env "b" * (Fn.csc (env "e" + (env "f" * t))))^(n + (-3)) * (env "b" * (Fn.csc (env "e" + (env "f" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "b" * (Fn.csc (env "e" + (env "f" * t))))^exponent)
      (show (n + (-2)) = (n + (-3))+(1:ℕ) by omega)).trans (TrigPower.shift (env "b" * (Fn.csc (env "e" + (env "f" * t)))) (n + (-3)) 1 dom0)
  have power0_3 : (env "b" * (Fn.csc (env "e" + (env "f" * t))))^n = (env "b" * (Fn.csc (env "e" + (env "f" * t))))^(n + (-3)) * (env "b" * (Fn.csc (env "e" + (env "f" * t))))^3 := by
    exact (congrArg (fun exponent : ℤ => (env "b" * (Fn.csc (env "e" + (env "f" * t))))^exponent)
      (show n = (n + (-3))+(3:ℕ) by omega)).trans (TrigPower.shift (env "b" * (Fn.csc (env "e" + (env "f" * t)))) (n + (-3)) 3 dom0)
  try simp only [power0_1, power0_3]
  generalize (env "b" * (Fn.csc (env "e" + (env "f" * t))))^(n + (-3)) = W0
  nextTrig at *
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  field_simp [*]
  grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_5_10_r7 with non-degeneracy conditions (numerically checked) -/
def rule7_nondegenerate : CRule where
  id := "integration.rubi_4_5_10_r7_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "d")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "m")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["b", "c", "d", "e", "f", "m", "n"]
  conditions := [.gt (.var "n") (.int 1),
    .ne (.var "n") (.int 2),
    .gt (.var "m") (.int 1),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)]
  priority := 13557
  description := "RUBI 4.5.10 #7"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:7" "4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n.m#7"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1750000 in
theorem rule7_nondegenerate_real : rule7_nondegenerate.Holds .real := by
  refine antiderivRec_open2 Calc.real rule7_nondegenerate.body (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "d")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))) (.int (-1))))) (rule7_nondegenerate.integrals[0]!).2 (rule7_nondegenerate.integrals[1]!).2 (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "m")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rule7_nondegenerate, Interp.real, Defined, eval, hm] at h
  have em := (intValue?_eq _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rule7_nondegenerate, Interp.real, Defined, eval, hn] at h
  have en := (intValue?_eq _ _).mp hn
  have idx0 : intValue? ((((m:ℝ) + (-1*1)) + -1) : ℝ) = some (m - 2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx1 : intValue? ((((n:ℝ) + (-1*2)) + -1) : ℝ) = some (n - 3) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx2 : intValue? (((m:ℝ) + (-1*1)) : ℝ) = some (m - 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx3 : intValue? (((m:ℝ) + (-1*2)) : ℝ) = some (m - 2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx4 : intValue? (((m:ℝ) + -1) : ℝ) = some (m - 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx5 : intValue? (((n:ℝ) + (-1*2)) : ℝ) = some (n - 2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx6 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx7 : intValue? ((2 + -1) : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx8 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx9 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx10 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx11 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx12 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx13 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx14 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx15 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15
  have guard0 := hcs (rule7_nondegenerate.conditions[0]!) (by simp [rule7_nondegenerate])
  norm_num [rule7_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard0
  have bound0 : 1 < n := by nextBound guard0
  have guard1 := hcs (rule7_nondegenerate.conditions[1]!) (by simp [rule7_nondegenerate])
  norm_num [rule7_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard1
  have guard2 := hcs (rule7_nondegenerate.conditions[2]!) (by simp [rule7_nondegenerate])
  norm_num [rule7_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard2
  have bound2 : 1 < m := by nextBound guard2
  have guard3 := hcs (rule7_nondegenerate.conditions[3]!) (by simp [rule7_nondegenerate])
  norm_num [rule7_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard3
  have intGuard1 : (n : ℤ) ≠ 2 := by exact_mod_cast guard1
  have h0 := hF.self_of_nhds
  norm_num [rule7_nondegenerate, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rule7_nondegenerate, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "c" + (env "d" * t)) ≠ 0 ∨ 0 ≤ (m + (-2)) := by nextDom
  have power0_1 : (env "c" + (env "d" * t))^(m + (-1)) = (env "c" + (env "d" * t))^(m + (-2)) * (env "c" + (env "d" * t))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "c" + (env "d" * t))^exponent)
      (show (m + (-1)) = (m + (-2))+(1:ℕ) by omega)).trans (TrigPower.shift (env "c" + (env "d" * t)) (m + (-2)) 1 dom0)
  have power0_2 : (env "c" + (env "d" * t))^m = (env "c" + (env "d" * t))^(m + (-2)) * (env "c" + (env "d" * t))^2 := by
    exact (congrArg (fun exponent : ℤ => (env "c" + (env "d" * t))^exponent)
      (show m = (m + (-2))+(2:ℕ) by omega)).trans (TrigPower.shift (env "c" + (env "d" * t)) (m + (-2)) 2 dom0)
  try simp only [power0_1, power0_2]
  generalize (env "c" + (env "d" * t))^(m + (-2)) = W0
  have dom1 : (env "b" * (Fn.csc (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ (n + (-3)) := by nextDom
  have power1_1 : (env "b" * (Fn.csc (env "e" + (env "f" * t))))^(n + (-2)) = (env "b" * (Fn.csc (env "e" + (env "f" * t))))^(n + (-3)) * (env "b" * (Fn.csc (env "e" + (env "f" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "b" * (Fn.csc (env "e" + (env "f" * t))))^exponent)
      (show (n + (-2)) = (n + (-3))+(1:ℕ) by omega)).trans (TrigPower.shift (env "b" * (Fn.csc (env "e" + (env "f" * t)))) (n + (-3)) 1 dom1)
  have power1_3 : (env "b" * (Fn.csc (env "e" + (env "f" * t))))^n = (env "b" * (Fn.csc (env "e" + (env "f" * t))))^(n + (-3)) * (env "b" * (Fn.csc (env "e" + (env "f" * t))))^3 := by
    exact (congrArg (fun exponent : ℤ => (env "b" * (Fn.csc (env "e" + (env "f" * t))))^exponent)
      (show n = (n + (-3))+(3:ℕ) by omega)).trans (TrigPower.shift (env "b" * (Fn.csc (env "e" + (env "f" * t)))) (n + (-3)) 3 dom1)
  try simp only [power1_1, power1_3]
  generalize (env "b" * (Fn.csc (env "e" + (env "f" * t))))^(n + (-3)) = W1
  nextTrig at *
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  field_simp [*]
  grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_5_10_r8 with non-degeneracy conditions (numerically checked) -/
def rule8_nondegenerate : CRule where
  id := "integration.rubi_4_5_10_r8_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "n")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 2)))))]
  independent := ["b", "c", "d", "e", "f", "n"]
  conditions := [.gt (.int (-1)) (.var "n"),
    .ne (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int 0)]
  priority := 13351
  description := "RUBI 4.5.10 #8"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:8" "4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n.m#8"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1750000 in
theorem rule8_nondegenerate_real : rule8_nondegenerate.Holds .real := by
  refine antiderivRec_open Calc.real rule8_nondegenerate.body (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "n")) (.int (-1))))) (rule8_nondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.var "n")) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rule8_nondegenerate, Interp.real, Defined, eval, hn] at h
  have en := (intValue?_eq _ _).mp hn
  have idx0 : intValue? ((((n:ℝ) + 1) + -1) : ℝ) = some (n) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx1 : intValue? (((n:ℝ) + -1) : ℝ) = some (n - 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx2 : intValue? (((n:ℝ) + 1) : ℝ) = some (n + 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx3 : intValue? (((n:ℝ) + 2) : ℝ) = some (n + 2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx4 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx5 : intValue? ((2 + -1) : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx6 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx7 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx8 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx9 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx10 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx11 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx12 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12
  have guard0 := hcs (rule8_nondegenerate.conditions[0]!) (by simp [rule8_nondegenerate])
  norm_num [rule8_nondegenerate, Cond.Holds, Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard0
  have bound0 : n < -1 := by nextBound guard0
  have guard1 := hcs (rule8_nondegenerate.conditions[1]!) (by simp [rule8_nondegenerate])
  norm_num [rule8_nondegenerate, Cond.Holds, Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard1

  have h0 := hF.self_of_nhds
  norm_num [rule8_nondegenerate, Defined, eval, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rule8_nondegenerate, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "b" * (Fn.csc (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ (n + (-1)) := by nextDom
  have power0_1 : (env "b" * (Fn.csc (env "e" + (env "f" * t))))^n = (env "b" * (Fn.csc (env "e" + (env "f" * t))))^(n + (-1)) * (env "b" * (Fn.csc (env "e" + (env "f" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "b" * (Fn.csc (env "e" + (env "f" * t))))^exponent)
      (show n = (n + (-1))+(1:ℕ) by omega)).trans (TrigPower.shift (env "b" * (Fn.csc (env "e" + (env "f" * t)))) (n + (-1)) 1 dom0)
  have power0_2 : (env "b" * (Fn.csc (env "e" + (env "f" * t))))^(n + (1)) = (env "b" * (Fn.csc (env "e" + (env "f" * t))))^(n + (-1)) * (env "b" * (Fn.csc (env "e" + (env "f" * t))))^2 := by
    exact (congrArg (fun exponent : ℤ => (env "b" * (Fn.csc (env "e" + (env "f" * t))))^exponent)
      (show (n + (1)) = (n + (-1))+(2:ℕ) by omega)).trans (TrigPower.shift (env "b" * (Fn.csc (env "e" + (env "f" * t)))) (n + (-1)) 2 dom0)
  have power0_3 : (env "b" * (Fn.csc (env "e" + (env "f" * t))))^(n + (2)) = (env "b" * (Fn.csc (env "e" + (env "f" * t))))^(n + (-1)) * (env "b" * (Fn.csc (env "e" + (env "f" * t))))^3 := by
    exact (congrArg (fun exponent : ℤ => (env "b" * (Fn.csc (env "e" + (env "f" * t))))^exponent)
      (show (n + (2)) = (n + (-1))+(3:ℕ) by omega)).trans (TrigPower.shift (env "b" * (Fn.csc (env "e" + (env "f" * t)))) (n + (-1)) 3 dom0)
  try simp only [power0_1, power0_2, power0_3]
  generalize (env "b" * (Fn.csc (env "e" + (env "f" * t))))^(n + (-1)) = W0
  nextTrig at *
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  field_simp [*]
  grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_5_10_r9 with non-degeneracy conditions (numerically checked) -/
def rule9_nondegenerate : CRule where
  id := "integration.rubi_4_5_10_r9_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "n")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.var "n")) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.var "m")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 2))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))))]
  independent := ["b", "c", "d", "e", "f", "m", "n"]
  conditions := [.gt (.int (-1)) (.var "n"),
    .gt (.var "m") (.int 1),
    .ne (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int 0)]
  priority := 13506
  description := "RUBI 4.5.10 #9"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:9" "4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n.m#9"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1750000 in
theorem rule9_nondegenerate_real : rule9_nondegenerate.Holds .real := by
  refine antiderivRec_open2 Calc.real rule9_nondegenerate.body (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "n")) (.int (-1))))) (rule9_nondegenerate.integrals[0]!).2 (rule9_nondegenerate.integrals[1]!).2 (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.var "m")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rule9_nondegenerate, Interp.real, Defined, eval, hm] at h
  have em := (intValue?_eq _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rule9_nondegenerate, Interp.real, Defined, eval, hn] at h
  have en := (intValue?_eq _ _).mp hn
  have idx0 : intValue? ((((m:ℝ) + (-1*1)) + -1) : ℝ) = some (m - 2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx1 : intValue? ((((n:ℝ) + 1) + -1) : ℝ) = some (n) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx2 : intValue? (((m:ℝ) + (-1*1)) : ℝ) = some (m - 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx3 : intValue? (((m:ℝ) + (-1*2)) : ℝ) = some (m - 2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx4 : intValue? (((m:ℝ) + -1) : ℝ) = some (m - 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx5 : intValue? (((n:ℝ) + -1) : ℝ) = some (n - 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx6 : intValue? (((n:ℝ) + 1) : ℝ) = some (n + 1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx7 : intValue? (((n:ℝ) + 2) : ℝ) = some (n + 2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx8 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx9 : intValue? ((2 + -1) : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx10 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx11 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx12 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx13 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx14 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx15 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx16 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq _ _).mpr (by nextCast)
  have idx17 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15 idx16 idx17
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15 idx16 idx17
  have guard0 := hcs (rule9_nondegenerate.conditions[0]!) (by simp [rule9_nondegenerate])
  norm_num [rule9_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16, idx17] at guard0
  have bound0 : n < -1 := by nextBound guard0
  have guard1 := hcs (rule9_nondegenerate.conditions[1]!) (by simp [rule9_nondegenerate])
  norm_num [rule9_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16, idx17] at guard1
  have bound1 : 1 < m := by nextBound guard1
  have guard2 := hcs (rule9_nondegenerate.conditions[2]!) (by simp [rule9_nondegenerate])
  norm_num [rule9_nondegenerate, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16, idx17] at guard2

  have h0 := hF.self_of_nhds
  norm_num [rule9_nondegenerate, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16, idx17] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rule9_nondegenerate, Defined, eval, Ok, d, Expr.varList, Calc.real, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16, idx17]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "c" + (env "d" * t)) ≠ 0 ∨ 0 ≤ (m + (-2)) := by nextDom
  have power0_1 : (env "c" + (env "d" * t))^(m + (-1)) = (env "c" + (env "d" * t))^(m + (-2)) * (env "c" + (env "d" * t))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "c" + (env "d" * t))^exponent)
      (show (m + (-1)) = (m + (-2))+(1:ℕ) by omega)).trans (TrigPower.shift (env "c" + (env "d" * t)) (m + (-2)) 1 dom0)
  have power0_2 : (env "c" + (env "d" * t))^m = (env "c" + (env "d" * t))^(m + (-2)) * (env "c" + (env "d" * t))^2 := by
    exact (congrArg (fun exponent : ℤ => (env "c" + (env "d" * t))^exponent)
      (show m = (m + (-2))+(2:ℕ) by omega)).trans (TrigPower.shift (env "c" + (env "d" * t)) (m + (-2)) 2 dom0)
  try simp only [power0_1, power0_2]
  generalize (env "c" + (env "d" * t))^(m + (-2)) = W0
  have dom1 : (env "b" * (Fn.csc (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ (n + (-1)) := by nextDom
  have power1_1 : (env "b" * (Fn.csc (env "e" + (env "f" * t))))^n = (env "b" * (Fn.csc (env "e" + (env "f" * t))))^(n + (-1)) * (env "b" * (Fn.csc (env "e" + (env "f" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "b" * (Fn.csc (env "e" + (env "f" * t))))^exponent)
      (show n = (n + (-1))+(1:ℕ) by omega)).trans (TrigPower.shift (env "b" * (Fn.csc (env "e" + (env "f" * t)))) (n + (-1)) 1 dom1)
  have power1_2 : (env "b" * (Fn.csc (env "e" + (env "f" * t))))^(n + (1)) = (env "b" * (Fn.csc (env "e" + (env "f" * t))))^(n + (-1)) * (env "b" * (Fn.csc (env "e" + (env "f" * t))))^2 := by
    exact (congrArg (fun exponent : ℤ => (env "b" * (Fn.csc (env "e" + (env "f" * t))))^exponent)
      (show (n + (1)) = (n + (-1))+(2:ℕ) by omega)).trans (TrigPower.shift (env "b" * (Fn.csc (env "e" + (env "f" * t)))) (n + (-1)) 2 dom1)
  have power1_3 : (env "b" * (Fn.csc (env "e" + (env "f" * t))))^(n + (2)) = (env "b" * (Fn.csc (env "e" + (env "f" * t))))^(n + (-1)) * (env "b" * (Fn.csc (env "e" + (env "f" * t))))^3 := by
    exact (congrArg (fun exponent : ℤ => (env "b" * (Fn.csc (env "e" + (env "f" * t))))^exponent)
      (show (n + (2)) = (n + (-1))+(3:ℕ) by omega)).trans (TrigPower.shift (env "b" * (Fn.csc (env "e" + (env "f" * t)))) (n + (-1)) 3 dom1)
  try simp only [power1_1, power1_2, power1_3]
  generalize (env "b" * (Fn.csc (env "e" + (env "f" * t))))^(n + (-1)) = W1
  nextTrig at *
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  field_simp [*]
  grobner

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
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule5_nondegenerate_real : rule5_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule5_nondegenerate.conditions rule5_nondegenerate.body
    rule5_nondegenerate.result rule5_nondegenerate.integrals
  intro env hc t hF
  have hf : env "f" ≠ 0 := by
    have h := hc (.ne (.var "f") (.int 0)) (by simp [rule5_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hgt : (0 : ℝ) < env "m" := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rule5_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule5_nondegenerate, Defined, eval, Interp.real, hkm] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq _ _).1 hkm
  have hj : 0 < j := by rw [hm] at hgt; exact_mod_cast hgt
  have hj0 : ¬ j < 0 := by omega
  have hj1 : ¬ j - 1 < 0 := by omega
  have em1 : intValue? (env "m" + -1) = some (j - 1) :=
    (intValue?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule5_nondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rule5_nondegenerate, Defined, eval, Interp.real, hkm, hj0, Toolkit.intValue_real_two, Fn.csc] at h
    exact h
  have hs0 := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule5_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [Defined, eval, Interp.real, em1, hj1, hD w hw]
  · filter_upwards [hF] with w hw
    simp [rule5_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hkm, hj0, hf, hD w hw]
  · simp only [rule5_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "c" + env "d" * t) ^ (j - 1) *
        Real.cot (env "e" + env "f" * t)) t := by
      convert hΦ using 1
      simp [eval, Interp.real, em1]
    have hfun : (fun w => eval Interp.real (recEnv env (rule5_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule5_nondegenerate.result) =
        fun w => -(env "c" + env "d" * w) ^ j * Real.cot (env "e" + env "f" * w) * (env "f")⁻¹ +
          env "d" * env "m" * (env "f")⁻¹ * Φ "I1" w := by
      funext w
      simp [rule5_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hkm]
    have hEF : eval Interp.real (Function.update env "x" t) rule5_nondegenerate.body =
        (env "c" + env "d" * t) ^ j * ((Real.sin (env "e" + env "f" * t))⁻¹) ^ 2 := by
      simp [rule5_nondegenerate, eval, Interp.real, hkm, Toolkit.intValue_real_two, Fn.csc]
    rw [hfun, hEF]
    have hP := (hasDerivAt_zpow j _ (Or.inr (by omega))).comp t
      (Toolkit.hasDerivAt_real_linear (env "c") (env "d") t)
    refine ((((hP.neg).mul (Toolkit.hasDerivAt_real_cot_linear hs0)).mul_const _).add
      (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply, Pi.neg_apply]
    rw [show ((j : ℤ) : ℝ) = env "m" from hm.symm]
    generalize (env "c" + env "d" * t) ^ (j - 1) = P
    generalize (env "c" + env "d" * t) ^ j = P1
    generalize Real.cot (env "e" + env "f" * t) = K
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.5.10 #11: rewriting as the same integral. -/
theorem rubi4510r11_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule11.conditions
      rule11.body rule11.result
      rule11.integrals := by
  intro env hcs t hF
  simp [rule11, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule11_fractional_real : rule11.HoldsF .real :=
  rubi4510r11_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule11_fractional_complex : rule11.HoldsF .complex :=
  rubi4510r11_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 4.5.10 #14: rewriting as the same integral. -/
theorem rubi4510r14_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule14.conditions
      rule14.body rule14.result
      rule14.integrals := by
  intro env _ t hF
  simp [rule14, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule14_fractional_real : rule14.HoldsF .real :=
  rubi4510r14_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule14_fractional_complex : rule14.HoldsF .complex :=
  rubi4510r14_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- 4.5.10 #12: pulling the integer powers through. -/
theorem rubi4510r12_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) :
    AntiderivRecHoldsF I P "x" rule12.conditions
      rule12.body rule12.result
      rule12.integrals := by
  intro env hcs t hF
  simp [rule12, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨N0, hi_n⟩, -, ⟨M0, hi_m⟩, -⟩ := hcs
  have hi_n := (I.toInt?_eq _ _).1 hi_n
  subst hi_n
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  obtain ⟨h1, h2, h3⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h2] with x h
    exact fc.csc_ne _ h
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.fn .csc (e + f * x) ≠ 0 := by
    intro x s0
    simp [fc.csc_eq, *]
  have z2 : ∀ x, I.sin (e + f * x) ≠ 0 → I.sin (e + f * x) ≠ 0 := by
    intro x s0
    exact s0
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → 
      b + a * I.sin (e + f * x) = (a + b * I.fn .csc (e + f * x)) * I.sin (e + f * x) := by
    intro x s0
    simp only [fc.csc_eq]
    field_simp
    ring
  have i1 : -(↑N0 : 𝕜) = ((-N0 : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [i1]
  simp only [K.pow_int]
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, h1, h3] with x s0 h1x h3x
      first
        | exact h1x
        | (rw [e1 x s0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h3x) (z2 x s0)))
        | (rw [e1 x s0]; exact Or.inl (zpow_ne_zero _ (mul_ne_zero (K.ne_zero _ _ h3x) (z2 x s0))))
        | exact K.int_defined _ _ (by simp [*])
  have s0 := hs.self_of_nhds
  have h1t := K.ne_zero _ _ h1.self_of_nhds
  have h3t := K.ne_zero _ _ h3.self_of_nhds
  refine h.congr_deriv ?_
  rw [e1 t s0]
  generalize a + b * I.fn .csc (e + f * t) = B1 at *
  clear h
  simp only [fc.csc_eq] at *
  generalize I.sin (e + f * t) = sn at *
  simp only [mul_zpow, zpow_neg]
  field_simp

theorem rule12_fractional_real : rule12.HoldsF .real :=
  rubi4510r12_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real

theorem rule12_fractional_complex : rule12.HoldsF .complex :=
  rubi4510r12_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex

/-- 4.5.10 #10: the prefactor `(b sin)ⁿ (b csc)ⁿ` is locally constant. -/
theorem rule10_fractional_real : rule10.HoldsF .real := by
  have K := PowerCalc.real
  have A := PowerAlg.real
  have fc := FunCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule10.conditions
    rule10.body rule10.result
      rule10.integrals
  intro env hcs t hF
  simp [rule10, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨h2, h1, hd⟩ := hF
  simp only [fc.csc_eq] at *
  have hn : ∀ᶠ x in 𝓝 t, PowerExt.real.powDefined (b * Interp.real.sin (e + f * x)) n := hd.mono
    fun x h => by simpa using S4.real_def_inv h
  refine ⟨⟨h2, hn, hn.mono fun x h => Or.inl (A.ne_zero _ _ h)⟩, fun Φ h => ⟨⟨hn, h1, hd⟩, ?_⟩⟩
  have hp := S4.real_pair (u := fun v => Interp.real.sin (e + f * v))
    (chain (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul f).const_add e))
    hn.self_of_nhds hd.self_of_nhds
  refine S4.const_mul_d hp h ?_
  have n1 := A.ne_zero _ _ hn.self_of_nhds
  generalize PowerExt.real.pow (b * Interp.real.sin (e + f * t)) n = W at n1 ⊢
  field_simp

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S4_5_10.rule8
  _root_.OSR.Rubi.S4_5_1_2.rule50
  _root_.OSR.Rubi.S4_5_10.rule5
  _root_.OSR.Rubi.S4_5_10.rule7
  _root_.OSR.Rubi.S4_5_10.rule9_listRule9
  _root_.OSR.Rubi.S4_5_1_2.rule2
  _root_.OSR.Rubi.S4_5_1_2.rule23
  _root_.OSR.Rubi.S4_5_1_2.rule51_listRule50
  _root_.OSR.Rubi.S4_5_1_2.rule54
  _root_.OSR.Rubi.S4_5_1_4.rule3_listRule3
  _root_.OSR.Rubi.S4_5_10.rule6
  _root_.OSR.Rubi.S4_5_1_2.rule1
  _root_.OSR.Rubi.S4_5_1_2.rule53
  _root_.OSR.Rubi.S4_5_1_2.rule7
  _root_.OSR.Rubi.S4_5_11.rule17_x
  _root_.OSR.Rubi.S4_5_11.rule18
  _root_.OSR.Rubi.S4_5_1_2.rule26
  _root_.OSR.Rubi.S4_5_1_2.rule55
  _root_.OSR.Rubi.S4_5_1_2.rule56
  _root_.OSR.Rubi.S4_5_1_3.rule4
  _root_.OSR.Rubi.S4_5_1_1.rule10
  _root_.OSR.Rubi.S4_5_1_1.rule12
  _root_.OSR.Rubi.S4_5_1_1.rule17
  _root_.OSR.Rubi.S4_5_1_1.rule20
  _root_.OSR.Rubi.S4_5_1_3.rule5
  _root_.OSR.Rubi.S4_5_1_4.rule10
  _root_.OSR.Rubi.S4_5_1_2.rule36
  _root_.OSR.Rubi.S4_5_1_2.rule37
  _root_.OSR.Rubi.S4_5_1_2.rule75
  _root_.OSR.Rubi.S4_5_1_2.rule78
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.5.10 #5: lowering `m` by 1. -/
theorem rubi4510r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" rule5_nondegenerate.conditions
      rule5_nondegenerate.body
      rule5_nondegenerate.result rule5_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule5_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨-, hn1⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hbk := hb2.mono fun x h => cotd _ h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb2.self_of_nhds
  refine (((((K.hasDerivAt_comp' (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).mul hco).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb10]
  generalize P.pow (c + d * t) m = U
  have hsc := cscr (e + f * t) hb2.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz1 : c + d * t = z1 at *
  field_simp
  subst hz1
  clear hn1 hb10
  grind

theorem rule5_nondegenerate_fractional_real : rule5_nondegenerate.HoldsF .real :=
  rubi4510r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq Toolkit.hasDerivAt_real_csc_linear

theorem rule5_nondegenerate_fractional_complex : rule5_nondegenerate.HoldsF .complex :=
  rubi4510r5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq Toolkit.hasDerivAt_complex_csc_linear

/-- 4.5.10 #6: lowering `n` by 2. -/
theorem rubi4510r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" rule6_nondegenerate.conditions
      rule6_nondegenerate.body
      rule6_nondegenerate.result rule6_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule6_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨-, hn1, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hg1 : ¬f ^ 2 = 0 := by grind
  have hg2 : ¬n + -2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((((((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _).mul hco).mul
    (K.hasDerivAt_comp' (f := fun v => b * I.fn Op1.csc (e + f * v)) hb2n.self_of_nhds
    ((hcs').const_mul _))).mul_const _).neg).add ((((K.hasDerivAt_comp'
    (f := fun v => b * I.fn Op1.csc (e + f * v)) hb2n.self_of_nhds ((hcs').const_mul _)).const_mul
    _).mul_const _).neg)).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_two _ hb20]
  generalize P.pow (b * I.fn Op1.csc (e + f * t)) n = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : b * cn = z2 at *
  generalize hw1 : n + -1 = w1 at *
  generalize hw2 : n + -2 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hg1 hg2 hb20
  grind

theorem rule6_nondegenerate_fractional_real : rule6_nondegenerate.HoldsF .real :=
  rubi4510r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq Toolkit.hasDerivAt_real_csc_linear

theorem rule6_nondegenerate_fractional_complex : rule6_nondegenerate.HoldsF .complex :=
  rubi4510r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq Toolkit.hasDerivAt_complex_csc_linear

/-- 4.5.10 #7: splitting into two integrals. -/
theorem rubi4510r7Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivRecHoldsF I P "x" rule7_nondegenerate.conditions
      rule7_nondegenerate.body
      rule7_nondegenerate.result rule7_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule7_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨-, hn1, -, hn2, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hbk := hb2.mono fun x h => cotd _ h
  have hb3n := hb3.mono fun x h => K.defined_add_neg_two h
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬f ^ 2 = 0 := by grind
  have hg2 : ¬n + -2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb2.self_of_nhds
  refine (((((((((K.hasDerivAt_comp' (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).mul hco).mul
    (K.hasDerivAt_comp' (f := fun v => b * I.fn Op1.csc (e + f * v)) hb3n.self_of_nhds
    ((hcs').const_mul _))).mul_const _).neg).add (((((K.hasDerivAt_comp' (f := fun v => c + d * v)
    hb1m.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).mul
    (K.hasDerivAt_comp' (f := fun v => b * I.fn Op1.csc (e + f * v)) hb3n.self_of_nhds
    ((hcs').const_mul _))).mul_const _).neg)).add (h1.const_mul _)).add
    (h2.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_two _ hb30, K.pow_add_neg_one _ hb10, K.pow_add_neg_two _ hb10]
  generalize P.pow (b * I.fn Op1.csc (e + f * t)) n = W
  generalize P.pow (c + d * t) m = U
  have hsc := cscr (e + f * t) hb2.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz3 : b * cn = z3 at *
  generalize hw1 : n + -1 = w1 at *
  generalize hw2 : n + -2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz3
  clear hn1 hn2 hn3 hg1 hg2 hb10 hb30
  grind

theorem rule7_nondegenerate_fractional_real : rule7_nondegenerate.HoldsF .real :=
  rubi4510r7Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq Toolkit.hasDerivAt_real_csc_linear

theorem rule7_nondegenerate_fractional_complex : rule7_nondegenerate.HoldsF .complex :=
  rubi4510r7Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq Toolkit.hasDerivAt_complex_csc_linear

/-- 4.5.10 #8: raising `n` by 2. -/
theorem rubi4510r8Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    AntiderivRecHoldsF I P "x" rule8_nondegenerate.conditions
      rule8_nondegenerate.body
      rule8_nondegenerate.result rule8_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule8_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨-, hn1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2q := hb2.mono fun x h => K.defined_add_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  have hg3 : ¬n = 0 := by grind
  have hg4 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.2.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  have hcs' := Toolkit.hasDerivAt_interp_csc_linear trig tri.2.2.1 e f t hs0
  refine (((((K.hasDerivAt_comp' (f := fun v => b * I.fn Op1.csc (e + f * v)) hb2.self_of_nhds
    ((hcs').const_mul _)).const_mul _).mul_const _).add
    ((((((hasDerivAt_id' t).const_mul _).const_add _).mul hc).mul
    (K.hasDerivAt_comp' (f := fun v => b * I.fn Op1.csc (e + f * v)) hb2p.self_of_nhds
    ((hcs').const_mul _))).mul_const _)).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_two _ hb20]
  generalize P.pow (b * I.fn Op1.csc (e + f * t)) n = V
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear trig
  field_simp
  clear hn1 hn2 hg1 hg2 hg3 hg4 hb20 hb2c tri hs0
  grind

theorem rule8_nondegenerate_fractional_real : rule8_nondegenerate.HoldsF .real :=
  rubi4510r8Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients

theorem rule8_nondegenerate_fractional_complex : rule8_nondegenerate.HoldsF .complex :=
  rubi4510r8Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients

/-- 4.5.10 #9: splitting into two integrals. -/
theorem rubi4510r9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    AntiderivRecHoldsF I P "x" rule9_nondegenerate.conditions
      rule9_nondegenerate.body
      rule9_nondegenerate.result rule9_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule9_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨-, -, hn1, hn2⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb3q := hb3.mono fun x h => K.defined_add_two h
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hb3p := hb3.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  have hg3 : ¬n = 0 := by grind
  have hg4 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb30 (by simp [tri.2.2.1, h])
  have hb3c := left_ne_zero_of_mul hb30
  have hcs' := Toolkit.hasDerivAt_interp_csc_linear trig tri.2.2.1 e f t hs0
  refine (((((((K.hasDerivAt_comp' (f := fun v => c + d * v) hb1m.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).mul
    (K.hasDerivAt_comp' (f := fun v => b * I.fn Op1.csc (e + f * v)) hb3.self_of_nhds
    ((hcs').const_mul _))).mul_const _).add ((((K.hasDerivAt_comp' (f := fun v => c + d * v)
    hb1.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _)).mul hc).mul
    (K.hasDerivAt_comp' (f := fun v => b * I.fn Op1.csc (e + f * v)) hb3p.self_of_nhds
    ((hcs').const_mul _))).mul_const _)).add (h1.const_mul _)).add
    ((h2.const_mul _).neg)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb10, K.pow_add_one _ hb30, K.pow_add_two _ hb30, K.pow_add_neg_two _
    hb10]
  generalize P.pow (b * I.fn Op1.csc (e + f * t)) n = W
  generalize P.pow (c + d * t) m = U
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : c + d * t = z1 at *
  clear trig
  field_simp
  subst hz1
  clear hn1 hn2 hg1 hg2 hg3 hg4 hb10 hb30 hb3c tri hs0
  grind

theorem rule9_nondegenerate_fractional_real : rule9_nondegenerate.HoldsF .real :=
  rubi4510r9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients

theorem rule9_nondegenerate_fractional_complex : rule9_nondegenerate.HoldsF .complex :=
  rubi4510r9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule15_fractional_real : rule15.HoldsF .real :=
  antiderivRecHoldsF_self (by decide)

theorem rule15_fractional_complex : rule15.HoldsF .complex :=
  antiderivRecHoldsF_self (by decide)

theorem rule16_fractional_real : rule16.HoldsF .real :=
  antiderivRecHoldsF_self (by decide)

theorem rule16_fractional_complex : rule16.HoldsF .complex :=
  antiderivRecHoldsF_self (by decide)

end

end OSR.Rubi.S4_5_10

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S4_5_10.rule5_complex : OSR.Rubi.S4_5_10.rule5.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_5_10.rule5_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_10.rule5, OSR.Rubi.S4_5_10.rule5_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_10.rule5_nondegenerate_complex

theorem OSR.Rubi.S4_5_10.rule5_fractional_complex : OSR.Rubi.S4_5_10.rule5.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_5_10.rule5_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_10.rule5, OSR.Rubi.S4_5_10.rule5_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_10.rule5_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_5_10.rule5_fractional_real : OSR.Rubi.S4_5_10.rule5.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_5_10.rule5_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_10.rule5, OSR.Rubi.S4_5_10.rule5_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_10.rule5_nondegenerate_fractional_real

theorem OSR.Rubi.S4_5_10.rule5_real : OSR.Rubi.S4_5_10.rule5.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_5_10.rule5_nondegenerate) rfl []
    (by simp [OSR.Rubi.S4_5_10.rule5, OSR.Rubi.S4_5_10.rule5_nondegenerate]) (by simp)
    OSR.Rubi.S4_5_10.rule5_nondegenerate_real

theorem OSR.Rubi.S4_5_10.rule6_fractional_complex : OSR.Rubi.S4_5_10.rule6.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_5_10.rule6_nondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [OSR.Rubi.S4_5_10.rule6, OSR.Rubi.S4_5_10.rule6_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [OSR.Rubi.S4_5_10.rule6])
      have h1 := h (.ne (.var "n") (.int 2)) (by simp [OSR.Rubi.S4_5_10.rule6])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_5_10.rule6])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_5_10.rule6_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_5_10.rule6_fractional_real : OSR.Rubi.S4_5_10.rule6.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_5_10.rule6_nondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [OSR.Rubi.S4_5_10.rule6, OSR.Rubi.S4_5_10.rule6_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [OSR.Rubi.S4_5_10.rule6])
      have h1 := h (.ne (.var "n") (.int 2)) (by simp [OSR.Rubi.S4_5_10.rule6])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_5_10.rule6])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_5_10.rule6_nondegenerate_fractional_real

theorem OSR.Rubi.S4_5_10.rule6_real : OSR.Rubi.S4_5_10.rule6.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_5_10.rule6_nondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [OSR.Rubi.S4_5_10.rule6, OSR.Rubi.S4_5_10.rule6_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [OSR.Rubi.S4_5_10.rule6])
      have h1 := h (.ne (.var "n") (.int 2)) (by simp [OSR.Rubi.S4_5_10.rule6])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_5_10.rule6])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_5_10.rule6_nondegenerate_real

theorem OSR.Rubi.S4_5_10.rule7_fractional_complex : OSR.Rubi.S4_5_10.rule7.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_5_10.rule7_nondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [OSR.Rubi.S4_5_10.rule7, OSR.Rubi.S4_5_10.rule7_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [OSR.Rubi.S4_5_10.rule7])
      have h1 := h (.ne (.var "n") (.int 2)) (by simp [OSR.Rubi.S4_5_10.rule7])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_5_10.rule7])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_5_10.rule7_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_5_10.rule7_fractional_real : OSR.Rubi.S4_5_10.rule7.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_5_10.rule7_nondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [OSR.Rubi.S4_5_10.rule7, OSR.Rubi.S4_5_10.rule7_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [OSR.Rubi.S4_5_10.rule7])
      have h1 := h (.ne (.var "n") (.int 2)) (by simp [OSR.Rubi.S4_5_10.rule7])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_5_10.rule7])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_5_10.rule7_nondegenerate_fractional_real

theorem OSR.Rubi.S4_5_10.rule7_real : OSR.Rubi.S4_5_10.rule7.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_5_10.rule7_nondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [OSR.Rubi.S4_5_10.rule7, OSR.Rubi.S4_5_10.rule7_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [OSR.Rubi.S4_5_10.rule7])
      have h1 := h (.ne (.var "n") (.int 2)) (by simp [OSR.Rubi.S4_5_10.rule7])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_5_10.rule7])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_5_10.rule7_nondegenerate_real

theorem OSR.Rubi.S4_5_10.rule8_fractional_complex : OSR.Rubi.S4_5_10.rule8.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_5_10.rule8_nondegenerate) rfl [(.ne (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S4_5_10.rule8, OSR.Rubi.S4_5_10.rule8_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S4_5_10.rule8])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_5_10.rule8])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_5_10.rule8_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_5_10.rule8_fractional_real : OSR.Rubi.S4_5_10.rule8.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_5_10.rule8_nondegenerate) rfl [(.ne (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S4_5_10.rule8, OSR.Rubi.S4_5_10.rule8_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S4_5_10.rule8])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_5_10.rule8])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_5_10.rule8_nondegenerate_fractional_real

theorem OSR.Rubi.S4_5_10.rule8_real : OSR.Rubi.S4_5_10.rule8.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_5_10.rule8_nondegenerate) rfl [(.ne (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S4_5_10.rule8, OSR.Rubi.S4_5_10.rule8_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S4_5_10.rule8])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_5_10.rule8])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_5_10.rule8_nondegenerate_real

theorem OSR.Rubi.S4_5_10.rule9_listRule9_fractional_complex : OSR.Rubi.S4_5_10.rule9_listRule9.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_5_10.rule9_nondegenerate) rfl [(.ne (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S4_5_10.rule9_listRule9, OSR.Rubi.S4_5_10.rule9_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S4_5_10.rule9_listRule9])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_5_10.rule9_listRule9])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_5_10.rule9_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_5_10.rule9_listRule9_fractional_real : OSR.Rubi.S4_5_10.rule9_listRule9.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_5_10.rule9_nondegenerate) rfl [(.ne (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S4_5_10.rule9_listRule9, OSR.Rubi.S4_5_10.rule9_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S4_5_10.rule9_listRule9])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_5_10.rule9_listRule9])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_5_10.rule9_nondegenerate_fractional_real

theorem OSR.Rubi.S4_5_10.rule9_listRule9_real : OSR.Rubi.S4_5_10.rule9_listRule9.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_5_10.rule9_nondegenerate) rfl [(.ne (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S4_5_10.rule9_listRule9, OSR.Rubi.S4_5_10.rule9_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S4_5_10.rule9_listRule9])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_5_10.rule9_listRule9])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_5_10.rule9_nondegenerate_real
