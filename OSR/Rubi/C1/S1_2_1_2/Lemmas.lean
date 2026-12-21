module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.QuadraticToolkit
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rewrite
public import OSR.Rubi.C1.S1_2_1_2.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.AffineTransfer
public import OSR.Toolkit.IntegrationRec47
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Section1_2_1_2
public import OSR.Toolkit.Statements.AffineTransfer
public import OSR.Toolkit.Statements.LinearParts
public import OSR.Toolkit.Statements.MixedTransfer
public import OSR.Toolkit.Statements.PolynomialEndpoints
public import OSR.Toolkit.Statements.QuadraticHermite
public import OSR.Toolkit.Statements.TrinomialWeight

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.2: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_1_2

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.FractionalPower.CondF _root_.OSR.FractionalPower.DefinedF _root_.OSR.FractionalPower.evalF _root_.OSR.FractionalPower.PowerExt.real _root_.OSR.FractionalPower.PowerExt.complex _root_.OSR.Interp.real
  _root_.OSR.Interp.complex Function.update _root_.OSR.Toolkit.Statements.trinomialWeight_coeff _root_.OSR.Toolkit.Statements.trinomialWeight_weight
  _root_.OSR.Toolkit.Statements.trinomial _root_.OSR.Toolkit.Statements.xn _root_.OSR.Toolkit.Statements.total _root_.OSR.Rubi.S1_2_1_2.rule1

theorem int_two {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] :
    intValue? (2 : 𝕜) = some 2 := (intValue?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

set_option maxHeartbeats 600000 in
theorem cubic_holds [CharZero 𝕜] (C : Calc I) (cs : List Cond) (hc : Cond.eq (.var "p") (.int 1) ∈ cs) :
    AntiderivHoldsUnder I "x" cs listRule13_linearTimesTrinomialPowerCubic.body Toolkit.Statements.cubicPrimitive := by
  refine antideriv_open C _ _ ?_
  intro env hcs t _
  have ep := hcs _ hc
  norm_num [Cond.Holds, Defined, eval] at ep
  have two : I.toInt? (2 : 𝕜) = some 2 := (I.toInt?_eq _ _).mpr (by simp)
  have one : I.toInt? (1 : 𝕜) = some 1 := (I.toInt?_eq _ _).mpr (by simp)
  refine ⟨?_, ?_, ?_⟩
  all_goals norm_num [listRule13_linearTimesTrinomialPowerCubic, Toolkit.Statements.cubicPrimitive, Toolkit.Statements.quadratic, Toolkit.Statements.linearParts_affine, Ok, d, Defined, eval, Expr.varList, ep, one, two]
  ring

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

set_option maxHeartbeats 900000 in
theorem raiseQuadratic (C : Calc I) (cs : List Cond)
    (hc : Cond.ne (.var "p") (.int (-1)) ∈ cs) (hd : Cond.ne Toolkit.Statements.disc (.int 0) ∈ cs) :
    AntiderivRecHolds I "x" cs listRule13_linearTimesTrinomialPowerHermite.body listRule13_linearTimesTrinomialPowerHermite.result listRule13_linearTimesTrinomialPowerHermite.integrals := by
  refine antiderivRec_open C _ Toolkit.Statements.leading Toolkit.Statements.raisedQ Toolkit.Statements.quadraticHermite_coeff (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  have hg := hcs _ hd
  have hne := hcs _ hc
  norm_num [Toolkit.Statements.disc, Cond.Holds, Defined, eval] at hg hne
  have h1 : env "p" + 1 ≠ 0 := fun h => hne (eq_neg_of_add_eq_zero_left h)
  have h0 := hF.self_of_nhds
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [listRule13_linearTimesTrinomialPowerHermite, Toolkit.Statements.quadratic, Defined, eval, hp] at h0
  have two : I.toInt? (2 : 𝕜) = some 2 := (I.toInt?_eq _ _).mpr (by simp)
  have one : I.toInt? (1 : 𝕜) = some 1 := (I.toInt?_eq _ _).mpr (by simp)
  norm_num [listRule13_linearTimesTrinomialPowerHermite, Toolkit.Statements.quadratic, Toolkit.Statements.linearParts_affine, Defined, eval, hp, two] at h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [listRule13_linearTimesTrinomialPowerHermite, Toolkit.Statements.quadratic, Toolkit.Statements.linearParts_affine, Toolkit.Statements.leading, Toolkit.Statements.quadraticHermite_coeff, Toolkit.Statements.reciprocal, Toolkit.Statements.sTerm, Toolkit.Statements.tTerm,
    Toolkit.Statements.disc, Toolkit.Statements.raisedQ, Toolkit.Statements.increment, Defined, Ok, d, eval, Expr.varList, hp, Toolkit.affineTransfer_readNext hp, Toolkit.affineTransfer_readInv, two, one, h1, hg]
  all_goals try solve | grind -ring
  rw [Toolkit.raisePower _ p h0]
  generalize (env "a" + env "b" * t + env "c" * t^2)^p = P
  rw [mul_right_comm _ (_⁻¹ * _⁻¹), ← add_mul, ← mul_inv_rev, ← div_eq_mul_inv,
    eq_div_iff (mul_ne_zero h1 hg)]
  ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Helpers.integrationRec47_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.Helpers.integrationRec47_repo, locator := legacy, revision := some Toolkit.Helpers.integrationRec47_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- With `c < 0`, a positive `b x + c x²` has `b x > 0`, and splits as `b x (1 + c x / b)`. -/
theorem split_q {b c x : ℝ} (hc : c < 0) (hQ : 0 < b * x + c * x ^ 2) :
    b ≠ 0 ∧ 0 < b * x ∧ 0 < 1 + c * b⁻¹ * x ∧ b * x + c * x ^ 2 = b * x * (1 + c * b⁻¹ * x) := by
  have h1 : c * x ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc.le (sq_nonneg x)
  have hbx : 0 < b * x := by linarith
  have hb : b ≠ 0 := by rintro rfl; simp at hbx
  have e : b * x + c * x ^ 2 = b * x * (1 + c * b⁻¹ * x) := by field_simp
  refine ⟨hb, hbx, pos_of_mul_pos_right (e ▸ hQ) hbx.le, e⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

theorem rootPower_real : Toolkit.RootPower Interp.real PowerExt.real := by
  intro u h
  have hu : 0 < u := by
    rcases h with ⟨n, hn, -⟩ | h | ⟨-, n, hn⟩
    · exact absurd ((Interp.real.toInt?_eq _ _).1 hn) (Toolkit.three_halves_not_int n)
    · exact h
    · exact absurd hn (Toolkit.three_halves_not_int n)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  refine ⟨Or.inl hu, ⟨h2, hu.le⟩, (Real.rpow_pos_of_pos hu _).ne', fun v => ?_⟩
  change Real.sqrt v = v ^ (2⁻¹ : ℝ)
  rw [Real.sqrt_eq_rpow, one_div]

theorem rootPower_complex : Toolkit.RootPower Interp.complex PowerExt.complex := by
  intro u h
  have hu : u ∈ Complex.slitPlane := by
    rcases h with ⟨n, hn, -⟩ | h | ⟨-, n, hn⟩
    · exact absurd ((Interp.complex.toInt?_eq _ _).1 hn) (Toolkit.three_halves_not_int n)
    · exact h
    · exact absurd hn (Toolkit.three_halves_not_int n)
  have h2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  refine ⟨Or.inl hu, ⟨h2, Or.inl hu⟩, ?_, fun v => rfl⟩
  change u ^ (2⁻¹ : ℂ) ≠ 0
  simp [Complex.cpow_eq_zero_iff, Complex.slitPlane_ne_zero hu]

omit [CharZero 𝕜] in
/-- With one residual, a result undefined where the integrand is defined refutes the rule. -/
theorem undefinedResult (I : Interp 𝕜) (F G H : Expr) (cs : List Cond)
    (env : String → 𝕜) (t : 𝕜) (hcs : ∀ c ∈ cs, c.Holds I env)
    (hF : ∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) F)
    (hG : ∀ Φ, ¬ Defined I (recEnv env ["I1"] Φ "x" t) G) :
    ¬ AntiderivRecHolds I "x" cs F G [("I1", H)] := by
  let k := eval I (Function.update env "x" t) H
  apply not_antiderivRecHolds_result (ints := [("I1", H)]) env t hcs hF (fun _ z => k * z) _ (hG _)
  intro i hi
  simp only [List.mem_singleton] at hi
  subst i
  simpa [k] using (hasDerivAt_id' t).const_mul k

theorem real_lt (a b : ℝ) : Interp.real.lt a b ↔ a < b := Iff.rfl

theorem complex_lt (a b : ℂ) :
    Interp.complex.lt a b ↔ a.im = 0 ∧ b.im = 0 ∧ a.re < b.re := Iff.rfl

theorem order_real : ∀ m p : ℝ, Interp.real.lt 0 p → Interp.real.lt (-1) m ∨ m = -1 →
    m + 2 * p + 1 ≠ 0 := by
  intro m p hp hm h
  replace hp : 0 < p := hp
  rcases hm with hm | rfl
  · replace hm : -1 < m := hm
    linarith
  · linarith

theorem order_complex : ∀ m p : ℂ, Interp.complex.lt 0 p →
    Interp.complex.lt (-1) m ∨ m = -1 → m + 2 * p + 1 ≠ 0 := by
  intro m p hp hm h
  have hp' : 0 < p.re := by simpa using hp.2.2
  have h' := congrArg Complex.re h
  simp at h'
  rcases hm with hm | rfl
  · have hm' : -1 < m.re := by simpa using hm.2.2
    linarith
  · simp at h'
    linarith

end

end OSR.Rubi.S1_2_1_2
