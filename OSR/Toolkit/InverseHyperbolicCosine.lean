module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import OSR.Rubi.C7.S7_1_4.Proofs1
public import OSR.Rubi.C7.S7_2_4.Stated

@[expose] public section
noncomputable section

/-! Lemmas shared by the proofs of the inverse hyperbolic cosine sections. -/

set_option linter.unusedSimpArgs false

namespace OSR.Toolkit

section
open Filter Topology

/-- Any open interval in the input domain of arcosh(cx) avoids its endpoint. -/
theorem one_lt_mul_of_eventually_one_le {c t : ℝ} (h : ∀ᶠ v in 𝓝 t, 1 ≤ c*v) : 1 < c*t := by
  rcases h.self_of_nhds.lt_or_eq with hp | he
  · exact hp
  · have hmin : IsLocalMin (fun v : ℝ => c*v) t := by
      change ∀ᶠ v in 𝓝 t, c*t ≤ c*v
      simpa only [← he] using h
    have hc := hmin.hasDerivAt_eq_zero ((hasDerivAt_id t).const_mul c)
    simp only [mul_one] at hc
    simp [hc] at he

end

end OSR.Toolkit

namespace OSR.Next2

section
open Filter Topology

theorem arcosh_affine {a b c t : ℝ} (ht : 1 < c*t) :
    HasDerivAt (fun v => a+b*Real.arcosh (c*v))
      (b*c*(Real.sqrt (1+c*t)*Real.sqrt (-1+c*t))⁻¹) t := by
  have hp : 0 ≤ 1+c*t := by linarith
  have hroot : Real.sqrt ((c*t)^2-1) = Real.sqrt (1+c*t)*Real.sqrt (-1+c*t) := by
    rw [← Real.sqrt_mul hp]; congr 1; ring
  have hd := ((RealDerivatives.arcosh_strict ht).hasDerivAt.comp t ((hasDerivAt_id t).const_mul c)).const_mul b
  apply (hd.const_add a).congr_deriv
  rw [hroot]
  ring

end

end OSR.Next2

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

/-- A bound `1 ≤ c + d w` holding near `t` holds strictly at `t` when `d ≠ 0`. -/
theorem one_lt_linear_of_eventually_one_le {c d t : ℝ} (hd : d ≠ 0)
    (h : ∀ᶠ w in 𝓝 t, 1 ≤ c + d * w) : 1 < c + d * t := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp h
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · have h1 := hball (y := t + ε / 2) (by
      rw [Real.dist_eq, show t + ε / 2 - t = ε / 2 by ring, abs_of_pos (by linarith)]; linarith)
    nlinarith
  · have h1 := hball (y := t - ε / 2) (by
      rw [Real.dist_eq, show t - ε / 2 - t = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
      linarith)
    nlinarith

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_7_2_4_r19 with non-degeneracy conditions (numerically checked) -/
def rubi724r19Nondeg : CRule where
  id := "integration.rubi_7_2_4_r19_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d1") (.var "d2")) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.pow (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.pow (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x"))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.var "p")) (.int (-1))))) (.app2 .mul (.pow (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.var "p")) (.pow (.pow (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.var "p")) (.int (-1))))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.pow (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "c", "d1", "e1", "d2", "e2", "f", "p", "m", "n"]
  conditions := [.eq (.var "e1") (.app2 .mul (.var "c") (.var "d1")),
    .eq (.var "e2") (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d2")),
    .gt (.var "n") (.int 0),
    .int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d1") (.var "d2")) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 12349
  description := "RUBI 7.2.4 #19"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n:19" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n.m#19"

/-- integration.rubi_7_2_4_r3 with non-degeneracy conditions (numerically checked) -/
def rubi724r3Nondeg : CRule where
  id := "integration.rubi_7_2_4_r3_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.var "p")) (.pow (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.var "p"))) (.int (-1))))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "c", "d", "e", "p", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "n") (.int 0),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 12326
  description := "RUBI 7.2.4 #3"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n:3" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n.m#3"

/-- integration.rubi_7_2_4_r4 with non-degeneracy conditions (numerically checked) -/
def rubi724r4Nondeg : CRule where
  id := "integration.rubi_7_2_4_r4_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x"))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e1")) (.var "e2")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.pow (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x"))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.var "p")) (.int (-1))))) (.app2 .mul (.pow (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.var "p")) (.pow (.pow (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.var "p")) (.int (-1))))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "c", "d1", "e1", "d2", "e2", "p", "n"]
  conditions := [.eq (.var "e1") (.app2 .mul (.var "c") (.var "d1")),
    .eq (.var "e2") (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d2")),
    .gt (.var "n") (.int 0),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e1")) (.var "e2")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 12348
  description := "RUBI 7.2.4 #4"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n:4" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n.m#4"

/-- integration.rubi_7_2_4_r6 with non-degeneracy conditions (numerically checked) -/
def rubi724r6Nondeg : CRule where
  id := "integration.rubi_7_2_4_r6_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.var "p")) (.pow (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.var "p"))) (.int (-1))))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.pow (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "n") (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 12337
  description := "RUBI 7.2.4 #6"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n:6" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n.m#6"

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `arcosh (c x)` has derivative `c / (√(1 + c x) √(-1 + c x))` where `1 < c x`. -/
theorem hasDerivAt_arcosh_const_mul {c t : ℝ} (h : 1 < c * t) :
    HasDerivAt (fun w => Real.arcosh (c * w))
      (c * (Real.sqrt (1 + c * t) * Real.sqrt (-1 + c * t))⁻¹) t := by
  have hA := (Real.hasDerivAt_arcosh (x := c * t) h).comp t ((hasDerivAt_id' t).const_mul c)
  refine hA.congr_deriv ?_
  rw [show (c * t) ^ 2 - 1 = (1 + c * t) * (-1 + c * t) by ring,
    Real.sqrt_mul (by linarith)]
  ring

theorem real_mul_rpow_of {d c p x s : ℝ} (hx : 0 < s + c * x) (h : 0 < d ∨ ∃ k : ℤ, p = k) :
    (d * (s + c * x)) ^ p = d ^ p * (s + c * x) ^ p := by
  rcases h with h | ⟨k, rfl⟩
  · rw [Real.mul_rpow h.le hx.le]
  · simp only [Real.rpow_intCast, mul_zpow]

theorem real_rpow_add_half {u p : ℝ} (hu : 0 < u) : u ^ (p + 2⁻¹) = u ^ p * √u := by
  rw [Real.rpow_add hu, Real.sqrt_eq_rpow]
  norm_num

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem acoshLogWeight_no_residual (env:String→ℝ) (gs:∀ g∈Rubi.S7_2_4.rule8.conditions,g.Holds .real env)
    (w:ℝ) (H:Defined Interp.real (Function.update env "x" w) Rubi.S7_2_4.rule8.integrals[0]!.2) : False := by
  have g1:=gs _ (show Rubi.S7_2_4.rule8.conditions[1]! ∈ Rubi.S7_2_4.rule8.conditions by simp [Rubi.S7_2_4.rule8])
  norm_num [Rubi.S7_2_4.rule8,Defined,eval,Interp.real,Cond.Holds] at g1 H
  obtain ⟨j,hj⟩:=g1
  have J:∃ k,intValue? (env "p"+ -(1/2))=some k := by grind
  obtain ⟨k,hk⟩:=J
  exact lp52HyperBoundaries_shifted _ hj hk

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus Filter Topology

theorem acoshLogWeight_witness :
    (∀ g∈Rubi.S7_2_4.rule8.conditions,g.Holds .real (_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness true true)) ∧
    (∀ᶠ u in 𝓝 (2:ℝ),Defined Interp.real (Function.update (_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness true true) "x" u) Rubi.S7_2_4.rule8.body) ∧
    eval Interp.real (Function.update (_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness true true) "x" 2) Rubi.S7_2_4.rule8.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [Rubi.S7_2_4.rule8,Defined,eval,Interp.real,Cond.Holds,_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness]
  · filter_upwards [eventually_gt_nhds (by norm_num :(1:ℝ)<2)] with z lo
    have pos : 0<z := by linarith
    have q:0< -1+z^2 := by nlinarith [mul_pos (by linarith:0<z-1) (by linarith:0<z+1)]
    norm_num [Rubi.S7_2_4.rule8,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness,lo.le,pos.ne']
  · have av:0<1+Real.arcosh 2 := by linarith [Real.arcosh_nonneg (by norm_num : (1:ℝ)≤2)]
    norm_num [Rubi.S7_2_4.rule8,Defined,eval,Interp.real,_root_.OSR.Handoff.Lp52HyperBoundaries.Helpers.witness,av.ne']

end

section
open OSR.SymDeriv OSR.NextInv OSR OSR.Calculus OSR.IntegrationNum1 OSR.BinomialProducts Filter Topology
open Lean.Parser.Tactic

theorem strictLower {f : ℝ → ℝ} {u t slope : ℝ} (df : HasDerivAt f slope t)
    (ns : slope ≠ 0) (dom : ∀ᶠ w in 𝓝 t, u ≤ f w) : u < f t := by
  rcases dom.self_of_nhds.lt_or_eq with hl|he
  · exact hl
  · have hmin : IsLocalMin f t := by
      change ∀ᶠ w in 𝓝 t, f t ≤ f w
      rwa [← he]
    exact False.elim (ns (hmin.hasDerivAt_eq_zero df))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "envNorm" simpArgs (location)? : tactic
macro_rules
| `(tactic| envNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "sampleBounds" : tactic => `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

theorem rubi724r3Nondeg_admissible : Rubi.S7_1_4.Admits rubi724r3Nondeg (Rubi.S7_1_4.sample (0) (1) (-1)) := by
  constructor
  · intro c hc
    simp only [rubi724r3Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> envNorm [Cond.Holds, Defined, eval, Interp.real, Rubi.S7_1_4.sample]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    have ha : 0 ≤ Real.arsinh w := Real.arsinh_nonneg_iff.mpr (by linarith)
    envNorm [rubi724r3Nondeg, Defined, eval, Interp.real, Rubi.S7_1_4.sample]
    all_goals sampleBounds

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "envNorm" simpArgs (location)? : tactic
macro_rules
| `(tactic| envNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "sampleBounds" : tactic => `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

theorem rubi724r4Nondeg_admissible : Rubi.S7_1_4.Admits rubi724r4Nondeg (Rubi.S7_1_4.sample (0) (1) (1)) := by
  constructor
  · intro c hc
    simp only [rubi724r4Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> envNorm [Cond.Holds, Defined, eval, Interp.real, Rubi.S7_1_4.sample]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    have ha : 0 ≤ Real.arsinh w := Real.arsinh_nonneg_iff.mpr (by linarith)
    envNorm [rubi724r4Nondeg, Defined, eval, Interp.real, Rubi.S7_1_4.sample]
    all_goals sampleBounds

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "envNorm" simpArgs (location)? : tactic
macro_rules
| `(tactic| envNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "sampleBounds" : tactic => `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

theorem rubi724r6Nondeg_admissible : Rubi.S7_1_4.Admits rubi724r6Nondeg (Rubi.S7_1_4.sample (-3) (1) (-1)) := by
  constructor
  · intro c hc
    simp only [rubi724r6Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> envNorm [Cond.Holds, Defined, eval, Interp.real, Rubi.S7_1_4.sample]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    have ha : 0 ≤ Real.arsinh w := Real.arsinh_nonneg_iff.mpr (by linarith)
    envNorm [rubi724r6Nondeg, Defined, eval, Interp.real, Rubi.S7_1_4.sample]
    all_goals sampleBounds

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "envNorm" simpArgs (location)? : tactic
macro_rules
| `(tactic| envNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "sampleBounds" : tactic => `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

theorem rubi724r19Nondeg_admissible : Rubi.S7_1_4.Admits rubi724r19Nondeg (Rubi.S7_1_4.sample (-2) (1) (1)) := by
  constructor
  · intro c hc
    simp only [rubi724r19Nondeg, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> envNorm [Cond.Holds, Defined, eval, Interp.real, Rubi.S7_1_4.sample]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    have ha : 0 ≤ Real.arsinh w := Real.arsinh_nonneg_iff.mpr (by linarith)
    envNorm [rubi724r19Nondeg, Defined, eval, Interp.real, Rubi.S7_1_4.sample]
    all_goals sampleBounds

end

end OSR.Toolkit
