module

public import OSR.IntegrationFindings
public import OSR.RecLin
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Small identities for powers and quotients, and the sign of a cubic under a root -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem zpow_two_mul (A : 𝕜) (q : ℤ) : A ^ (2 * q) = (A ^ 2) ^ q := by
  rw [zpow_mul]; norm_cast

theorem zpow_three_mul (A : 𝕜) (q : ℤ) : A ^ (3 * q) = (A ^ 3) ^ q := by
  rw [zpow_mul]; norm_cast

end

end OSR.Toolkit

namespace OSR.Lp48AlgebraKernels

section
open OSR OSR.Calculus
variable {K : Type*} [Field K]

theorem expand_scaled (a b c d e X : K) :
    e*(a+b*X)*(c+d*X)=a*c*e+(b*c+a*d)*e*X+b*d*e*X^2 := by ring

theorem opposite (a b c d X : K) (hb : b≠0) (rel : b*c+a*d=0) :
    (a+b*X)*(c+d*X)= -a^2*d*b⁻¹ + b*d*X^2 := by
  field_simp [hb]
  linear_combination (a+b*X)*rel

end

end OSR.Lp48AlgebraKernels

namespace OSR.Toolkit

section
open OSR OSR.Calculus
open Lean.Parser.Tactic
variable {K : Type} [NontriviallyNormedField K]

theorem affine_ratio {F : Type*} [Field F] {a b c d e y : F}
    (rel : b*c+ -(a*d) = 0) (hd : d≠0) (den : c+d*y≠0) :
    e*(a+b*y)*(c+d*y)⁻¹ = b*e*d⁻¹ := by
  apply (mul_right_injective₀ (mul_ne_zero hd den))
  calc
    d*(c+d*y)*(e*(a+b*y)*(c+d*y)⁻¹) = e*(a*d+b*d*y) := by
      field_simp [den]
    _ = e*(b*c+b*d*y) := by rw [show a*d=b*c by linear_combination -rel]
    _ = d*(c+d*y)*(b*e*d⁻¹) := by field_simp [hd]

def _root_.OSR.Handoff.Lp47AlgebraProofs.Helpers.multiplier : Expr := .pow (.app2 .mul (.app2 .mul (.var "b") (.var "e"))
  (.pow (.var "d") (.int (-1)))) (.var "p")

end

end OSR.Toolkit

namespace OSR.Lp49AlgebraKernels

section
open OSR OSR.Calculus Filter Topology
variable {K : Type*} [Field K]

theorem reduce_quadratic (a b A B C v : K) (rel : A*b^2+ -(a*b*B)+a^2*C=0) :
    b^2*(A+B*v+C*v^2)=(a+b*v)*(b*B+ -(a*C)+b*C*v) := by linear_combination rel

end

end OSR.Lp49AlgebraKernels

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.Lp48AlgebraKernels OSR.Lp49AlgebraKernels
open Lean.Parser.Tactic
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

def _root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff1 : Expr := .app2 .mul (.int (1)) (.pow (.pow (.var "b") (.var "m")) (.int (-1)))

def _root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff3 : Expr := .app2 .mul (.int (1)) (.pow (.pow (.var "b") (.int (2))) (.int (-1)))

def _root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff4 : Expr := .pow (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))) (.pow (.var "d") (.int (-1)))) (.var "m")

end

section
open OSR OSR.Calculus Filter Topology

theorem cubic_radicand_pos {a b c d t : ℝ} (hc : b*c^3 - a*d^3 ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, 0 ≤ a + b*v^3) : 0 < a+b*t^3 := by
  by_contra! hz
  have ht := le_antisymm hz h.self_of_nhds
  have hb : b ≠ 0 := by
    intro hzero
    simp [hzero] at ht hc
    exact hc.1 ht
  obtain ⟨ε, he, hh⟩ := Metric.eventually_nhds_iff.mp h
  have mono : StrictMono (fun v : ℝ => v^3) := (by decide : Odd 3).strictMono_pow
  rcases lt_or_gt_of_ne hb with hn | hp
  · have hv := hh (y := t+ε/2) (by rw [Real.dist_eq]; rw [show t+ε/2-t=ε/2 by ring, abs_of_pos (by positivity : 0<ε/2)]; linarith)
    have hh' := mul_lt_mul_of_neg_left (mono (show t<t+ε/2 by linarith)) hn
    linarith
  · have hv := hh (y := t-ε/2) (by rw [Real.dist_eq]; rw [show t-ε/2-t= -(ε/2) by ring, abs_neg, abs_of_pos (by positivity : 0<ε/2)]; linarith)
    have hh' := mul_lt_mul_of_pos_left (mono (show t-ε/2<t by linarith)) hp
    linarith

end

end OSR.Toolkit
