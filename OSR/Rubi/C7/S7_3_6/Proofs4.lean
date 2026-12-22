module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C7.S7_3.Lemmas
public import OSR.Rubi.C7.S7_3_6.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.InverseHyperbolicTangent
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.RealRule

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_3_6

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] (I : Interp K) (E : String → K)

theorem rule88_real : rule88.Holds .real := Toolkit.expRule _ .arctanh _

theorem rule88_complex : rule88.Holds .complex := Toolkit.expRule _ .arctanh _

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open Calculus

def rule84_exponential : CRule := { Toolkit.rubi733er78 with
  conditions := [(Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "m")), (.gt (Toolkit.Statements.Helpers.integrationBounds_z 0) (Toolkit.Statements.Helpers.integrationBounds_v "m")), (.gt (Toolkit.Statements.Helpers.integrationBounds_v "n") (Toolkit.Statements.Helpers.integrationBounds_z (-1))), (.gt (Toolkit.Statements.Helpers.integrationBounds_z 1) (Toolkit.Statements.Helpers.integrationBounds_v "n")),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)] }

def rule84 : CRule := { Toolkit.rubi736r78 with
  conditions := [(Cond.int (Toolkit.Statements.Helpers.integrationBounds_v "m")), (.gt (Toolkit.Statements.Helpers.integrationBounds_z 0) (Toolkit.Statements.Helpers.integrationBounds_v "m")), (.gt (Toolkit.Statements.Helpers.integrationBounds_v "n") (Toolkit.Statements.Helpers.integrationBounds_z (-1))), (.gt (Toolkit.Statements.Helpers.integrationBounds_z 1) (Toolkit.Statements.Helpers.integrationBounds_v "n")),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_zero _root_.OSR.Toolkit.intValue_one _root_.OSR.Toolkit.intValue_two _root_.OSR.Toolkit.intValue_three _root_.OSR.Toolkit.intValue_four _root_.OSR.Toolkit.iv5 _root_.OSR.Toolkit.iv6 _root_.OSR.Toolkit.iv7 _root_.OSR.Toolkit.iv8 _root_.OSR.Toolkit.iv9 _root_.OSR.Toolkit.iv10 _root_.OSR.Toolkit.iv11 _root_.OSR.Toolkit.iv12 _root_.OSR.Toolkit.intValue_neg_one _root_.OSR.Toolkit.intValue_neg_two _root_.OSR.Toolkit.intValue_neg_three _root_.OSR.Toolkit.intValue_neg_four _root_.OSR.Toolkit.intValue_neg_five _root_.OSR.Toolkit.intValue_neg_six _root_.OSR.Toolkit.intValue_neg_seven _root_.OSR.Toolkit.intValue_neg_eight _root_.OSR.Toolkit.intValue_neg_nine _root_.OSR.Toolkit.intValue_neg_ten _root_.OSR.Toolkit.intValue_neg_eleven _root_.OSR.Toolkit.intValue_neg_twelve _root_.OSR.Toolkit.intValue_ofNat _root_.OSR.Toolkit.intValue_neg_ofNat
open Calculus
open Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

end

/-! Substitutions with a factor that is constant over ℝ -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule80_fractional_real : CRule.HoldsF rule80 .real :=
  antiderivSubstHoldsF_const (by decide) fun env hc => by
    have hq : env "c" + env "a" ^ 2 * env "d" = 0 := by
      simpa [CondF, evalF, DefinedF, RealRule.pow_eq] using (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hm := RealRule.not_int (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have hc₀ : env "c" ≠ 0 := value_ne_zero (e := .var "c") (hc _ (List.mem_of_getElem? (i := 5) rfl))
    have ha : env "a" ≠ 0 := value_ne_zero (e := .var "a") (hc _ (List.mem_of_getElem? (i := 9) rfl))
    have hp : (∃ k : ℤ, env "p" = k) ∨ 0 < env "c" := (hc _ (List.mem_of_getElem? (i := 2) rfl)).imp RealRule.int fun h => by
      simpa [CondF, evalF, DefinedF, Interp.real] using h
    refine ⟨-env "c" ^ env "p", fun v => v⁻¹, fun v hF => ?_⟩
    dsimp only [rule80] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin, RealRule.def_inv, RealRule.def_sq, RealRule.def_root, RealRule.def_funs, RealRule.def_pow, evalF, RealRule.casts, RealRule.pow_eq, RealRule.evals, Function.update_self, Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at hF ⊢
    obtain ⟨⟨h₁, h₂, h₅⟩, h₀, h₃, h₄⟩ := hF
    have hv := RealRule.pos_of_not_int hm h₁
    have e : v⁻¹ * (env "a")⁻¹ = (env "a" * v)⁻¹ := by rw [mul_inv, mul_comm]
    have e₁ : -1 * v⁻¹ * (env "a")⁻¹ = -(env "a" * v)⁻¹ := by rw [← e]; ring
    have p₁ : 0 < 1 + (env "a" * v)⁻¹ := by linarith
    have p₂ : 0 < 1 - (env "a" * v)⁻¹ := by linarith
    have e₂ : env "c" + env "d" * (v ^ 2)⁻¹ =
        env "c" * ((1 + (env "a" * v)⁻¹) * (1 - (env "a" * v)⁻¹)) := by
      have hq : env "c" = -(env "a" ^ 2 * env "d") := by linarith
      rw [hq]
      field_simp
      ring
    simp only [e, e₁, e₂, RealRule.mul_base hp (mul_pos p₁ p₂), RealRule.exp_artanh h₃ h₄,
      RealRule.inv_rpow_add_two hv, Real.mul_rpow p₁.le p₂.le]
    rw [← sub_eq_add_neg, show env "p" + -1 * env "n" * 2⁻¹ = env "p" - env "n" * 2⁻¹ by ring,
      show env "p" + env "n" * 2⁻¹ = env "p" + env "n" * 2⁻¹ by ring, Real.rpow_add p₁,
      Real.rpow_sub p₂]
    generalize (env "a" * v)⁻¹ = w at p₁ p₂ ⊢
    have hy : 0 < v⁻¹ := inv_pos.2 hv
    have q₁ := Real.rpow_pos_of_pos hv (env "m")
    have q₂ := Real.rpow_pos_of_pos p₂ (env "n" * 2⁻¹)
    have q₃ := RealRule.rpow_ne hp hc₀
    refine ⟨hv.ne', fun E hE hx => ?_, ⟨⟨⟨ha, .inl p₂⟩, ha, .inl p₁⟩, .inl hy, by positivity⟩, _,
      RealRule.hasStrictDerivAt_inv hv.ne', by simp [hv.ne'], ?_⟩
    · rw [hx, hE "c" (by decide) (by decide), hE "p" (by decide) (by decide), mul_assoc,
        RealRule.rpow_mul_inv_rpow hv]
      exact ⟨⟨⟨RealRule.defined_of hp hc₀, .inl hv⟩, hv.ne', .inl hy⟩, by ring⟩
    · field_simp

end

end OSR.Rubi.S7_3_6
