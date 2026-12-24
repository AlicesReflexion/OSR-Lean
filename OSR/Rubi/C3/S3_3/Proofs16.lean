module

public import OSR.HeadSemantics
public import OSR.Rubi.C3.S3_3.Stated6
public import OSR.Toolkit.BranchCuts
public import OSR.Toolkit.LinearCombinationPowerFactor
public import OSR.Toolkit.LogarithmFactor
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 3.3: a locally constant factor in a logarithm

RUBI substitutes one term for another in the result; they differ by a factor that does not change
with `x` near a point off the branch cuts (`OSR.Toolkit.power_factor_eventually_const`).  The integral that remains has
this factor written out. -/

namespace OSR.Rubi.S3_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- Where the integrand has a value, so do its two powers. -/
theorem rule61_powers (I : Interp 𝕜) (P : PowerExt I) (ρ : String → 𝕜) (h : DefinedF I P ρ rule61.body) :
    P.powDefined (ρ "e" + ρ "f" * ρ "x") (ρ "m") ∧ P.powDefined (ρ "d" * P.pow (ρ "e" + ρ "f" * ρ "x") (ρ "m")) (ρ "n") := by
  simp only [rule61, DefinedF, evalF, Expr.closed, Bool.false_eq_true, false_and, false_or, true_and] at h
  tauto

/-- The new integrand has the value of the old one, wherever `d^n` and `(e + f x)^(m n)` have one. -/
theorem rule61_same (L : Laws I P) (ρ : String → 𝕜) (h : DefinedF I P ρ rule61.body)
    (d1 : P.powDefined (ρ "d") (ρ "n")) (d2 : P.powDefined (ρ "e" + ρ "f" * ρ "x") (ρ "m" * ρ "n")) :
    DefinedF I P ρ rule61.integrals.head!.2 ∧
      evalF I P ρ rule61.integrals.head!.2 = evalF I P ρ rule61.body := by
  simp only [rule61, List.head!, DefinedF, evalF, evalArgsF, DefinedArgsF, L.pow.pow_neg_one, Int.cast_neg,
    Int.cast_one, Int.reduceNeg, true_and, and_true, ne_eq, Expr.closed, Bool.false_eq_true, false_and,
    false_or] at h ⊢
  obtain ⟨-, e1⟩ := L.pow_opposite d1
  obtain ⟨-, e2⟩ := L.pow_opposite d2
  generalize (ρ "e" + ρ "f" * ρ "x") = z at *
  have n1 : P.pow (ρ "d") (ρ "n") ≠ 0 := fun h0 => by simp [h0] at e1
  have n2 : P.pow z (ρ "m" * ρ "n") ≠ 0 := fun h0 => by simp [h0] at e2
  have k : ρ "c" * (P.pow (ρ "d" * P.pow z (ρ "m")) (ρ "n") *
      (P.pow (ρ "d") (ρ "n") * P.pow z (ρ "m" * ρ "n"))⁻¹) * P.pow (ρ "d") (ρ "n") *
      P.pow z (ρ "m" * ρ "n") = ρ "c" * P.pow (ρ "d" * P.pow z (ρ "m")) (ρ "n") := by
    field_simp
  have n3 : P.powDefined (P.pow (ρ "d") (ρ "n") * P.pow z (ρ "m" * ρ "n")) (-1) := by
    simpa using L.pow.int_defined _ (-1) (mul_ne_zero n1 n2)
  rw [k]
  tauto

/-- Over ℂ the points where `e + f x` is a negative real number are left out. -/
theorem rule61_v2fractional_complex : CRule.HoldsFX rule61.heads rule61 .complex := by
  refine ⟨by simp [Supported, rule61.heads], fun E _ => ⟨cutThin_of_varies fun env hc t _ e he => ?_,
    antiderivRecHoldsF_same (by decide) fun env hc v hF => ?_⟩⟩
  · obtain rfl := List.mem_singleton.1 he
    have h1 := hc _ List.mem_cons_self
    simp [CondF, evalF, DefinedF] at h1
    exact ⟨.of_forall fun v => by simp [rule61, DefinedF], (((Varies.var t).const_mul h1).const_add
      (env "e")).congr fun v => by simp [evalF, show rule61.x = "x" from rfl]⟩
  · have h1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [CondF, DefinedF, evalF, Expr.closed, Bool.false_eq_true, false_and, false_or, true_and] at h1
    obtain ⟨hF, hs⟩ := (definedF_cutAway_complex _ _).1 hF
    have h2 := (hs _ List.mem_cons_self).2
    have h3 := rule61_same (.complexWith E) (Function.update env "x" v) hF (by simpa using h1) (.inl h2)
    exact ⟨h3.1, h3.2.trans (evalF_cutAway _ _).symm⟩

/-- `rule61` over ℝ: `(e + f x)^(m n)` has a value wherever the integrand has one, if `m n` is an
integer or `m` is not even. -/
def rule61_over_reals : CRule := {rule61 with
  id := rule61.id ++ "_over_reals"
  conditions := [.defined (.pow (.var "d") (.var "n")), .or (.int (.app2 .mul (.var "m") (.var "n")))
    (.nint (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))))]
  offCutComplex := [] }

/-- The heads `rule61_over_reals` uses, with their registered meanings. -/
def rule61_over_reals.heads : List OSR.HeadSem := []

theorem rule61_over_reals_v2fractional_real :
    CRule.HoldsFX rule61_over_reals.heads rule61_over_reals .real := by
  refine ⟨by simp [Supported, rule61_over_reals.heads], fun E _ => antiderivRecHoldsF_same (by decide)
    fun env hc v hF => ?_⟩
  change DefinedF _ _ (Function.update env "x" v) rule61.body at hF
  have h1 := hc _ List.mem_cons_self
  have h2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [CondF, DefinedF, evalF, Expr.closed, Bool.false_eq_true, false_and, false_or,
    true_and] at h1 h2
  refine rule61_same (.realWith E) (Function.update env "x" v) hF (by simpa using h1) ?_
  obtain ⟨h3, h4⟩ := rule61_powers _ _ _ hF
  simp only [String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    PowerExt.realWith] at h1 h3 h4 ⊢
  generalize env "e" + env "f" * v = z at *
  rcases h3 with hz | ⟨hz, k, hk⟩
  · exact .inl hz
  by_cases hn : ∃ j : ℤ, env "n" = j
  · obtain ⟨j, hj⟩ := hn
    exact .inr ⟨hz, k * j, by rw [hk, hj, Int.cast_mul]⟩
  rcases h2 with ⟨j, hj⟩ | ⟨-, h2⟩
  · exact .inr ⟨hz, j, ((intValue?_eq _ _).1 hj)⟩
  refine .inl (lt_of_not_ge fun hz' => ?_)
  have hodd : Odd k := by
    refine Int.not_even_iff_odd.1 fun ⟨j, hj⟩ => h2 ⟨j, (intValue?_eq _ _).2 ?_⟩
    rw [(PowerCalc.realWith E).pow_int, hk, hj]
    push_cast
    rw [zpow_neg_one]
    ring
  have h5 := (h1.resolve_right fun h => hn h.2)
  have h6 := h4.resolve_right fun h => hn h.2
  rw [hk, Real.rpow_intCast] at h6
  exact (hodd.zpow_neg (lt_of_le_of_ne hz' hz)).not_gt (pos_of_mul_pos_right h6 h5.le)

end

end OSR.Rubi.S3_3
