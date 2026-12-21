module

public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rewrite
public import OSR.Rubi.C1.S1_1_1_3.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.AffineTransfer
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ScaleReduction
public import OSR.Toolkit.Statements.AffineTransfer
public import OSR.Toolkit.Statements.LinearParts
public import OSR.Toolkit.Statements.LinearSplit
public import OSR.Toolkit.Statements.LinearTransfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.3: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_1_3

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

theorem split_holds {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}
    (C : Calc I) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (cs : List Cond) (hc : Cond.gt (.var "n") (.int 0) ∈ cs) :
    AntiderivRecHolds I "x" cs listRule30_parts.body Toolkit.Statements.result Toolkit.Statements.residuals := by
  refine antiderivRec_lin2 C _ Toolkit.Statements.linearSplit_rest (.app2 .mul (.var "x") Toolkit.Statements.linearSplit_rest) (.var "c") (.var "d")
    (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [listRule30_parts, Toolkit.Statements.linearParts_affine, Defined, eval, hm] at h0
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [listRule30_parts, Toolkit.Statements.linearParts_affine, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [listRule30_parts, Toolkit.Statements.linearParts_affine, Defined, eval, hp] at h0
  have en := (I.toInt?_eq _ _).mp hn
  have hpos : 0 < n := Toolkit.lt_cast hlt (by simpa [Cond.Holds, Defined, eval, en] using hcs _ hc)
  have read : I.toInt? (env "n" + -1) = some (n + -1) := (I.toInt?_eq _ _).mpr (by simp [en])
  norm_num [listRule30_parts, Toolkit.Statements.linearParts_affine, Defined, eval, hm, hn, hp] at h0
  refine ⟨trivial, trivial, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [listRule30_parts, Toolkit.Statements.linearSplit_rest, Toolkit.Statements.linearParts_affine, Defined, Ok, eval, Expr.varList, hm, hn, hp, read]
  all_goals try solve | grind -ring
  rw [← Toolkit.pred_mul (env "c" + env "d" * t) n hpos.ne' (by omega)]
  ring

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

set_option maxHeartbeats 600000 in
theorem middle (C : Calc I) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (cs : List Cond) (k : ℤ) (hk : 0 ≤ k) (hc : Cond.gt (.var "n") (.int k) ∈ cs)
    (hs : Cond.ne (.var "b") (.int 0) ∈ cs) :
    AntiderivRecHolds I "x" cs (Toolkit.Statements.three (.var "m") (.var "n")) (Toolkit.Statements.combine "a" "b" "c" "d") Toolkit.Statements.lowerMiddle := by
  refine antiderivRec_lin2 C _ (Toolkit.Statements.three (.var "m") (Toolkit.Statements.decrement "n")) (Toolkit.Statements.three (Toolkit.Statements.increment "m") (Toolkit.Statements.decrement "n"))
    (Toolkit.Statements.offset "a" "b" "c" "d") (Toolkit.Statements.ratio "b" "d") (by decide) (by decide) ?_
  intro env hcs t hF
  have hb := hcs _ hs
  norm_num [Cond.Holds, Defined, eval] at hb
  have h0 := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [Toolkit.Statements.three, Toolkit.Statements.linearParts_affine, Defined, eval, hm] at h0
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [Toolkit.Statements.three, Toolkit.Statements.linearParts_affine, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [Toolkit.Statements.three, Toolkit.Statements.linearParts_affine, Defined, eval, hp] at h0
  have en := (I.toInt?_eq _ _).mp hn
  have pos : k < n := Toolkit.lt_cast hlt (by simpa [Cond.Holds, Defined, eval, en] using hcs _ hc)
  norm_num [Toolkit.Statements.three, Toolkit.Statements.linearParts_affine, Defined, eval, hm, hn, hp] at h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [Toolkit.Statements.three, Toolkit.Statements.linearParts_affine, Toolkit.Statements.offset, Toolkit.Statements.ratio, Toolkit.Statements.increment, Toolkit.Statements.decrement, Defined, Ok, eval,
    Expr.varList, hm, hn, hp, Toolkit.affineTransfer_readNext hm, Toolkit.readPrev hn, Toolkit.affineTransfer_readInv, hb]
  all_goals try solve | grind -ring
  rw [Toolkit.raisePower _ m h0.1.1, ← Toolkit.pred_mul _ n (by omega) h0.1.2]
  linear_combination (env "a" + env "b"*t)^m * (env "c" + env "d"*t)^(n + -1) *
    (env "e" + env "f"*t)^p * Toolkit.exchange (env "a") _ (env "c") (env "d") t hb

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology

theorem zsplit {K : Type} [DivisionRing K] (X : K) (j : ℤ) (n : ℕ) (h : X ≠ 0 ∨ 0 ≤ j) :
    X ^ (j + n) = X ^ j * X ^ n := by
  rcases h with h | h
  · rw [zpow_add₀ h, zpow_natCast]
  · lift j to ℕ using h
    rw [show ((j : ℤ) + n) = ((j + n : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
      pow_add]

end

end OSR.Rubi.S1_1_1_3
