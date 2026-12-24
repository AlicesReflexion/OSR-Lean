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
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Section 1.1.1.3, about the statements of its rules: the proof of list rule 30, which splits the integral in two

Lemmas that other sections can use go in `OSR/Toolkit`, stated without a rule. -/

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

end OSR.Rubi.S1_1_1_3
