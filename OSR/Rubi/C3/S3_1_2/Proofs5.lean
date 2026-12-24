module

public import OSR.Rubi.C3.S3_1_2.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.OffCutWeights
public import OSR.Toolkit.OffLogLaws

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.2: proofs over ℂ off the branch cuts -/

namespace OSR.Rubi.S3_1_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- 3.1.2 #11 over `ℂ` where `x` and `c x ^ n` are not on the branch cuts. -/
def rule11_off_cut : CRule := {rule11 with
  id := rule11.id ++ "_off_cut"
  conditions := [.ne (.var "c") (.int 0), .ne (.var "n") (.int 0)]
  offCutComplex := [.var "x", .app2 .mul (.var "c") (.pow (.var "x") (.var "n"))]}

def rule11_off_cut.heads : List OSR.HeadSem := []

theorem rule11_off_cut_v2fractional_complex :
    CRule.HoldsFX rule11_off_cut.heads rule11_off_cut .complex :=
  holdsFX_offCut_cutAway (by decide) (by simp [Supported, rule11_off_cut.heads])
    (fun _ _ => cutThin_of_moves (by decide)) (fun _ _ hF e he => by
      simp only [rule11_off_cut, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · trivial
      · simp only [rule11_off_cut, rule11, DefinedF] at hF ⊢
        tauto)
    fun E => by
  have L := Laws.offLog E
  refine antiderivRecHoldsF_weight (by decide) (by decide) fun env hc x hF => ?_
  rw [definedF_cutAway_offLog] at hF
  obtain ⟨hF, hx⟩ := hF
  have hx := (hx _ (List.mem_cons_self ..)).2
  rw [evalF_cutAway]
  simp only [rule11_off_cut, rule11, L.read] at hF hx ⊢
  simp [Dom, val, Expr.closed] at hF hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n,
      env "p" = p, env "q" = q at *
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hF
  have h6 : (offLogPower E).powDefined x (m * q) := .inl hx
  have h7 := L.alg.ne_zero _ _ h6
  exact ⟨⟨⟨h1, h2⟩, h6, h7⟩, ⟨h6, ⟨h3, h4⟩, h5⟩, by field_simp, nested_weight L h1 h2 h6⟩

end OSR.Rubi.S3_1_2
