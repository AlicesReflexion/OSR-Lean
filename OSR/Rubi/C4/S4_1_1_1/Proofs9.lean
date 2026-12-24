-- NOT CHECKED BY LEAN YET: the whole file
module

public import OSR.Rubi.C4.S4_1_1_1.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.OffCutWeights
public import OSR.Toolkit.OffLogLaws

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.1: proofs over ℂ off the branch cuts -/

namespace OSR.Rubi.S4_1_1_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- 4.1.1.1 #10 over `ℂ` where the sine is not on the branch cut of the power. -/
def rule10_off_cut : CRule := {rule10 with
  id := rule10.id ++ "_off_cut"
  conditions := [.ne (.var "d") (.int 0)]
  offCutComplex := [.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]}

def rule10_off_cut.heads : List OSR.HeadSem := []

theorem rule10_off_cut_v2fractional_complex :
    CRule.HoldsFX rule10_off_cut.heads rule10_off_cut .complex :=
  holdsFX_offCut_cutAway (by decide) (by simp [Supported, rule10_off_cut.heads])
    (fun E _ => cutThin_of_varies fun env hcs t _ e he => by
      obtain rfl := List.mem_singleton.1 he
      refine ⟨.of_forall fun v => by simp [DefinedF], (varies_sin (env "c")
        (ne_of_condF hcs "d" (by simp [rule10_off_cut])) t).congr fun v => ?_⟩
      simp [rule10_off_cut, rule10, evalF, Interp.withExt, Interp.complex])
    (fun _ _ e he => by
      obtain rfl := List.mem_singleton.1 he
      simp [DefinedF])
    fun E => by
  have L := Laws.offLog E
  refine antiderivRecHoldsF_weight (by decide) (by decide) fun env hc x hF => ?_
  rw [definedF_cutAway_offLog] at hF
  obtain ⟨hF, hx⟩ := hF
  have hx := (hx _ (List.mem_singleton.2 rfl)).2
  rw [evalF_cutAway]
  simp only [rule10_off_cut, rule10, L.read] at hF hx ⊢
  simp [Dom, val, Expr.closed] at hF hx ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  have h1 : (offLogPower E).powDefined ((offLog E).sin (c + d * x)) n := .inl hx
  have h3 := L.alg.ne_zero _ _ h1
  exact ⟨⟨hF, h1, h3⟩, h1, by field_simp, scaled_weight L
    ((L.fn.sin _).comp x (hasStrictDerivAt_affine c d x).hasDerivAt) hF h1⟩

end OSR.Rubi.S4_1_1_1
