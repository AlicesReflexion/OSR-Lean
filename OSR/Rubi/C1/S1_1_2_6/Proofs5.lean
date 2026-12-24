-- NOT CHECKED BY LEAN YET: the whole file
module

public import OSR.Rubi.C1.S1_1_2_6.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.OffCutWeights
public import OSR.Toolkit.OffLogLaws

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.6: proofs over ℂ off the branch cuts -/

namespace OSR.Rubi.S1_1_2_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- 1.1.2.6 #19 over `ℂ` where `x` is not on the branch cut of the power. -/
def rule19_off_cut : CRule := {rule19 with
  id := rule19.id ++ "_off_cut"
  conditions := []
  offCutComplex := [.var "x"]}

def rule19_off_cut.heads : List OSR.HeadSem := []

theorem rule19_off_cut_v2fractional_complex :
    CRule.HoldsFX rule19_off_cut.heads rule19_off_cut .complex :=
  holdsFX_offCut_cutAway (by decide) (by simp [Supported, rule19_off_cut.heads])
    (fun _ _ => cutThin_of_moves (by decide)) (fun _ _ e he => by
      obtain rfl := List.mem_singleton.1 he
      trivial)
    fun E => by
  have L := Laws.offLog E
  refine antiderivRecHoldsF_weight₂ (by decide) (by decide) (by decide)
      (by decide) fun env hc x hF => ?_
  rw [definedF_cutAway_offLog] at hF
  obtain ⟨hF, hx⟩ := hF
  have hx := (hx _ (List.mem_singleton.2 rfl)).2
  rw [evalF_cutAway]
  simp only [rule19_off_cut, rule19, L.read] at hF hx ⊢
  simp [Dom, val, Expr.closed] at hF hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
      env "g" = g, env "m" = m, env "p" = p, env "q" = q at *
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have h4 : (offLogPower E).powDefined x m := .inl hx
  have h6 := L.alg.ne_zero _ _ h4
  have h7 : (offLogPower E).pow x (m + 2) = (offLogPower E).pow x m * x ^ 2 := by
    rw [L.pow.pow_eq (p := m) (q := m + 2) 2 (L.pow.ne_zero _ _ h4) (by push_cast; rfl)]; norm_cast
  refine ⟨⟨⟨h1, h4, h6⟩, ⟨⟨h1, h2⟩, h3⟩, ⟨.inl hx, h2⟩, h3⟩, ?_, hasDerivAt_const _ _, ?_⟩
  · rw [h7]; field_simp
  · simpa [mul_assoc] using (scaled_weight L (hasDerivAt_id' x) h1 h4).const_mul f

end OSR.Rubi.S1_1_2_6
