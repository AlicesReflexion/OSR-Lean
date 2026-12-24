module

public import OSR.Rubi.C4.S4_1_1_1.Proofs1
public import OSR.Toolkit.WeightedIntegral

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.1: proofs for every exponent -/

namespace OSR.Rubi.S4_1_1_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- 4.1.1.1 #10 with a positive `b` or an integer exponent. -/
def rule10_nondegenerate : CRule := {rule10 with
  id := rule10.id ++ "_nondegenerate"
  conditions := rule10.conditions ++ [.or (.int (.var "n")) (.gt (.var "b") (.int 0))]}

theorem rule10_nondegenerate_weight (L : Laws I P) (U : Unscale I P) :
    AntiderivRecHoldsF I P "x" rule10_nondegenerate.conditions rule10_nondegenerate.body
        rule10_nondegenerate.result rule10_nondegenerate.integrals := by
  refine antiderivRecHoldsF_weight (by decide) (by decide) fun env hc x hF => ?_
  have hb := (L.cond env _).1 (hc (.or (.int (.var "n")) (.gt (.var "b") (.int 0))) (by
      simp [rule10_nondegenerate]))
  simp only [rule10_nondegenerate, rule10, L.read] at hF ⊢
  simp [Dom, val, CondVal, Expr.closed] at hb hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨h1, h2⟩ := U.split L.alg hb hF
  have h3 := L.alg.ne_zero _ _ h1
  refine ⟨⟨hF, h1, h3⟩, h1, by field_simp, ?_⟩
  exact U.weight L.pow L.alg hb ((L.fn.sin _).continuousAt.comp
    (hasStrictDerivAt_affine c d x).hasDerivAt.continuousAt) hF

theorem rule10_nondegenerate_fractional_real : rule10_nondegenerate.HoldsF .real :=
  rule10_nondegenerate_weight Laws.real Unscale.real

theorem rule10_nondegenerate_fractional_complex : rule10_nondegenerate.HoldsF .complex :=
  rule10_nondegenerate_weight Laws.complex Unscale.complex

end OSR.Rubi.S4_1_1_1
