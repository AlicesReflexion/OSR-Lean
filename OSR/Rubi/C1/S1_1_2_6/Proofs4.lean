module

public import OSR.Rubi.C1.S1_1_2_6.Proofs
public import OSR.Toolkit.WeightedIntegral

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.6: proofs for every exponent -/

namespace OSR.Rubi.S1_1_2_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- 1.1.2.6 #19 with a positive `g` or an integer `m`. -/
def rule19_integer_or_positive : CRule := {rule19 with
  id := rule19.id ++ "_integer_or_positive"
  conditions := [.or (.int (.var "m")) (.gt (.var "g") (.int 0))]}

theorem rule19_integer_or_positive_weight (L : Laws I P) (U : Unscale I P) :
    AntiderivRecHoldsF I P "x" rule19_integer_or_positive.conditions
        rule19_integer_or_positive.body rule19_integer_or_positive.result
        rule19_integer_or_positive.integrals := by
  refine antiderivRecHoldsF_weight₂ (by decide) (by decide) (by decide)
      (by decide) fun env hc x hF => ?_
  have hb := (L.cond env _).1 (hc (.or (.int (.var "m")) (.gt (.var "g") (.int 0))) (by
      simp [rule19_integer_or_positive]))
  simp only [rule19_integer_or_positive, rule19, L.read] at hF ⊢
  simp [Dom, val, CondVal, Expr.closed] at hb hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "g" = g, env "m" = m, env "p" = p, env "q" = q at *
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  obtain ⟨h4, h5⟩ := U.split L.alg hb h1
  have h6 := L.alg.ne_zero _ _ h4
  have h7 : P.pow x (m + 2) = P.pow x m * x ^ 2 := by
    rw [L.pow.pow_eq (p := m) (q := m + 2) 2 (L.pow.ne_zero _ _ h4) (by push_cast; rfl)]; norm_cast
  refine ⟨⟨⟨h1, h4, h6⟩, ⟨⟨h1, h2⟩, h3⟩, ⟨L.pow.defined_of_eq (p := m) 2 h4 (by push_cast; rfl),
      h2⟩, h3⟩, ?_,
    hasDerivAt_const _ _, ?_⟩
  · rw [h7]; field_simp
  · simpa [mul_assoc] using
      (U.weight L.pow L.alg hb (f := fun w => w) continuousAt_id h1).const_mul f

theorem rule19_integer_or_positive_fractional_real : rule19_integer_or_positive.HoldsF .real :=
  rule19_integer_or_positive_weight Laws.real Unscale.real

theorem rule19_integer_or_positive_fractional_complex : rule19_integer_or_positive.HoldsF .complex
    :=
  rule19_integer_or_positive_weight Laws.complex Unscale.complex

end OSR.Rubi.S1_1_2_6
