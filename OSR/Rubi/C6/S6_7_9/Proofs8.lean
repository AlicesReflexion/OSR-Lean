module

public import OSR.Rubi.C6.S6_7_9.Proofs4
public import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.9: proofs for every exponent -/

namespace OSR.Rubi.S6_7_9

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule93_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule93.conditions rule93.body rule93.result rule93.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp [rule93, Doms, Dom, val, withHoles, Expr.closed] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  have e1 := L.fn.sinh_exp (d * (a + b * I.ln (c * P.pow x n)) ^ 2)
  have e2 := L.fn.exp_neg (d * (a + b * I.ln (c * P.pow x n)) ^ 2)
  refine ⟨?_, ?_⟩
  · tauto
  · rw [e1, e2]; ring

theorem rule93_fractional_complex : rule93.HoldsF .complex := rule93_linear Laws.complex

theorem rule94_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule94.conditions rule94.body rule94.result rule94.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp [rule94, Doms, Dom, val, withHoles, Expr.closed] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  have e1 := L.fn.cosh_exp (d * (a + b * I.ln (c * P.pow x n)) ^ 2)
  have e2 := L.fn.exp_neg (d * (a + b * I.ln (c * P.pow x n)) ^ 2)
  refine ⟨?_, ?_⟩
  · tauto
  · rw [e1, e2]; ring

theorem rule94_fractional_complex : rule94.HoldsF .complex := rule94_linear Laws.complex

theorem rule95_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule95.conditions rule95.body rule95.result rule95.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp [rule95, Doms, Dom, val, withHoles, Expr.closed] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
      env "n" = n at *
  have e1 := L.fn.sinh_exp (d * (a + b * I.ln (c * P.pow x n)) ^ 2)
  have e2 := L.fn.exp_neg (d * (a + b * I.ln (c * P.pow x n)) ^ 2)
  refine ⟨?_, ?_⟩
  · tauto
  · rw [e1, e2]; ring

theorem rule95_fractional_complex : rule95.HoldsF .complex := rule95_linear Laws.complex

theorem rule96_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule96.conditions rule96.body rule96.result rule96.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp [rule96, Doms, Dom, val, withHoles, Expr.closed] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
      env "n" = n at *
  have e1 := L.fn.cosh_exp (d * (a + b * I.ln (c * P.pow x n)) ^ 2)
  have e2 := L.fn.exp_neg (d * (a + b * I.ln (c * P.pow x n)) ^ 2)
  refine ⟨?_, ?_⟩
  · tauto
  · rw [e1, e2]; ring

theorem rule96_fractional_complex : rule96.HoldsF .complex := rule96_linear Laws.complex

theorem rule92_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule92_nondegenerate.conditions rule92_nondegenerate.body
        rule92_nondegenerate.result rule92_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp [rule92_nondegenerate, Toolkit.lp50HyperProducts_repaired, Toolkit.expReduce,
      Toolkit.mkRule, Toolkit.combo, Toolkit.sameSquare, Toolkit.lp50HyperProducts_v,
      Toolkit.lp50HyperProducts_mul, Toolkit.lp50HyperProducts_pow,
      Toolkit.lp50HyperProducts_residual, Conds, CondVal, Doms, Dom, val, withHoles,
      Expr.closed] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "u" = u, env "v" = v at *
  obtain ⟨hq, h0⟩ := hc
  have e1 := exp_base (I.fn .sinh) (I.fn .cosh) I.exp
    (fun t => by rw [L.fn.sinh_exp, L.fn.cosh_exp]; ring)
    (fun t => by rw [L.fn.sinh_exp, L.fn.cosh_exp, L.fn.exp_neg]; ring) a b v
        (by linear_combination hq) h0
  rw [e1] at hF ⊢
  exact ⟨⟨h0, hF.2⟩, .inl rfl⟩

theorem rule92_nondegenerate_fractional_real : rule92_nondegenerate.HoldsF .real :=
    rule92_nondegenerate_linear Laws.real

theorem rule92_nondegenerate_fractional_complex : rule92_nondegenerate.HoldsF .complex :=
    rule92_nondegenerate_linear Laws.complex

end OSR.Rubi.S6_7_9
