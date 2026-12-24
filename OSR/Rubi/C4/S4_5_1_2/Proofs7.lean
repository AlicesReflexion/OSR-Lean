module

public import OSR.Rubi.C4.S4_5_1_2.Proofs4
public import OSR.Toolkit.PowerSubstitution
public import OSR.Toolkit.WeightedIntegral

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.2: proofs for every exponent -/

namespace OSR.Rubi.S4_5_1_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- 4.5.1.2 #84 with a positive `d` or an integer exponent `n`. -/
def rule84_nondegenerate : CRule := {rule84 with
  id := rule84.id ++ "_nondegenerate"
  conditions := rule84.conditions ++ [.or (.int (.var "n")) (.gt (.var "d") (.int 0))]}

theorem rule84_nondegenerate_weight (L : Laws I P) (U : Unscale I P) (V : PowerInv I P) :
    AntiderivRecHoldsF I P "x" rule84_nondegenerate.conditions rule84_nondegenerate.body
        rule84_nondegenerate.result rule84_nondegenerate.integrals := by
  refine antiderivRecHoldsF_weight (by decide) (by decide) fun env hc x hF => ?_
  have hb := (L.cond env _).1 (hc (.or (.int (.var "n")) (.gt (.var "d") (.int 0))) (by
      simp [rule84_nondegenerate]))
  have hm := (L.cond env _).1 (hc (.int (.var "m")) (by simp [rule84_nondegenerate, rule84]))
  simp only [rule84_nondegenerate, rule84, L.read] at hF ⊢
  simp [Dom, val, CondVal, Expr.closed] at hb hm hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m,
    env "n" = n at *
  obtain ⟨k, rfl⟩ := hm
  obtain ⟨⟨hs, h1⟩, -, h2⟩ := hF
  have hs0 := L.fn.csc_ne _ hs
  have inv : ∀ w, P.powDefined (d * I.fn .csc w) n → P.powDefined (I.sin w) n ∧
      P.pow (I.sin w) n * P.pow (d * I.fn .csc w) n = P.pow d n := by
    intro w hw
    obtain ⟨h3, h4⟩ := U.split L.alg hb hw
    obtain ⟨h5, h6⟩ := V.inv _ _ h3
    rw [L.fn.csc_eq, inv_inv] at h5 h6
    have h8 := L.alg.mul_int _ _ (-1) h5
    simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, neg_neg] at h8
    refine ⟨h8.1, ?_⟩
    rw [h4, h8.2, h6, L.fn.csc_eq]
    have := L.alg.ne_zero _ _ (L.fn.csc_eq w ▸ h3)
    rw [zpow_neg_one, mul_left_comm, inv_mul_cancel₀ this, mul_one]
  obtain ⟨h3, h4⟩ := inv _ h1
  have h5 := L.alg.ne_zero _ _ h3
  have h6 := L.pow.ne_zero _ _ h2
  have h7 : a + b * I.fn .csc (e + f * x) =
      (b + a * I.sin (e + f * x)) * (I.sin (e + f * x))⁻¹ := by
    rw [L.fn.csc_eq]; field_simp; ring
  have h8 : b + a * I.sin (e + f * x) ≠ 0 := left_ne_zero_of_mul (h7 ▸ h6)
  have h9 := L.pow.pow_eq k hs0 (q := k + n) (add_comm _ _)
  have h10 := zpow_ne_zero k hs0
  refine ⟨⟨h3, hs, h1⟩, ⟨L.pow.int_defined _ k h8, L.pow.defined_of_eq k h3 (add_comm _ _),
    by rw [h9]; exact mul_ne_zero h5 h10⟩, ?_, ?_⟩
  · rw [h7, h9, L.pow.pow_int, L.pow.pow_int, mul_zpow, inv_zpow]
    field_simp
  · have hd : ContinuousAt (fun w => d * I.fn .csc (e + f * w)) x := by
      have h := ((L.fn.sin _).comp x (hasStrictDerivAt_affine e f x).hasDerivAt).continuousAt
      simp only [L.fn.csc_eq]
      exact continuousAt_const.mul (h.inv₀ hs0)
    refine (hasDerivAt_const x (P.pow d n)).congr_of_eventuallyEq ?_
    filter_upwards [hd.eventually (L.pow.defined_nhds _ _ h1)] with w hw
    exact (inv _ hw).2

theorem rule84_nondegenerate_fractional_real : rule84_nondegenerate.HoldsF .real :=
  rule84_nondegenerate_weight Laws.real Unscale.real (PowerInv.real .none)

theorem rule84_nondegenerate_fractional_complex : rule84_nondegenerate.HoldsF .complex :=
  rule84_nondegenerate_weight Laws.complex Unscale.complex (PowerInv.complex .none)

end OSR.Rubi.S4_5_1_2
