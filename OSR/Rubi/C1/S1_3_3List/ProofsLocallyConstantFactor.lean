module

public import OSR.Rubi.C1.S1_3_3List.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantExcluded
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.PowerIdentities

@[expose] public section

/-!
# Rubi section 1.3.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_3_3List

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem listRule47_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (J : PowerIdentities I P) {F' : Expr}
    (hB : Bases I P listRule47.conditions listRule47.body F'
      [((.var "x"), (.var "m")), ((.app2 .add (.pow (.var "c") (.int 2))
        (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))
        (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))), (.int 0))]) :
    AntiderivRecHoldsF I P "x" listRule47.conditions F' listRule47.result listRule47.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule47] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "nn" = nn, env "p" = p, env "q" = q at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain ⟨hz, hE⟩ := hz
  have hU : P.powDefined (c + d * P.pow x n) q := by grind
  have hg : P.powDefined (e * x) m := by grind
  have E0 := L.pow.ne_zero _ _ hE
  have u0 := L.pow.ne_zero _ _ hU
  have dx : P.powDefined x n := by grind
  have hX := L.pow_two_mul dx
  have dxx := (L.alg.mul_int x n 2 dx).1
  rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at dxx
  have ew : c * (c ^ 2 + -1 * d ^ 2 * P.pow x (2 * n))⁻¹ + -1 * d * P.pow x n *
      (c ^ 2 + -1 * d ^ 2 * P.pow x (2 * n))⁻¹ = (c + d * P.pow x n)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    have k := mul_inv_cancel₀ E0
    rw [hX] at k ⊢
    linear_combination k
  obtain ⟨h1, h2⟩ := J.inv _ _ hU
  have n1 := L.pow_ne hz
  have x0 := L.pow.ne_zero _ _ hz
  have g0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hg)
  rw [ew, show -1 * q = -q by ring, h2]
  refine ⟨by grind, by grind, by field_simp; ring, ?_⟩
  field_simp

theorem listRule47_simpleZeros {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    :
    SimpleZeros I P listRule47.conditions listRule47.body listRule47.excluded := by
  intro env hc t hF e he
  slope_values [listRule47] at hc
  simp only [listRule47, List.mem_singleton] at he
  obtain rfl := he
  have h1 : ∀ᶠ v in nhds t, P.powDefined v (env "n") := hF.mono fun v hv => by
    slope_values [listRule47] at hv
    grind
  obtain ⟨f', h2, h3⟩ := simple_zero_power L (a := env "c" ^ 2) (b := -1 * env "d" ^ 2)
    (n := 2 * env "n") (by grind) (by grind) (by grind) (L.dom_two_mul h1.self_of_nhds)
  refine ⟨_, f', h1.mono fun v hv => ⟨?_, ?_⟩, h2, h3⟩
  · have h4 := L.dom_two_mul hv
    slope_values [listRule47]
    grind
  · slope_values [listRule47]

theorem listRule47_v2fractional_real : CRule.HoldsFX listRule47.heads listRule47 .real := by
  refine ⟨by simp [Supported, listRule47.heads], fun E _ =>
      ⟨(listRule47_simpleZeros (Laws.realWith E)).isolated (Laws.realWith E),
    listRule47_holdsF (Laws.realWith E) (PowerIdentities.realWith E)
    (bases_real E _ _ [(.app2 .add (.pow (.var "c") (.int 2))
      (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))
      (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))] _ fun env hc x hF hp => ?_)⟩⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [listRule47] at hc hx ⊢
  have x0 : (∃ j : ℤ, env "m" = j) ∨ 0 < env "e" ∨ ¬∃ j : ℤ, env "n" = j := by
    obtain ⟨q1, q2, q3, q4, q5⟩ := hc
    exact q1.imp id fun h => h.imp (fun h => by
      have h := positive_of_defined h
      slope_values [listRule47] at h
      exact h) id
  have hp := hp _ (List.mem_singleton.2 rfl)
  slope_values [listRule47] at hp
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "nn" = nn, env "p" = p, env "q" = q at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  have hg : (PowerExt.realWith E).powDefined (e * x) m := by grind
  refine ⟨?_, .inr ⟨hp, 0, by simp⟩⟩
  rcases x0 with h | h | h
  · exact defined_of_mul_or hg (.inl h) rfl
  · exact defined_of_mul_or hg (.inr h) rfl
  · have dx : (PowerExt.realWith E).powDefined x n := by grind
    exact .inl (dx.resolve_right fun k => h k.2)

theorem listRule47_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule47.conditions listRule47.body listRule47.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule47] at hc'
  simp only [listRule47, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [listRule47] at hv ⊢
      try grind,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [listRule47]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule47_v2fractional_complex : CRule.HoldsFX listRule47.heads listRule47 .complex :=
  holdsFX_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule47.heads]) listRule47_cut 
    (fun E => listRule47_simpleZeros (Laws.complexWith E))
    fun E => listRule47_holdsF (Laws.complexWith E) (PowerIdentities.complexWith E)
      (bases_complex E _ _ _ _ _ (by simp [listRule47]))

end OSR.Rubi.S1_3_3List
