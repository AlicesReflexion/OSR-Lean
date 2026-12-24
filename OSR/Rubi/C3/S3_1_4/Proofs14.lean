module

public import OSR.Rubi.C3.S3_1_4.Stated
public import OSR.Rubi.C3.S3_1_4.Stated4
public import OSR.Rubi.C3.S3_1_4.StatedConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.LogarithmParts
public import OSR.Toolkit.OffLogLaws

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.4: integration by parts with a logarithm, and a locally constant factor -/

namespace OSR.Rubi.S3_1_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- RUBI 3.1.4 #15: the factor `u ^ q v ^ q/w ^ q` with `u v = d1 d2 w` is locally constant. -/
theorem rule21_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' : Expr}
    {cs : List Cond} (hs : ∀ env, Conds I P env cs → Conds I P env rule21.conditions)
    (hB : Bases I P cs rule21.body F' [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "e1") (.var "e2"))
        (.pow (.app2 .mul (.var "d1") (.var "d2")) (.int (-1)))) (.pow (.var "x") (.int 2)))),
        (.var "q"))]) :
    AntiderivRecHoldsF I P "x" cs F' rule21.result rule21.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  replace hc := hs _ hc
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule21] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "e1" = e1, env "d2" = d2,
    env "e2" = e2, env "n" = n, env "m" = m, env "q" = q at *
  obtain ⟨q0, q1, q2, q3⟩ := hc
  obtain ⟨⟨⟨hm, r1⟩, r2⟩, hl⟩ := hF
  have K := L.pow
  have u0 := K.ne_zero _ _ r1
  have v0 := K.ne_zero _ _ r2
  have w0 := K.ne_zero _ _ hz
  have hd := mul_ne_zero q1 q2
  have p0 := L.alg.ne_zero _ _ hz
  refine ⟨⟨⟨hm, hd, hz⟩, hl⟩, ⟨⟨⟨u0, r1⟩, v0, r2⟩, ⟨hd, w0⟩, hz⟩, ?_, ?_⟩
  · linear_combination -q * slope_two_factors q0 q1 q2 u0 v0
  · generalize P.pow (1 + e1 * e2 * (d1 * d2)⁻¹ * x ^ 2) q = r at p0 ⊢
    field_simp

theorem rule21_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule21.conditions rule21.body rule21.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  slope_values [rule21] at hc
  simp only [rule21, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  obtain ⟨h1, h2, h3, h4⟩ := hc
  refine ⟨.of_forall fun v => ?_, (varies_two_factors t h1 h2 h3 h4).congr fun v => ?_⟩ <;>
    slope_values [rule21]
  exact mul_ne_zero h2 h3

/-- Off the branch cut of the new power, over ℂ. -/
theorem rule21_v2fractional_complex : rule21.HoldsFX rule21.heads .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule21.heads]) rule21_cut (.inl rfl)
    fun E => rule21_holdsF (Laws.complexWith E) (fun _ h => h) (bases_complex E _ _ _ _ _ (by simp [rule21]))

/-- RUBI 3.1.4 #15 for `q ∈ ℤ` or `d1 d2 > 0`, over ℝ. -/
theorem rule21_nondegenerate_v2fractional_real :
    rule21_nondegenerate.HoldsFX rule21_nondegenerate.heads .real :=
  ⟨by simp [Supported, rule21_nondegenerate.heads], fun E _ => rule21_holdsF (Laws.realWith E)
    (cs := rule21_nondegenerate.conditions) (fun env h => by
      slope_values [rule21_nondegenerate] at h
      slope_values [rule21] at ⊢
      tauto)
    (bases_real E _ _ [] _ fun env hc x hF hp => by
      have L := Laws.realWith E
      have hx := hF.self_of_nhds
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      slope_values [rule21_nondegenerate] at hc
      slope_values [rule21] at hx ⊢
      obtain ⟨q0, q1, q2, q3, q4⟩ := hc
      have hu := L.pow.ne_zero _ _ hx.1.1.2
      have hv := L.pow.ne_zero _ _ hx.1.2
      rw [two_factors q0 q1 q2]
      have h0 := mul_ne_zero (inv_ne_zero (mul_ne_zero q1 q2)) (mul_ne_zero hu hv)
      by_cases hq : ∃ k : ℤ, env "q" = k
      · exact .inr ⟨h0, hq⟩
      · have h1 : 0 < env "d1" + env "e1" * x := hx.1.1.2.resolve_right fun h => hq h.2
        have h2 : 0 < env "d2" + env "e2" * x := hx.1.2.resolve_right fun h => hq h.2
        exact .inl (mul_pos (inv_pos.2 (q4.resolve_left hq)) (mul_pos h1 h2)))⟩

end OSR.Rubi.S3_1_4
