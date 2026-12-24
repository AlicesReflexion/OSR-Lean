module

public import OSR.Rubi.C3.S3_1_3.Stated
public import OSR.Rubi.C3.S3_1_3.Stated5
public import OSR.Toolkit.BranchCutResult
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.EllipticRoot
public import OSR.Toolkit.LogarithmParts
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.SlitRoots

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.3: integration by parts with a logarithm -/

namespace OSR.Rubi.S3_1_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- RUBI 3.1.3 #14: the factor `√w/(√u √v)` with `u v = d1 d2 w` is locally constant. -/
theorem rule18_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' : Expr}
    {cs : List Cond} (hs : ∀ env, Conds I P env cs → Conds I P env rule18.conditions)
    (hB : Bases I P cs rule18.body F' [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "e1") (.var "e2"))
        (.pow (.app2 .mul (.var "d1") (.var "d2")) (.int (-1)))) (.pow (.var "x") (.int 2)))),
        (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" cs F' rule18.result rule18.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  replace hc := hs _ hc
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule18] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "e1" = e1, env "d2" = d2,
    env "e2" = e2, env "n" = n at *
  obtain ⟨q0, q1, q2, q3⟩ := hc
  obtain ⟨hl, ⟨r1, r2⟩, hr⟩ := hF
  have u0 := L.of_root_ne r1 (left_ne_zero_of_mul hr)
  have v0 := L.of_root_ne r2 (right_ne_zero_of_mul hr)
  have w0 := L.pow.ne_zero _ _ hz
  have rw' := L.root_of_half _ _ 1 hz (by norm_num)
  have rw0 := L.root_ne rw' w0
  have hd := mul_ne_zero q1 q2
  refine ⟨⟨hl, ⟨hd, rw'⟩, rw0⟩, ⟨⟨⟨hd, w0⟩, rw'⟩, ⟨u0, r1⟩, v0, r2⟩, ?_, ?_⟩
  · have := slope_two_factors q0 q1 q2 u0 v0
    linear_combination 2⁻¹ * this
  · generalize I.root (1 + e1 * e2 * (d1 * d2)⁻¹ * x ^ 2) 2 = r at rw0 ⊢
    field_simp

theorem rule18_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule18.conditions rule18.body rule18.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  slope_values [rule18] at hc
  simp only [rule18, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  obtain ⟨h1, h2, h3, h4⟩ := hc
  refine ⟨.of_forall fun v => ?_, (varies_two_factors t h1 h2 h3 h4).congr fun v => ?_⟩ <;>
    slope_values [rule18]
  exact mul_ne_zero h2 h3

/-- Off the branch cut of the new root, over ℂ. -/
theorem rule18_v2fractional_complex : rule18.HoldsFX rule18.heads .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule18.heads]) rule18_cut (.inl rfl)
    fun E => rule18_holdsF (Laws.complexWith E) (fun _ h => h) (bases_complex E _ _ _ _ _ (by simp [rule18]))

/-- RUBI 3.1.3 #14 for `d1 d2 > 0`, over ℝ. -/
theorem rule18_nondegenerate_v2fractional_real :
    rule18_nondegenerate.HoldsFX rule18_nondegenerate.heads .real :=
  ⟨by simp [Supported, rule18_nondegenerate.heads], fun E _ => rule18_holdsF (Laws.realWith E)
    (cs := rule18_nondegenerate.conditions) (fun env h => by
      slope_values [rule18_nondegenerate] at h
      slope_values [rule18] at ⊢
      tauto)
    (bases_real E _ _ [] _ fun env hc x hF hp => by
      have L := Laws.realWith E
      have hx := hF.self_of_nhds
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      slope_values [rule18_nondegenerate] at hc
      slope_values [rule18] at hx ⊢
      obtain ⟨q0, q1, q2, q3, q4⟩ := hc
      obtain ⟨-, ⟨r1, r2⟩, hr⟩ := hx
      have u0 := L.of_root_ne r1 (left_ne_zero_of_mul hr)
      have v0 := L.of_root_ne r2 (right_ne_zero_of_mul hr)
      have hu : 0 < env "d1" + env "e1" * x := lt_of_le_of_ne (by simpa using r1.2) (Ne.symm u0)
      have hv : 0 < env "d2" + env "e2" * x := lt_of_le_of_ne (by simpa using r2.2) (Ne.symm v0)
      rw [two_factors q0 q1 q2]
      exact .inl (mul_pos (inv_pos.2 q4) (mul_pos hu hv)))⟩

end OSR.Rubi.S3_1_3
