module

public import OSR.Rubi.C3.S3_3.Stated
public import OSR.Rubi.C3.S3_3.Stated2
public import OSR.Rubi.C3.S3_3.Stated7
public import OSR.Toolkit.BranchCutResult
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.EllipticRoot
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.LogarithmLinear
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.OppositeRoots
public import OSR.Toolkit.SlitRoots

@[expose] public section
noncomputable section

/-! # Rubi section 3.3: factors in another order, locally constant factors, and roots of a product -/

namespace OSR.Rubi.S3_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- RUBI 3.3 #18: the same function, with its factors in another order. -/
theorem rule21_holdsF {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" rule21.conditions rule21.body rule21.result rule21.integrals := by
  intro env _ t hF
  simp only [rule21, DefinedF, evalF, recEnv, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true] at hF ⊢
  exact ⟨hF.mono fun _ h => ⟨h.2, h.1⟩, fun Φ hΦ => ⟨.of_forall fun _ => trivial, hΦ.congr_deriv (by ring)⟩⟩

theorem rule21_fractional_real : rule21.HoldsF .real := rule21_holdsF _ _

theorem rule21_fractional_complex : rule21.HoldsF .complex := rule21_holdsF _ _

/-- RUBI 3.3 #19: the same function, with its factors in another order. -/
theorem rule22_holdsF {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" rule22.conditions rule22.body rule22.result rule22.integrals := by
  intro env _ t hF
  simp only [rule22, DefinedF, evalF, recEnv, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true] at hF ⊢
  exact ⟨hF.mono fun _ h => ⟨h.1.2, h.1.1, h.2⟩, fun Φ hΦ => ⟨.of_forall fun _ => trivial, hΦ.congr_deriv (by ring)⟩⟩

theorem rule22_fractional_real : rule22.HoldsF .real := rule22_holdsF _ _

theorem rule22_fractional_complex : rule22.HoldsF .complex := rule22_holdsF _ _

/-- RUBI 3.3 #23: the same function, with its factors in another order. -/
theorem rule28_holdsF {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" rule28.conditions rule28.body rule28.result rule28.integrals := by
  intro env _ t hF
  simp only [rule28, DefinedF, evalF, recEnv, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true] at hF ⊢
  exact ⟨hF.mono fun _ h => ⟨h.2, h.1⟩, fun Φ hΦ => ⟨.of_forall fun _ => trivial, hΦ.congr_deriv (by ring)⟩⟩

theorem rule28_fractional_real : rule28.HoldsF .real := rule28_holdsF _ _

theorem rule28_fractional_complex : rule28.HoldsF .complex := rule28_holdsF _ _

/-- RUBI 3.3 #9: integration by parts with `(d + e x)/(f + g x)`. -/
theorem rule9_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P) (L : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule9.conditions rule9.body rule9.result rule9.integrals := by
  intro env hcs t hF
  simp [rule9, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g,
    env "n" = n, env "p" = p at *
  have h := hF.self_of_nhds
  have or2 : ∀ v, (¬f + g * v = 0 ∨ P.powDefined ((f + g * v) ^ 2) (-1)) → f + g * v ≠ 0 := fun v h =>
    h.elim id fun h h0 => K.ne_zero _ _ h (by rw [h0]; ring)
  have shift : ∀ v, P.powDefined v p → P.powDefined v (p + -1) := fun v hv => by
    simpa using K.shift_defined _ _ (-1) hv
  refine ⟨hF.mono fun v w => ⟨⟨w.1.1, shift _ w.1.2⟩, .inl (or2 v w.2)⟩, fun Φ hΦ =>
    ⟨hF.mono fun v w => ⟨⟨w.1, .inl ⟨hcs.1, or2 v w.2⟩⟩, .inl hcs.1⟩, ?_⟩⟩
  have hu := K.ne_zero _ _ h.1.1.1
  have hv := or2 t h.2
  have hS := deriv_pow_comp K (deriv_add_ln_linear K L a b h.1.1.1 h.1.1.2) h.1.2
  have hU := K.ne_zero _ _ h.1.2
  have hk : e * f + -(d * g) ≠ 0 := hcs.1
  refine ((((((hasDerivAt_id' t).const_mul e).const_add d).fun_mul hS).fun_mul
    ((((hasDerivAt_id' t).const_mul g).const_add f).const_mul (e * f + -(d * g)) |>.fun_inv
      (mul_ne_zero hk hv))).fun_add (hΦ.const_mul (b * e * n * p * (e * f + -(d * g))⁻¹)).fun_neg).congr_deriv ?_
  have hp : P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) (p + -1) =
      P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) p * (a + b * I.ln (c * P.pow (d + e * t) n))⁻¹ := by
    rw [← sub_eq_add_neg]
    exact (K.pow_sub_one _ hU).trans (div_eq_mul_inv _ _)
  rw [hp]
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) p = S at *
  generalize a + b * I.ln (c * P.pow (d + e * t) n) = V at *
  field_simp
  ring

theorem rule9_v2fractional_real : rule9.HoldsFX rule9.heads .real :=
  ⟨by simp [Supported, rule9.heads], fun E _ => rule9_holdsF (PowerCalc.realWith E) (LogCalc.realWith E)⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule9_v2fractional_complex : rule9.HoldsFX rule9.heads .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule9.heads]) (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule9_holdsF (Laws.offLog E).pow (LogCalc.offLog E)

/-- RUBI 3.3 #53: integration by parts with the integral of `1/√(f1 f2 + g1 g2 x²)`. -/
theorem rule17_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (A : Laws I P) (L : LogCalc I)
    (R : OppositeRoots I) :
    AntiderivSharedHoldsF I P "x" rule17.conditions rule17.body rule17.result rule17.integrals := by
  have K := A.pow
  intro env hcs t hF Φ hΦ
  simp [rule17, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF hΦ ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f1" = f1, env "g1" = g1,
    env "f2" = f2, env "g2" = g2, env "n" = n at *
  have h := hF.self_of_nhds
  have key : ∀ v, (I.rootDefined (f1 + g1 * v) 2 ∧ I.rootDefined (f2 + g2 * v) 2) ∧
      (¬I.root (f1 + g1 * v) 2 = 0 ∧ ¬I.root (f2 + g2 * v) 2 = 0 ∨
        P.powDefined (I.root (f1 + g1 * v) 2 * I.root (f2 + g2 * v) 2) (-1)) →
      (I.rootDefined (f1 * f2 + g1 * g2 * v ^ 2) 2 ∧ I.root (f1 * f2 + g1 * g2 * v ^ 2) 2 =
        I.root (f1 + g1 * v) 2 * I.root (f2 + g2 * v) 2) ∧ I.root (f1 * f2 + g1 * g2 * v ^ 2) 2 ≠ 0 := fun v w => by
    have hr : I.root (f1 + g1 * v) 2 ≠ 0 ∧ I.root (f2 + g2 * v) 2 ≠ 0 :=
      w.2.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
    have h1 := R.mul f1 g1 f2 g2 v hcs.1 hcs.2.1 hcs.2.2.1 w.1.1 w.1.2 (A.of_root_ne w.1.1 hr.1)
      (A.of_root_ne w.1.2 hr.2)
    exact ⟨h1, h1.2 ▸ mul_ne_zero hr.1 hr.2⟩
  refine ⟨⟨hF.mono fun v w => ⟨(key v w.2).1.1, .inl (key v w.2).2⟩, hF.mono fun v w => .inl (K.ne_zero _ _ w.1.1)⟩,
    hF.mono fun v w => w.1, ?_⟩
  refine ((hΦ.1.fun_mul (deriv_add_ln_linear K L a b h.1.1 h.1.2)).fun_add
    (hΦ.2.const_mul (b * e * n)).fun_neg).congr_deriv ?_
  rw [(key t h.2).1.2]
  ring

theorem rule17_v2fractional_real : rule17.HoldsFX rule17.heads .real :=
  ⟨by simp [Supported, rule17.heads],
    fun E _ => rule17_holdsF (Laws.realWith E) (LogCalc.realWith E) (OppositeRoots.realWith E)⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule17_v2fractional_complex : rule17.HoldsFX rule17.heads .complex :=
  holdsFX_offCut_shared (by decide) (by simp [Supported, rule17.heads]) (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule17_holdsF (Laws.offLog E) (LogCalc.offLog E) (OppositeRoots.offLog E)

/-- RUBI 3.3 #17: the factor `√w/(√u √v)` with `u v = f1 f2 w` is locally constant. -/
theorem rule19_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' : Expr}
    {cs : List Cond} (hs : ∀ env, Conds I P env cs → Conds I P env rule19.conditions)
    (hB : Bases I P cs rule19.body F' [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "g1") (.var "g2"))
        (.pow (.app2 .mul (.var "f1") (.var "f2")) (.int (-1)))) (.pow (.var "x") (.int 2)))),
        (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" cs F' rule19.result rule19.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  replace hc := hs _ hc
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule19] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f1" = f1, env "g1" = g1, env "f2" = f2,
    env "g2" = g2, env "n" = n at *
  obtain ⟨q0, q1, q3, q2⟩ := hc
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
  · generalize I.root (1 + g1 * g2 * (f1 * f2)⁻¹ * x ^ 2) 2 = r at rw0 ⊢
    field_simp

theorem rule19_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule19.conditions rule19.body rule19.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  slope_values [rule19] at hc
  simp only [rule19, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  obtain ⟨h1, h2, h4, h3⟩ := hc
  refine ⟨.of_forall fun v => ?_, (varies_two_factors t h1 h2 h3 h4).congr fun v => ?_⟩ <;>
    slope_values [rule19]
  exact mul_ne_zero h2 h3

/-- Off the branch cut of the new root, over ℂ. -/
theorem rule19_v2fractional_complex : rule19.HoldsFX rule19.heads .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule19.heads]) rule19_cut (.inl rfl)
    fun E => rule19_holdsF (Laws.complexWith E) (fun _ h => h) (bases_complex E _ _ _ _ _ (by simp [rule19]))

/-- RUBI 3.3 #17 for `f1 f2 > 0`, over ℝ. -/
theorem rule19_nondegenerate_v2fractional_real :
    rule19_nondegenerate.HoldsFX rule19_nondegenerate.heads .real :=
  ⟨by simp [Supported, rule19_nondegenerate.heads], fun E _ => rule19_holdsF (Laws.realWith E)
    (cs := rule19_nondegenerate.conditions) (fun env h => by
      slope_values [rule19_nondegenerate] at h
      slope_values [rule19] at ⊢
      tauto)
    (bases_real E _ _ [] _ fun env hc x hF hp => by
      have L := Laws.realWith E
      have hx := hF.self_of_nhds
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      slope_values [rule19_nondegenerate] at hc
      slope_values [rule19] at hx ⊢
      obtain ⟨q0, q1, q3, q2, q4⟩ := hc
      obtain ⟨-, ⟨r1, r2⟩, hr⟩ := hx
      have u0 := L.of_root_ne r1 (left_ne_zero_of_mul hr)
      have v0 := L.of_root_ne r2 (right_ne_zero_of_mul hr)
      have hu : 0 < env "f1" + env "g1" * x := lt_of_le_of_ne (by simpa using r1.2) (Ne.symm u0)
      have hv : 0 < env "f2" + env "g2" * x := lt_of_le_of_ne (by simpa using r2.2) (Ne.symm v0)
      rw [two_factors q0 q1 q2]
      exact .inl (mul_pos (inv_pos.2 q4) (mul_pos hu hv)))⟩

end OSR.Rubi.S3_3
