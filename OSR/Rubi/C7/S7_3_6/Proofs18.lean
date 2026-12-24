module

public import OSR.Rubi.C7.S7_3_6.Stated
public import OSR.Rubi.C7.S7_3_6.StatedLocallyConstantFactor
public import OSR.Toolkit.ConjugatePowers
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.NoCommonDomain

@[expose] public section

/-! # Rubi section 7.3.6: rule 39 over ℂ, and rule 82, which has no common domain over ℝ -/

namespace OSR.Rubi.S7_3_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule39_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (Lf : FunLaws I P)
    (J : PowerIdentities I P) {F' :
    Expr}
    (hB : Bases I P rule39.conditions rule39.body F'
      [((.var "x"), (.app2 .mul (.int 2) (.var "p"))), ((.app2 .add (.int 1)
        (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
        (.pow (.var "x") (.int 2)))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule39.conditions F' rule39.result rule39.integrals := by
  have L := Lf.toLaws
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule39] at hc hF hz ⊢
  obtain ⟨C, X⟩ := conjugatePowers_arctanh Lf J hF.2
  have eZ : 1 + -(env "a" * x) ^ 2 = 1 + -1 * env "a" ^ 2 * x ^ 2 := by ring
  have hk := C.left_only L (p := env "p") (k := env "n" * 2⁻¹) (r := env "p" + -(env "n" * 2⁻¹)) (s := env "n") rfl (by ring)
  have hn := L.pow_neg (C.prod (env "p" + -(env "n" * 2⁻¹))).1
  rw [show -(env "p" + -(env "n" * 2⁻¹)) = env "n" * 2⁻¹ + -1 * env "p" by ring] at hn
  have hr := L.dom_neg (C.prod (env "p" + -(env "n" * 2⁻¹))).1
  rw [show -(env "p" + -(env "n" * 2⁻¹)) = env "n" * 2⁻¹ + -1 * env "p" by ring] at hr
  have hr0 := L.pow_ne (C.prod (env "p" + -(env "n" * 2⁻¹))).1
  have hs := C.left (env "n")
  replace X := X (env "n")
  rw [← X] at hk
  clear X C
  rw [eZ] at hk hn hr hr0
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "u" = u at *
  obtain ⟨q1, q2⟩ := hc
  have a0 : PowerValue P x ((2 * p)) (P.pow x ((2 * p))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have d1 := a0.1
  have dv00 : P.powDefined ((1 + (((-1) * (a) ^ 2) * (x) ^ 2))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerValue P ((1 + (((-1) * (a) ^ 2) * (x) ^ 2))) (p)
      (P.pow ((1 + (((-1) * (a) ^ 2) * (x) ^ 2))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d2 := v00.1
  have e0 : (c + (d * ((x) ^ 2)⁻¹)) = (d) * (x ^ 2)⁻¹ * ((1 + (((-1) * (a) ^ 2) * (x) ^ 2))) := by
    try generalize P.pow x ((2 * p)) = y0 at *
    first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P ((c + (d * ((x) ^ 2)⁻¹))) (p) (P.pow ((c + (d * ((x) ^ 2)⁻¹))) (p)) :=
      ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d3 := u00.1
  have k_d : d ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((d * ((-1) * ((x) ^ 2) ^ (-2 : ℤ) * (2 * x ^ 1 * 1)))) * ((c + (d * ((x) ^ 2)⁻¹)))⁻¹ =
      ((-2)) * x⁻¹ + ((((-1) * (a) ^ 2) * (2 * x ^ 1 * 1))) * ((1 + (((-1) * (a) ^ 2) * (x) ^ 2)))⁻¹
      := slope_monomial u0n v00n x0 (by
    generalize P.pow x ((2 * p)) = y0 at *
    field_simp
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (c + (d * ((x) ^ 2)⁻¹)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize (1 + (((-1) * (a) ^ 2) * (x) ^ 2)) = v0b at *
    generalize P.pow x ((2 * p)) = y0 at *
    generalize P.pow v0b (p) = yv0 at *
    generalize P.pow u0b (p) = yv1 at *
    rw [hn]
    generalize P.pow v0b (p + -(n * 2⁻¹)) = R at *
    generalize P.pow (1 + a * x) n = S at *
    field_simp
    linear_combination -I.ext.fn "u" [x] * hk

theorem rule39_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule39.conditions rule39.body rule39.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule39] at hc'
  simp only [rule39, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule39] at hv ⊢,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [rule39]⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule39] at hv ⊢,
      (((Varies.sq t).const_mul (c := ((-1) * ((env "a")) ^ 2)) (by grind)).const_add (1)).congr fun
        v => by
      slope_values [rule39]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule39_v2fractional_complex : CRule.HoldsFX rule39.heads rule39 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule39.heads]) rule39_cut (.inl rfl)
    fun E => rule39_holdsF (FunLaws.complexWith E) (PowerIdentities.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule39]))

/-- `arctanh (1/w)` is real for `|w| > 1` and `arctanh w` for `|w| < 1`. -/
theorem rule82_no_common_real_domain : rule82.NoCommonRealDomain [] := by
  refine CRule.noCommonRealDomain_of fun E _ env _ v hF hO => ?_
  obtain ⟨w, hw, -, hI⟩ := hO
  have hI := hI _ (List.mem_singleton_self _)
  have ha : w "a" = env "a" := by rw [hw "a" (by simp [rule82])]; simp [rule82]
  have hb : w "b" = env "b" := by rw [hw "b" (by simp [rule82])]; simp [rule82]
  have hc : w "c" = env "c" := by rw [hw "c" (by simp [rule82])]; simp [rule82]
  have hx : w "x" = v := by rw [hw "x" (by simp [rule82])]; simp [rule82]
  simp only [rule82, List.lookup] at hF hI
  simp only [DefinedF, evalF, ha, hb, hc, hx, ↓evalF_neg_one, ↓definedF_neg_one] at hF hI
  simp [Interp.real, Interp.withExt, -mul_inv_rev] at hF hI
  have h3 : env "c" * (env "a" + env "b" * v) ≠ 0 := mul_ne_zero hF.1.1 hF.1.2
  generalize env "c" * (env "a" + env "b" * v) = z at *
  have h1 : z ^ 2 < 1 := by nlinarith [hI.1, hI.2]
  have h2 : (z⁻¹) ^ 2 < 1 := by nlinarith [hF.2.1, hF.2.2]
  have h4 : z ^ 2 * (z⁻¹) ^ 2 = 1 := by field_simp
  nlinarith [sq_nonneg z, sq_nonneg z⁻¹]

end OSR.Rubi.S7_3_6
