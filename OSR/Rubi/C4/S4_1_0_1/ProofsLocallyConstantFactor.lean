module

public import OSR.Rubi.C4.S4_1_0_1.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-!
# Rubi section 4.1.0.1: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S4_1_0_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule12_source_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {F' : Expr}
    (hB : Bases I P rule12_source.conditions rule12_source.body F'
      [((.app1 .sin (.app2 .add (.app2 .mul (.int 2) (.var "e"))
        (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.var "x")))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule12_source.conditions F' rule12_source.result
      rule12_source.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule12_source] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "osrIntegral1" = osrIntegral1
      at *
  obtain ⟨q1, q2, q3⟩ := hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have e0 : I.sin (2 * e + 2 * f * x) = 2 * (I.sin (e + f * x)) * (I.cos (e + f * x)) := by
    rw [← L.fn.sin_two]
    congr 1
    ring
  have e1 : I.cos (2 * e + 2 * f * x) = 1 - 2 * (I.sin (e + f * x)) ^ 2 := by
    rw [← L.fn.cos_two]
    congr 1
    ring
  have w0 := L.pow.ne_zero _ _ hz
  have s0 : (I.sin (e + f * x)) ≠ 0 := fun h => w0 (by rw [e0, h]; ring)
  have c0 : (I.cos (e + f * x)) ≠ 0 := fun h => w0 (by rw [e0, h]; ring)
  have dw := L.root_of_half _ _ 1 hz (by norm_num)
  have w1 := L.root_ne dw w0
  have s := L.fn.sq (e + f * x)
  have t1 := left_ne_zero_of_mul h3
  have t2 := right_ne_zero_of_mul h3
  refine ⟨by grind, by grind, ?_, ?_⟩
  · rw [e0, e1]
    field_simp
    linear_combination -f * s
  · generalize I.root (I.sin (2 * e + 2 * f * x)) 2 = W at *
    field_simp

theorem rule12_source_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E)
    "x"
    rule12_source.conditions rule12_source.body rule12_source.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule12_source] at hc'
  simp only [rule12_source, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule12_source] at hv ⊢
      try grind,
      ((varies_sine (E := E) (t := t) (a := (2 * (env "e"))) (b := (2 * (env "f")))
        (by simp_all)).const_add (0)).congr fun v => by
      slope_values [rule12_source]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule12_source_v2fractional_complex : CRule.HoldsFX rule12_source.heads rule12_source
    .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule12_source.heads]) rule12_source_cut
      (.inl rfl)
    fun E => rule12_source_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _
      (by simp [rule12_source]))

end OSR.Rubi.S4_1_0_1
