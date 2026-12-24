module

public import OSR.Rubi.C4.S4_3_2_3.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-!
# Rubi section 4.3.2.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S4_3_2_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule7_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule7.conditions rule7.body F'
      [((.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule7.conditions F' rule7.result rule7.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule7] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨j, rfl⟩, q1, q2⟩ := hc
  obtain ⟨⟨⟨d0, h1⟩, d2, h2⟩, d1, h3⟩ := hF
  have n0 := L.pow.ne_zero _ _ hz
  have t0 := right_ne_zero_of_mul (L.pow.ne_zero _ _ h1)
  have a0 := L.pow.ne_zero _ _ h2
  have D := FnDeriv.cot L.fn d1 rfl
  have DT := FnDeriv.tan L.fn d0 rfl
  have e0 := L.fn.tan_inv (e + f * x)
  have e1 : a + b * (I.tan (e + f * x)) = (I.tan (e + f * x)) * (b + a * (I.fn .cot (e + f * x))) :=
      by
    rw [e0]
    field_simp
    ring
  have b0 : b + a * (I.fn .cot (e + f * x)) ≠ 0 := fun h => a0 (by rw [e1, h, mul_zero])
  have b1 := L.pow.int_defined _ j b0
  have h4 := L.pow.defined_of_eq j hz (add_comm (j : 𝕜) p)
  have h5 := L.pow.pow_eq j n0 (add_comm (j : 𝕜) p)
  have u4 := L.alg.ne_zero _ _ h4
  have u5 := L.alg.ne_zero _ _ hz
  have s1 := zpow_ne_zero j n0
  refine ⟨by grind, by grind, ?_, ?_⟩
  · rw [e0]
    field_simp
    ring
  · have e2 : (I.tan (e + f * x)) ^ j = ((I.fn .cot (e + f * x)) ^ j)⁻¹ := by rw [e0, inv_zpow]
    rw [h5, L.pow.pow_int, L.pow.pow_int, e1, mul_zpow, e2]
    field_simp

theorem rule7_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule7.conditions rule7.body rule7.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule7] at hc'
  simp only [rule7, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule7] at hv ⊢
      try grind,
      ((varies_cotangent (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)
        (hF.mono fun v hv => by
      slope_values [rule7] at hv
      grind)).const_add (0)).congr fun v => by
      slope_values [rule7]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule7_v2fractional_complex : CRule.HoldsFX rule7.heads rule7 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule7.heads]) rule7_cut (.inl rfl)
    fun E => rule7_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule7]))

end OSR.Rubi.S4_3_2_3
