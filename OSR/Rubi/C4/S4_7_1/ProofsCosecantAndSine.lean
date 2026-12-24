module

public import OSR.Rubi.C4.S4_7_1.StatedCosecantAndSine
public import OSR.Toolkit.FactorReduction
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantTrigonometric
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.TrigReduction

@[expose] public section

/-!
# Rubi section 4.7.1: the corrected form of the rule for `(c csc)^m (d sin)^n`

The factor `(c csc u)^m (d sin u)^m` is locally constant.
-/

namespace OSR.Rubi.S4_7_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule6_corrected_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {F' : Expr}
    (hB : Bases I P rule6_corrected.conditions rule6_corrected.body F'
      [((.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))),
        (.var "m"))]) :
    AntiderivRecHoldsF I P "x" rule6_corrected.conditions F' rule6_corrected.result
      rule6_corrected.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule6_corrected] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  obtain ⟨⟨h0, d1, h1⟩, h2⟩ := hF
  have D := FnDeriv.csc L.fn d1 rfl
  have x0 := L.pow.ne_zero _ _ h1
  have p0 := L.alg.ne_zero _ _ hz
  obtain ⟨g1, g2⟩ := L.alg.combo L.pow (u := d * I.sin (a + b * x)) (p := n) (q := m) 1 (-1) 0
    (n + -1 * m) h2 hz (by push_cast; ring)
  have y0 := L.pow.ne_zero _ _ h2
  have c0 : c ≠ 0 := left_ne_zero_of_mul x0
  have s0 : I.fn .csc (a + b * x) ≠ 0 := right_ne_zero_of_mul x0
  have d0 : d ≠ 0 := left_ne_zero_of_mul y0
  have t0 : I.sin (a + b * x) ≠ 0 := right_ne_zero_of_mul y0
  refine ⟨⟨h0, g1⟩, ⟨⟨⟨c0, d1, s0, D⟩, h1⟩, ⟨d0, t0⟩, hz⟩, ?_, ?_⟩
  · rw [L.fn.cot_csc, L.fn.sin_csc]
    field_simp
    ring
  · rw [g2, zpow_one, zpow_zero, zpow_neg_one, mul_one]
    field_simp

theorem rule6_corrected_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule6_corrected.conditions rule6_corrected.body rule6_corrected.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule6_corrected] at hc'
  simp only [rule6_corrected, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  have d0 : env "d" ≠ 0 := by
    have h := hF.self_of_nhds
    slope_values [rule6_corrected] at h
    exact left_ne_zero_of_mul ((Laws.complexWith E).pow.ne_zero _ _ h.2)
  exact ⟨.of_forall fun v => by
      slope_values [rule6_corrected],
      ((varies_sine (E := E) (t := t) (a := env "a") (b := env "b") hc').const_mul (c := env "d") d0).congr
        fun v => by
      slope_values [rule6_corrected]⟩

/-- Off the branch cut of the power of the sine, over ℂ. -/
theorem rule6_corrected_v2fractional_complex :
    CRule.HoldsFX rule6_corrected.heads rule6_corrected .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule6_corrected.heads]) rule6_corrected_cut
    (.inl rfl)
    fun E => rule6_corrected_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule6_corrected]))

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule6_nondegenerate_corrected_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P) :
    AntiderivRecHoldsF I P "x" rule6_nondegenerate_corrected.conditions rule6_nondegenerate_corrected.body
        rule6_nondegenerate_corrected.result rule6_nondegenerate_corrected.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule6_nondegenerate_corrected)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule6_nondegenerate_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
      DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "m" = m, env "d" = d, env "n" = n at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  have Ho1 := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination I.fn .csc (a + b * x) * h)
  have hn2 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination I.sin (a + b * x) * h)
  have hn3 : c * d ≠ 0 := by
    rw [show c * d = c * d by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hc1 : PowerIs P (c * d) m _ := Mo.const Ho1 (1) one_ne_zero (by
      first | ring1 | (field_simp <;> ring)) L.pow hn3
  have hn5 : I.sin (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination d * h)
  have hm1 : PowerIs P (d * I.sin (a + b * x)) m ((P.pow (c * I.fn .csc (a + b * x)) m)⁻¹ * P.pow
      (c * d) m) := (Mo.mul (Mo.inv (PowerIs.of H2)) hc1).congr (by
      have hz0 : d ≠ 0 := hn2; have hz1 : I.sin (a + b * x) ≠ 0 := hn5; have hz2 : c ≠ 0 :=
        hn1; simp only [L.fn.csc_eq]; first | ring1 | (field_simp <;> ring))
  have hp1 := L.shift (v := d * I.sin (a + b * x)) (e := m) (r := (P.pow (c * I.fn .csc
      (a + b * x)) m)⁻¹ * P.pow (c * d) m) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * I.fn .csc (a + b * x)) (e := m + -1) (r := P.pow (c * I.fn .csc
      (a + b * x)) m * (c * I.fn .csc (a + b * x))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.sin (a + b * x)) (e := m + -1) (r := (P.pow (c * I.fn .csc
      (a + b * x)) m)⁻¹ * P.pow (c * d) m * (d * I.sin (a + b * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift₂ (v := d * I.sin (a + b * x)) (e := n + -1 * m) (r := P.pow (d * I.sin
      (a + b * x)) n * ((P.pow (c * I.fn .csc (a + b * x)) m)⁻¹ * P.pow (c * d) m)⁻¹) 1
      (-1) 0 H3 hm1.1
      rfl (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨hp4.1, ⟨⟨⟨H1, H2⟩, hp1.1⟩, fun _ => FnDeriv.csc L.fn H1 rfl⟩, fun ψ => ?_⟩
  have e1 := L.fn.cot_csc (a + b * x)
  have e2 := L.fn.sin_csc (a + b * x)
  have hc2 : PowerIs P (c * d) m _ := Mo.const Ho1 (1) one_ne_zero (by
      first | ring1 | (field_simp <;> ring)) L.pow hn3
  have hm2 : PowerIs P (c * d) m (P.pow (c * d) m) := hc2.congr (by
      have hz0 : c ≠ 0 := hn1; have hz1 : d ≠ 0 := hn2; first | ring1 | (field_simp <;> ring))
  have hp5 := L.shift (v := c * d) (e := m) (r := P.pow (c * d) m) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (c * d) m ≠ 0 := (L.pow_ne hc1.1)
  have hx2 : P.pow (c * I.fn .csc (a + b * x)) m ≠ 0 := (L.pow_ne H2)
  have hx3 : I.fn .csc (a + b * x) ≠ 0 := (L.fn.csc_ne_zero H1)
  generalize I.fn .csc (a + b * x) = X1 at *
  generalize I.sin (a + b * x) = X2 at *
  generalize P.pow (c * X1) m = X3 at *
  generalize P.pow (d * X2) n = X4 at *
  generalize P.pow (c * d) m = X5 at *
  generalize I.fn .cot (a + b * x) = X6 at *
  generalize I.cos (a + b * x) = X7 at *
  subst e1 e2
  field_simp
  ring

theorem rule6_nondegenerate_corrected_v2fractional_real : CRule.HoldsFX rule6_nondegenerate_corrected.heads
    rule6_nondegenerate_corrected .real :=
  ⟨by
      simp [Supported, rule6_nondegenerate_corrected.heads],
        fun E _ => rule6_nondegenerate_corrected_reduction (Laws.realWith E) (MonomialLaws.realWith E)⟩

end

end OSR.Rubi.S4_7_1
