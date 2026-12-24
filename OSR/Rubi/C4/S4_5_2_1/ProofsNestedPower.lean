module

public import OSR.Rubi.C4.S4_5_2_1.StatedNestedPower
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
# Rubi section 4.5.2.1: the power of a power of a secant or a cosecant

The factor `c^k (c u^p)^(n - k) / u^(p (n - k))` is locally constant.
-/

namespace OSR.Rubi.S4_5_2_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule47_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {F' : Expr}
    (hB : Bases I P rule47.conditions rule47.body F'
      [((.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))),
        (.var "p")), ((.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))),
        (.app2 .mul (.var "p") (.app2 .add (.var "n") (.app2 .mul (.int (-1))
        (.fn "k" (.args [(.var "n")]))))))]) :
    AntiderivRecHoldsF I P "x" rule47.conditions F' rule47.result rule47.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule47] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [n] = K at *
  obtain ⟨⟨_, j, rfl⟩, _⟩ := hc
  obtain ⟨⟨d1, h1⟩, ⟨-, h2⟩, h3⟩ := hF
  obtain ⟨-, hr⟩ := hz
  have D := FnDeriv.sec L.fn d1 rfl
  have x0 := L.pow.ne_zero _ _ h2
  have y0 := L.pow.ne_zero _ _ h3
  obtain ⟨g1, g2⟩ := L.alg.combo L.pow (u := c * P.pow (d * I.fn .sec (e + f * x)) p) (p := n) (q := n) 1 0 (-j)
    (n + -1 * (j : 𝕜)) h3 h3 (by push_cast; ring)
  obtain ⟨g3, g4⟩ := L.alg.mul_int (d * I.fn .sec (e + f * x)) p j h2
  obtain ⟨g5, g6⟩ := L.alg.add (d * I.fn .sec (e + f * x)) (p * (n + -1 * (j : 𝕜))) (p * (j : 𝕜)) hr g3
  have eq : p * (n + -1 * (j : 𝕜)) + p * (j : 𝕜) = n * p := by ring
  rw [eq] at g5 g6
  have w0 := L.alg.ne_zero _ _ hr
  have c0 : c ≠ 0 := left_ne_zero_of_mul y0
  have p0 := L.alg.ne_zero _ _ h2
  have s0 : I.fn .sec (e + f * x) ≠ 0 := right_ne_zero_of_mul x0
  have r0 : d ≠ 0 := left_ne_zero_of_mul x0
  have cj : P.powDefined c (j : 𝕜) := L.pow.int_defined c j c0
  refine ⟨by simp_all, by simp_all, ?_, ?_⟩
  · field_simp
    ring
  · rw [g2, g6, g4, L.pow.pow_int, zpow_one, zpow_zero, mul_zpow]
    have c1 := zpow_ne_zero j c0
    have p1 := zpow_ne_zero j p0
    simp only [zpow_neg]
    generalize P.pow (d * I.fn .sec (e + f * x)) (p * (n + -1 * (j : 𝕜))) = X1 at *
    generalize P.pow (d * I.fn .sec (e + f * x)) p ^ j = X2 at *
    generalize c ^ j = X3 at *
    field_simp

theorem rule47_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule47.conditions rule47.body rule47.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule47] at hc'
  simp only [rule47, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  have d0 : env "d" ≠ 0 := by
    have h := hF.self_of_nhds
    slope_values [rule47] at h
    exact left_ne_zero_of_mul ((Laws.complexWith E).pow.ne_zero _ _ h.2.1.2)
  exact ⟨hF.mono fun v hv => by
      slope_values [rule47] at hv ⊢
      exact hv.1.1,
      ((varies_secant (E := E) (t := t) (a := env "e") (b := env "f") hc'.2 (hF.mono fun v hv => by
        slope_values [rule47] at hv
        exact hv.1.1)).const_mul (c := env "d") d0).congr fun v => by
      slope_values [rule47]⟩

/-- Off the branch cut of the power, over ℂ. -/
theorem rule47_v2fractional_complex : CRule.HoldsFX rule47.heads rule47 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule47.heads]) rule47_cut (.inl rfl)
    fun E => rule47_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule47]))

theorem rule48_corrected_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {F' : Expr}
    (hB : Bases I P rule48_corrected.conditions rule48_corrected.body F'
      [((.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))),
        (.var "p")), ((.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))),
        (.app2 .mul (.var "p") (.app2 .add (.var "n") (.app2 .mul (.int (-1))
        (.fn "k" (.args [(.var "n")]))))))]) :
    AntiderivRecHoldsF I P "x" rule48_corrected.conditions F' rule48_corrected.result rule48_corrected.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule48_corrected] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [n] = K at *
  obtain ⟨⟨_, j, rfl⟩, _⟩ := hc
  obtain ⟨⟨d1, h1⟩, ⟨-, h2⟩, h3⟩ := hF
  obtain ⟨-, hr⟩ := hz
  have D := FnDeriv.csc L.fn d1 rfl
  have x0 := L.pow.ne_zero _ _ h2
  have y0 := L.pow.ne_zero _ _ h3
  obtain ⟨g1, g2⟩ := L.alg.combo L.pow (u := c * P.pow (d * I.fn .csc (e + f * x)) p) (p := n) (q := n) 1 0 (-j)
    (n + -1 * (j : 𝕜)) h3 h3 (by push_cast; ring)
  obtain ⟨g3, g4⟩ := L.alg.mul_int (d * I.fn .csc (e + f * x)) p j h2
  obtain ⟨g5, g6⟩ := L.alg.add (d * I.fn .csc (e + f * x)) (p * (n + -1 * (j : 𝕜))) (p * (j : 𝕜)) hr g3
  have eq : p * (n + -1 * (j : 𝕜)) + p * (j : 𝕜) = n * p := by ring
  rw [eq] at g5 g6
  have w0 := L.alg.ne_zero _ _ hr
  have c0 : c ≠ 0 := left_ne_zero_of_mul y0
  have p0 := L.alg.ne_zero _ _ h2
  have s0 : I.fn .csc (e + f * x) ≠ 0 := right_ne_zero_of_mul x0
  have r0 : d ≠ 0 := left_ne_zero_of_mul x0
  have cj : P.powDefined c (j : 𝕜) := L.pow.int_defined c j c0
  refine ⟨by simp_all, by simp_all, ?_, ?_⟩
  · field_simp
    ring
  · rw [g2, g6, g4, L.pow.pow_int, zpow_one, zpow_zero, mul_zpow]
    have c1 := zpow_ne_zero j c0
    have p1 := zpow_ne_zero j p0
    simp only [zpow_neg]
    generalize P.pow (d * I.fn .csc (e + f * x)) (p * (n + -1 * (j : 𝕜))) = X1 at *
    generalize P.pow (d * I.fn .csc (e + f * x)) p ^ j = X2 at *
    generalize c ^ j = X3 at *
    field_simp

theorem rule48_corrected_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule48_corrected.conditions rule48_corrected.body rule48_corrected.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule48_corrected] at hc'
  simp only [rule48_corrected, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  have d0 : env "d" ≠ 0 := by
    have h := hF.self_of_nhds
    slope_values [rule48_corrected] at h
    exact left_ne_zero_of_mul ((Laws.complexWith E).pow.ne_zero _ _ h.2.1.2)
  exact ⟨hF.mono fun v hv => by
      slope_values [rule48_corrected] at hv ⊢
      exact hv.1.1,
      ((varies_cosecant (E := E) (t := t) (a := env "e") (b := env "f") hc'.2 (hF.mono fun v hv => by
        slope_values [rule48_corrected] at hv
        exact hv.1.1)).const_mul (c := env "d") d0).congr fun v => by
      slope_values [rule48_corrected]⟩

/-- Off the branch cut of the power, over ℂ. -/
theorem rule48_corrected_v2fractional_complex : CRule.HoldsFX rule48_corrected.heads rule48_corrected .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule48_corrected.heads]) rule48_corrected_cut (.inl rfl)
    fun E => rule48_corrected_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule48_corrected]))

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule48_nondegenerate_corrected_reduction [CharZero 𝕜] (L : Laws I P) (Mo : MonomialLaws I P)
    (hc : CoshCalc I) :
    AntiderivRecHoldsF I P "x" rule48_nondegenerate_corrected.conditions rule48_nondegenerate_corrected.body
        rule48_nondegenerate_corrected.result rule48_nondegenerate_corrected.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule48_nondegenerate_corrected)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rule48_nondegenerate_corrected, rule48_corrected, Conds, CondVal, Doms, Dom, val, withHoles, evalF,
      DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "p" = p, env "n" = n at *
  have hdk : I.ext.fnDefined "k" [n] := hc.1.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [n] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1, Ho2⟩ := hc
  obtain ⟨⟨H1, H2⟩, ⟨H3, H4⟩, H5⟩ := hF
  have hp1 := L.shift (v := d * I.fn .csc (e + f * x)) (e := p + -1) (r := P.pow (d * I.fn .csc
      (e + f * x)) p * (d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by
      linear_combination P.pow (d * I.fn .csc (e + f * x)) p * h)
  have hp2 := L.int_pow (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (hn1)
      (by push_cast; ring) (rfl)
  have hz1 : P.pow (d * I.fn .csc (e + f * x)) p ^ (-k1) = (P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow_ne H4) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (c * P.pow (d * I.fn .csc (e + f * x)) p) ^ (-k1) = (P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ * (c ^ k1)⁻¹ := by
    rw [show c * P.pow (d * I.fn .csc (e + f * x)) p = P.pow (d * I.fn .csc
        (e + f * x)) p * c by ring, mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := c * P.pow (d * I.fn .csc (e + f * x)) p) (e := n + -1 * (k1 : 𝕜)) (r :=
      P.pow (c * P.pow (d * I.fn .csc (e + f * x)) p) n * ((P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ * (c ^ k1)⁻¹)) 1 (-k1) H5 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hd1 : P.powDefined (c * P.pow (d * I.fn .csc (e + f * x)) p) n := (show c * P.pow
      (d * I.fn .csc (e + f * x)) p = c * P.pow (d * I.fn .csc (e + f * x)) p by ring) ▸ H5
  have hl1 : P.powDefined (d * I.fn .csc (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) :=
      Mo.nested_one H4 hd1 (fun ⟨u, hu⟩ ⟨w, hw⟩ => ⟨1 * u * w + ((-k1)) * w + 0,
      by push_cast; linear_combination (1 * p) * hu + ((1 : 𝕜) * u + (-(k1 : 𝕜))) * hw⟩) Mo.one
      (Ho1.elim (fun ⟨z, hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z +
      ((-k1)) * j + 0, by
      push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inr hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h)) (Ho2.elim (fun ⟨z,
        hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z + ((-k1)) * j + 0,
        by push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inl hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h))
  have hz3 : P.pow (d * I.fn .csc (e + f * x)) p ^ (-k1 - 1) = (P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.fn .csc (e + f * x)) p)⁻¹ := zpow_shift (n := k1)
      (L.pow_ne H4) (-1) (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : c ^ (-k1 - 1) = (c ^ k1)⁻¹ * c⁻¹ := zpow_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (c * P.pow (d * I.fn .csc (e + f * x)) p) ^ (-k1 - 1) = (P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.fn .csc (e + f * x)) p)⁻¹ * ((c ^ k1)⁻¹ * c⁻¹) := by
    rw [show c * P.pow (d * I.fn .csc (e + f * x)) p = P.pow (d * I.fn .csc
        (e + f * x)) p * c by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := c * P.pow (d * I.fn .csc (e + f * x)) p) (e := n + -1 * (k1 : 𝕜) + -1)
      (r := P.pow (c * P.pow (d * I.fn .csc (e + f * x)) p) n * ((P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.fn .csc (e + f * x)) p)⁻¹ * ((c ^ k1)⁻¹ * c⁻¹))) 1
      (-k1 - 1) H5 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := d * I.fn .csc (e + f * x)) (e := p * (n + -1 * (k1 : 𝕜)) + -1) (r :=
      P.pow (d * I.fn .csc (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) * (d * I.fn .csc
      (e + f * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.shift₂ (v := d * I.fn .csc (e + f * x)) (e := n * p) (r := P.pow (d * I.fn .csc
      (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) * P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1) 1 k1 0 hl1 H4
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨H3, H2⟩, H3, hp6.1⟩, ⟨⟨⟨hp2.1, ⟨H3, H4⟩, hp3.1⟩, ⟨H3, hl1⟩, (L.pow_ne hl1)⟩,
      fun _ => FnDeriv.csc L.fn H3 rfl, fun _ => FnDeriv.csc L.fn H3 rfl⟩, fun ψ => ?_⟩
  have hx1 : P.pow (d * I.fn .csc (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (d * I.fn .csc (e + f * x)) p ≠ 0 := (L.pow_ne H4)
  have hx3 : P.pow (d * I.fn .csc (e + f * x)) p ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H4))
  have hx4 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hn3 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
      linear_combination I.fn .csc (e + f * x) * h)
  have hx5 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H1)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (d * X1) p = X3 at *
  generalize P.pow (c * X3) n = X4 at *
  generalize c ^ k1 = X5 at *
  generalize X3 ^ k1 = X6 at *
  generalize P.pow (d * X1) (p * (n + -1 * (k1 : 𝕜))) = X7 at *
  generalize I.fn .cot (e + f * x) = X8 at *
  field_simp
  ring

theorem rule48_nondegenerate_corrected_v2fractional_real : CRule.HoldsFX rule48_nondegenerate_corrected.heads
    rule48_nondegenerate_corrected .real :=
  ⟨by
      simp [Supported, rule48_nondegenerate_corrected.heads],
        fun E _ => rule48_nondegenerate_corrected_reduction (Laws.realWith E) (MonomialLaws.realWith E)
        (CoshCalc.realWith E)⟩

end

end OSR.Rubi.S4_5_2_1
