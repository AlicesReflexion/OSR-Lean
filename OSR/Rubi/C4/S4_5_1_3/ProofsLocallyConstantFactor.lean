module

public import OSR.Rubi.C4.S4_5_1_3.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-!
# Rubi section 4.5.1.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S4_5_1_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule6_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule6.conditions rule6.body F'
      [((.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))), (.var "m")),
        ((.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin
        (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.var "m"))]) :
    AntiderivRecHoldsF I P "x" rule6.conditions F' rule6.result rule6.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule6] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "p" =
      p at *
  obtain ⟨⟨k0, j, hj⟩, q1, q2⟩ := hc
  obtain ⟨z1, z2⟩ := hz
  obtain ⟨h1, d1, h2⟩ := hF
  generalize I.ext.fn "k" [m] = K at *
  subst hj
  have s0 := L.pow.ne_zero _ _ z1
  have b0 := L.pow.ne_zero _ _ z2
  have a0 := L.pow.ne_zero _ _ h2
  have D := FnDeriv.csc L.fn d1 rfl
  have eb : b + a * (I.sin (e + f * x)) = (I.sin (e + f * x)) * (a + b * (I.fn .csc (e + f * x))) :=
      by
    rw [L.fn.csc_eq]
    field_simp
    ring
  have l := product_slope (m + -1 * (j : 𝕜)) s0 a0 eb
    (u' := (I.cos (e + f * x)) * f) (v' := b * (-((I.fn .csc (e + f * x)) * (I.fn .cot (e + f * x)))
      * f)) (z' := a * ((I.cos (e + f * x)) * f)) (by
      rw [L.fn.csc_eq, L.fn.cot_eq]
      field_simp
      ring)
  have k : m + -1 * (j : 𝕜) = m + (-j : ℤ) := by push_cast; ring
  have g1 := L.pow.defined_of_eq (-j) z1 k
  have g2 := L.pow.defined_of_eq (-j) z2 k
  have g3 := L.pow.defined_of_eq (-j) h2 k
  have u1 := L.alg.ne_zero _ _ z1
  have u2 := L.alg.ne_zero _ _ z2
  have s1 := zpow_ne_zero j s0
  have a1 := zpow_ne_zero j a0
  refine ⟨by grind, by grind, by linear_combination l, ?_⟩
  rw [L.pow.pow_eq (-j) s0 k, L.pow.pow_eq (-j) b0 k, L.pow.pow_eq (-j) a0 k]
  have e2 : (b + a * (I.sin (e + f * x))) ^ (-j) = (I.sin (e + f * x)) ^ (-j) *
      (a + b * (I.fn .csc (e + f * x))) ^ (-j) := by rw [eb, mul_zpow]
  rw [e2]
  simp only [zpow_neg]
  field_simp

theorem rule6_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule6.conditions rule6.body rule6.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule6] at hc'
  simp only [rule6, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule6] at hv ⊢
      try grind,
      ((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_add
        (0)).congr fun v => by
      slope_values [rule6]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule6] at hv ⊢
      try grind,
      (((varies_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul
        (c := (env "a")) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rule6]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule6.heads]) rule6_cut (.inl rfl)
    fun E => rule6_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule6]))

end OSR.Rubi.S4_5_1_3
