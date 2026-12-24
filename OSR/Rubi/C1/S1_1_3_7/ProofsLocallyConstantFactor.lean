module

public import OSR.Rubi.C1.S1_1_3_7.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.PowerIdentities

@[expose] public section

/-!
# Rubi section 1.1.3.7: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_1_3_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule49_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule49.conditions rule49.body F'
      [((.app2 .add (.app2 .mul (.var "a1") (.var "a2"))
        (.app2 .mul (.app2 .mul (.var "b1") (.var "b2"))
        (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule49.conditions F' rule49.result rule49.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule49] at hc hF hz ⊢
  generalize env "a1" = a1', env "a2" = a2', env "b1" = b1', env "b2" = b2', env "n" = n, env "p" =
      p at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain ⟨k0, j, hj⟩ := q1
  subst hj
  have hU : P.powDefined (a1' + b1' * P.pow x n) p := by grind
  have hW : P.powDefined (a2' + b2' * P.pow x n) p := by grind
  have hV : P.powDefined (a1' * a2' + b1' * b2' * P.pow x (2 * n)) p := hz
  have dx : P.powDefined x n := by grind
  have hX := L.pow_two_mul dx
  have dxx := (L.alg.mul_int x n 2 dx).1
  rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at dxx
  obtain ⟨dx1, -⟩ := L.alg.combo L.pow 1 0 (-1) (n + -1) dx dx (by push_cast; ring)
  have hy := (L.alg.add x (n + -1) n dx1 dx).2
  rw [show n + -1 + n = 2 * n + -1 by ring] at hy
  have ev : a1' * a2' + b1' * b2' * P.pow x (2 * n) = 1 * (a1' + b1' * P.pow x n) *
      (a2' + b2' * P.pow x n) := by
    rw [hX]
    linear_combination -P.pow x n * q2
  have u0 := L.pow.ne_zero _ _ hU
  have w0 := L.pow.ne_zero _ _ hW
  have v0 := L.pow.ne_zero _ _ hV
  obtain ⟨m1, g1⟩ := L.alg.combo L.pow 1 0 (-j) (p + -1 * j) hU hU (by push_cast; ring)
  obtain ⟨m2, g2⟩ := L.alg.combo L.pow 1 0 (-j) (p + -1 * j) hW hW (by push_cast; ring)
  obtain ⟨m3, g3⟩ := L.alg.combo L.pow 1 0 (-j) (p + -1 * j) hV hV (by push_cast; ring)
  have ej : (a1' * a2' + b1' * b2' * P.pow x (2 * n)) ^ j = (a1' + b1' * P.pow x n) ^ j *
      (a2' + b2' * P.pow x n) ^ j := by
    rw [ev, one_mul, mul_zpow]
  have n1 := L.pow_ne hV
  refine ⟨by grind, by grind, ?_, ?_⟩
  · rw [hy]
    have s := slope_of_product (u' := b1' * b2' * (2 * n * (P.pow x (n + -1) * P.pow x n)))
      (v' := b1' * (n * P.pow x (n + -1))) (w' := b2' * (n * P.pow x (n + -1))) v0 u0 w0 ev (by
      linear_combination -(n * P.pow x (n + -1)) * q2)
    linear_combination -(p + -1 * j) * s
  · rw [g1, g2, g3]
    simp only [zpow_neg, zpow_zero, zpow_one, mul_one]
    rw [ej]
    have n2 := zpow_ne_zero j u0
    have n3 := zpow_ne_zero j w0
    generalize P.pow (a1' * a2' + b1' * b2' * P.pow x (2 * n)) p = y1 at *
    generalize (a1' + b1' * P.pow x n) ^ j = y2 at *
    generalize (a2' + b2' * P.pow x n) ^ j = y3 at *
    field_simp

theorem rule49_v2fractional_real : CRule.HoldsFX rule49.heads rule49 .real := by
  refine ⟨by simp [Supported, rule49.heads], fun E _ => rule49_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule49] at hc hx ⊢
  generalize env "a1" = a1', env "a2" = a2', env "b1" = b1', env "b2" = b2', env "n" = n, env "p" =
      p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  have dx : (PowerExt.realWith E).powDefined x n := by grind
  have hX := (Laws.realWith E).pow_two_mul dx
  have ev : a1' * a2' + b1' * b2' * (PowerExt.realWith E).pow x (2 * n) =
      (a1' + b1' * (PowerExt.realWith E).pow x n) * (a2' + b2' * (PowerExt.realWith E).pow x n) :=
      by
    rw [hX]
    linear_combination -(PowerExt.realWith E).pow x n * q2
  rw [ev]
  exact defined_mul (E := E) (show (PowerExt.realWith E).powDefined
      (a1' + b1' * (PowerExt.realWith E).pow x n) p by grind)
    (show (PowerExt.realWith E).powDefined (a2' + b2' * (PowerExt.realWith E).pow x n) p by grind)

theorem rule49_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule49.conditions rule49.body rule49.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule49] at hc'
  simp only [rule49, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  have hn : ∀ᶠ v in nhds t, (PowerExt.complexWith E).powDefined v (env "n") := hF.mono fun v hv =>
      by
    slope_values [rule49] at hv
    grind
  exact ⟨(hF.and hn).mono fun v hv => by
      obtain ⟨hv, h1⟩ := hv
      have h2 := (Laws.complexWith E).pow_two_mul h1
      have h3 := ((Laws.complexWith E).alg.mul_int v _ 2 h1).1
      rw [show env "n" * ((2 : ℤ) : ℂ) = 2 * env "n" by push_cast; ring] at h3
      slope_values [rule49] at hv ⊢
      grind,
      (varies_power_trinomial (E := E) (n := env "n") (env "a1" * env "a2") (b := 0)
        (c := env "b1" * env "b2")
        (by simp_all) (.inr (by grind)) hn).congr fun v => by
      slope_values [rule49]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule49_v2fractional_complex : CRule.HoldsFX rule49.heads rule49 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule49.heads]) rule49_cut (.inl rfl)
    fun E => rule49_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule49]))

end OSR.Rubi.S1_1_3_7
