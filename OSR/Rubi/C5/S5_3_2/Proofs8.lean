module

public import OSR.Rubi.C5.S5_3_2.Stated2
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.ScaledBase

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.2: the factor of `(d x)^m` -/

namespace OSR.Rubi.S5_3_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

section
/-- `rule21` with `arctan(c x^n)` in the remaining integral, where RUBI has `arctan(c x)`. -/
def rule21_corrected : CRule := {rule21 with
  id := rule21.id ++ "_corrected"
  integrals := [("I1", .app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))]
  conditions := [.int (.fn "k" (.args [.var "m"])), .or (.int (.var "m")) (.gt (.var "d") (.int 0))]}

noncomputable def rule21_corrected.heads : List OSR.HeadSem := []

/-- The factor `(d x)^(m - k)/x^(m - k)` is locally constant. -/
theorem rule21_corrected_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hs : ∀ d u p, I.lt 0 d → P.powDefined (d * u) p → P.powDefined u p) :
    AntiderivRecHoldsF I P "x" rule21_corrected.conditions rule21_corrected.body rule21_corrected.result rule21_corrected.integrals := by
  refine L.slope_bases (zs := []) (fun env _ x hF => ⟨hF, rfl, by simp⟩) _ (by rfl) (by decide)
    fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  simp only [rule21_corrected, rule21] at hc hF ⊢
  slope_values [rule21_corrected] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p, env "n" = n at *
  obtain ⟨⟨hk, j, hj⟩, hd⟩ := hc
  obtain ⟨hU, hE⟩ := hF
  have U0 := L.pow.ne_zero _ _ hU
  have d0 : d ≠ 0 := left_ne_zero_of_mul U0
  have t0 : x ≠ 0 := right_ne_zero_of_mul U0
  have hX : P.powDefined x m := by
    rcases hd with ⟨i, hi⟩ | hd
    · exact hi ▸ L.pow.int_defined _ _ t0
    · exact hs _ _ _ (by tauto) hU
  have ed : m + -1 * I.ext.fn "k" [m] = m + ((-j : ℤ) : 𝕜) := by
    rw [hj]
    push_cast
    ring
  have d1 : P.powDefined (d * x) (m + -1 * I.ext.fn "k" [m]) := ed ▸ L.pow.shift_defined _ _ (-j) hU
  have d2 : P.powDefined x (m + -1 * I.ext.fn "k" [m]) := ed ▸ L.pow.shift_defined _ _ (-j) hX
  have d3 : P.powDefined d (I.ext.fn "k" [m]) := hj ▸ L.pow.int_defined _ _ d0
  have sh : ∀ z, z ≠ 0 → P.pow z m = P.pow z (m + -1 * I.ext.fn "k" [m]) * z ^ j := fun z z0 => by
    rw [← L.pow.pow_add_int _ _ _ z0]
    congr 1
    rw [hj]
    ring
  have y0 := L.alg.ne_zero _ _ d2
  refine ⟨by tauto, by tauto, ?_, ?_⟩
  · field_simp
    try ring
  · rw [sh _ U0, sh _ t0, show P.pow d (I.ext.fn "k" [m]) = d ^ j by rw [hj, L.pow.pow_int], mul_zpow]
    generalize m + -1 * I.ext.fn "k" [m] = q at *
    field_simp

theorem rule21_corrected_v2fractional_real : rule21_corrected.HoldsFX rule21_corrected.heads .real :=
  ⟨by simp [Supported, rule21_corrected.heads], fun E _ => rule21_corrected_holdsF (Laws.realWith E)
    fun _ _ _ hd h => defined_of_eq_mul h hd rfl⟩

theorem rule21_corrected_v2fractional_complex : rule21_corrected.HoldsFX rule21_corrected.heads .complex :=
  ⟨by simp [Supported, rule21_corrected.heads], fun E _ => rule21_corrected_holdsF (Laws.complexWith E)
    fun _ _ _ => powDefined_of_scaled_complex⟩

/-- `rule22` with `arctan(1/(c x^n))` in the remaining integral, where RUBI has `arctan(1/(c x))`. -/
def rule22_corrected : CRule := {rule22 with
  id := rule22.id ++ "_corrected"
  integrals := [("I1", .app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p")))]
  conditions := [.int (.fn "k" (.args [.var "m"])), .or (.int (.var "m")) (.gt (.var "d") (.int 0))]}

noncomputable def rule22_corrected.heads : List OSR.HeadSem := []

/-- The factor `(d x)^(m - k)/x^(m - k)` is locally constant. -/
theorem rule22_corrected_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hs : ∀ d u p, I.lt 0 d → P.powDefined (d * u) p → P.powDefined u p) :
    AntiderivRecHoldsF I P "x" rule22_corrected.conditions rule22_corrected.body rule22_corrected.result rule22_corrected.integrals := by
  refine L.slope_bases (zs := []) (fun env _ x hF => ⟨hF, rfl, by simp⟩) _ (by rfl) (by decide)
    fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  simp only [rule22_corrected, rule22] at hc hF ⊢
  slope_values [rule22_corrected] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p, env "n" = n at *
  obtain ⟨⟨hk, j, hj⟩, hd⟩ := hc
  obtain ⟨hU, hE⟩ := hF
  have U0 := L.pow.ne_zero _ _ hU
  have d0 : d ≠ 0 := left_ne_zero_of_mul U0
  have t0 : x ≠ 0 := right_ne_zero_of_mul U0
  have hX : P.powDefined x m := by
    rcases hd with ⟨i, hi⟩ | hd
    · exact hi ▸ L.pow.int_defined _ _ t0
    · exact hs _ _ _ (by tauto) hU
  have ed : m + -1 * I.ext.fn "k" [m] = m + ((-j : ℤ) : 𝕜) := by
    rw [hj]
    push_cast
    ring
  have d1 : P.powDefined (d * x) (m + -1 * I.ext.fn "k" [m]) := ed ▸ L.pow.shift_defined _ _ (-j) hU
  have d2 : P.powDefined x (m + -1 * I.ext.fn "k" [m]) := ed ▸ L.pow.shift_defined _ _ (-j) hX
  have d3 : P.powDefined d (I.ext.fn "k" [m]) := hj ▸ L.pow.int_defined _ _ d0
  have sh : ∀ z, z ≠ 0 → P.pow z m = P.pow z (m + -1 * I.ext.fn "k" [m]) * z ^ j := fun z z0 => by
    rw [← L.pow.pow_add_int _ _ _ z0]
    congr 1
    rw [hj]
    ring
  have y0 := L.alg.ne_zero _ _ d2
  refine ⟨by tauto, by tauto, ?_, ?_⟩
  · field_simp
    try ring
  · rw [sh _ U0, sh _ t0, show P.pow d (I.ext.fn "k" [m]) = d ^ j by rw [hj, L.pow.pow_int], mul_zpow]
    generalize m + -1 * I.ext.fn "k" [m] = q at *
    field_simp

theorem rule22_corrected_v2fractional_real : rule22_corrected.HoldsFX rule22_corrected.heads .real :=
  ⟨by simp [Supported, rule22_corrected.heads], fun E _ => rule22_corrected_holdsF (Laws.realWith E)
    fun _ _ _ hd h => defined_of_eq_mul h hd rfl⟩

theorem rule22_corrected_v2fractional_complex : rule22_corrected.HoldsFX rule22_corrected.heads .complex :=
  ⟨by simp [Supported, rule22_corrected.heads], fun E _ => rule22_corrected_holdsF (Laws.complexWith E)
    fun _ _ _ => powDefined_of_scaled_complex⟩

end

end OSR.Rubi.S5_3_2
