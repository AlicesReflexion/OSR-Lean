module

public import OSR.Rubi.C9.S9_3.StatedLocallyConstantFactor
public import OSR.Toolkit.DefinedCondition
public import OSR.Toolkit.FactorSlope
public import OSR.Toolkit.LogAbs

@[expose] public section
noncomputable section

/-! # Rubi section 9.3: a locally constant factor taken out of the integral, over ℝ

With the absolute values of the new bases the formulas hold for both signs. -/

namespace OSR.Rubi.S9_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule43` over ℝ for both signs of the bases. -/
def rule43_both_signs : CRule := {rule43 with
  id := rule43.id ++ "_both_signs"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "b")) (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.var "b") (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "n") (.var "p")))) (.pow (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.var "b") (.int (-1)))))) (.var "p"))))]
  conditions := [.nint (.var "p"), .int (.fn "k" (.args [.var "p"])), .ne (.var "b") (.int 0)]
  offCutComplex := []}

noncomputable def rule43_both_signs.heads : List OSR.HeadSem := []

theorem rule43_both_signs_v2fractional_real : CRule.HoldsFX rule43_both_signs.heads rule43_both_signs .real :=
  ⟨by simp [Supported, rule43_both_signs.heads], fun E _ => by
    have L := Laws.realWith E
    refine L.reduction_deriv (by decide) fun env hc t hF => ?_
    simp only [rule43_both_signs, rule43] at hc hF ⊢
    read_powers at hc hF ⊢
    obtain ⟨hp, ⟨k0, k, hk⟩, b0⟩ := hc
    have split : ∀ v : ℝ, (PowerExt.realWith E).powDefined v (env "n") → (PowerExt.realWith E).powDefined v (-1 * env "n") ∧
        env "a" + env "b" * (PowerExt.realWith E).pow v (env "n") =
          env "b" * (PowerExt.realWith E).pow v (env "n") * (1 + env "a" * (PowerExt.realWith E).pow v (-1 * env "n") * (env "b")⁻¹) := fun v h => by
      obtain ⟨h1, h2⟩ := L.opposite h (e := -1 * env "n") (by ring)
      have := L.alg.ne_zero _ _ h
      refine ⟨h1, ?_⟩
      rw [h2]
      field_simp
      ring
    have hB : ∀ᶠ v in 𝓝 t, 1 + env "a" * (PowerExt.realWith E).pow v (-1 * env "n") * (env "b")⁻¹ ≠ 0 :=
      hF.mono fun v ⟨u1, x1, hu⟩ h => L.pow.ne_zero _ _ hu (by rw [(split v x1).2, h, mul_zero])
    have key := real_factor (E := E) (U := fun v => env "a" + env "b" * (PowerExt.realWith E).pow v (env "n"))
      (V := fun v => v) (W := fun v => 1 + env "a" * (PowerExt.realWith E).pow v (-1 * env "n") * (env "b")⁻¹)
      (Z := fun _ => 1) (a := env "b") (m := env "n") (n := 1) (q := 0) (p := env "p")
      (t := t) (e := env "p" + -1 * (Interp.real.withExt E).ext.fn "k" [env "p"]) (k := k) (by rw [hk])
      ((hF.and hB).mono fun v ⟨⟨u1, x1, hu⟩, hb⟩ => ?_)
    · simp only [zero_mul, one_mul, pow_one_zero L, abs_one_real, mul_one, ← hk] at key
      obtain ⟨-, k1, k2, k3, k4⟩ := key
      have ab := fun u : ℝ => (absDefined_real (E := E) (v := u))
      have pa := fun u : ℝ => fun h : u ≠ 0 => powDefined_abs (E := E) h
      have w0 := hB.self_of_nhds
      obtain ⟨u1, x1, hu⟩ := hF.self_of_nhds
      have p2 := (split t x1).1
      refine ⟨?_, ?_, k3, by linear_combination (Interp.real.withExt E).ext.fn "u" [t] * k4⟩
      all_goals
        repeat' apply And.intro
        all_goals first
          | exact ab _
          | exact pa _ (abs_pow_real x1).1 _
          | exact pa _ w0 _
          | exact pa _ b0 _
          | exact k2
          | tauto
    · refine ⟨base_pos_real hp hu, (abs_pow_real x1).1, hb, one_ne_zero, ?_⟩
      simp only [abs_one, Real.one_rpow, Real.rpow_one, mul_one]
      rw [(split v x1).2, abs_mul, abs_mul, (abs_pow_real x1).2]⟩

/-- `U^p = |w|^(2 p) d^(-p)` for `d U = w²`. -/
theorem square_base_abs {E : Ext ℝ} {U w d p : ℝ} (h : d * U = w ^ 2) (hd : d ≠ 0) (hU : (PowerExt.realWith E).powDefined U p) :
    w ≠ 0 ∧ U ^ p = |w| ^ (2 * p) * d ^ (-p) := by
  have U0 : U ≠ 0 := (Laws.realWith E).pow.ne_zero _ _ hU
  have w0 : w ≠ 0 := fun e => mul_ne_zero hd U0 (by rw [h, e]; ring)
  have hw : |w| ^ (2 * p) = (w ^ 2) ^ p := by
    rw [Real.rpow_mul (abs_nonneg _), Real.rpow_two, sq_abs]
  refine ⟨w0, ?_⟩
  rw [hw, ← h]
  rcases hU with h1 | ⟨-, k, rfl⟩
  · have d0 : 0 < d := by
      have hp : 0 < d * U := h ▸ (by positivity : 0 < w ^ 2)
      exact (pos_iff_pos_of_mul_pos hp).2 h1
    rw [Real.mul_rpow d0.le h1.le, Real.rpow_neg d0.le]
    have := (Real.rpow_pos_of_pos d0 p).ne'
    field_simp
  · rw [← Int.cast_neg, Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, mul_zpow, zpow_neg]
    have := zpow_ne_zero k hd
    field_simp

/-- `rule49` over ℝ for both signs of the bases. -/
def rule49_both_signs : CRule := {rule49 with
  id := rule49.id ++ "_both_signs"
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p")) (.pow (.pow (.app1 .abs (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.var "n"))))) (.app2 .mul (.int 2) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.var "n"))))) (.app2 .mul (.int 2) (.var "p")))))]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0), .ne (.var "c") (.int 0)]
  offCutComplex := []}

noncomputable def rule49_both_signs.heads : List OSR.HeadSem := []

theorem rule49_both_signs_v2fractional_real : CRule.HoldsFX rule49_both_signs.heads rule49_both_signs .real :=
  ⟨by simp [Supported, rule49_both_signs.heads], fun E _ => by
    have L := Laws.realWith E
    refine L.reduction_deriv (by decide) fun env hc t hF => ?_
    simp only [rule49_both_signs, rule49] at hc hF ⊢
    read_powers at hc hF ⊢
    obtain ⟨h1, h2, c0⟩ := hc
    rw [h1] at hF ⊢
    have hd : 4 * env "c" ≠ 0 := mul_ne_zero four_ne_zero c0
    have hU : ∀ᶠ v in 𝓝 t, env "b" + 2 * env "c" * (PowerExt.realWith E).pow v (env "n") ≠ 0 ∧
        (env "a" + env "b" * (PowerExt.realWith E).pow v (env "n") + env "c" * (PowerExt.realWith E).pow v (2 * env "n")) ^ env "p" =
          |env "b" + 2 * env "c" * (PowerExt.realWith E).pow v (env "n")| ^ (2 * env "p") * (4 * env "c") ^ (-env "p") :=
      hF.mono fun v hv => square_base_abs (E := E) (by
        rw [L.pow_two_mul hv.2.1.1]
        linear_combination -h2) hd hv.2.2
    have hc' : ∀ᶠ v in 𝓝 t,
        (env "a" + env "b" * (PowerExt.realWith E).pow v (env "n") + env "c" * (PowerExt.realWith E).pow v (2 * env "n")) ^ env "p" *
          (|env "b" + 2 * env "c" * (PowerExt.realWith E).pow v (env "n")| ^ (2 * env "p"))⁻¹ = (4 * env "c") ^ (-env "p") :=
      hU.mono fun v ⟨w0, hv⟩ => by
        have := (Real.rpow_pos_of_pos (abs_pos.2 w0) (2 * env "p")).ne'
        rw [hv]
        field_simp
    obtain ⟨w0, -⟩ := hU.self_of_nhds
    have hF := hF.self_of_nhds
    have ab := absDefined_real (E := E) (v := env "b" + 2 * env "c" * (PowerExt.realWith E).pow t (env "n"))
    have pa := powDefined_abs (E := E) w0 (2 * env "p")
    have n0 := (Real.rpow_pos_of_pos (abs_pos.2 w0) (2 * env "p")).ne'
    refine ⟨by tauto, by tauto, (hasDerivAt_const t _).congr_of_eventuallyEq hc', ?_⟩
    exact (fun A B N hN => by field_simp : ∀ A B N : ℝ, N ≠ 0 → A * N⁻¹ * (B * N) = B * A) _ _ _ n0⟩

end

end OSR.Rubi.S9_3
