module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Stated.Section4_5_1_4

@[expose] public section

/-! # RUBI 4.5.1.4: `cot^(-2)` as `sec² - 1`, mechanically stated rules

Proof over `ℝ` under `fractional_powers/1` of a rule stated in `OSR/Rubi/Stated/` whose result is
  one
integral of an equal integrand. -/

namespace OSR.Rubi.Section4_5_1_4StatedCotSec

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

private theorem pow_r (u p : ℝ) : PowerExt.real.pow u p = u ^ p := rfl
private theorem def_r (u p : ℝ) :
    PowerExt.real.powDefined u p ↔ 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k := Iff.rfl
private theorem cot_r (u : ℝ) : Interp.real.fn .cot u = Real.cot u := rfl
private theorem csc_r (u : ℝ) : Interp.real.fn .csc u = 1 / Real.sin u := rfl
private theorem sec_r (u : ℝ) : Interp.real.fn .sec u = 1 / Real.cos u := rfl
private theorem secDef_r (u : ℝ) : Interp.real.fnDefined .sec u ↔ Real.cos u ≠ 0 := Iff.rfl
private theorem cotDef_r (u : ℝ) : Interp.real.fnDefined .cot u ↔ Real.sin u ≠ 0 := Iff.rfl

private theorem ne_of_def {u p : ℝ} (h : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k) : u ≠ 0 := by
  rcases h with h | h; exacts [h.ne', h.1]

/-- 4.5.1.4 #18: `cot^(-2) = sec² - 1` where `cot ≠ 0`. -/
theorem rubi4514r18_holdsF_real : Rubi.Section4_5_1_4.rubi4514r18.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    Rubi.Section4_5_1_4.rubi4514r18.conditions Rubi.Section4_5_1_4.rubi4514r18.body
      Rubi.Section4_5_1_4.rubi4514r18.result Rubi.Section4_5_1_4.rubi4514r18.integrals
  intro env hcs t hF
  simp [Rubi.Section4_5_1_4.rubi4514r18, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m,
    env "n" = n at *
  simp only [K.pow_neg_one, K.pow_two, pow_r, def_r, cot_r, csc_r, cotDef_r, sec_r,
    secDef_r] at *
  obtain ⟨-, -, -, -, rfl⟩ := hcs
  obtain ⟨⟨hS, hCt⟩, -, hA⟩ := hF
  have hC : ∀ᶠ x in 𝓝 t, Real.cos (c + d * x) ≠ 0 := (hS.and hCt).mono fun x h hc => by
    have := ne_of_def h.2
    rw [Real.cot_eq_cos_div_sin, hc, zero_div] at this
    exact this rfl
  have e : ∀ x, Real.sin x ≠ 0 → Real.cos x ≠ 0 →
      -1 + (1 / Real.cos x) ^ 2 = Real.sin x ^ 2 / Real.cos x ^ 2 := fun x hs hc => by
    rw [Real.sin_sq]
    field_simp
    ring
  refine ⟨⟨⟨hS, hA⟩, hC, (hS.and hC).mono fun x h => Or.inr ⟨by
    rw [e _ h.1 h.2]
    exact div_ne_zero (pow_ne_zero 2 h.1) (pow_ne_zero 2 h.2), 1, by norm_num⟩⟩,
    fun Φ i1 => i1.congr_deriv ?_⟩
  have hs := hS.self_of_nhds
  have hc := hC.self_of_nhds
  rw [e _ hs hc, show -((-2 : ℝ) * 2⁻¹) = 1 by norm_num, Real.rpow_one,
    show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, Real.cot_eq_cos_div_sin]
  field_simp

end OSR.Rubi.Section4_5_1_4StatedCotSec
