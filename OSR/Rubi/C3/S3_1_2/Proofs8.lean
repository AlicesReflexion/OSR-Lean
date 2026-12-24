module

public import OSR.Rubi.C3.S3_1_2.Stated2
public import OSR.Toolkit.LogAbs
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LogarithmRatios

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.2: a locally constant factor over ℝ -/

namespace OSR.Rubi.S3_1_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- RUBI 3.1.2 #12, with the power of `|x|` over ℝ. -/
theorem rule12_real_form_v2fractional_real : rule12_real_form.HoldsFX rule12_real_form.heads .real :=
  ⟨by simp [Supported, rule12_real_form.heads], fun E _ env _ t hF => by
    have K := PowerCalc.realWith E
    have pos : ∀ v p : ℝ, v ≠ 0 → (PowerExt.realWith E).powDefined |v| p := fun v p h => .inl (abs_pos.2 h)
    simp [rule12_real_form, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and] at hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d₁, env "d2" = d₂, env "m1" = m₁, env "m2" = m₂,
      env "n" = n, env "p" = p, env "q1" = q₁, env "q2" = q₂ at *
    have A := (Laws.realWith E).alg
    have ha : ∀ v, (Interp.real.withExt E).fn Op1.abs v = |v| := fun _ => rfl
    have hd : ∀ v, (Interp.real.withExt E).fnDefined Op1.abs v := fun _ => trivial
    simp only [ha, hd, true_and]
    have x0 : ∀ v, (PowerExt.realWith E).powDefined v q₁ → v ≠ 0 := fun v h => K.ne_zero _ _ h
    have w := hF.self_of_nhds
    have t0 := x0 t w.1.1.1
    have h1 := A.ne_zero _ _ (pos t (m₁ * q₁ + m₂ * q₂) t0)
    refine ⟨hF.mono fun v w => ⟨pos v _ (x0 v w.1.1.1), w.2⟩, fun Φ hΦ => ⟨hF.mono fun v w =>
      ⟨w.1, pos v _ (x0 v w.1.1.1), .inl (A.ne_zero _ _ (pos v _ (x0 v w.1.1.1)))⟩, ?_⟩⟩
    have di : HasDerivAt (fun v : ℝ => v) (t * t⁻¹) t := (hasDerivAt_id' t).congr_deriv (mul_inv_cancel₀ t0).symm
    have db : HasDerivAt (fun v : ℝ => |v|) (|t| * t⁻¹) t := (hasDerivAt_abs t0).congr_deriv (by
      rw [← sign_mul_abs t]
      rcases lt_or_gt_of_ne t0 with h | h
      · simp [abs_of_neg h, sign_neg h, t0]
      · simp [abs_of_pos h, sign_pos h, t0])
    have H := logDeriv_mul (logDeriv_mul (logDeriv_pow K (logDeriv_const_mul d₁ (logDeriv_pow K di w.1.1.1)) w.1.1.2)
      (logDeriv_pow K (logDeriv_const_mul d₂ (logDeriv_pow K di w.1.2.1)) w.1.2.2))
      (logDeriv_inv (logDeriv_pow K db (pos t (m₁ * q₁ + m₂ * q₂) t0)) h1)
    refine (H.fun_mul hΦ).congr_deriv ?_
    generalize (PowerExt.realWith E).pow |t| (m₁ * q₁ + m₂ * q₂) = z at *
    field_simp
    ring⟩

end OSR.Rubi.S3_1_2
