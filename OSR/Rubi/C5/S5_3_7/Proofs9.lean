module

public import OSR.Rubi.C5.S5_3_7.Stated
public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Toolkit.NonzeroFactors
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.OffLogLaws

@[expose] public section

/-!
# RUBI 5.3.7 #47 and #49 over ℝ and, off the branch cuts of their arctangents, over ℂ

`arctan (tanh z)` has the derivative `1 / (cosh² z + sinh² z) = sech (2 z)`, and `arctan (coth z)`
has
`- sech (2 z)`.
-/

namespace OSR.Rubi.S5_3_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem cosh_double (F : FunCalc I) (z : 𝕜) :
    I.fn .cosh (2 * z) = I.fn .cosh z ^ 2 + I.fn .sinh z ^ 2 := by
  have h := F.exp_ne z
  rw [F.cosh_exp, F.cosh_exp, F.sinh_exp, two_mul, F.exp_add]
  generalize I.exp z = w at h
  field_simp
  ring

theorem linear_deriv (a b t : 𝕜) : HasDerivAt (fun v => a + b * v) b t :=
  (((hasDerivAt_id' t).const_mul b).const_add a).congr_deriv (mul_one b)

theorem hasDerivAt_tanh (F : FunCalc I) {z : 𝕜} (h : I.fn .cosh z ≠ 0) :
    HasDerivAt (I.fn .tanh) ((I.fn .cosh z ^ 2)⁻¹) z := by
  rw [show I.fn .tanh = fun w => I.fn .sinh w * (I.fn .cosh w)⁻¹ from funext F.tanh_eq]
  refine ((F.sinh z).fun_mul ((F.cosh z).fun_inv h)).congr_deriv ?_
  field_simp
  linear_combination F.hsq z

/-- `arctan (tanh z)` where it is defined. -/
theorem arctan_tanh (F : FunCalc I) (A : ArctanCalc I) {a b t : 𝕜}
    (h : I.fnDefined .tanh (a + b * t)) (h1 : I.arctanDefined (I.fn .tanh (a + b * t))) :
    I.fn .cosh (2 * a + 2 * b * t) ≠ 0 ∧
      HasDerivAt (fun v => I.arctan (I.fn .tanh (a + b * v)))
        ((b * I.fn .sech (2 * a + 2 * b * t))) t := by
  have h0 := F.tanh_ne _ h
  have h2 := A.ne _ h1
  rw [F.sech_eq, show 2 * a + 2 * b * t = 2 * (a + b * t) by ring, cosh_double F]
  have h3 := chain (f := fun v => I.fn .tanh (a + b * v)) (A.arctan _ h1)
    (chain (f := fun v => a + b * v) (hasDerivAt_tanh F h0) (linear_deriv a b t))
  rw [F.tanh_eq] at h2 h3
  generalize I.fn .cosh (a + b * t) = C at *
  generalize I.fn .sinh (a + b * t) = S at *
  have h4 : C ^ 2 + S ^ 2 ≠ 0 := fun h => h2 (by field_simp; linear_combination h)
  refine ⟨h4, h3.congr_deriv ?_⟩
  have h5 : S ^ 2 + C ^ 2 ≠ 0 := by rwa [add_comm]
  field_simp
  try ring

theorem hasDerivAt_coth (F : FunCalc I) {z : 𝕜} (h : I.fn .sinh z ≠ 0) :
    HasDerivAt (I.fn .coth) (-(I.fn .sinh z ^ 2)⁻¹) z := by
  rw [show I.fn .coth = fun w => I.fn .cosh w * (I.fn .sinh w)⁻¹ from funext F.coth_eq]
  refine ((F.cosh z).fun_mul ((F.sinh z).fun_inv h)).congr_deriv ?_
  field_simp
  linear_combination -F.hsq z

/-- `arctan (coth z)` where it is defined. -/
theorem arctan_coth (F : FunCalc I) (A : ArctanCalc I) {a b t : 𝕜}
    (h : I.fnDefined .coth (a + b * t)) (h1 : I.arctanDefined (I.fn .coth (a + b * t))) :
    I.fn .cosh (2 * a + 2 * b * t) ≠ 0 ∧
      HasDerivAt (fun v => I.arctan (I.fn .coth (a + b * v)))
        (-(b * I.fn .sech (2 * a + 2 * b * t))) t := by
  have h0 := F.coth_ne _ h
  have h2 := A.ne _ h1
  rw [F.sech_eq, show 2 * a + 2 * b * t = 2 * (a + b * t) by ring, cosh_double F]
  have h3 := chain (f := fun v => I.fn .coth (a + b * v)) (A.arctan _ h1)
    (chain (f := fun v => a + b * v) (hasDerivAt_coth F h0) (linear_deriv a b t))
  rw [F.coth_eq] at h2 h3
  generalize I.fn .cosh (a + b * t) = C at *
  generalize I.fn .sinh (a + b * t) = S at *
  have h4 : C ^ 2 + S ^ 2 ≠ 0 := fun h => h2 (by field_simp; linear_combination h)
  refine ⟨h4, h3.congr_deriv ?_⟩
  have h5 : S ^ 2 + C ^ 2 ≠ 0 := by rwa [add_comm]
  field_simp
  try ring

theorem rule49_listRule47_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) (F : FunCalc I)
    (A : ArctanCalc I) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule49_listRule47.conditions rule49_listRule47.body
        rule49_listRule47.result rule49_listRule47.integrals := by
  intro env hcs t hF
  simp [rule49_listRule47, CondF, DefinedF, evalF, recEnv, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨-, hm, hf, hb⟩ := hcs
  obtain ⟨h1, h2, h3⟩ := hF
  have hm1 : m + 1 ≠ 0 := N.above _ hm
  have g1 : ∀ᶠ v in 𝓝 t, P.powDefined (e + f * v) (m + 1) :=
    h1.mono fun v h => by simpa using K.shift_defined _ _ 1 h
  have g2 : ∀ᶠ v in 𝓝 t, I.fnDefined .sech (2 * a + 2 * b * v) :=
    (h2.and h3).mono fun v h => F.sech_of _ (arctan_tanh F A h.1 h.2).1
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp only [hf, hm1]; tauto, ?_⟩⟩
  have hp := chain (f := fun v => e + f * v) (K.deriv _ _ g1.self_of_nhds) (linear_deriv e f t)
  have ha := (arctan_tanh F A h2.self_of_nhds h3.self_of_nhds).2
  refine (((hp.fun_mul ha).mul_const _).fun_add (hΦ.const_mul _).fun_neg).congr_deriv ?_
  rw [add_sub_cancel_right]
  generalize P.pow (e + f * t) (m + 1) = U
  generalize P.pow (e + f * t) m = V
  generalize I.arctan (I.fn .tanh (a + b * t)) = W
  generalize I.fn .sech (2 * a + 2 * b * t) = Z
  field_simp
  try ring

theorem rule49_listRule47_v2fractional_real : CRule.HoldsFX
    rule49_listRule47.heads rule49_listRule47 .real :=
  ⟨by simp [Supported, rule49_listRule47.heads], fun E _ => rule49_listRule47_holdsF _ _
      (PowerCalc.realWith E)
    (FunCalc.realWith E) (ArctanCalc.realWith E) (OrderNe.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule49_listRule47_v2fractional_complex : CRule.HoldsFX
    rule49_listRule47.heads rule49_listRule47 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule49_listRule47.heads]) (fun E _ =>
    cutThin_of_varies fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have F := FunCalc.complexWith E
      have K := PowerCalc.complexWith E
      have hb := ne_of_condF hcs "b" (by simp [rule49_listRule47])
      simp [rule49_listRule47, DefinedF, evalF] at hF
      have h2 := hF.2.1
      have hd := h2.mono fun v h =>
        chain (f := fun v => env "a" + env "b" * v) (hasDerivAt_tanh F (F.tanh_ne _ h))
          (linear_deriv (env "a") (env "b") v)
      refine ⟨h2.mono fun v h => ?_, (Varies.one_add_sq (hd.mono fun v h => h.differentiableAt)
        fun hc => ?_).congr fun v => ?_⟩
      · simpa [rule49_listRule47, DefinedF, evalF] using h
      · have h3 := hd.self_of_nhds.unique ((hasDerivAt_const t _).congr_of_eventuallyEq hc)
        have h4 := F.tanh_ne _ h2.self_of_nhds
        simp [hb, h4] at h3
      · simp [rule49_listRule47, evalF, K.pow_two])
    fun E _ => rule49_listRule47_holdsF _ _ (Laws.offLog E).pow (FunCalc.offLog E)
        (ArctanCalc.offLog E)
      (.offLog E)

theorem rule51_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) (F : FunCalc I)
    (A : ArctanCalc I) (N : OrderNe I) :
    AntiderivRecHoldsF I P "x" rule51.conditions rule51.body rule51.result rule51.integrals := by
  intro env hcs t hF
  simp [rule51, CondF, DefinedF, evalF, recEnv, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨-, hm, hf, hb⟩ := hcs
  obtain ⟨h1, h2, h3⟩ := hF
  have hm1 : m + 1 ≠ 0 := N.above _ hm
  have g1 : ∀ᶠ v in 𝓝 t, P.powDefined (e + f * v) (m + 1) :=
    h1.mono fun v h => by simpa using K.shift_defined _ _ 1 h
  have g2 : ∀ᶠ v in 𝓝 t, I.fnDefined .sech (2 * a + 2 * b * v) :=
    (h2.and h3).mono fun v h => F.sech_of _ (arctan_coth F A h.1 h.2).1
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp only [hf, hm1]; tauto, ?_⟩⟩
  have hp := chain (f := fun v => e + f * v) (K.deriv _ _ g1.self_of_nhds) (linear_deriv e f t)
  have ha := (arctan_coth F A h2.self_of_nhds h3.self_of_nhds).2
  refine (((hp.fun_mul ha).mul_const _).fun_add (hΦ.const_mul _)).congr_deriv ?_
  rw [add_sub_cancel_right]
  generalize P.pow (e + f * t) (m + 1) = U
  generalize P.pow (e + f * t) m = V
  generalize I.arctan (I.fn .coth (a + b * t)) = W
  generalize I.fn .sech (2 * a + 2 * b * t) = Z
  field_simp
  try ring

theorem rule51_v2fractional_real : CRule.HoldsFX rule51.heads rule51 .real :=
  ⟨by simp [Supported, rule51.heads], fun E _ => rule51_holdsF _ _ (PowerCalc.realWith E)
    (FunCalc.realWith E) (ArctanCalc.realWith E) (OrderNe.realWith E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rule51_v2fractional_complex : CRule.HoldsFX rule51.heads rule51 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule51.heads]) (fun E _ =>
    cutThin_of_varies fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have F := FunCalc.complexWith E
      have K := PowerCalc.complexWith E
      have hb := ne_of_condF hcs "b" (by simp [rule51])
      simp [rule51, DefinedF, evalF] at hF
      have h2 := hF.2.1
      have hd := h2.mono fun v h =>
        chain (f := fun v => env "a" + env "b" * v) (hasDerivAt_coth F (F.coth_ne _ h))
          (linear_deriv (env "a") (env "b") v)
      refine ⟨h2.mono fun v h => ?_, (Varies.one_add_sq (hd.mono fun v h => h.differentiableAt)
        fun hc => ?_).congr fun v => ?_⟩
      · simpa [rule51, DefinedF, evalF] using h
      · have h3 := hd.self_of_nhds.unique ((hasDerivAt_const t _).congr_of_eventuallyEq hc)
        have h4 := F.coth_ne _ h2.self_of_nhds
        simp [hb, h4] at h3
      · simp [rule51, evalF, K.pow_two])
    fun E _ => rule51_holdsF _ _ (Laws.offLog E).pow (FunCalc.offLog E) (ArctanCalc.offLog E)
      (.offLog E)

end OSR.Rubi.S5_3_7
