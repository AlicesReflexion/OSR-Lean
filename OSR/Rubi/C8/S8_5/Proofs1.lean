module

public import OSR.Toolkit.BranchCutPoints
public import OSR.Rubi.C8.S8_5.Lemmas
public import OSR.Toolkit.IntegralFunctions
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ExcludedArguments
public import OSR.Toolkit.SubstitutionRule
public import OSR.Rubi.C8.S8_5.Stated
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 8.5: proofs (core v2 layout, docs/core-v2.md)

Each `…_holdsF` proves a rule in any interpretation with the power laws (`PowerCalc`) and the
integral function (`IntegralCalc`, in `OSR.Toolkit.IntegralFunctions`); the statements over ℝ and
over ℂ are its instances. -/

namespace OSR.Rubi.S8_5

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {G : 𝕜 → 𝕜} {D : Set 𝕜}

theorem rule9_holdsF (K : PowerCalc I P) (ic : IntegralCalc I ⟨"rubi1", "SinhIntegral"⟩ G (I.fn .sinh) D)
    (h1 : ∀ m, I.lt 0 m → m + 1 ≠ 0) (fd : ∀ u, I.fnDefined .sinh u) :
    AntiderivRecHoldsF I P "x" rule9.conditions rule9.body
      rule9.result rule9.integrals := by
  intro env hcs t hF
  simp [rule9, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one, fd] at hcs hF ⊢
  generalize env "m" = m, env "b" = b at *
  have hm := h1 m hcs.2.1
  obtain ⟨hp, hD⟩ := hF
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined v (m + 1) := hp.mono fun v hv => by
    simpa using K.shift_defined v m 1 hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  exact ic.parts_sq K hp.self_of_nhds hD.self_of_nhds hm hΦ

theorem rule9_v2fractional_real : CRule.HoldsFX rule9.heads rule9 .real :=
  ⟨sinhIntegral_supported_real, fun E hE => rule9_holdsF (PowerCalc.realWith E) (sinhIntegralCalc_real hE)
    (fun _ => lt_zero_add_one_ne_real) (fun _ => trivial)⟩

theorem rule9_v2fractional_complex : CRule.HoldsFX rule9.heads rule9 .complex :=
  ⟨sinhIntegral_supported_complex, fun E hE => rule9_holdsF (PowerCalc.complexWith E) (sinhIntegralCalc_complex hE)
    (fun _ => lt_zero_add_one_ne_complex) (fun _ => trivial)⟩

theorem rule10_holdsF (K : PowerCalc I P) (ic : IntegralCalc I ⟨"rubi1", "CoshIntegral"⟩ G (I.fn .cosh) D)
    (h1 : ∀ m, I.lt 0 m → m + 1 ≠ 0) (fd : ∀ u, I.fnDefined .cosh u) :
    AntiderivRecHoldsF I P "x" rule10.conditions rule10.body
      rule10.result rule10.integrals := by
  intro env hcs t hF
  simp [rule10, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one, fd] at hcs hF ⊢
  generalize env "m" = m, env "b" = b at *
  have hm := h1 m hcs.2.1
  obtain ⟨hp, hD⟩ := hF
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined v (m + 1) := hp.mono fun v hv => by
    simpa using K.shift_defined v m 1 hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  exact ic.parts_sq K hp.self_of_nhds hD.self_of_nhds hm hΦ

theorem rule10_v2fractional_real : CRule.HoldsFX rule10.heads rule10 .real :=
  ⟨coshIntegral_supported_real, fun E hE => rule10_holdsF (PowerCalc.realWith E) (coshIntegralCalc_real hE)
    (fun _ => lt_zero_add_one_ne_real) (fun _ => trivial)⟩

theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex :=
  ⟨coshIntegral_supported_complex, fun E hE => rule10_holdsF (PowerCalc.complexWith E) (coshIntegralCalc_complex hE)
    (fun _ => lt_zero_add_one_ne_complex) (fun _ => trivial)⟩

theorem rule28_holdsF (K : PowerCalc I P) (ic : IntegralCalc I ⟨"rubi1", "CoshIntegral"⟩ G (I.fn .cosh) D)
    (Lc : LogCalc I) (h0 : ∀ u ∈ D, u ≠ 0) (fd : ∀ u, I.fnDefined .cosh u) :
    AntiderivRecHoldsF I P "x" rule28.conditions rule28.body
      rule28.result rule28.integrals := by
  intro env hcs t hF
  simp [rule28, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, ic.head, ic.dom,
    K.pow_neg_one, fd] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨⟨hp, hl⟩, hD⟩ := hF
  have hx := K.ne_zero _ _ hp.self_of_nhds
  have hi : ∀ᶠ v in 𝓝 t, (¬d = 0 ∧ ¬a + b * I.ln (c * P.pow v n) = 0) ∨
      P.powDefined (d * (a + b * I.ln (c * P.pow v n))) (-1) := hD.mono fun v hv => by
    exact Or.inr (K.defined_neg_one (h0 _ hv))
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hu := h0 _ hD.self_of_nhds
  have hG := ic.log_arg K Lc hp.self_of_nhds hl.self_of_nhds hD.self_of_nhds hu
  have H := ((hasDerivAt_id' t).fun_mul hG).fun_add (hΦ.const_mul (b * d * n)).fun_neg
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  have hd := left_ne_zero_of_mul hu
  have hr := right_ne_zero_of_mul hu
  field_simp
  ring_nf

theorem rule28_v2fractional_real : CRule.HoldsFX rule28.heads rule28 .real :=
  ⟨coshIntegral_supported_real, fun E hE => rule28_holdsF (PowerCalc.realWith E) (coshIntegralCalc_real hE)
    (LogCalc.realWith E) (fun _ h => ne_of_gt h) (fun _ => trivial)⟩

/-! Rules that leave out the zeros of the argument. -/

/-- By parts, with `(c + d x)^(m+1) / (d (m+1))` as the integral of `(c + d x)^m`. -/
theorem rule5_holdsShapeF (K : PowerCalc I P) (A : FunCalc I)
    (ic : IntegralCalc I ⟨"rubi1", "SinhIntegral"⟩ G (I.fn .sinh) D) :
    rule5.HoldsShapeF I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hb : env "b" ≠ 0 := by
      simpa [CondF, DefinedF, evalF] using hc (.ne (.var "b") (.int 0)) (by simp [rule5])
    simpa [rule5, DefinedF, evalF] using eventually_ne_zero_linear (env "a") hb t
  refine antiderivRecHoldsF_away.2 fun env hcs t hF => ?_
  simp [NearAway, rule5, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, ic.head,
    ic.dom, K.pow_neg_one, A.sinh_def, A.cosh_def] at hcs hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hm, hd, -, hb⟩ := hcs
  obtain ⟨⟨hp, hD⟩, hu⟩ := hF
  have hm1 : m + 1 ≠ 0 := fun h => hm (eq_neg_of_add_eq_zero_left h)
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined (c + d * v) (m + 1) := hp.mono fun v hv => by
    simpa using K.shift_defined _ m 1 hv
  have hi : ∀ᶠ v in 𝓝 t, ¬a + b * v = 0 ∨ P.powDefined (a + b * v) (-1) :=
    hu.mono fun _ => Or.inl
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hG := ic.linear_arg hD.self_of_nhds hu.self_of_nhds
  have hp2 := hasDerivAt_linear_comp (K.deriv _ _ hp1.self_of_nhds)
  rw [add_sub_cancel_right] at hp2
  refine (((hp2.fun_mul hG).mul_const (((m + 1)⁻¹ * d⁻¹))).fun_add
    (hΦ.const_mul (-(b * ((m + 1)⁻¹ * d⁻¹))))).congr_deriv ?_ |>.congr_of_eventuallyEq
      (.of_forall fun v => by ring)
  field_simp
  ring

theorem rule5_v2fractional_real : CRule.HoldsFX rule5.heads rule5 .real :=
  ⟨sinhIntegral_supported_real, fun E hE => rule5_holdsShapeF (PowerCalc.realWith E) (FunCalc.realWith E)
    (sinhIntegralCalc_real hE)⟩

theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  ⟨sinhIntegral_supported_complex, fun E hE => rule5_holdsShapeF (PowerCalc.complexWith E) (FunCalc.complexWith E)
    (sinhIntegralCalc_complex hE)⟩

/-- By parts, with the integral of `sinh (a + b x)`. -/
theorem rule15_holdsShapeF (K : PowerCalc I P) (A : FunCalc I)
    (ic : IntegralCalc I ⟨"rubi1", "SinhIntegral"⟩ G (I.fn .sinh) D) :
    rule15.HoldsShapeF I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hb : env "d" ≠ 0 := by
      simpa [CondF, DefinedF, evalF] using hc (.ne (.var "d") (.int 0)) (by simp [rule15])
    simpa [rule15, DefinedF, evalF] using eventually_ne_zero_linear (env "c") hb t
  refine antiderivRecHoldsF_away.2 fun env hcs t hF => ?_
  simp [NearAway, rule15, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, ic.head,
    ic.dom, K.pow_neg_one, A.sinh_def, A.cosh_def] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hD, hu⟩ := hF
  have hi : ∀ᶠ v in 𝓝 t, ¬c + d * v = 0 ∨ P.powDefined (c + d * v) (-1) :=
    hu.mono fun _ => Or.inl
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hG := ic.linear_arg hD.self_of_nhds hu.self_of_nhds
  have hT := hasDerivAt_linear_comp (A.cosh (a + b * t))
  refine (((hT.fun_mul hG).mul_const (b⁻¹)).fun_add
    (hΦ.const_mul (-(d * b⁻¹)))).congr_deriv ?_ |>.congr_of_eventuallyEq
      (.of_forall fun v => by ring)
  have hb := hcs.1
  field_simp
  ring

theorem rule15_v2fractional_real : CRule.HoldsFX rule15.heads rule15 .real :=
  ⟨sinhIntegral_supported_real, fun E hE => rule15_holdsShapeF (PowerCalc.realWith E) (FunCalc.realWith E)
    (sinhIntegralCalc_real hE)⟩

theorem rule15_v2fractional_complex : CRule.HoldsFX rule15.heads rule15 .complex :=
  ⟨sinhIntegral_supported_complex, fun E hE => rule15_holdsShapeF (PowerCalc.complexWith E) (FunCalc.complexWith E)
    (sinhIntegralCalc_complex hE)⟩

/-- By parts, with the integral of `cosh (a + b x)`. -/
theorem rule21_holdsShapeF (K : PowerCalc I P) (A : FunCalc I)
    (ic : IntegralCalc I ⟨"rubi1", "SinhIntegral"⟩ G (I.fn .sinh) D) :
    rule21.HoldsShapeF I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hb : env "d" ≠ 0 := by
      simpa [CondF, DefinedF, evalF] using hc (.ne (.var "d") (.int 0)) (by simp [rule21])
    simpa [rule21, DefinedF, evalF] using eventually_ne_zero_linear (env "c") hb t
  refine antiderivRecHoldsF_away.2 fun env hcs t hF => ?_
  simp [NearAway, rule21, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, ic.head,
    ic.dom, K.pow_neg_one, A.sinh_def, A.cosh_def] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hD, hu⟩ := hF
  have hi : ∀ᶠ v in 𝓝 t, ¬c + d * v = 0 ∨ P.powDefined (c + d * v) (-1) :=
    hu.mono fun _ => Or.inl
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hG := ic.linear_arg hD.self_of_nhds hu.self_of_nhds
  have hT := hasDerivAt_linear_comp (A.sinh (a + b * t))
  refine (((hT.fun_mul hG).mul_const (b⁻¹)).fun_add
    (hΦ.const_mul (-(d * b⁻¹)))).congr_deriv ?_ |>.congr_of_eventuallyEq
      (.of_forall fun v => by ring)
  have hb := hcs.1
  field_simp
  ring

theorem rule21_v2fractional_real : CRule.HoldsFX rule21.heads rule21 .real :=
  ⟨sinhIntegral_supported_real, fun E hE => rule21_holdsShapeF (PowerCalc.realWith E) (FunCalc.realWith E)
    (sinhIntegralCalc_real hE)⟩

theorem rule21_v2fractional_complex : CRule.HoldsFX rule21.heads rule21 .complex :=
  ⟨sinhIntegral_supported_complex, fun E hE => rule21_holdsShapeF (PowerCalc.complexWith E) (FunCalc.complexWith E)
    (sinhIntegralCalc_complex hE)⟩

/-- By parts, with the integral of `sinh (a + b x)`. -/
theorem rule17_holdsShapeF (K : PowerCalc I P) (A : FunCalc I)
    (ic : IntegralCalc I ⟨"rubi1", "SinhIntegral"⟩ G (I.fn .sinh) D) :
    rule17.HoldsShapeF I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hb : env "d" ≠ 0 := by
      simpa [CondF, DefinedF, evalF] using hc (.ne (.var "d") (.int 0)) (by simp [rule17])
    simpa [rule17, DefinedF, evalF] using eventually_ne_zero_linear (env "c") hb t
  refine antiderivRecHoldsF_away.2 fun env hcs t hF => ?_
  simp [NearAway, rule17, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, ic.head,
    ic.dom, K.pow_neg_one, A.sinh_def, A.cosh_def] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨-, -, -, hb, -⟩ := hcs
  obtain ⟨⟨hp, hD⟩, hu⟩ := hF
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined (e + f * v) (m + -1) := hp.mono fun v hv => by
    simpa using K.shift_defined _ m (-1) hv
  have hi : ∀ᶠ v in 𝓝 t, ¬c + d * v = 0 ∨ P.powDefined (c + d * v) (-1) :=
    hu.mono fun _ => Or.inl
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  have hG := ic.linear_arg hD.self_of_nhds hu.self_of_nhds
  have hT := hasDerivAt_linear_comp (A.cosh (a + b * t))
  have hp2 := hasDerivAt_linear_comp (K.deriv _ _ hp.self_of_nhds)
  rw [sub_eq_add_neg] at hp2
  refine ((((hp2.fun_mul hT).fun_mul hG).mul_const (b⁻¹)).fun_add
    (h1.const_mul (-(d * b⁻¹)))).fun_add (h2.const_mul (-(f * m * b⁻¹))) |>.congr_deriv ?_
      |>.congr_of_eventuallyEq (.of_forall fun v => by ring)
  field_simp
  ring

theorem rule17_v2fractional_real : CRule.HoldsFX rule17.heads rule17 .real :=
  ⟨sinhIntegral_supported_real, fun E hE => rule17_holdsShapeF (PowerCalc.realWith E) (FunCalc.realWith E)
    (sinhIntegralCalc_real hE)⟩

theorem rule17_v2fractional_complex : CRule.HoldsFX rule17.heads rule17 .complex :=
  ⟨sinhIntegral_supported_complex, fun E hE => rule17_holdsShapeF (PowerCalc.complexWith E) (FunCalc.complexWith E)
    (sinhIntegralCalc_complex hE)⟩

/-- By parts, with the integral of `cosh (a + b x)`. -/
theorem rule23_holdsShapeF (K : PowerCalc I P) (A : FunCalc I)
    (ic : IntegralCalc I ⟨"rubi1", "SinhIntegral"⟩ G (I.fn .sinh) D) :
    rule23.HoldsShapeF I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hb : env "d" ≠ 0 := by
      simpa [CondF, DefinedF, evalF] using hc (.ne (.var "d") (.int 0)) (by simp [rule23])
    simpa [rule23, DefinedF, evalF] using eventually_ne_zero_linear (env "c") hb t
  refine antiderivRecHoldsF_away.2 fun env hcs t hF => ?_
  simp [NearAway, rule23, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, ic.head,
    ic.dom, K.pow_neg_one, A.sinh_def, A.cosh_def] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨-, -, -, hb, -⟩ := hcs
  obtain ⟨⟨hp, hD⟩, hu⟩ := hF
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined (e + f * v) (m + -1) := hp.mono fun v hv => by
    simpa using K.shift_defined _ m (-1) hv
  have hi : ∀ᶠ v in 𝓝 t, ¬c + d * v = 0 ∨ P.powDefined (c + d * v) (-1) :=
    hu.mono fun _ => Or.inl
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  have hG := ic.linear_arg hD.self_of_nhds hu.self_of_nhds
  have hT := hasDerivAt_linear_comp (A.sinh (a + b * t))
  have hp2 := hasDerivAt_linear_comp (K.deriv _ _ hp.self_of_nhds)
  rw [sub_eq_add_neg] at hp2
  refine ((((hp2.fun_mul hT).fun_mul hG).mul_const (b⁻¹)).fun_add
    (h1.const_mul (-(d * b⁻¹)))).fun_add (h2.const_mul (-(f * m * b⁻¹))) |>.congr_deriv ?_
      |>.congr_of_eventuallyEq (.of_forall fun v => by ring)
  field_simp
  ring

theorem rule23_v2fractional_real : CRule.HoldsFX rule23.heads rule23 .real :=
  ⟨sinhIntegral_supported_real, fun E hE => rule23_holdsShapeF (PowerCalc.realWith E) (FunCalc.realWith E)
    (sinhIntegralCalc_real hE)⟩

theorem rule23_v2fractional_complex : CRule.HoldsFX rule23.heads rule23 .complex :=
  ⟨sinhIntegral_supported_complex, fun E hE => rule23_holdsShapeF (PowerCalc.complexWith E) (FunCalc.complexWith E)
    (sinhIntegralCalc_complex hE)⟩

/-- By parts, with the integral of `(e + f x)^m`. -/
theorem rule19_holdsShapeF (K : PowerCalc I P) (A : FunCalc I)
    (oc : ∀ a b, I.lt a b → a ≠ b)
    (ic : IntegralCalc I ⟨"rubi1", "SinhIntegral"⟩ G (I.fn .sinh) D) :
    rule19.HoldsShapeF I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hb : env "d" ≠ 0 := by
      simpa [CondF, DefinedF, evalF] using hc (.ne (.var "d") (.int 0)) (by simp [rule19])
    simpa [rule19, DefinedF, evalF] using eventually_ne_zero_linear (env "c") hb t
  refine antiderivRecHoldsF_away.2 fun env hcs t hF => ?_
  simp [NearAway, rule19, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, ic.head,
    ic.dom, K.pow_neg_one, A.sinh_def, A.cosh_def] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨-, hm, hf, -, -⟩ := hcs
  obtain ⟨⟨hp, hD⟩, hu⟩ := hF
  have hm1 : m + 1 ≠ 0 := fun h => oc _ _ hm (eq_neg_of_add_eq_zero_left h)
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined (e + f * v) (m + 1) := hp.mono fun v hv => by
    simpa using K.shift_defined _ m 1 hv
  have hi : ∀ᶠ v in 𝓝 t, ¬c + d * v = 0 ∨ P.powDefined (c + d * v) (-1) :=
    hu.mono fun _ => Or.inl
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  have hG := ic.linear_arg hD.self_of_nhds hu.self_of_nhds
  have hT := hasDerivAt_linear_comp (A.sinh (a + b * t))
  have hp2 := hasDerivAt_linear_comp (K.deriv _ _ hp1.self_of_nhds)
  rw [add_sub_cancel_right] at hp2
  refine ((((hp2.fun_mul hT).fun_mul hG).mul_const ((m + 1)⁻¹ * f⁻¹)).fun_add
    (h1.const_mul (-(d * ((m + 1)⁻¹ * f⁻¹))))).fun_add
      (h2.const_mul (-(b * ((m + 1)⁻¹ * f⁻¹)))) |>.congr_deriv ?_
      |>.congr_of_eventuallyEq (.of_forall fun v => by ring)
  field_simp
  ring

theorem rule19_v2fractional_real : CRule.HoldsFX rule19.heads rule19 .real :=
  ⟨sinhIntegral_supported_real, fun E hE => rule19_holdsShapeF (PowerCalc.realWith E) (FunCalc.realWith E) OrdCalc.real.ne
    (sinhIntegralCalc_real hE)⟩

theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex :=
  ⟨sinhIntegral_supported_complex, fun E hE => rule19_holdsShapeF (PowerCalc.complexWith E) (FunCalc.complexWith E) OrdCalc.complex.ne
    (sinhIntegralCalc_complex hE)⟩

/-- By parts, with the integral of `(e + f x)^m`. -/
theorem rule25_holdsShapeF (K : PowerCalc I P) (A : FunCalc I)
    (oc : ∀ a b, I.lt a b → a ≠ b)
    (ic : IntegralCalc I ⟨"rubi1", "SinhIntegral"⟩ G (I.fn .sinh) D) :
    rule25.HoldsShapeF I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hb : env "d" ≠ 0 := by
      simpa [CondF, DefinedF, evalF] using hc (.ne (.var "d") (.int 0)) (by simp [rule25])
    simpa [rule25, DefinedF, evalF] using eventually_ne_zero_linear (env "c") hb t
  refine antiderivRecHoldsF_away.2 fun env hcs t hF => ?_
  simp [NearAway, rule25, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, ic.head,
    ic.dom, K.pow_neg_one, A.sinh_def, A.cosh_def] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨-, hm, hf, -, -⟩ := hcs
  obtain ⟨⟨hp, hD⟩, hu⟩ := hF
  have hm1 : m + 1 ≠ 0 := fun h => oc _ _ hm (eq_neg_of_add_eq_zero_left h)
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined (e + f * v) (m + 1) := hp.mono fun v hv => by
    simpa using K.shift_defined _ m 1 hv
  have hi : ∀ᶠ v in 𝓝 t, ¬c + d * v = 0 ∨ P.powDefined (c + d * v) (-1) :=
    hu.mono fun _ => Or.inl
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  have hG := ic.linear_arg hD.self_of_nhds hu.self_of_nhds
  have hT := hasDerivAt_linear_comp (A.cosh (a + b * t))
  have hp2 := hasDerivAt_linear_comp (K.deriv _ _ hp1.self_of_nhds)
  rw [add_sub_cancel_right] at hp2
  refine ((((hp2.fun_mul hT).fun_mul hG).mul_const ((m + 1)⁻¹ * f⁻¹)).fun_add
    (h1.const_mul (-(d * ((m + 1)⁻¹ * f⁻¹))))).fun_add
      (h2.const_mul (-(b * ((m + 1)⁻¹ * f⁻¹)))) |>.congr_deriv ?_
      |>.congr_of_eventuallyEq (.of_forall fun v => by ring)
  field_simp
  ring

theorem rule25_v2fractional_real : CRule.HoldsFX rule25.heads rule25 .real :=
  ⟨sinhIntegral_supported_real, fun E hE => rule25_holdsShapeF (PowerCalc.realWith E) (FunCalc.realWith E) OrdCalc.real.ne
    (sinhIntegralCalc_real hE)⟩

theorem rule25_v2fractional_complex : CRule.HoldsFX rule25.heads rule25 .complex :=
  ⟨sinhIntegral_supported_complex, fun E hE => rule25_holdsShapeF (PowerCalc.complexWith E) (FunCalc.complexWith E) OrdCalc.complex.ne
    (sinhIntegralCalc_complex hE)⟩

/-- By parts, with `x` as the integral of `1`. -/
theorem rule27_holdsShapeF (K : PowerCalc I P) (A : FunCalc I) (Lc : LogCalc I)
    (ic : IntegralCalc I ⟨"rubi1", "SinhIntegral"⟩ G (I.fn .sinh) D) :
    rule27.HoldsShapeF I P := by
  constructor
  · intro env hcs t hF e he
    obtain rfl := List.mem_singleton.1 he
    simp [rule27, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
    obtain ⟨hd, hb, hc, hn⟩ := hcs
    obtain ⟨⟨hp, hl⟩, -⟩ := hF
    exact ⟨⟨hp.filter_mono nhdsWithin_le_nhds, hl.filter_mono nhdsWithin_le_nhds⟩,
      eventually_ne_zero_log K Lc hb hn hp.self_of_nhds hl.self_of_nhds⟩
  refine antiderivRecHoldsF_away.2 fun env hcs t hF => ?_
  simp [NearAway, rule27, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, ic.head,
    ic.dom, K.pow_neg_one, A.sinh_def, A.cosh_def] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hd, hb, hc, hn⟩ := hcs
  obtain ⟨⟨⟨hp, hl⟩, hD⟩, -, hr⟩ := hF
  have hi : ∀ᶠ v in 𝓝 t, (¬d = 0 ∧ ¬a + b * I.ln (c * P.pow v n) = 0) ∨
      P.powDefined (d * (a + b * I.ln (c * P.pow v n))) (-1) := hr.mono fun v hv => Or.inl ⟨hd, hv⟩
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hr := hr.self_of_nhds
  have hG := ic.log_arg K Lc hp.self_of_nhds hl.self_of_nhds hD.self_of_nhds (mul_ne_zero hd hr)
  have hx := K.ne_zero _ _ hp.self_of_nhds
  have H := ((hasDerivAt_id' t).fun_mul hG).fun_add (hΦ.const_mul (b * d * n)).fun_neg
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  field_simp
  ring_nf

theorem rule27_v2fractional_real : CRule.HoldsFX rule27.heads rule27 .real :=
  ⟨sinhIntegral_supported_real, fun E hE => rule27_holdsShapeF (PowerCalc.realWith E) (FunCalc.realWith E) (LogCalc.realWith E)
    (sinhIntegralCalc_real hE)⟩

/-- By parts, with the integral of `(e x)^m`. -/
theorem rule30_holdsShapeF (K : PowerCalc I P) (A : FunCalc I) (Lc : LogCalc I)
    (ic : IntegralCalc I ⟨"rubi1", "SinhIntegral"⟩ G (I.fn .sinh) D) :
    rule30.HoldsShapeF I P := by
  constructor
  · intro env hcs t hF e he
    obtain rfl := List.mem_singleton.1 he
    simp [rule30, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
    obtain ⟨hm, he, -, hd, hb, hc, hn⟩ := hcs
    obtain ⟨-, ⟨hp, hl⟩, -⟩ := hF
    exact ⟨⟨hp.filter_mono nhdsWithin_le_nhds, hl.filter_mono nhdsWithin_le_nhds⟩,
      eventually_ne_zero_log K Lc hb hn hp.self_of_nhds hl.self_of_nhds⟩
  refine antiderivRecHoldsF_away.2 fun env hcs t hF => ?_
  simp [NearAway, rule30, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, ic.head,
    ic.dom, K.pow_neg_one, A.sinh_def, A.cosh_def] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  obtain ⟨hm, he, -, hd, hb, hc, hn⟩ := hcs
  obtain ⟨⟨hq, ⟨hp, hl⟩, hD⟩, -, hr⟩ := hF
  have hm1 : m + 1 ≠ 0 := fun h => hm (eq_neg_of_add_eq_zero_left h)
  have hq1 : ∀ᶠ v in 𝓝 t, P.powDefined (e * v) (m + 1) := hq.mono fun v hv => by
    simpa using K.shift_defined _ m 1 hv
  have hi : ∀ᶠ v in 𝓝 t, (¬d = 0 ∧ ¬a + b * I.ln (c * P.pow v n) = 0) ∨
      P.powDefined (d * (a + b * I.ln (c * P.pow v n))) (-1) := hr.mono fun v hv => Or.inl ⟨hd, hv⟩
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hr := hr.self_of_nhds
  have hG := ic.log_arg K Lc hp.self_of_nhds hl.self_of_nhds hD.self_of_nhds (mul_ne_zero hd hr)
  have hx := K.ne_zero _ _ hp.self_of_nhds
  have hq2 := (K.deriv _ _ hq1.self_of_nhds).comp t ((hasDerivAt_id' t).const_mul e)
  have h3 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) := by
    simpa using K.pow_add_int _ m 1 (mul_ne_zero he hx)
  rw [add_sub_cancel_right] at hq2
  have H := ((hq2.fun_mul hG).mul_const ((m + 1)⁻¹ * e⁻¹)).fun_add
    (hΦ.const_mul (b * d * n * (m + 1)⁻¹)).fun_neg
  refine (H.congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => by simp only [Function.comp])
  simp only [Function.comp, h3]
  field_simp
  ring_nf

theorem rule30_v2fractional_real : CRule.HoldsFX rule30.heads rule30 .real :=
  ⟨sinhIntegral_supported_real, fun E hE => rule30_holdsShapeF (PowerCalc.realWith E) (FunCalc.realWith E) (LogCalc.realWith E)
    (sinhIntegralCalc_real hE)⟩

end

/-! ### Off the branch cuts -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule28` over ℂ, off the branch cuts. -/
theorem rule28_v2fractional_complex : CRule.HoldsFX rule28.heads rule28 .complex :=
  holdsFX_offCut (by decide) coshIntegral_supported_complex
    (fun E _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule28]) (by simp [rule28])
      (by decide) (by decide))
    fun E hE => let H := coshIntegralCalc_complex hE
      rule28_holdsF (Laws.offLog E).pow ⟨H.head, H.dom, H.deriv⟩ (LogCalc.offLog E) (fun _ h => Complex.slitPlane_ne_zero h) (fun _ => trivial)

/-- `rule27` over ℂ, off the branch cut and the excluded points. -/
theorem rule27_v2fractional_complex : CRule.HoldsFX rule27.heads rule27 .complex :=
  holdsFX_offCut_away (by decide) sinhIntegral_supported_complex
    (fun E _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule27]) (by simp [rule27])
      (by decide) (by decide))
    fun E hE => let H := sinhIntegralCalc_complex hE
      rule27_holdsShapeF (Laws.offLog E).pow (Laws.offLog E).fn (LogCalc.offLog E) ⟨H.head, H.dom, H.deriv⟩

/-- `rule30` over ℂ, off the branch cut and the excluded points. -/
theorem rule30_v2fractional_complex : CRule.HoldsFX rule30.heads rule30 .complex :=
  holdsFX_offCut_away (by decide) sinhIntegral_supported_complex
    (fun E _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule30]) (by simp [rule30])
      (by decide) (by decide))
    fun E hE => let H := sinhIntegralCalc_complex hE
      rule30_holdsShapeF (Laws.offLog E).pow (Laws.offLog E).fn (LogCalc.offLog E) ⟨H.head, H.dom, H.deriv⟩

end

end OSR.Rubi.S8_5
