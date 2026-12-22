module

public import OSR.Rubi.C8.S8_5.Lemmas
public import OSR.Heads.SinhIntegral
public import OSR.Heads.CoshIntegral
public import OSR.Toolkit.IntegralFunctions
public import OSR.Toolkit.MathlibImports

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

end

end OSR.Rubi.S8_5
