module

public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Rubi.C8.S8_5.Lemmas
public import OSR.Toolkit.IntegralFunctions
public import OSR.Toolkit.MathlibImports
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

theorem rule31_holdsF (K : PowerCalc I P) (ic : IntegralCalc I ⟨"rubi1", "CoshIntegral"⟩ G (I.fn .cosh) D)
    (Lc : LogCalc I) (h0 : ∀ u ∈ D, u ≠ 0) (fd : ∀ u, I.fnDefined .cosh u) :
    AntiderivRecHoldsF I P "x" rule31.conditions rule31.body
      rule31.result rule31.integrals := by
  intro env hcs t hF
  simp [rule31, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, ic.head, ic.dom,
    K.pow_neg_one, fd] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "e" = e,
    env "m" = m at *
  obtain ⟨hm, ⟨hp, hl⟩, hD⟩ := hF
  have ht := K.ne_zero _ _ hm.self_of_nhds
  have he := left_ne_zero_of_mul ht
  have hx := right_ne_zero_of_mul ht
  have hm1 : m + 1 ≠ 0 := fun h => hcs.1 (eq_neg_of_add_eq_zero_left h)
  have hs : ∀ᶠ v in 𝓝 t, P.powDefined (e * v) (m + 1) := hm.mono fun v hv => by
    simpa using K.shift_defined (e * v) m 1 hv
  have hi : ∀ᶠ v in 𝓝 t, (¬d = 0 ∧ ¬a + b * I.ln (c * P.pow v n) = 0) ∨
      P.powDefined (d * (a + b * I.ln (c * P.pow v n))) (-1) := hD.mono fun v hv => by
    exact Or.inr (K.defined_neg_one (h0 _ hv))
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hu := h0 _ hD.self_of_nhds
  have hG := ic.log_arg K Lc hp.self_of_nhds hl.self_of_nhds hD.self_of_nhds hu
  have h1 := (K.deriv (e * t) (m + 1) (by simpa using hs.self_of_nhds)).comp t
    ((hasDerivAt_id' t).const_mul e)
  have h3 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) := by
    simpa using K.pow_add_int (e * t) m 1 ht
  have H := ((h1.fun_mul hG).mul_const ((m + 1)⁻¹ * e⁻¹)).fun_add
    (hΦ.const_mul (b * d * n * (m + 1)⁻¹)).fun_neg
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    simp only [Function.comp])
  rw [add_sub_cancel_right]
  simp only [Function.comp, h3]
  have hd := left_ne_zero_of_mul hu
  have hr := right_ne_zero_of_mul hu
  field_simp
  ring_nf

theorem rule31_v2fractional_real : CRule.HoldsFX rule31.heads rule31 .real :=
  ⟨coshIntegral_supported_real, fun E hE => rule31_holdsF (PowerCalc.realWith E) (coshIntegralCalc_real hE)
    (LogCalc.realWith E) (fun _ h => ne_of_gt h) (fun _ => trivial)⟩

end

/-! ### Off the branch cuts -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule31` over ℂ, off the branch cuts. -/
theorem rule31_v2fractional_complex : CRule.HoldsFX rule31.heads rule31 .complex :=
  holdsFX_offCut (by decide) coshIntegral_supported_complex
    (fun E _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule31]) (by simp [rule31])
      (by decide) (by decide))
    fun E hE => let H := coshIntegralCalc_complex hE
      rule31_holdsF (Laws.offLog E).pow ⟨H.head, H.dom, H.deriv⟩ (LogCalc.offLog E) (fun _ h => Complex.slitPlane_ne_zero h) (fun _ => trivial)

end

end OSR.Rubi.S8_5
