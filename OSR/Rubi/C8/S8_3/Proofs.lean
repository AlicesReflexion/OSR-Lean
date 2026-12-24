module

public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Rubi.C8.S8_3.Lemmas
public import OSR.Heads.ExpIntegralE
public import OSR.Heads.LogIntegral
public import OSR.Toolkit.IntegralFunctions
public import OSR.Toolkit.LogIntegral
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule
public import OSR.Rubi.C8.S8_3.Stated
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 8.3: proofs (core v2 layout, docs/core-v2.md)

Each `…_holdsF` proves a rule in any interpretation with the power laws (`PowerCalc`) and the
integral function (`IntegralCalc`, `ExpIntegralECalc`, or `LogIntegralCalc`); the statements over ℝ and
over ℂ are its instances. -/

namespace OSR.Rubi.S8_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {G : 𝕜 → 𝕜} {D : Set 𝕜}

variable {Eₙ : 𝕜 → 𝕜 → 𝕜} {Dₙ : 𝕜 → Set 𝕜}

theorem rule2_holdsF (K : PowerCalc I P) (ec : ExpIntegralECalc I Eₙ Dₙ) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body
      rule2.result rule2.integrals := by
  intro env hcs t hF
  simp [rule2, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, ec.head, ec.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "n" = n, env "b" = b at *
  obtain ⟨hp, hD⟩ := hF
  obtain ⟨hmn, hk, hm, -⟩ := hcs
  have hD1 : ∀ᶠ v in 𝓝 t, b * v ∈ Dₙ (n + 1) := hD.mono fun v => ec.add_one m n hmn hk hm _
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined v (m + -1) := hp.mono fun v hv => by
    simpa using K.shift_defined v m (-1) hv
  have hb : b ≠ 0 := left_ne_zero_of_mul (ec.ne_zero _ _ hD.self_of_nhds)
  have hb1 : ∀ᶠ _ in 𝓝 t, ¬b = 0 ∨ P.powDefined b (-1) := .of_forall fun _ => Or.inl hb
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hE := (ec.deriv _ _ hD1.self_of_nhds).comp t ((hasDerivAt_id' t).const_mul b)
  have H := (((K.deriv t m hp.self_of_nhds).fun_mul hE).fun_neg.mul_const b⁻¹).fun_add
    (hΦ.const_mul (m * b⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    simp only [Function.comp]; ring)
  simp only [Function.comp, sub_eq_add_neg, add_neg_cancel_right]
  field_simp
  ring

theorem rule2_v2fractional_real : CRule.HoldsFX rule2.heads rule2 .real :=
  ⟨expIntegralE_supported_real, fun E hE => rule2_holdsF (PowerCalc.realWith E) (ExpIntegralECalc.real hE)⟩

theorem rule2_v2fractional_complex : CRule.HoldsFX rule2.heads rule2 .complex :=
  ⟨expIntegralE_supported_complex, fun E hE => rule2_holdsF (PowerCalc.complexWith E) (ExpIntegralECalc.complex hE)⟩

theorem rule4_holdsF (K : PowerCalc I P) (ec : ExpIntegralECalc I Eₙ Dₙ) (oc : ∀ a b, I.lt a b → a ≠ b) :
    AntiderivRecHoldsF I P "x" rule4.conditions rule4.body
      rule4.result rule4.integrals := by
  intro env hcs t hF
  simp [rule4, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, ec.head, ec.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "n" = n, env "b" = b at *
  obtain ⟨hp, hD⟩ := hF
  have hm : m + 1 ≠ 0 := fun h => oc _ _ hcs.2.2.1 (eq_neg_of_add_eq_zero_left h)
  have hD1 : ∀ᶠ v in 𝓝 t, b * v ∈ Dₙ (n + -1) := hD.mono fun v => ec.sub_one n _
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined v (m + 1) := hp.mono fun v hv => by
    simpa using K.shift_defined v m 1 hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hE := (ec.deriv _ _ hD.self_of_nhds).comp t ((hasDerivAt_id' t).const_mul b)
  have H := (((K.deriv t (m + 1) hp1.self_of_nhds).fun_mul hE).mul_const (m + 1)⁻¹).fun_add
    (hΦ.const_mul (b * (m + 1)⁻¹))
  refine H.congr_deriv ?_
  simp only [Function.comp, add_sub_cancel_right]
  field_simp
  ring

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨expIntegralE_supported_real, fun E hE => rule4_holdsF (PowerCalc.realWith E) (ExpIntegralECalc.real hE)
    OrdCalc.real.ne⟩

theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨expIntegralE_supported_complex, fun E hE => rule4_holdsF (PowerCalc.complexWith E) (ExpIntegralECalc.complex hE)
    OrdCalc.complex.ne⟩

theorem rule9_v2fractional_real : CRule.HoldsFX rule9.heads rule9 .real :=
  ⟨by simp [Supported, rule9.heads, Heads.expIntegralE], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule9_v2fractional_complex : CRule.HoldsFX rule9.heads rule9 .complex :=
  ⟨by simp [Supported, rule9.heads, Heads.expIntegralE], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule12_v2fractional_real : CRule.HoldsFX rule12.heads rule12 .real :=
  ⟨by simp [Supported, rule12.heads, Heads.expIntegralEi], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule12_v2fractional_complex : CRule.HoldsFX rule12.heads rule12 .complex :=
  ⟨by simp [Supported, rule12.heads, Heads.expIntegralEi], fun _ _ => antiderivRecHoldsF_self (by decide)⟩


theorem rule15_holdsF (K : PowerCalc I P) (ic : IntegralCalc I ⟨"rubi1", "ExpIntegralEi"⟩ G I.exp D)
    (h1 : ∀ m, I.lt 0 m → m + 1 ≠ 0) :
    AntiderivRecHoldsF I P "x" rule15.conditions rule15.body
      rule15.result rule15.integrals := by
  intro env hcs t hF
  simp [rule15, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "b" = b at *
  have hm := h1 m hcs.2.1
  obtain ⟨hp, hD⟩ := hF
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined v (m + 1) := hp.mono fun v hv => by
    simpa using K.shift_defined v m 1 hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  exact ic.parts_sq K hp.self_of_nhds hD.self_of_nhds hm hΦ

theorem rule15_v2fractional_real : CRule.HoldsFX rule15.heads rule15 .real :=
  ⟨expIntegralEi_supported_real, fun E hE => rule15_holdsF (PowerCalc.realWith E) (expIntegralEiCalc_real hE)
    (fun _ => lt_zero_add_one_ne_real)⟩

theorem rule15_v2fractional_complex : CRule.HoldsFX rule15.heads rule15 .complex :=
  ⟨expIntegralEi_supported_complex, fun E hE => rule15_holdsF (PowerCalc.complexWith E) (expIntegralEiCalc_complex hE)
    (fun _ => lt_zero_add_one_ne_complex)⟩

theorem rule21_holdsF (K : PowerCalc I P)
    (ic : IntegralCalc I ⟨"rubi1", "ExpIntegralEi"⟩ G I.exp D) (Lc : LogCalc I)
    (h0 : ∀ u ∈ D, u ≠ 0)
    (he : ∀ w q, I.lnDefined w → P.powDefined w q ∧ ∀ s, I.exp (s + q * I.ln w) = I.exp s * P.pow w q) :
    AntiderivRecHoldsF I P "x" rule21.conditions rule21.body
      rule21.result rule21.integrals := by
  intro env hcs t hF
  simp [rule21, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, ic.head, ic.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨⟨hp, hl⟩, hD⟩ := hF
  have hx := K.ne_zero _ _ hp.self_of_nhds
  have hi : ∀ᶠ v in 𝓝 t, ¬a + b * I.ln (c * P.pow v n) = 0 ∨
      P.powDefined (a + b * I.ln (c * P.pow v n)) (-1) := hD.mono fun v hv =>
    Or.inl (right_ne_zero_of_mul (h0 _ hv))
  have hq : ∀ᶠ v in 𝓝 t, P.powDefined (c * P.pow v n) (b * d) := hl.mono fun v hv => (he _ _ hv).1
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hu := h0 _ hD.self_of_nhds
  have hG := ic.log_arg K Lc hp.self_of_nhds hl.self_of_nhds hD.self_of_nhds hu
  have H := ((hasDerivAt_id' t).fun_mul hG).fun_add
    (hΦ.const_mul (b * n * I.exp (a * d))).fun_neg
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  have hd := left_ne_zero_of_mul hu
  have hr := right_ne_zero_of_mul hu
  have e1 := (he _ (b * d) hl.self_of_nhds).2 (a * d)
  rw [show a * d + b * d * I.ln (c * P.pow t n) = d * (a + b * I.ln (c * P.pow t n)) by ring] at e1
  rw [e1]
  field_simp
  ring

theorem rule21_v2fractional_real : CRule.HoldsFX rule21.heads rule21 .real :=
  ⟨expIntegralEi_supported_real, fun E hE => rule21_holdsF (PowerCalc.realWith E)
    (expIntegralEiCalc_real hE) (LogCalc.realWith E) (fun _ h => h)
    fun w q hw => ⟨Or.inl hw, fun s => by
      change Real.exp (s + q * Real.log w) = Real.exp s * w ^ q
      rw [Real.exp_add, Real.rpow_def_of_pos hw, mul_comm q]⟩⟩

theorem rule25_holdsF (K : PowerCalc I P) (lc : LogIntegralCalc I G D) :
    AntiderivHoldsUnderF I P "x" rule25.conditions rule25.body rule25.result := by
  intro env hcs t hF
  simp [rule25, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, lc.head, lc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "b" = b at *
  obtain ⟨hD, hx⟩ := hF
  have hl : ∀ᶠ v in 𝓝 t, I.lnDefined (b * v) := hD.mono fun v hv => (lc.ln _ hv).1
  obtain ⟨-, h0, h1, hz⟩ := lc.ln _ hD.self_of_nhds
  have ht : t ≠ 0 := K.ne_of_closed_neg_one hx.self_of_nhds
  refine ⟨by tauto, ?_⟩
  have hu := (hasDerivAt_id' t).const_mul b
  have H := hu.fun_neg.fun_add ((h1.comp t hu).fun_mul ((lc.deriv _ hD.self_of_nhds).comp t hu))
  refine H.congr_deriv ?_
  simp only [Function.comp]
  have hb : b ≠ 0 := left_ne_zero_of_mul hz
  field_simp
  ring

theorem rule25_v2fractional_real : CRule.HoldsFX rule25.heads rule25 .real :=
  ⟨logIntegral_supported_real, fun E hE => rule25_holdsF (PowerCalc.realWith E) (LogIntegralCalc.real hE)⟩

theorem rule25_v2fractional_complex : CRule.HoldsFX rule25.heads rule25 .complex :=
  ⟨logIntegral_supported_complex, fun E hE => rule25_holdsF (PowerCalc.complexWith E) (LogIntegralCalc.complex hE)⟩

theorem rule26_v2fractional_real : CRule.HoldsFX rule26.heads rule26 .real :=
  ⟨by simp [Supported, rule26.heads, Heads.logIntegral], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule26_v2fractional_complex : CRule.HoldsFX rule26.heads rule26 .complex :=
  ⟨by simp [Supported, rule26.heads, Heads.logIntegral], fun _ _ => antiderivRecHoldsF_self (by decide)⟩


end

/-! ### Off the branch cuts -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule21` over ℂ, off the branch cuts. -/
theorem rule21_v2fractional_complex : CRule.HoldsFX rule21.heads rule21 .complex :=
  holdsFX_offCut (by decide) expIntegralEi_supported_complex
    (fun E _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule21]) (by simp [rule21])
      (by decide) (by decide))
    fun E hE => let H := expIntegralEiCalc_complex hE
      rule21_holdsF (Laws.offLog E).pow ⟨H.head, H.dom, H.deriv⟩ (LogCalc.offLog E) (fun _ h => Complex.slitPlane_ne_zero h)
        fun w q hw => ⟨.inl hw, fun s => by
          change Complex.exp (s + q * Complex.log w) = Complex.exp s * w ^ q
          rw [Complex.exp_add, Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hw), mul_comm q]⟩

end

end OSR.Rubi.S8_3
