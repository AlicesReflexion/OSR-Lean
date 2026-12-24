module

public import OSR.Rubi.C8.S8_3.Lemmas
public import OSR.Rubi.C8.S8_3.Lemmas2
public import OSR.Rubi.C8.S8_3.Stated
public import OSR.Toolkit.BranchCutBody
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.ExcludedArguments
public import OSR.Toolkit.IntegralFunctionsAffine
public import OSR.Toolkit.LogIntegral
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.PowerSubstitution
public import OSR.Toolkit.ElementaryDerivatives

@[expose] public section
noncomputable section

/-! # Rubi section 8.3: proofs (core v2 layout, docs/core-v2.md)

By parts and by the recurrence of `ExpIntegralE[n, z]` in `n`; `ExpIntegralEi` and `LogIntegral` of
a
logarithm. -/

namespace OSR.Rubi.S8_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {Ei Li : 𝕜 → 𝕜} {DE DL : Set 𝕜} {Eₙ : 𝕜 → 𝕜 → 𝕜} {DEₙ : 𝕜 → Set 𝕜}

/-- RUBI 8.3 #1 with the added condition, in any interpretation with these laws. -/
theorem rule1_nondegenerate_holdsF [CharZero 𝕜] (K : PowerCalc I P) (ec : S8_3.ExpIntegralECalc I Eₙ
    DEₙ) (es : S8_3.ExpIntegralEStep I Eₙ DEₙ) :
    AntiderivHoldsUnderF I P "x" rule1_nondegenerate.conditions rule1_nondegenerate.body
        rule1_nondegenerate.result := by
  intro env hcs t hF
  simp [rule1_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, ec.head,
    ec.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨hb, hn⟩ := hcs
  have h1 : ∀ᶠ x in 𝓝 t, a + b * x ∈ DEₙ (n + 1) := hF.mono fun x h => es.succ _ hn _ h
  have H := ((ec.deriv _ _ h1.self_of_nhds).comp t (affine_deriv' (a := a) (b := b)))
  refine ⟨by from_hyps, ((H.mul_const b⁻¹).fun_neg).congr_deriv ?_⟩
  rw [add_neg_cancel_right]
  field_simp

/-- RUBI 8.3 #1 with the added condition, over ℝ. -/
theorem rule1_nondegenerate_v2fractional_real : CRule.HoldsFX rule1_nondegenerate.heads
    rule1_nondegenerate .real :=
  ⟨by simp [Supported, rule1_nondegenerate.heads, rule1.heads, Heads.expIntegralE],
    fun E hE => rule1_nondegenerate_holdsF (PowerCalc.realWith E)
      (S8_3.ExpIntegralECalc.real (hE.single (by simp [rule1_nondegenerate.heads, rule1.heads])))
      (S8_3.ExpIntegralEStep.real E)⟩

/-- RUBI 8.3 #1 with the added condition, over ℂ. -/
theorem rule1_nondegenerate_v2fractional_complex : CRule.HoldsFX rule1_nondegenerate.heads
    rule1_nondegenerate .complex :=
  ⟨by simp [Supported, rule1_nondegenerate.heads, rule1.heads, Heads.expIntegralE],
    fun E hE => rule1_nondegenerate_holdsF (PowerCalc.complexWith E)
      (S8_3.ExpIntegralECalc.complex (hE.single (by simp [rule1_nondegenerate.heads, rule1.heads])))
      (S8_3.ExpIntegralEStep.complex E)⟩

/-- RUBI 8.3 #6 with the added condition, in any interpretation with these laws. -/
theorem rule6_nondegenerate_holdsF [CharZero 𝕜] (K : PowerCalc I P) (ec : S8_3.ExpIntegralECalc I Eₙ
    DEₙ) (es : S8_3.ExpIntegralEStep I Eₙ DEₙ) :
    AntiderivHoldsUnderF I P "x" rule6_nondegenerate.conditions rule6_nondegenerate.body
        rule6_nondegenerate.result := by
  intro env hcs t hF
  simp [rule6_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, ec.head,
    ec.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "d" = d, env "m" = m, env "n" = n, env "b" = b at *
  casesm* _ ∧ _
  have hd : d ≠ 0 := ‹_›
  have hb : b ≠ 0 := ‹_›
  have hmn : m + n ≠ 0 := ‹_›
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) m := ‹_›
  have hE : ∀ᶠ x in 𝓝 t, b * x ∈ DEₙ n := ‹_›
  have hA : ∀ᶠ x in 𝓝 t, ∀ s, b * x ∈ DEₙ s := hE.mono fun x h => es.pos _ ‹_› _ h
  have h1 : ∀ᶠ x in 𝓝 t, b * x ∈ DEₙ (-m) := hA.mono fun x h => h _
  have h2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    defined_near K 1 hp (by push_cast; rfl)
  refine ⟨by from_hyps, ?_⟩
  have hl : ∀ c : 𝕜, HasDerivAt (fun v => c * v) c t := fun c => by
    simpa using (hasDerivAt_id' t).const_mul c
  have H1 := (ec.deriv _ _ hE.self_of_nhds).comp t (hl b)
  have H2 := (ec.deriv _ _ h1.self_of_nhds).comp t (hl b)
  have H3 := K.hasDerivAt_comp (f := fun v => d * v) h2.self_of_nhds (hl d)
  have hx := right_ne_zero_of_mul (K.ne_zero _ _ hp.self_of_nhds)
  have hq : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) := by
    simpa using K.pow_add_int _ m 1 (K.ne_zero _ _ hp.self_of_nhds)
  refine (((H3.fun_mul H1).mul_const ((m + n)⁻¹ * d⁻¹)).fun_add
    (((H3.fun_mul H2).mul_const ((m + n)⁻¹ * d⁻¹)).fun_neg)).congr_deriv ?_
  have h3 := es.step _ hA.self_of_nhds (n + -1)
  have h4 := es.step _ hA.self_of_nhds (-m + -1)
  rw [neg_add_cancel_right, mul_comm b t] at h3 h4
  simp only [Function.comp, hq, add_sub_cancel_right]
  field_simp
  linear_combination P.pow (d * t) m * (h4 - h3)

/-- RUBI 8.3 #6 with the added condition, over ℝ. -/
theorem rule6_nondegenerate_v2fractional_real : CRule.HoldsFX rule6_nondegenerate.heads
    rule6_nondegenerate .real :=
  ⟨by simp [Supported, rule6_nondegenerate.heads, rule6.heads, Heads.expIntegralE],
    fun E hE => rule6_nondegenerate_holdsF (PowerCalc.realWith E)
      (S8_3.ExpIntegralECalc.real (hE.single (by simp [rule6_nondegenerate.heads, rule6.heads])))
      (S8_3.ExpIntegralEStep.real E)⟩

/-- RUBI 8.3 #6 with the added condition, over ℂ. -/
theorem rule6_nondegenerate_v2fractional_complex : CRule.HoldsFX rule6_nondegenerate.heads
    rule6_nondegenerate .complex :=
  ⟨by simp [Supported, rule6_nondegenerate.heads, rule6.heads, Heads.expIntegralE],
    fun E hE => rule6_nondegenerate_holdsF (PowerCalc.complexWith E)
      (S8_3.ExpIntegralECalc.complex (hE.single (by simp [rule6_nondegenerate.heads, rule6.heads])))
      (S8_3.ExpIntegralEStep.complex E)⟩

/-- RUBI 8.3 #7 with the added condition, in any interpretation with these laws. -/
theorem rule7_nondegenerate_holdsF [CharZero 𝕜] (K : PowerCalc I P) (ec : S8_3.ExpIntegralECalc I Eₙ
    DEₙ) (es : S8_3.ExpIntegralEStep I Eₙ DEₙ) :
    AntiderivRecHoldsF I P "x" rule7_nondegenerate.conditions rule7_nondegenerate.body
        rule7_nondegenerate.result rule7_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule7_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv,
    ec.head, ec.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) m := ‹_›
  have hE : ∀ᶠ x in 𝓝 t, a + b * x ∈ DEₙ n := ‹_›
  have h1 : ∀ᶠ x in 𝓝 t, a + b * x ∈ DEₙ (n + 1) := hE.mono fun x h => es.succ _ ‹¬n = 0› _ h
  have h2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + -1) :=
    defined_near K (-1) hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := (ec.deriv _ _ h1.self_of_nhds).comp t (affine_deriv' (a := a) (b := b))
  obtain ⟨hq, H2⟩ := power_down K hp.self_of_nhds
  refine ((((H2.fun_mul H).mul_const b⁻¹).fun_neg).fun_add
    (H1.const_mul (d * m * b⁻¹))).congr_deriv ?_
  simp only [Function.comp, add_neg_cancel_right]
  field_simp
  ring

/-- RUBI 8.3 #7 with the added condition, over ℝ. -/
theorem rule7_nondegenerate_v2fractional_real : CRule.HoldsFX rule7_nondegenerate.heads
    rule7_nondegenerate .real :=
  ⟨by simp [Supported, rule7_nondegenerate.heads, rule7.heads, Heads.expIntegralE],
    fun E hE => rule7_nondegenerate_holdsF (PowerCalc.realWith E)
      (S8_3.ExpIntegralECalc.real (hE.single (by simp [rule7_nondegenerate.heads, rule7.heads])))
      (S8_3.ExpIntegralEStep.real E)⟩

/-- RUBI 8.3 #7 with the added condition, over ℂ. -/
theorem rule7_nondegenerate_v2fractional_complex : CRule.HoldsFX rule7_nondegenerate.heads
    rule7_nondegenerate .complex :=
  ⟨by simp [Supported, rule7_nondegenerate.heads, rule7.heads, Heads.expIntegralE],
    fun E hE => rule7_nondegenerate_holdsF (PowerCalc.complexWith E)
      (S8_3.ExpIntegralECalc.complex (hE.single (by simp [rule7_nondegenerate.heads, rule7.heads])))
      (S8_3.ExpIntegralEStep.complex E)⟩

/-- RUBI 8.3 #8, in any interpretation with these laws. -/
theorem rule8_holdsF [CharZero 𝕜] (K : PowerCalc I P) (ec : S8_3.ExpIntegralECalc I Eₙ DEₙ) :
    AntiderivRecHoldsF I P "x" rule8.conditions rule8.body rule8.result rule8.integrals := by
  intro env hcs t hF
  simp [rule8, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, ec.head, ec.dom,
    I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hd : d ≠ 0 := ‹_›
  have hm : m + 1 ≠ 0 := fun h => ‹¬m = -1› (eq_neg_of_add_eq_zero_left h)
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) m := ‹_›
  have hE : ∀ᶠ x in 𝓝 t, a + b * x ∈ DEₙ n := ‹_›
  have h1 : ∀ᶠ x in 𝓝 t, a + b * x ∈ DEₙ (n + -1) := hE.mono fun x h => ec.sub_one _ _ h
  have h2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + 1) :=
    defined_near K 1 hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := (ec.deriv _ _ hE.self_of_nhds).comp t (affine_deriv' (a := a) (b := b))
  obtain ⟨hq, H2⟩ := power_up K hp.self_of_nhds
  refine (((H2.fun_mul H).mul_const ((m + 1)⁻¹ * d⁻¹)).fun_add
    (H1.const_mul (b * ((m + 1)⁻¹ * d⁻¹)))).congr_deriv ?_
  simp only [Function.comp]
  field_simp
  ring

/-- RUBI 8.3 #8, over ℝ. -/
theorem rule8_v2fractional_real : CRule.HoldsFX rule8.heads rule8 .real :=
  ⟨by simp [Supported, rule8.heads, Heads.expIntegralE],
    fun E hE => rule8_holdsF (PowerCalc.realWith E)
      (S8_3.ExpIntegralECalc.real (hE.single (by simp [rule8.heads])))⟩

/-- RUBI 8.3 #8, over ℂ. -/
theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex :=
  ⟨by simp [Supported, rule8.heads, Heads.expIntegralE],
    fun E hE => rule8_holdsF (PowerCalc.complexWith E)
      (S8_3.ExpIntegralECalc.complex (hE.single (by simp [rule8.heads])))⟩

/-- RUBI 8.3 #22 at a point near which the powers of `e x` in the result have values, in any
interpretation with these laws. -/
theorem rule23_core [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P) (C : FunCalc I)
    (L : LogCalc I) (ei : IntegralCalc I ⟨"rubi1", "ExpIntegralEi"⟩ Ei I.exp DE)
    (he : ∀ u w, I.lnDefined u → P.powDefined u w ∧ P.pow u w = I.exp (I.ln u * w))
    (hDE : ∀ z ∈ DE, z ≠ 0)
    {env : String → 𝕜} {t : 𝕜} (hcs : ∀ c ∈ rule23.conditions, CondF I P env c)
    (hF : ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule23.body)
    (hq : ∀ᶠ x in 𝓝 t, P.powDefined (env "e" * x) (env "b" * env "d" * env "n") ∧
      P.powDefined (env "e" * x) (env "m" + env "b" * env "d" * env "n")) :
    (∀ i ∈ rule23.integrals, ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) i.2) ∧
      ∀ Φ : String → 𝕜 → 𝕜,
        (∀ i ∈ rule23.integrals,
          HasDerivAt (Φ i.1) (evalF I P (Function.update env "x" t) i.2) t) →
          (∀ᶠ v in 𝓝 t, DefinedF I P (recEnv env (rule23.integrals.map (·.1)) Φ "x" v)
            rule23.result) ∧
            HasDerivAt (fun v => evalF I P (recEnv env (rule23.integrals.map (·.1)) Φ "x" v)
              rule23.result) (evalF I P (Function.update env "x" t) rule23.body) t := by
  simp [rule23, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv,
    ei.head, ei.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" =
      n at *
  casesm* _ ∧ _
  have he0 : e ≠ 0 := ‹_›
  have hc : c ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  have hm : m + 1 ≠ 0 := fun h => ‹¬m = -1› (eq_neg_of_add_eq_zero_left h)
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) m := ‹_›
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hl : ∀ᶠ x in 𝓝 t, I.lnDefined (c * P.pow x n) := ‹_›
  have h2 : ∀ᶠ x in 𝓝 t, P.powDefined (c * P.pow x n) (b * d) := hl.mono fun x h => (he _ _ h).1
  have h3 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    defined_near K 1 hp (by push_cast; rfl)
  have h4 := hq.mono fun _ h => h.1
  have hx := right_ne_zero_of_mul (K.ne_zero _ _ hp.self_of_nhds)
  have hxe : HasDerivAt (fun v => e * v) e t := by simpa using (hasDerivAt_id' t).const_mul e
  have D1 := K.hasDerivAt_comp' (f := fun v => e * v) h3.self_of_nhds hxe
  have D2 := K.hasDerivAt_comp' (f := fun v => e * v) h4.self_of_nhds hxe
  have D3 := K.hasDerivAt_comp' (f := fun v => c * P.pow v n) h2.self_of_nhds
    ((K.hasDerivAt_var hn.self_of_nhds).const_mul c)
  have hT := A.ne_zero _ _ hn.self_of_nhds
  have hq0 : P.pow (e * t) (b * d * n) ≠ 0 := A.ne_zero _ _ h4.self_of_nhds
  have hu := hasDerivAt_log_arg K L (a := a) (b := b) (d := d) hn.self_of_nhds hl.self_of_nhds
  have hP1 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) := by
    simpa using K.pow_add_int _ m 1 (K.ne_zero _ _ hp.self_of_nhds)
  have hQ := A.ne_zero _ _ h2.self_of_nhds
  have hP2 := (A.add _ m (b * d * n) hp.self_of_nhds h4.self_of_nhds).2
  have hD : ∀ᶠ x in 𝓝 t, d * (a + b * I.ln (c * P.pow x n)) ∈ DE := ‹_›
  have h5 := hq.mono fun _ h => h.2
  have h6 : ∀ᶠ x in 𝓝 t, ¬a + b * I.ln (c * P.pow x n) = 0 ∨
      P.powDefined (a + b * I.ln (c * P.pow x n)) (-1) :=
    hD.mono fun x h => .inl (right_ne_zero_of_mul (hDE _ h))
  have h7 : ∀ᶠ x in 𝓝 t, ¬m + 1 = 0 ∧ ¬P.pow (e * x) (b * d * n) = 0 ∨
      P.powDefined ((m + 1) * P.pow (e * x) (b * d * n)) (-1) :=
    h4.mono fun x h => .inl ⟨hm, A.ne_zero _ _ h⟩
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have hu0 := right_ne_zero_of_mul (hDE _ hD.self_of_nhds)
  have D4 := ei.log_arg K L hn.self_of_nhds hl.self_of_nhds hD.self_of_nhds (hDE _ hD.self_of_nhds)
  have hX : I.exp (d * (a + b * I.ln (c * P.pow t n))) =
      I.exp (a * d) * P.pow (c * P.pow t n) (b * d) := by
    rw [(he _ _ hl.self_of_nhds).2, ← C.exp_add]
    congr 1
    ring
  refine (((D1.fun_mul D4).mul_const ((m + 1)⁻¹ * e⁻¹)).fun_add
    ((((D3.const_mul (b * n * I.exp (a * d))).fun_mul ((D2.fun_inv hq0).mul_const
      (m + 1)⁻¹)).fun_mul H1).fun_neg)).congr_deriv ?_
  have hq1 := hq0
  rw [hX, hP1, hP2]
  generalize P.pow (c * P.pow t n) (b * d) = v1 at *
  generalize P.pow (e * t) (b * d * n) = v2 at *
  generalize Ei _ = v3
  generalize a + b * I.ln (c * P.pow t n) = v4 at *
  field_simp
  ring


/-- `(e x)^m` has a value where the integrand has. -/
theorem rule23_pow {env : String → 𝕜} {t : 𝕜}
    (hF : ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule23.body) :
    ∀ᶠ x in 𝓝 t, P.powDefined (env "e" * x) (env "m") := hF.mono fun x h => by
  simp [rule23, DefinedF, DefinedArgsF, evalF, evalArgsF, I.toInt?_eq] at h
  exact h.1

/-- RUBI 8.3 #22 with the added condition, over ℝ. -/
theorem rule23_nondegenerate_v2fractional_real : CRule.HoldsFX rule23_nondegenerate.heads
    rule23_nondegenerate .real := by
  refine ⟨by simp [Supported, rule23_nondegenerate.heads, rule23.heads, Heads.expIntegralEi],
      fun E hE env hcs t hF => ?_⟩
  have hm : ∀ k : ℤ, env "m" ≠ k := by
    simpa [CondF, DefinedF, evalF, Interp.toInt?_eq] using
      hcs (.nint (.var "m")) (by simp [rule23_nondegenerate])
  exact rule23_core (PowerCalc.realWith E) (PowerAlg.realWith E) (FunCalc.realWith E)
    (LogCalc.realWith E)
    (S8_3.expIntegralEiCalc_real (hE.single (by simp [rule23_nondegenerate.heads, rule23.heads])))
    (fun u w (h : 0 < u) => ⟨.inl h, Real.rpow_def_of_pos h w⟩) (fun _ h => h)
    (fun c h => hcs c (by simp only [rule23, rule23_nondegenerate, List.mem_cons] at h ⊢; tauto)) hF
    ((rule23_pow hF).mono fun _ h => have h := fun q => (PowerInv.real E).any _ _ q hm h
      ⟨h _, h _⟩)

/-- `ExpIntegralEi` in `offLog`. -/
theorem expIntegralEiCalc_offLog {E : Ext ℂ} (hE : E.Admits HeadSem.complex [Heads.expIntegralEi]) :
    IntegralCalc (offLog E) ⟨"rubi1", "ExpIntegralEi"⟩ Heads.complexExpIntegralEi (offLog E).exp
      Complex.slitPlane :=
  let L := expIntegralEiCalc_complex hE
  ⟨L.head, L.dom, L.deriv⟩

/-- RUBI 8.3 #22 over ℂ, off the branch cuts of `ln(c x^n)` and `(e x)^(b d n)`. -/
theorem rule23_v2fractional_complex : CRule.HoldsFX rule23.heads rule23 .complex := by
  refine holdsFX_offCut_body (by decide) (by simp [Supported, rule23.heads, Heads.expIntegralEi])
      (fun _ _ => cutThin_of_moves (by decide))
    fun E hE => antiderivRecHoldsF_cutAway half_offLog fun env hcs t hF => ?_
  have hsl : ∀ᶠ v in 𝓝 t, env "e" * v ∈ Complex.slitPlane := hF.mono fun v h => by
    have h := (h.2 _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))).2
    simpa [rule23, CRule.offCut, evalF] using h
  exact rule23_core (Laws.offLog E).pow (Laws.offLog E).alg (FunCalc.offLog E)
    (LogCalc.offLog E) (expIntegralEiCalc_offLog (hE.single (by simp [rule23.heads])))
    (ln_mul_offLog E) (fun _ h => Complex.slitPlane_ne_zero h) hcs (hF.mono fun _ h => h.1)
    (hsl.mono fun _ h => ⟨.inl h, .inl h⟩)

/-- RUBI 8.3 #22 for an integer `b d n`, over ℂ off the branch cut of `ln(c x^n)`. -/
theorem rule23_integer_shift_v2fractional_complex : CRule.HoldsFX rule23_integer_shift.heads
    rule23_integer_shift .complex := by
  refine holdsFX_offCut (by decide) (by simp [Supported, rule23_integer_shift.heads, rule23.heads,
      Heads.expIntegralEi])
    (fun _ _ => cutThin_of_moves (by decide)) fun E hE env hcs t hF => ?_
  obtain ⟨k, hk⟩ : ∃ k : ℤ, env "b" * env "d" * env "n" = k := by
    simpa [CondF, DefinedF, evalF, Interp.toInt?_eq] using hcs
      (.int (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n"))) (by simp
          [rule23_integer_shift])
  exact rule23_core (Laws.offLog E).pow (Laws.offLog E).alg (FunCalc.offLog E)
    (LogCalc.offLog E) (expIntegralEiCalc_offLog (hE.single (by simp [rule23_integer_shift.heads,
        rule23.heads])))
    (ln_mul_offLog E) (fun _ h => Complex.slitPlane_ne_zero h)
    (fun c h => hcs c (by simp only [rule23, rule23_integer_shift, List.mem_cons] at h ⊢; tauto)) hF
    ((rule23_pow hF).mono fun _ h => by
      have h0 := (Laws.offLog E).pow.ne_zero _ _ h
      rw [hk]
      exact ⟨.inr ⟨h0, k, rfl⟩, (Laws.offLog E).pow.defined_of_eq k h rfl⟩)

/-- RUBI 8.3 #23, in any interpretation with these laws. -/
theorem rule24_holdsF [CharZero 𝕜] (K : PowerCalc I P) (ei : IntegralCalc I ⟨"rubi1",
    "ExpIntegralEi"⟩ Ei I.exp DE) (li : LogIntegralCalc I Li DL) (hX : ∀ z ∈ DL, 2 * I.ln z ∈ DE ∧
    I.exp (2 * I.ln z) = z ^ 2) :
    AntiderivHoldsUnderF I P "x" rule24.conditions rule24.body rule24.result := by
  intro env hcs t hF
  simp [rule24, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, ei.head, ei.dom, li.head,
    li.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  have hb : b ≠ 0 := hcs
  have h1 : ∀ᶠ x in 𝓝 t, I.lnDefined (a + b * x) := hF.mono fun x h => (li.ln _ h).1
  have h2 : ∀ᶠ x in 𝓝 t, 2 * I.ln (a + b * x) ∈ DE := hF.mono fun x h => (hX _ h).1
  refine ⟨by from_hyps, ?_⟩
  obtain ⟨-, h3, h4, h5⟩ := li.ln _ hF.self_of_nhds
  have ha := affine_deriv' (a := a) (b := b) (t := t)
  obtain ⟨g, hg, hg'⟩ := ei.deriv _ h2.self_of_nhds
  have H1 := ha.fun_mul ((li.deriv _ hF.self_of_nhds).comp t ha)
  have H2 := hg.comp t ((h4.comp t ha).const_mul 2)
  refine ((H1.mul_const b⁻¹).fun_add ((H2.mul_const b⁻¹).fun_neg)).congr_deriv ?_
  rw [(hX _ hF.self_of_nhds).2] at hg'
  have hg2 : g = (a + b * t) ^ 2 * (2 * I.ln (a + b * t))⁻¹ := by
    rw [← hg', mul_inv_cancel_right₀ (mul_ne_zero two_ne_zero h3)]
  simp only [Function.comp, hg2]
  field_simp
  ring

/-- RUBI 8.3 #23, over ℝ. -/
theorem rule24_v2fractional_real : CRule.HoldsFX rule24.heads rule24 .real :=
  ⟨by simp [Supported, rule24.heads, Heads.expIntegralEi, Heads.logIntegral],
    fun E hE => rule24_holdsF (PowerCalc.realWith E)
      (S8_3.expIntegralEiCalc_real (hE.single (by simp [rule24.heads]))) (LogIntegralCalc.real
          (hE.single (by simp [rule24.heads])))
      (two_ln_real E)⟩

/-- RUBI 8.3 #23, over ℂ. -/
theorem rule24_v2fractional_complex : CRule.HoldsFX rule24.heads rule24 .complex :=
  ⟨by simp [Supported, rule24.heads, Heads.expIntegralEi, Heads.logIntegral],
    fun E hE => rule24_holdsF (PowerCalc.complexWith E)
      (S8_3.expIntegralEiCalc_complex (hE.single (by simp [rule24.heads]))) (LogIntegralCalc.complex
          (hE.single (by simp [rule24.heads])))
      (two_ln_complex E)⟩

end

end OSR.Rubi.S8_3
