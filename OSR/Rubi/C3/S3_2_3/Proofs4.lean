module

public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Rubi.C3.S3_2_3.Stated3
public import OSR.Toolkit.IntegralFunctionsAffine
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.PowerSubstitution
public import OSR.Toolkit.BranchCutPolyLog
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.ElementaryDerivatives

@[expose] public section
noncomputable section

/-! # Rubi section 3.2.3: proofs (core v2 layout, docs/core-v2.md)

By parts, with `Liₖ(g (a + b x)/(c + d x))` and a power of a logarithm, over ℝ. -/

namespace OSR.Rubi.S3_2_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {Lis : 𝕜 → 𝕜 → 𝕜} {DLis : Set 𝕜}

/-- RUBI 3.2.3 #17, in any interpretation with these laws. -/
theorem rule12_holdsF [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P) (L : LogCalc I) (pl :
    PolyLogCalc I Lis DLis) (hlD : ∀ z, I.lnDefined z → 1 - z ∈ DLis) :
    AntiderivRecHoldsF I P "x" rule12.conditions rule12.body rule12.result rule12.integrals := by
  intro env hcs t hF
  simp [rule12, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, pl.head, pl.dom,
    I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "h" = h, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "g" = g, env "e" =
      e, env "f" = f, env "p" = p, env "q" = q, env "r" = r, env "s" = s at *
  casesm* _ ∧ _
  have hdet : b * c + -(a * d) ≠ 0 := ‹_›
  have hu : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) p := ‹_›
  have hw : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) q := ‹_›
  have hr : ∀ᶠ x in 𝓝 t, P.powDefined (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r := ‹_›
  have hl : ∀ᶠ x in 𝓝 t,
      I.lnDefined (e * P.pow (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r) := ‹_›
  have hs : ∀ᶠ x in 𝓝 t,
      P.powDefined (I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r)) s := ‹_›
  have hs' := defined_near K (-1) hs (p := s + -1) (by push_cast; rfl)
  have hu0 := K.ne_zero _ _ hu.self_of_nhds
  have hw0 := K.ne_zero _ _ hw.self_of_nhds
  have hR0 := K.ne_zero _ _ hr.self_of_nhds
  have hp1 := A.ne_zero _ _ hu.self_of_nhds
  have hp2 := A.ne_zero _ _ hw.self_of_nhds
  have hp3 := A.ne_zero _ _ hr.self_of_nhds
  have he0 := left_ne_zero_of_mul (L.ln_ne _ hl.self_of_nhds)
  have hf0 := left_ne_zero_of_mul (left_ne_zero_of_mul hR0)
  have hqp : q = -p := by linear_combination ‹p + q = 0›
  have D1 := (((K.hasDerivAt_comp' (f := fun v => a + b * v) hu.self_of_nhds
    (hasDerivAt_add_mul a b t)).const_mul f).fun_mul (K.hasDerivAt_comp' (f := fun v => c + d * v)
      hw.self_of_nhds (hasDerivAt_add_mul c d t)))
  have D2 := (L.ln _ hl.self_of_nhds).comp t ((K.hasDerivAt_comp'
    (f := fun v => f * P.pow (a + b * v) p * P.pow (c + d * v) q) hr.self_of_nhds D1).const_mul e)
  have D3 : HasDerivAt
      (fun v => I.ln (e * P.pow (f * P.pow (a + b * v) p * P.pow (c + d * v) q) r))
      (r * p * (b * c + -(a * d)) * ((c + d * t)⁻¹ * (a + b * t)⁻¹)) t := by
    refine D2.congr_deriv ?_
    generalize P.pow (f * P.pow (a + b * t) p * P.pow (c + d * t) q) r = v3 at *
    generalize P.pow (a + b * t) p = v1 at *
    generalize P.pow (c + d * t) q = v2 at *
    rw [hqp]
    have h9 := mul_inv_cancel₀ hw0
    field_simp
    linear_combination -b * h9
  have D4 := K.hasDerivAt_comp
    (f := fun v => I.ln (e * P.pow (f * P.pow (a + b * v) p * P.pow (c + d * v) q) r))
    hs.self_of_nhds D3
  have D5 : HasDerivAt (fun v => (a + b * v) * (c + d * v)⁻¹)
      ((b * c + -(a * d)) * ((c + d * t) ^ 2)⁻¹) t := by
    refine ((hasDerivAt_add_mul a b t).fun_mul
      ((hasDerivAt_add_mul c d t).fun_inv hw0)).congr_deriv ?_
    field_simp
    ring
  have hD : ∀ᶠ x in 𝓝 t, -(g * (a + b * x) * (c + d * x)⁻¹) ∈ DLis :=
    ‹∀ᶠ x in 𝓝 t, I.lnDefined (1 + g * (a + b * x) * (c + d * x)⁻¹)›.mono fun x h => by
      simpa using hlD _ h
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have hL := pl.hasDerivAt_mul (c := -g) (s := 1) (g := fun v => (a + b * v) * (c + d * v)⁻¹)
    (by simpa [mul_assoc] using hD.self_of_nhds) (mul_ne_zero hu0 (inv_ne_zero hw0)) D5
  simp only [neg_mul, ← mul_assoc] at hL
  rw [one_add_one_eq_two, pl.one _ hD.self_of_nhds, sub_neg_eq_add] at hL
  refine ((((hL.const_mul h).fun_mul D4).mul_const (b * c + -(a * d))⁻¹).fun_neg.fun_add
    (H1.const_mul (h * p * r * s))).congr_deriv ?_
  rw [sub_eq_add_neg s 1]
  field_simp
  ring

/-- RUBI 3.2.3 #17, over ℝ. -/
theorem rule12_v2fractional_real : CRule.HoldsFX rule12.heads rule12 .real :=
  ⟨by simp [Supported, rule12.heads, Heads.polyLog],
    fun E hE => rule12_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E) (LogCalc.realWith E)
      (PolyLogCalc.real (hE.single (by simp [rule12.heads])))
      (fun z hz => show 1 - z < 1 from by linarith [show 0 < z from hz])⟩

/-- RUBI 3.2.3 #19, in any interpretation with these laws. -/
theorem rule14_holdsF [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P) (L : LogCalc I) (pl :
    PolyLogCalc I Lis DLis) :
    AntiderivRecHoldsF I P "x" rule14.conditions rule14.body rule14.result rule14.integrals := by
  intro env hcs t hF
  simp [rule14, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, pl.head, pl.dom,
    I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "h" = h, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "g" =
      g, env "e" = e, env "f" = f, env "p" = p, env "q" = q, env "r" = r, env "s" = s at *
  casesm* _ ∧ _
  have hdet : b * c + -(a * d) ≠ 0 := ‹_›
  have hu : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) p := ‹_›
  have hw : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) q := ‹_›
  have hr : ∀ᶠ x in 𝓝 t, P.powDefined (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r := ‹_›
  have hl : ∀ᶠ x in 𝓝 t,
      I.lnDefined (e * P.pow (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r) := ‹_›
  have hs : ∀ᶠ x in 𝓝 t,
      P.powDefined (I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow (c + d * x) q) r)) s := ‹_›
  have hs' := defined_near K (-1) hs (p := s + -1) (by push_cast; rfl)
  have hu0 := K.ne_zero _ _ hu.self_of_nhds
  have hw0 := K.ne_zero _ _ hw.self_of_nhds
  have hR0 := K.ne_zero _ _ hr.self_of_nhds
  have hp1 := A.ne_zero _ _ hu.self_of_nhds
  have hp2 := A.ne_zero _ _ hw.self_of_nhds
  have hp3 := A.ne_zero _ _ hr.self_of_nhds
  have he0 := left_ne_zero_of_mul (L.ln_ne _ hl.self_of_nhds)
  have hf0 := left_ne_zero_of_mul (left_ne_zero_of_mul hR0)
  have hqp : q = -p := by linear_combination ‹p + q = 0›
  have D1 := (((K.hasDerivAt_comp' (f := fun v => a + b * v) hu.self_of_nhds
    (hasDerivAt_add_mul a b t)).const_mul f).fun_mul (K.hasDerivAt_comp' (f := fun v => c + d * v)
      hw.self_of_nhds (hasDerivAt_add_mul c d t)))
  have D2 := (L.ln _ hl.self_of_nhds).comp t ((K.hasDerivAt_comp'
    (f := fun v => f * P.pow (a + b * v) p * P.pow (c + d * v) q) hr.self_of_nhds D1).const_mul e)
  have D3 : HasDerivAt
      (fun v => I.ln (e * P.pow (f * P.pow (a + b * v) p * P.pow (c + d * v) q) r))
      (r * p * (b * c + -(a * d)) * ((c + d * t)⁻¹ * (a + b * t)⁻¹)) t := by
    refine D2.congr_deriv ?_
    generalize P.pow (f * P.pow (a + b * t) p * P.pow (c + d * t) q) r = v3 at *
    generalize P.pow (a + b * t) p = v1 at *
    generalize P.pow (c + d * t) q = v2 at *
    rw [hqp]
    have h9 := mul_inv_cancel₀ hw0
    field_simp
    linear_combination -b * h9
  have D4 := K.hasDerivAt_comp
    (f := fun v => I.ln (e * P.pow (f * P.pow (a + b * v) p * P.pow (c + d * v) q) r))
    hs.self_of_nhds D3
  have D5 : HasDerivAt (fun v => (a + b * v) * (c + d * v)⁻¹)
      ((b * c + -(a * d)) * ((c + d * t) ^ 2)⁻¹) t := by
    refine ((hasDerivAt_add_mul a b t).fun_mul
      ((hasDerivAt_add_mul c d t).fun_inv hw0)).congr_deriv ?_
    field_simp
    ring
  have hD : ∀ᶠ x in 𝓝 t, g * (a + b * x) * (c + d * x)⁻¹ ∈ DLis := ‹_›
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have hL := pl.hasDerivAt_mul (c := g) (s := n) (g := fun v => (a + b * v) * (c + d * v)⁻¹)
    (by simpa [mul_assoc] using hD.self_of_nhds) (mul_ne_zero hu0 (inv_ne_zero hw0)) D5
  simp only [← mul_assoc] at hL
  refine ((((hL.const_mul h).fun_mul D4).mul_const (b * c + -(a * d))⁻¹).fun_add
    ((H1.const_mul (h * p * r * s)).fun_neg)).congr_deriv ?_
  rw [sub_eq_add_neg s 1]
  field_simp
  ring

/-- RUBI 3.2.3 #19, over ℝ. -/
theorem rule14_v2fractional_real : CRule.HoldsFX rule14.heads rule14 .real :=
  ⟨by simp [Supported, rule14.heads, Heads.polyLog],
    fun E hE => rule14_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E) (LogCalc.realWith E)
      (PolyLogCalc.real (hE.single (by simp [rule14.heads])))⟩

end

/-! ### Off the branch cuts -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule12` over ℂ, off the branch cuts. -/
theorem rule12_v2fractional_complex : CRule.HoldsFX rule12.heads rule12 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule12.heads, Heads.polyLog])
    (fun E _ => cutThin_within (x := "x") (by decide) fun env hcs t hF e he => by
      have hf := ne_of_condF hcs "f" (by simp [rule12])
      have hg := ne_of_condF hcs "g" (by simp [rule12])
      have hp := ne_of_condF hcs "p" (by simp [rule12])
      have hr := ne_of_condF hcs "r" (by simp [rule12])
      have he' := ne_of_condF hcs "e" (by simp [rule12])
      have hD : env "b" * env "c" + -(env "a" * env "d") ≠ 0 := by
        have := hcs (rule12.conditions[0]) (by simp [rule12])
        simpa [rule12, CondF, DefinedF, evalF] using this
      have hpq : env "p" + env "q" = 0 := by
        have := hcs (.eq (.app2 .add (.var "p") (.var "q")) (.int 0)) (by simp [rule12])
        simpa [CondF, DefinedF, evalF] using this
      rcases List.mem_pair.1 he with rfl | rfl
      · refine (((Varies.moebius hD (by simpa [evalF] using (ne_zero_of_definedF_inv
          (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (hF _ (by decide))))).const_mul hg).const_add 1).congr fun v => ?_
        simp [evalF, PowerExt.complexWith, Complex.cpow_neg_one, mul_assoc]
      · exact ((((Varies.moebius_pow hD hpq hp
          (by simpa [evalF] using (powDefined_of_definedF (n := "p") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (by decide) (hF _ (by decide))))
          (by simpa [evalF] using (powDefined_of_definedF (n := "q") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (by decide) (hF _ (by decide))))).const_mul hf).pow hr
          (by simpa [evalF, PowerExt.complexWith, mul_assoc] using
            (powDefined_of_definedF (n := "r") (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (by decide) (hF _ (by decide))))).const_mul he').congr fun v => by
            simp [evalF, PowerExt.complexWith, mul_assoc])
    fun E hE => rule12_holdsF (Laws.offLog E).pow (Laws.offLog E).alg (LogCalc.offLog E)
      (PolyLogCalc.offLog (hE.single (by simp [rule12.heads]))) one_sub_mem_polyLogPlane

/-- `rule14` over ℂ, off the branch cuts. -/
theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule14.heads, Heads.polyLog])
    (fun E _ => cutThin_within (x := "x") (by decide) fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have hf := ne_of_condF hcs "f" (by simp [rule14])
      have hp := ne_of_condF hcs "p" (by simp [rule14])
      have hr := ne_of_condF hcs "r" (by simp [rule14])
      have he' := ne_of_condF hcs "e" (by simp [rule14])
      have hD : env "b" * env "c" + -(env "a" * env "d") ≠ 0 := by
        have := hcs (rule14.conditions[0]) (by simp [rule14])
        simpa [rule14, CondF, DefinedF, evalF] using this
      have hpq : env "p" + env "q" = 0 := by
        have := hcs (.eq (.app2 .add (.var "p") (.var "q")) (.int 0)) (by simp [rule14])
        simpa [CondF, DefinedF, evalF] using this
      exact ((((Varies.moebius_pow hD hpq hp
          (by simpa [evalF] using (powDefined_of_definedF (n := "p") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (by decide) (hF _ (by decide))))
          (by simpa [evalF] using (powDefined_of_definedF (n := "q") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (by decide) (hF _ (by decide))))).const_mul hf).pow hr
          (by simpa [evalF, PowerExt.complexWith, mul_assoc] using
            (powDefined_of_definedF (n := "r") (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (by decide) (hF _ (by decide))))).const_mul he').congr fun v => by
            simp [evalF, PowerExt.complexWith, mul_assoc])
    fun E hE => rule14_holdsF (Laws.offLog E).pow (Laws.offLog E).alg (LogCalc.offLog E)
      (PolyLogCalc.offLog (hE.single (by simp [rule14.heads])))

end

end OSR.Rubi.S3_2_3
