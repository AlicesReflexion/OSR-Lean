module

public import OSR.Rubi.C6.S6_3_12.Stated
public import OSR.Toolkit.BranchCutResult
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.OffLogLaws

@[expose] public section

/-!
# RUBI 6.3.12 #3 and #4 off the branch cut of the logarithm in the result

The logarithm has the argument `cosh (a + b x + c x²)` or `sinh (a + b x + c x²)`.  Over ℝ `cosh` is
positive, so nothing is left out for #3.
-/

namespace OSR.Rubi.S6_3_12

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem hasDerivAt_quadratic (a b c t : 𝕜) :
    HasDerivAt (fun v => a + b * v + c * v ^ 2) (b + 2 * c * t) t :=
  ((((hasDerivAt_id' t).const_mul b).const_add a).add
    ((hasDerivAt_pow 2 t).const_mul c)).congr_deriv (by simp; ring)

/-- A quadratic polynomial over ℂ takes every value. -/
theorem quadratic_surjective (a b : ℂ) {c : ℂ} (hc : c ≠ 0) (w : ℂ) :
    ∃ v, a + b * v + c * v ^ 2 = w := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (b ^ 2 - 4 * c * (a - w)) two_pos
  refine ⟨(-b + s) * (2 * c)⁻¹, ?_⟩
  field_simp
  linear_combination hs

/-- An entire function of a quadratic polynomial varies unless it is constant. -/
theorem varies_quadratic {f : ℂ → ℂ} (hf : Differentiable ℂ f) {y z : ℂ} (hyz : f y ≠ f z)
    (a b : ℂ) {c : ℂ} (hc : c ≠ 0) (t : ℂ) : Varies t fun v => f (a + b * v + c * v ^ 2) := by
  have hd : Differentiable ℂ fun v => f (a + b * v + c * v ^ 2) :=
    hf.comp fun v => (hasDerivAt_quadratic a b c v).differentiableAt
  refine .of_nonconstant (.of_forall fun v => hd v) fun h => hyz ?_
  have key := (hd.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    (analyticOnNhd_const (v := f (a + b * t + c * t ^ 2))) h
  obtain ⟨v, hv⟩ := quadratic_surjective a b hc y
  obtain ⟨w, hw⟩ := quadratic_surjective a b hc z
  have h1 := congrFun key v
  have h2 := congrFun key w
  simp only [hv, hw] at h1 h2
  exact h1.trans h2.symm

/-- RUBI 6.3.12 #3 where the logarithm in the result has a value. -/
theorem rule3_near (K : PowerCalc I P) (L : LogCalc I) (F : FunCalc I) {env : String → 𝕜} {t : 𝕜}
    (hc : env "c" ≠ 0)
    (hF : ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule3.body)
    (hl : ∀ᶠ v in 𝓝 t, I.lnDefined (I.fn .cosh (env "a" + env "b" * v + env "c" * v ^ 2))) :
    (∀ i ∈ rule3.integrals, ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) i.2) ∧
      ∀ Φ : String → 𝕜 → 𝕜,
        (∀ i ∈ rule3.integrals,
          HasDerivAt (Φ i.1) (evalF I P (Function.update env "x" t) i.2) t) →
        (∀ᶠ v in 𝓝 t, DefinedF I P (recEnv env (rule3.integrals.map (·.1)) Φ "x" v)
          rule3.result) ∧
          HasDerivAt (fun v => evalF I P (recEnv env (rule3.integrals.map (·.1)) Φ "x" v)
            rule3.result) (evalF I P (Function.update env "x" t) rule3.body) t := by
  simp [rule3, DefinedF, evalF, recEnv, K.pow_two, K.pow_neg_one] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  have g1 := hF
  have g2 : ∀ᶠ v in 𝓝 t, I.fnDefined .cosh (a + b * v + c * v ^ 2) :=
    .of_forall fun _ => F.cosh_def _
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp only [hc]; tauto, ?_⟩⟩
  have hX := chain (f := fun v => I.fn .cosh (a + b * v + c * v ^ 2)) (L.ln _ hl.self_of_nhds)
    (chain (f := fun v => a + b * v + c * v ^ 2) (F.cosh _) (hasDerivAt_quadratic a b c t))
  have h0 := L.ln_ne _ hl.self_of_nhds
  refine (((hX.const_mul e).mul_const _).fun_add (hΦ.const_mul _)).congr_deriv ?_
  simp only [F.tanh_eq]
  clear hX hΦ hl g1 g2 hF
  generalize I.fn .cosh (a + b * t + c * t ^ 2) = C at *
  generalize I.fn .sinh (a + b * t + c * t ^ 2) = Z at *
  field_simp
  ring

/-- Over ℝ nothing is left out: `cosh` is positive. -/
theorem rule3_v2fractional_real : CRule.HoldsFX rule3.heads rule3 .real :=
  ⟨by simp [Supported, rule3.heads], fun E _ env hcs _ hF =>
    rule3_near (PowerCalc.realWith E) (LogCalc.realWith E) (FunCalc.realWith E)
      (ne_of_condF hcs "c" (by simp [rule3])) hF (.of_forall fun _ => Real.cosh_pos _)⟩

/-- RUBI 6.3.12 #3 over ℂ, off the branch cut of the logarithm in the result. -/
theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule3.heads]) (fun E _ =>
    cutThin_of_varies fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerCalc.complexWith E
      refine ⟨.of_forall fun v => by simp [rule3, DefinedF, evalF, (FunCalc.complexWith E).cosh_def],
        (varies_quadratic Complex.differentiable_cosh (y := 0) (z := (Real.pi * Complex.I))
          (by rw [Complex.cosh_zero, Complex.cosh_mul_I, Complex.cos_pi]; norm_num) (env "a")
              (env "b")
          (ne_of_condF hcs "c" (by simp [rule3])) t).congr fun v => ?_⟩
      simp [rule3, evalF, K.pow_two, Interp.withExt, Interp.complex])
    fun E _ env hcs t hF h => rule3_near (Laws.offLog E).pow (LogCalc.offLog E) (FunCalc.offLog E)
      (ne_of_condF hcs "c" (by simp [rule3])) hF (h.mono fun v hv => by
        show _ ∈ Complex.slitPlane
        simpa [rule3, evalF, (Laws.offLog E).pow.pow_two] using hv _ (List.mem_singleton.2 rfl))

/-- RUBI 6.3.12 #4 where the logarithm in the result has a value. -/
theorem rule4_near (K : PowerCalc I P) (L : LogCalc I) (F : FunCalc I) {env : String → 𝕜} {t : 𝕜}
    (hc : env "c" ≠ 0)
    (hF : ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule4.body)
    (hl : ∀ᶠ v in 𝓝 t, I.lnDefined (I.fn .sinh (env "a" + env "b" * v + env "c" * v ^ 2))) :
    (∀ i ∈ rule4.integrals, ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) i.2) ∧
      ∀ Φ : String → 𝕜 → 𝕜,
        (∀ i ∈ rule4.integrals,
          HasDerivAt (Φ i.1) (evalF I P (Function.update env "x" t) i.2) t) →
        (∀ᶠ v in 𝓝 t, DefinedF I P (recEnv env (rule4.integrals.map (·.1)) Φ "x" v)
          rule4.result) ∧
          HasDerivAt (fun v => evalF I P (recEnv env (rule4.integrals.map (·.1)) Φ "x" v)
            rule4.result) (evalF I P (Function.update env "x" t) rule4.body) t := by
  simp [rule4, DefinedF, evalF, recEnv, K.pow_two, K.pow_neg_one] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  have g1 := hF
  have g2 : ∀ᶠ v in 𝓝 t, I.fnDefined .sinh (a + b * v + c * v ^ 2) :=
    .of_forall fun _ => F.sinh_def _
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp only [hc]; tauto, ?_⟩⟩
  have hX := chain (f := fun v => I.fn .sinh (a + b * v + c * v ^ 2)) (L.ln _ hl.self_of_nhds)
    (chain (f := fun v => a + b * v + c * v ^ 2) (F.sinh _) (hasDerivAt_quadratic a b c t))
  have h0 := L.ln_ne _ hl.self_of_nhds
  refine (((hX.const_mul e).mul_const _).fun_add (hΦ.const_mul _)).congr_deriv ?_
  simp only [F.coth_eq]
  clear hX hΦ hl g1 g2 hF
  generalize I.fn .cosh (a + b * t + c * t ^ 2) = C at *
  generalize I.fn .sinh (a + b * t + c * t ^ 2) = Z at *
  field_simp
  ring

/-- RUBI 6.3.12 #4 over ℂ, off the branch cut of the logarithm in the result. -/
theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule4.heads]) (fun E _ =>
    cutThin_of_varies fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have K := PowerCalc.complexWith E
      refine ⟨.of_forall fun v => by simp [rule4, DefinedF, evalF, (FunCalc.complexWith E).sinh_def],
        (varies_quadratic Complex.differentiable_sinh (y := 0) (z := (Real.pi / 2 * Complex.I))
          (by rw [Complex.sinh_zero, Complex.sinh_mul_I, Complex.sin_pi_div_two,
              one_mul]; exact Complex.I_ne_zero.symm) (env "a") (env "b")
          (ne_of_condF hcs "c" (by simp [rule4])) t).congr fun v => ?_⟩
      simp [rule4, evalF, K.pow_two, Interp.withExt, Interp.complex])
    fun E _ env hcs t hF h => rule4_near (Laws.offLog E).pow (LogCalc.offLog E) (FunCalc.offLog E)
      (ne_of_condF hcs "c" (by simp [rule4])) hF (h.mono fun v hv => by
        show _ ∈ Complex.slitPlane
        simpa [rule4, evalF, (Laws.offLog E).pow.pow_two] using hv _ (List.mem_singleton.2 rfl))

end OSR.Rubi.S6_3_12
