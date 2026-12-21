module

public import OSR.FractionalPower.Functions
public import OSR.IntegrationNum1.Exponential
public import OSR.Handoff.Lp53RefR8

@[expose] public section

/-! # RUBI 2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p

Proofs under `fractional_powers/1` of the strengthened variants of 2.1 #9 and #10 (Rubi
4.16.1 numbers; release #10 and #12), whose v1 proofs cover integer exponents only, and the
complex counterexample of release #10 as transcribed. -/

namespace OSR.Rubi.Section2_1

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

private theorem rubi21r9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi21r9Nondeg.conditions
      IntegrationNum1.rubi21r9Nondeg.body IntegrationNum1.rubi21r9Nondeg.result
      IntegrationNum1.rubi21r9Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi21r9Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "m" = m, env "n" = n at *
  obtain ⟨-, -, ⟨⟨ha, hd⟩, hm1⟩, -⟩ := hcs
  obtain ⟨hC, ⟨hE1, hE2⟩, hU⟩ := hF
  refine ⟨⟨⟨hC, hE1, hE2⟩, ⟨hE1, hE2⟩, hU⟩, fun Φ hΦ => ⟨⟨⟨hC.mono fun x hx =>
    K.defined_add_one hx, Or.inl ⟨⟨ha, hd⟩, hm1⟩⟩, Or.inl ha⟩, ?_⟩⟩
  have hU0 := K.ne_of_closed_neg_one hU.self_of_nhds
  simp only [K.pow_neg_one] at hΦ ⊢
  generalize P.pow (P.pow F (g * (e + f * t))) n = G at hU0 hΦ ⊢
  have hC0 := hC.self_of_nhds
  have hc0 : c + d * t ≠ 0 := K.ne_zero _ _ hC0
  have hP := K.hasDerivAt_affine1 (K.defined_add_one hC0)
  refine ((hP.mul_const _).add ((hΦ.const_mul (b * a⁻¹)).neg)).congr_deriv ?_
  rw [show m + 1 - 1 = m by ring]
  field_simp
  ring

private theorem rubi21r10Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" IntegrationNum1.rubi21r10Nondeg.conditions
      IntegrationNum1.rubi21r10Nondeg.body IntegrationNum1.rubi21r10Nondeg.result
      IntegrationNum1.rubi21r10Nondeg.integrals := by
  intro env hcs t hF
  simp [IntegrationNum1.rubi21r10Nondeg, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨-, -, -, -, ha⟩ := hcs
  obtain ⟨hC, ⟨hE1, hE2⟩, hU⟩ := hF
  refine ⟨⟨⟨hC, ⟨hE1, hE2⟩, hU.mono fun x hx => K.defined_add_one hx⟩, ⟨hC, hE1, hE2⟩, ⟨hE1, hE2⟩,
    hU⟩, fun Φ h1 h2 => ⟨Or.inl ha, ?_⟩⟩
  have hU0 := K.ne_zero _ _ hU.self_of_nhds
  rw [K.pow_add_one _ hU0] at h1
  simp only [K.pow_neg_one]
  generalize P.pow (P.pow F (g * (e + f * t))) n = G at hU0 h1 h2 ⊢
  refine ((h1.const_mul a⁻¹).add ((h2.const_mul (b * a⁻¹)).neg)).congr_deriv ?_
  field_simp
  ring

theorem rubi21r9Nondeg_holdsF_real : IntegrationNum1.rubi21r9Nondeg.HoldsF .real :=
  rubi21r9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi21r9Nondeg_holdsF_complex : IntegrationNum1.rubi21r9Nondeg.HoldsF .complex :=
  rubi21r9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

theorem rubi21r10Nondeg_holdsF_real : IntegrationNum1.rubi21r10Nondeg.HoldsF .real :=
  rubi21r10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rubi21r10Nondeg_holdsF_complex : IntegrationNum1.rubi21r10Nondeg.HoldsF .complex :=
  rubi21r10Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-! ## Counterexamples over ℂ

At the listed values the integrand is defined near the point, but a denominator of the result is
zero, exactly as in the real counterexamples. -/

/-- With one residual, a result undefined where the integrand is defined refutes the rule. -/
private theorem undefinedResult (I : Interp 𝕜) (F G H : Expr) (cs : List Cond)
    (env : String → 𝕜) (t : 𝕜) (hcs : ∀ c ∈ cs, c.Holds I env)
    (hF : ∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) F)
    (hG : ∀ Φ, ¬ Defined I (recEnv env ["I1"] Φ "x" t) G) :
    ¬ AntiderivRecHolds I "x" cs F G [("I1", H)] := by
  let k := eval I (Function.update env "x" t) H
  apply not_antiderivRecHolds_result (ints := [("I1", H)]) env t hcs hF (fun _ z => k * z) _ (hG _)
  intro i hi
  simp only [List.mem_singleton] at hi
  subst i
  simpa [k] using (hasDerivAt_id' t).const_mul k

private theorem complex_lt (a b : ℂ) :
    Interp.complex.lt a b ↔ a.im = 0 ∧ b.im = 0 ∧ a.re < b.re := Iff.rfl

/-- Release 2.1 #10 at `b = -2`, `m = 2` (other metavariables 0): `(a d (m + 1))⁻¹` is
undefined. -/
theorem r21c10_counterexample_complex : ¬ Lp53RefR8.r7.Holds .complex := by
  have i0 : Interp.complex.toInt? 0 = some 0 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.complex.toInt? 1 = some 1 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i2 : Interp.complex.toInt? 2 = some 2 := (Interp.complex.toInt?_eq _ _).2 (by norm_num)
  have i3 : Interp.complex.toInt? 3 = some 3 := (Interp.complex.toInt?_eq _ _).2 (by norm_num)
  have im : Interp.complex.toInt? (-1) = some (-1) := (Interp.complex.toInt?_eq _ _).2 (by simp)
  apply undefinedResult Interp.complex _ _ _ _
    (fun s => if s = "b" then -2 else if s = "m" then 2 else 0) 1
  · norm_num [Lp53RefR8.r7, Cond.Holds, Defined, eval, i0, i1, i2, im, complex_lt]
  · filter_upwards with v
    norm_num [Lp53RefR8.r7, Defined, eval, i0, i1, i2, im]
  · intro Φ
    norm_num [Lp53RefR8.r7, Defined, eval, recEnv, i0, i1, i2, i3, im]

end OSR.Rubi.Section2_1
