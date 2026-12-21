module

public import OSR.FractionalPower.Functions
public import OSR.IntegrationNum1.Exponential
public import OSR.Handoff.Lp53RefR8
public import OSR.Rubi.Stated2.Section2_1

@[expose] public section

/-! # RUBI 2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p

Proofs under `fractional_powers/1` of the strengthened variants of 2.1 #9 and #10 (Rubi
4.16.1 numbers; release #10 and #12), whose v1 proofs cover integer exponents only, the
complex counterexample of release #10 as transcribed, and the proofs and counterexamples of the
rules of the generator's second batch (`OSR/Rubi/Stated2/Section2_1.lean`). -/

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

private theorem real_lt (a b : ℝ) : Interp.real.lt a b ↔ a < b := Iff.rfl

private theorem undefinedResultSubst (I : Interp 𝕜) (F G H g : Expr) (cs : List Cond)
    (env : String → 𝕜) (t : 𝕜) (hcs : ∀ c ∈ cs, c.Holds I env)
    (hF : ∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) F)
    (hG : ∀ Φ, ¬ Defined I (substEnv I env ["I1"] [("I1", g)] Φ "x" t) G) :
    ¬ AntiderivSubstHolds I "x" cs F G [("I1", H)] [("I1", g)] := by
  let s := substAt I env [("I1", g)] "x" "I1" t
  let k := eval I (Function.update env "x" s) H
  apply not_antiderivSubstHolds_result (ints := [("I1", H)]) env t hcs hF (fun _ z => k * z) _
    (hG _)
  intro i hi
  simp only [List.mem_singleton] at hi
  subst i
  simpa [k, s] using (hasDerivAt_id' s).const_mul k

/-- 2.1 #1 at `f = 0` (with `d = m = b = n = 1`, `F = 2`, the others 0): `(f g n log F)⁻¹` is
undefined. -/
theorem rubi21r1_counterexample_real : ¬ rubi21r1.Holds .real := by
  have i0 : Interp.real.toInt? 0 = some 0 := (Interp.real.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.real.toInt? 1 = some 1 := (Interp.real.toInt?_eq _ _).2 (by simp)
  have i2 : Interp.real.toInt? 2 = some 2 := (Interp.real.toInt?_eq _ _).2 (by norm_num)
  have im : Interp.real.toInt? (-1) = some (-1) := (Interp.real.toInt?_eq _ _).2 (by simp)
  apply undefinedResult Interp.real _ _ _ _
    (fun s => if s = "d" then 1 else if s = "m" then 1 else if s = "b" then 1 else if s = "n" then
      1 else if s = "F" then 2 else 0) 1
  · norm_num [rubi21r1, Cond.Holds, Defined, eval, i0, i1, i2, im, real_lt]
  · filter_upwards with v
    norm_num [rubi21r1, Defined, eval, i0, i1, i2, im]
  · intro Φ
    norm_num [rubi21r1, Defined, eval, recEnv, i0, i1, i2, im]

theorem rubi21r1_counterexample_complex : ¬ rubi21r1.Holds .complex := by
  have i0 : Interp.complex.toInt? 0 = some 0 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.complex.toInt? 1 = some 1 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i2 : Interp.complex.toInt? 2 = some 2 := (Interp.complex.toInt?_eq _ _).2 (by norm_num)
  have im : Interp.complex.toInt? (-1) = some (-1) := (Interp.complex.toInt?_eq _ _).2 (by simp)
  apply undefinedResult Interp.complex _ _ _ _
    (fun s => if s = "d" then 1 else if s = "m" then 1 else if s = "b" then 1 else if s = "n" then
      1 else if s = "F" then 2 else 0) 1
  · norm_num [rubi21r1, Cond.Holds, Defined, eval, i0, i1, i2, im, complex_lt]
  · filter_upwards with v
    norm_num [rubi21r1, Defined, eval, i0, i1, i2, im]
  · intro Φ
    norm_num [rubi21r1, Defined, eval, recEnv, i0, i1, i2, im]

/-- 2.1 #2 at `d = 0` (with `c = b = n = 1`, `m = -2`, `F = 2`, the others 0):
`(d (m + 1))⁻¹` is undefined. -/
theorem rubi21r2_counterexample_real : ¬ rubi21r2.Holds .real := by
  have i0 : Interp.real.toInt? 0 = some 0 := (Interp.real.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.real.toInt? 1 = some 1 := (Interp.real.toInt?_eq _ _).2 (by simp)
  have im : Interp.real.toInt? (-1) = some (-1) := (Interp.real.toInt?_eq _ _).2 (by simp)
  have im2 : Interp.real.toInt? (-2) = some (-2) := (Interp.real.toInt?_eq _ _).2 (by norm_num)
  have im4 : Interp.real.toInt? (-4) = some (-4) := (Interp.real.toInt?_eq _ _).2 (by norm_num)
  apply undefinedResult Interp.real _ _ _ _
    (fun s => if s = "c" then 1 else if s = "m" then -2 else if s = "b" then 1 else if s = "n" then
      1 else if s = "F" then 2 else 0) 1
  · norm_num [rubi21r2, Cond.Holds, Defined, eval, i0, i1, im, im2, im4, real_lt]
  · filter_upwards with v
    norm_num [rubi21r2, Defined, eval, i0, i1, im, im2]
  · intro Φ
    norm_num [rubi21r2, Defined, eval, recEnv, i0, i1, im, im2]

theorem rubi21r2_counterexample_complex : ¬ rubi21r2.Holds .complex := by
  have i0 : Interp.complex.toInt? 0 = some 0 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.complex.toInt? 1 = some 1 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have im : Interp.complex.toInt? (-1) = some (-1) := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have im2 : Interp.complex.toInt? (-2) = some (-2) :=
    (Interp.complex.toInt?_eq _ _).2 (by norm_num)
  have im4 : Interp.complex.toInt? (-4) = some (-4) :=
    (Interp.complex.toInt?_eq _ _).2 (by norm_num)
  apply undefinedResult Interp.complex _ _ _ _
    (fun s => if s = "c" then 1 else if s = "m" then -2 else if s = "b" then 1 else if s = "n" then
      1 else if s = "F" then 2 else 0) 1
  · norm_num [rubi21r2, Cond.Holds, Defined, eval, i0, i1, im, im2, im4, complex_lt]
  · filter_upwards with v
    norm_num [rubi21r2, Defined, eval, i0, i1, im, im2]
  · intro Φ
    norm_num [rubi21r2, Defined, eval, recEnv, i0, i1, im, im2]

/-- 2.1 #5 at `d = 0` (with `c = 1`, `F = 2`, the others 0): `2 / d` is undefined. -/
theorem rubi21r5_counterexample_real : ¬ rubi21r5.Holds .real := by
  have i0 : Interp.real.toInt? 0 = some 0 := (Interp.real.toInt?_eq _ _).2 (by simp)
  have im : Interp.real.toInt? (-1) = some (-1) := (Interp.real.toInt?_eq _ _).2 (by simp)
  apply undefinedResultSubst Interp.real _ _ _ _ _
    (fun s => if s = "c" then 1 else if s = "F" then 2 else 0) 1
  · simp [rubi21r5]
  · filter_upwards with v
    norm_num [rubi21r5, Defined, eval, i0, im]
    simp only [Interp.real]
    exact ⟨⟨(intValue?_eq _ _).2 (by norm_num), zero_le_one⟩, by simp⟩
  · intro Φ
    norm_num [rubi21r5, Defined, eval, substEnv, im]

theorem rubi21r5_counterexample_complex : ¬ rubi21r5.Holds .complex := by
  have i0 : Interp.complex.toInt? 0 = some 0 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have im : Interp.complex.toInt? (-1) = some (-1) := (Interp.complex.toInt?_eq _ _).2 (by simp)
  apply undefinedResultSubst Interp.complex _ _ _ _ _
    (fun s => if s = "c" then 1 else if s = "F" then 2 else 0) 1
  · simp [rubi21r5]
  · filter_upwards with v
    norm_num [rubi21r5, Defined, eval, i0, im]
    simp only [Interp.complex]
    exact ⟨⟨(intValue?_eq _ _).2 (by norm_num), Or.inl (by simp [Complex.mem_slitPlane_iff])⟩,
      by simp [FnC.sqrt]⟩
  · intro Φ
    norm_num [rubi21r5, Defined, eval, substEnv, im]

/-- Release 2.1 #14: rewriting as the same integral. -/
private theorem r21c14_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" r21c14.conditions r21c14.body r21c14.result r21c14.integrals := by
  intro env _ t hF
  simp [r21c14, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p, env "v0" = v0, env "v1" = v1 at *
  tauto

theorem r21c14_holdsF_real : r21c14.HoldsF .real := r21c14_holdsF Interp.real PowerExt.real

theorem r21c14_holdsF_complex : r21c14.HoldsF .complex :=
  r21c14_holdsF Interp.complex PowerExt.complex

end OSR.Rubi.Section2_1
