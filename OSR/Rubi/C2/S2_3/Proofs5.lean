module

public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C2.S2_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Exponential
public import OSR.Toolkit.Statements
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S2_3

section
open OSR OSR.Calculus Filter Topology

/-- complex: counterexample at x=0 with F=2, c=1, n=1, other parameters 0. The source conditions hold and the integrand is defined near x=0. The result is undefined (Lean theorem OSR.SourceNestedPower.rubi23r1_counterexample_complex). -/
theorem listRule1_counterexample_complex : ¬ listRule1.Holds .complex := by
  show ¬ AntiderivHoldsUnder Interp.complex "x" listRule1.conditions listRule1.body listRule1.result
  change ¬ AntiderivHoldsUnder Interp.complex "x" [] Toolkit.body (Toolkit.sourceNestedPower_mul Toolkit.body (Toolkit.inv (Toolkit.sourceNestedPower_mul (Toolkit.sourceNestedPower_mul (Toolkit.sourceNestedPower_mul (Toolkit.sourceNestedPower_v "b") (Toolkit.sourceNestedPower_v "c")) (Toolkit.sourceNestedPower_v "n")) (.app1 .ln (Toolkit.sourceNestedPower_v "F")))))
  let env : String → ℂ := fun s => if s = "F" then 2 else if s = "c" ∨ s = "n" then 1 else 0
  refine not_antiderivHoldsUnder env 0 ?_ ?_ ?_
  · intro c hc
    simp at hc
  · filter_upwards with w
    have h0 : intValue? (0 : ℂ) = some 0 := (intValue?_eq _ _).2 (by norm_num)
    have h1 : intValue? (1 : ℂ) = some 1 := (intValue?_eq _ _).2 (by norm_num)
    simp [Defined, eval, Interp.complex,
      env, Function.update, h0, h1]
  · have h0 : intValue? (0 : ℂ) = some 0 := (intValue?_eq _ _).2 (by norm_num)
    have h1 : intValue? (1 : ℂ) = some 1 := (intValue?_eq _ _).2 (by norm_num)
    have hm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
    simp [Defined, eval, Interp.complex,
      env, Function.update, h0, h1, hm1]

end

section
open OSR OSR.Calculus Filter Topology

/-- At F=2, a=b=0, c=n=1 the integrand is defined but the result divides by zero. -/
theorem listRule1_counterexample_real : ¬ listRule1.Holds .real := by
  show ¬ AntiderivHoldsUnder Interp.real "x" listRule1.conditions listRule1.body listRule1.result
  let env : String → ℝ := fun s => if s = "F" then 2 else if s = "c" ∨ s = "n" then 1 else 0
  refine not_antiderivHoldsUnder env 0 ?_ ?_ ?_
  · intro c hc
    simp [listRule1] at hc
  · filter_upwards with w
    have h0 : intValue? (0 : ℝ) = some 0 := (intValue?_eq _ _).2 (by norm_num)
    have h1 : intValue? (1 : ℝ) = some 1 := (intValue?_eq _ _).2 (by norm_num)
    simp [listRule1, Toolkit.Statements.Helpers.body, Toolkit.Statements.Helpers.integrationExpPower_pow, Toolkit.Statements.Helpers.integrationExpPower_mul, Toolkit.Statements.Helpers.integrationExpPower_add, Toolkit.Statements.Helpers.integrationExpPower_v, Defined, eval, Interp.real,
      env, Function.update, h0, h1]
  · have h0 : intValue? (0 : ℝ) = some 0 := (intValue?_eq _ _).2 (by norm_num)
    have h1 : intValue? (1 : ℝ) = some 1 := (intValue?_eq _ _).2 (by norm_num)
    have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
    simp [listRule1, Toolkit.Statements.Helpers.body, Toolkit.Statements.Helpers.integrationExpPower_pow, Toolkit.Statements.Helpers.integrationExpPower_inv, Toolkit.Statements.Helpers.integrationExpPower_mul, Toolkit.Statements.Helpers.integrationExpPower_add, Toolkit.Statements.Helpers.integrationExpPower_v, Defined, eval, Interp.real,
      env, Function.update, h0, h1, hm1]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 2.3 #88: rewriting as the same integral. -/
theorem rubi23r88_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule110.conditions
      rule110.body rule110.result
      rule110.integrals := by
  intro env hcs t hF
  simp [rule110, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "F" = F, env "a" = a, env "b" = b, env
    "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule110_fractional_real : rule110.HoldsF .real :=
  rubi23r88_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule110_fractional_complex : rule110.HoldsF .complex :=
  rubi23r88_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 2.3 #89: rewriting as the same integral. -/
theorem rubi23r89_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule111.conditions
      rule111.body rule111.result
      rule111.integrals := by
  intro env hcs t hF
  simp [rule111, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "F" = F, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule111_fractional_real : rule111.HoldsF .real :=
  rubi23r89_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule111_fractional_complex : rule111.HoldsF .complex :=
  rubi23r89_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 2.3 #6: closed form. -/
theorem rubi23r6_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (al : PowerAlg I P) :
    AntiderivHoldsUnderF I P "x" listRule6.conditions
      listRule6.body listRule6.result := by
  intro env hcs t hF
  simp [listRule6, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, ⟨hlf1, he2⟩, hn1⟩ := hcs
  have hv1 : e = -(-(f * h * (n + 1))) := by linear_combination he1
  subst hv1
  clear he1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.ln (d * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬n + 1 = 0 := by grind
  refine ⟨by tauto, ?_⟩
  refine (((((hasDerivAt_id' t).const_mul _).fun_mul (chain (f := fun v => c * (a + b * v))
    (al.const_base F _ hlf1) ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.ln (d * v)) hd1.self_of_nhds
    (chain (f := fun v => d * v) (lc.ln _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)))).mul_const _).congr_deriv ?_
  have hp1 : P.pow (I.ln (d * t)) (n + 1) = P.pow (I.ln (d * t)) n * (I.ln (d * t)) ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hd1 hp1
  generalize P.pow (I.ln (d * t)) (n + 1) = W1 at *
  generalize P.pow F (c * (a + b * t)) = W2 at *
  generalize P.pow (I.ln (d * t)) n = W3 at *
  generalize I.ln (d * t) = ln1 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem listRule6_fractional_real : listRule6.HoldsF .real :=
  rubi23r6_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real PowerAlg.real

/-- 2.3 #7: closed form. -/
theorem rubi23r7_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (lc : LogCalc I) (al : PowerAlg I P) :
    AntiderivHoldsUnderF I P "x" listRule7.conditions
      listRule7.body listRule7.result := by
  intro env hcs t hF
  simp [listRule7, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨he1, ⟨hlf1, he2⟩, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := lc.ln_ne _ hbe.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.ln (d * x)) (n + 1) :=
    hbd.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬n + 1 = 0 := by grind
  refine ⟨by tauto, ?_⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => v) hd1.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_mul (chain (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.ln (d * v)) hd2.self_of_nhds
    (chain (f := fun v => d * v) (lc.ln _ hbc.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)))).mul_const _).congr_deriv ?_
  have hp1 : P.pow (I.ln (d * t)) (n + 1) = P.pow (I.ln (d * t)) n * (I.ln (d * t)) ^ 1 :=
    K.pow_shift hbd0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hd1 hd2 hp1 hp2
  generalize P.pow (I.ln (d * t)) (n + 1) = W1 at *
  generalize P.pow F (c * (a + b * t)) = W2 at *
  generalize P.pow (I.ln (d * t)) n = W3 at *
  generalize P.pow t (m + 1) = W4 at *
  generalize I.ln (d * t) = ln1 at *
  generalize P.pow t m = W5 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem listRule7_fractional_real : listRule7.HoldsF .real :=
  rubi23r7_holdsF Interp.real PowerExt.real PowerCalc.real LogCalc.real PowerAlg.real

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 2.3 #86 fails over `ℝ` at `C = 0` and `e = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule108_fractional_counterexample_real : ¬rule108.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    rule108 h (by simp [rule108, List.lookup])
    (fun s => if s = "C" then 0 else if s = "e" then 0 else 1)
    (by real_defined [rule108])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule108, h0, h0.ne', pow_pos h0 2])
  real_defined [rule108] at hΦ

/-- 2.3 #87 fails over `ℝ` at `d = 0` and `e = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule109_fractional_counterexample_real : ¬rule109.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    rule109 h (by simp [rule109, List.lookup])
    (fun s => if s = "d" then 0 else if s = "e" then 0 else 1)
    (by real_defined [rule109])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule109, h0, h0.ne', pow_pos h0 2])
  real_defined [rule109] at hΦ

end

end OSR.Rubi.S2_3
