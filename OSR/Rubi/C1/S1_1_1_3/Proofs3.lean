module

public import OSR.Toolkit.WeakerConditions
public import OSR.Rubi.C1.S1_1_1_3.Proofs6
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1_1_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSRTest.Calculus
public import OSR.Toolkit.RealRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_1_3

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | exact Or.inl ⟨real_root_ne (by nlinarith), real_root_ne (by nlinarith)⟩
              | exact Or.inl (real_pow_ne _ (by nlinarith))
              | positivity))

/-- 1.1.1.3 #56 fails over `ℝ` at `m = -3`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule56_fractional_counterexample_real : ¬rule56.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined rule56 h
    (by simp [rule56, List.lookup])
    (fun s => if s = "m" then -3 else 1)
    (by real_defined [rule56, Toolkit.real_toInt_halves_ne, Toolkit.halves_are_rational, Toolkit.real_toInt_fractions_ne, Toolkit.real_inverse_hyperbolic_defined, Toolkit.real_hyperbolic_values])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule56, h0, h0.ne', pow_pos h0 2, Toolkit.real_toInt_halves_ne, Toolkit.halves_are_rational, Toolkit.real_toInt_fractions_ne,
        Toolkit.real_inverse_hyperbolic_defined, Toolkit.real_hyperbolic_values])
  real_defined [rule56, substAtF, List.lookup, Toolkit.real_root_one_and_four, Toolkit.real_toInt_halves_ne, Toolkit.halves_are_rational,
    Toolkit.real_toInt_fractions_ne, Toolkit.real_inverse_hyperbolic_defined, Toolkit.real_hyperbolic_values] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.3 #60: rewriting as the same integral. -/
theorem r1113c60_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule60.conditions
      rule60.body rule60.result
      rule60.integrals := by
  intro env hcs t hF
  simp [rule60, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule60_fractional_real : rule60.HoldsF .real :=
  r1113c60_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule60_fractional_complex : rule60.HoldsF .complex :=
  r1113c60_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus

/-- `r1113c61` with the condition `f ≠ 0`. -/
def rule61_nondegenerate : CRule :=
  { rule61 with
    id := rule61.id ++ "_nondegenerate"
    conditions := [.int (.app2 .add (.var "m") (.var "n")),
    .gt (.app2 .add (.var "m") (.var "n")) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))))) (.int 0)] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.1.3 #61: splitting into two integrals. -/
theorem r1113c61Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule61_nondegenerate.conditions
      rule61_nondegenerate.body
        rule61_nondegenerate.result
      rule61_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule61_nondegenerate, rule61, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hi1, ho1, he1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_of_closed_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hg1 : ¬f ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + (-1)) = P.pow (a + b * t) m / (a + b * t) ^ 1 := by
    rw [K.pow_shift hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (c + d * t) (n + (-1)) = P.pow (c + d * t) n / (c + d * t) ^ 1 := by
    rw [K.pow_shift hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * t) (m + (-1)) = W1 at *
  generalize P.pow (c + d * t) (n + (-1)) = W2 at *
  generalize P.pow (a + b * t) m = W3 at *
  generalize P.pow (c + d * t) n = W4 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : (e + f * t) ^ 2 = z3 at *
  field_simp
  subst hz1 hz2 hz3
  grind

theorem rule61_nondegenerate_fractional_real : rule61_nondegenerate.HoldsF .real :=
  r1113c61Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule61_nondegenerate_fractional_complex : rule61_nondegenerate.HoldsF .complex
  :=
  r1113c61Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

/-! Substitutions with a factor that is constant over ℝ -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule69_fractional_real : CRule.HoldsF rule69 .real :=
  antiderivSubstHoldsF_const (by decide) fun env H₀ => by
    have hb : env "b" ≠ 0 := value_ne_zero (e := .var "b") (H₀ _ (List.mem_of_getElem? (i := 2)
      rfl))
    have hd : env "d" ≠ 0 := value_ne_zero (e := .var "d") (H₀ _ (List.mem_of_getElem? (i := 4)
      rfl))
    have hf : env "f" ≠ 0 := value_ne_zero (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 6)
      rfl))
    have hp : env "p" = env "n" := by simpa [CondF, evalF, DefinedF] using (H₀ _
      (List.mem_of_getElem? (i := 0) rfl))
    have hq : env "b" * env "d" * env "e" + env "b" * env "c" * env "f" + -2 * env "a" * env "d" *
      env "f" = 0 := by
      simpa [CondF, evalF, DefinedF] using (H₀ _ (List.mem_of_getElem? (i := 1) rfl))
    refine ⟨(env "b")⁻¹, fun v => env "a" + env "b" * v, fun v hF => ?_⟩
    dsimp only [rule69] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_nat, RealRule.def_quarter, RealRule.def_root,
      RealRule.def_funs, RealRule.def_pow, evalF, RealRule.casts, RealRule.pow_eq, RealRule.evals,
      Function.update_self, Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true] at hF ⊢
    rw [hp] at hF
    obtain ⟨⟨k₁, k₂⟩, k₃⟩ := hF
    obtain ⟨k₄, e⟩ := RealRule.mul_rpow k₂ k₃
    have e₁ : env "c" * env "e" + (env "d" * env "e" + env "c" * env "f") * v + env "d" * env "f" *
      v ^ 2 =
        (env "c" + env "d" * v) * (env "e" + env "f" * v) := by ring
    have ha : env "a" = env "b" * (env "d" * env "e" + env "c" * env "f") / (2 * env "d" * env "f")
      := by
      field_simp
      linarith
    have e₂ : env "c" * env "e" + -1 * (env "d" * env "e" + env "c" * env "f") ^ 2 * (4 * env "d" *
      env "f")⁻¹ +
        env "d" * env "f" * (env "a" + env "b" * v) ^ 2 * (env "b" ^ 2)⁻¹ = (env "c" + env "d" * v)
          * (env "e" + env "f" * v) := by
      rw [ha]
      field_simp
      ring
    rw [e₂]
    have q := PowerAlg.real.ne_zero _ _ k₂
    have r := PowerAlg.real.ne_zero _ _ k₃
    simp only [RealRule.pow_eq] at q r
    refine ⟨fun E hE hx => ?_, ⟨k₁, ⟨by simp [hd, hf], pow_ne_zero 2 hb⟩, k₄⟩, env "b",
      by simpa using ((hasStrictDerivAt_id v).const_mul (env "b")).const_add (env "a"), hb, ?_⟩
    · rw [hx, hE "b" (by decide) (by decide), hE "c" (by decide) (by decide), hE "d" (by decide) (by
      decide), hE "e" (by decide) (by decide), hE "f" (by decide) (by decide), hE "p" (by decide)
      (by decide), hE "n" (by decide) (by decide), hp, e₁, e]
      exact ⟨⟨⟨k₂, k₃⟩, k₄, mul_ne_zero hb (mul_ne_zero q r)⟩, by
        generalize (env "c" + env "d" * v) ^ env "n" = Q at q ⊢
        generalize (env "e" + env "f" * v) ^ env "n" = R at r ⊢
        field_simp⟩
    · rw [hp, e]
      generalize (env "c" + env "d" * v) ^ env "n" = Q
      generalize (env "e" + env "f" * v) ^ env "n" = R
      field_simp

end

end OSR.Rubi.S1_1_1_3

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_1_1_3.rule58_complex : OSR.Rubi.S1_1_1_3.rule58.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_1_1_3.listRule50) rfl []
    (by simp [OSR.Rubi.S1_1_1_3.rule58, OSR.Rubi.S1_1_1_3.listRule50]) (by simp)
    OSR.Rubi.S1_1_1_3.listRule50_complex

theorem OSR.Rubi.S1_1_1_3.rule58_real : OSR.Rubi.S1_1_1_3.rule58.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_1_3.listRule50) rfl []
    (by simp [OSR.Rubi.S1_1_1_3.rule58, OSR.Rubi.S1_1_1_3.listRule50]) (by simp)
    OSR.Rubi.S1_1_1_3.listRule50_real

theorem OSR.Rubi.S1_1_1_3.rule61_fractional_complex : OSR.Rubi.S1_1_1_3.rule61.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_1_3.rule61_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_1_3.rule61, OSR.Rubi.S1_1_1_3.rule61_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_1_3.rule61_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_1_3.rule61_fractional_real : OSR.Rubi.S1_1_1_3.rule61.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_1_3.rule61_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_1_3.rule61, OSR.Rubi.S1_1_1_3.rule61_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_1_3.rule61_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_1_3.rule70_fractional_real : OSR.Rubi.S1_1_1_3.rule70.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_1_3.listRule60) rfl []
    (by simp [OSR.Rubi.S1_1_1_3.rule70, OSR.Rubi.S1_1_1_3.listRule60]) (by simp)
    OSR.Rubi.S1_1_1_3.listRule60_fractional_real

theorem OSR.Rubi.S1_1_1_3.listRule53_fractional_complex : OSR.Rubi.S1_1_1_3.listRule53.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_1_3.rule61_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_1_3.listRule53, OSR.Rubi.S1_1_1_3.rule61_nondegenerate, OSR.Rubi.S1_1_1_3.rule61]) (by simp)
    OSR.Rubi.S1_1_1_3.rule61_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_1_3.listRule53_fractional_real : OSR.Rubi.S1_1_1_3.listRule53.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_1_3.rule61_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_1_3.listRule53, OSR.Rubi.S1_1_1_3.rule61_nondegenerate, OSR.Rubi.S1_1_1_3.rule61]) (by simp)
    OSR.Rubi.S1_1_1_3.rule61_nondegenerate_fractional_real
