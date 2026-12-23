module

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
public import OSR.Rubi.C1.S1_1_1_3.Proofs6
public import OSR.Rubi.C1.S1_1_1_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.BasePowers
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.RealRule
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.WeakerConditions
public import OSRTest.Calculus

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

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_1_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule62_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule62.conditions rule62.body rule62.result rule62.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule62, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, -, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : m = -n - (k1 : 𝕜) := by linear_combination hq1
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.int_pow (v := e + f * x) (e := (k1 : 𝕜)) (r := (e + f
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hz1 : f ^ (k1 - 1) = f ^ k1
      * f⁻¹ := zpow_shift (n := k1) H5 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp2 := L.int_pow (v := f) (e := (k1 : 𝕜) + -1 * 1) (r := f ^ k1 * f⁻¹) (k1 - 1) (H5)
      (by push_cast; ring) (hz1)
  have hp3 := L.int_pow (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H3)
      (by ring) (rfl)
  have hz2 : (c + d * x) ^ (1 - k1) = ((c + d * x) ^ k1)⁻¹ * (c + d
      * x) := zpow_shift (n := k1) (L.pow.ne_zero _ _ H7) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : (c + d * x) ^ (1 - k1) = ((c + d * x) ^ k1)⁻¹ * (c + d * x) := hz2
  have hp4 := L.shift (v := c + d * x) (e := (-n - (k1 : 𝕜)) + 1) (r := (P.pow (c + d * x) n)⁻¹
      * (((c + d * x) ^ k1)⁻¹ * (c + d * x))) (-1) (1 - k1) H7 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz3 : f ^ (1 - k1) = (f ^ k1)⁻¹
      * f := zpow_shift (n := k1) H5 (-1) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.int_pow (v := f) (e := -1 * (k1 : 𝕜) + 1) (r := (f ^ k1)⁻¹ * f) (1 - k1) (H5)
      (by push_cast; ring) (hz3)
  have hp6 := L.int_pow (v := c + d * x) (e := -1 * (k1 : 𝕜) + 1) (r := ((c + d * x) ^ k1)⁻¹
      * (c + d * x)) (1 - k1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  refine ⟨⟨⟨H6, hp4.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H7))) (mul_ne_zero (inv_ne_zero ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H7)))) ((L.pow.ne_zero _ _ H7)))⟩, ⟨⟨H6, hp1.1⟩, hp4.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H7))) (mul_ne_zero (inv_ne_zero ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H7)))) ((L.pow.ne_zero _ _ H7)))⟩, ⟨hp5.1, hp6.1⟩, ⟨hp3.1, hp1.1⟩, mul_ne_zero ((zpow_ne_zero k1 H3)) ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H8)))⟩, ⟨⟨hp2.1, hp3.1, (zpow_ne_zero k1 H3)⟩, hp2.1⟩, ?_⟩
  have hx1 : P.pow (c + d * x) n ≠ 0 := (L.pow_ne H7)
  have hx2 : (c + d * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H7))
  have hx3 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx4 : (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H8))
  have hx5 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H5)
  have hx6 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x) (-n - (k1 : 𝕜)) = X2 at *
  generalize (e + f * x) ^ k1 = X3 at *
  generalize f ^ k1 = X4 at *
  generalize d ^ k1 = X5 at *
  generalize (c + d * x) ^ k1 = X6 at *
  generalize eD1 : c + d * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rule62_fractional_real : rule62.HoldsF .real := rule62_linear Laws.real

theorem rule62_fractional_complex : rule62.HoldsF .complex := rule62_linear Laws.complex

theorem rule63_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule63.conditions rule63.body rule63.result rule63.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule63, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, -, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : m = -n - (k1 : 𝕜) - 1 := by linear_combination hq1
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.int_pow (v := e + f * x) (e := (k1 : 𝕜)) (r := (e + f
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hz1 : d ^ (-k1 - 1) = (d ^ k1)⁻¹
      * d⁻¹ := zpow_shift (n := k1) H3 (-1) (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp2 := L.int_pow (v := d) (e := (-n - (k1 : 𝕜) - 1) + n) (r := (d ^ k1)⁻¹
      * d⁻¹) (-k1 - 1) (H3)
      (by push_cast; ring) (hz1)
  have hp3 := L.int_pow (v := f) (e := (k1 : 𝕜)) (r := f ^ k1) k1 (H5)
      (by ring) (rfl)
  have hp4 := L.shift (v := a + b * x) (e := (-n - (k1 : 𝕜) - 1) + -1 * 1) (r := P.pow (a + b
      * x) (-n - (k1 : 𝕜) - 1) * (a + b * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz2 : (c + d * x) ^ (-k1 - 1) = ((c + d * x) ^ k1)⁻¹ * (c + d
      * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H7) (-1) (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (c + d * x) ^ (-k1 - 1) = ((c + d * x) ^ k1)⁻¹ * (c + d * x)⁻¹ := hz2
  have hp5 := L.shift (v := c + d * x) (e := -n - (k1 : 𝕜) - 1) (r := (P.pow (c + d * x) n)⁻¹
      * (((c + d * x) ^ k1)⁻¹ * (c + d * x)⁻¹)) (-1) (-k1 - 1) H7 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.int_pow (v := c + d * x) (e := -1 * (k1 : 𝕜) + -1 * 1) (r := ((c + d * x) ^ k1)⁻¹
      * (c + d * x)⁻¹) (-k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz2)
  have hp7 := L.int_pow (v := d) (e := -1 * (k1 : 𝕜) + -1 * 1) (r := (d ^ k1)⁻¹
      * d⁻¹) (-k1 - 1) (H3)
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  refine ⟨⟨⟨hp4.1, hp5.1,
      mul_ne_zero (inv_ne_zero ((L.pow_ne H7))) (mul_ne_zero (inv_ne_zero ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H7)))) (inv_ne_zero ((L.pow.ne_zero _ _ H7))))⟩, ⟨⟨hp4.1, hp1.1⟩, hp5.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H7))) (mul_ne_zero (inv_ne_zero ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H7)))) (inv_ne_zero ((L.pow.ne_zero _ _ H7))))⟩, hp6.1, ⟨hp7.1, hp3.1⟩, hp1.1, (zpow_ne_zero k1 (L.pow.ne_zero _ _ H8))⟩, ⟨hp2.1, hp3.1⟩, ?_⟩
  have hx1 : P.pow (c + d * x) n ≠ 0 := (L.pow_ne H7)
  have hx2 : (c + d * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H7))
  have hx3 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx4 : (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H8))
  have hx5 : a + b * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hx6 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x) (-n - (k1 : 𝕜) - 1) = X2 at *
  generalize (e + f * x) ^ k1 = X3 at *
  generalize d ^ k1 = X4 at *
  generalize f ^ k1 = X5 at *
  generalize (c + d * x) ^ k1 = X6 at *
  generalize eD1 : a + b * x = D1 at *
  generalize eD2 : c + d * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule63_fractional_real : rule63.HoldsF .real := rule63_linear Laws.real

theorem rule63_fractional_complex : rule63.HoldsF .complex := rule63_linear Laws.complex

/-- Rubi 4.17.3.0 1.1.1.3 #66, with c f - d e ≠ 0. -/
def rule66_nondegenerate : CRule where
  id := "integration.release4173_1_1_1_3_r66_nondegenerate"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:66"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e"))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.pow (.pow (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.pow (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e"))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (-1))))))]
  independent := ["a", "b", "m", "c", "d", "n", "e", "f"]
  conditions := [.int (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)),
    .gt (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e"))) (.int 0)]
  priority := 200169
  description := "Rubi 4.17.3.0 1.1.1.3 #66"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#66"

theorem rule66_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule66_nondegenerate.conditions rule66_nondegenerate.body rule66_nondegenerate.result rule66_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule66_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f at *
  obtain ⟨⟨k1, hi1⟩, Hg1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = -n + (k1 : 𝕜) - 1 := by linear_combination hi1
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hn1 : c * f - d * e ≠ 0 := fun h => H6 (by linear_combination h)
  have hp1 := L.int_pow (v := c * f + -1 * d * e) (e := -n + (k1 : 𝕜) - 1 + n + 1) (r := (c
      * f - d * e) ^ k1) k1 (H6)
      (by ring) (by
      rw [show c * f + -1 * d * e = (c * f - d * e) by ring, ])
  have hp2 := L.int_pow (v := f) (e := -n + (k1 : 𝕜) - 1 + n + 1) (r := f ^ k1) k1 (H5)
      (by ring) (rfl)
  have hb1 : (c + d * x) ^ k1 = (c + d * x) ^ k1 := rfl
  have hp3 := L.shift (v := c + d * x) (e := -n + (k1 : 𝕜) - 1 + 1) (r := (P.pow (c + d * x) n)⁻¹
      * (c + d * x) ^ k1) (-1) k1 H8 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := c + d * x) (e := -n + (k1 : 𝕜) - 1 + n + 1) (r := (c + d
      * x) ^ k1) k1 ((L.pow.ne_zero _ _ H8))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨H7, hp3.1, mul_ne_zero (mul_ne_zero (inv_ne_zero ((L.pow_ne H8))) ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H8)))) (H9)⟩, ⟨H7, hp3.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H8))) ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H8)))⟩, ⟨⟨hp2.1, hp4.1⟩, hp1.1⟩, H9⟩, ⟨⟨hp1.1, hp2.1, (zpow_ne_zero k1 H5)⟩, hp2.1, (zpow_ne_zero k1 H5)⟩, ?_⟩
  have hx1 : P.pow (c + d * x) n ≠ 0 := (L.pow_ne H8)
  have hx2 : (c + d * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H8))
  have hx3 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H5)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x) (-n + (k1 : 𝕜) - 1) = X2 at *
  generalize (c * f - d * e) ^ k1 = X3 at *
  generalize f ^ k1 = X4 at *
  generalize (c + d * x) ^ k1 = X5 at *
  generalize eD1 : e + f * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rule66_nondegenerate_fractional_real : rule66_nondegenerate.HoldsF .real := rule66_nondegenerate_linear Laws.real

theorem rule66_nondegenerate_fractional_complex : rule66_nondegenerate.HoldsF .complex := rule66_nondegenerate_linear Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule67` where the denominators of the result are not zero. -/
def rule67_nondegenerate : CRule := {rule67 with
  id := rule67.id ++ "_nondegenerate"
  conditions := rule67.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "a") (.var "d"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0), .ne (.app2 .add
      (.app2 .mul (.var "a") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b"))
      (.var "e"))) (.int 0)]}

theorem rule67_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule67_nondegenerate.conditions rule67_nondegenerate.body
        rule67_nondegenerate.result rule67_nondegenerate.integrals := by
  refine L.reduction (derivative% rule67_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule67_nondegenerate, rule67, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨H1, ⟨k1, hi1⟩, Ho1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : m = -n - p + (k1 : 𝕜) - 2 := by linear_combination hi1
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := -n - p + (k1 : 𝕜) - 2 + 1) (r := P.pow (a + b
      * x) (-n - p + (k1 : 𝕜) - 2) * (a + b * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e + f * x) (e := p + 1) (r := P.pow (e + f * x) p * (e + f
      * x)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x) (e := -n - p + (k1 : 𝕜) - 2 + 1 + -1) (r := P.pow (a + b
      * x) (-n - p + (k1 : 𝕜) - 2)) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := e + f * x) (e := p + 1 + -1) (r := P.pow (e + f * x) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : a * d - b * c ≠ 0 := fun h => H8 (by linear_combination h)
  have hn2 : a * f - b * e ≠ 0 := fun h => H9 (by linear_combination h)
  have hn3 : n + p - (k1 : 𝕜) + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination -1 * h)
  have hn4 : (-n - p + (k1 : 𝕜) - 2 + 1) * (b * c + -1 * a * d) * (b * e + -1 * a * f) ≠ 0 := by
    rw [show (-n - p + (k1 : 𝕜) - 2 + 1) * (b * c + -1 * a * d) * (b * e + -1 * a * f) = (-1)
        * (a * d - b * c) * (a * f - b * e) * (n + p - (k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (hn3)
  refine ⟨⟨⟨hp1.1, H11⟩, H12⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn4⟩, hn4⟩, ?_⟩
  have hn5 : -n - p + (k1 : 𝕜) - 2 + 1 ≠ 0 := fun h => hn3 (by linear_combination -h)
  have hn6 : b * c + -1 * a * d ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hn7 : b * e + -1 * a * f ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (e + f * x) p = X2 at *
  generalize P.pow (a + b * x) (-n - p + (k1 : 𝕜) - 2) = X3 at *
  generalize eD1 : -n - p + (k1 : 𝕜) - 2 + 1 = D1 at *
  generalize eD2 : b * c + -1 * a * d = D2 at *
  generalize eD3 : b * e + -1 * a * f = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule67_nondegenerate_fractional_real : rule67_nondegenerate.HoldsF .real :=
    rule67_nondegenerate_reduction Laws.real

theorem rule67_nondegenerate_fractional_complex : rule67_nondegenerate.HoldsF .complex :=
    rule67_nondegenerate_reduction Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule58_reduction [CharZero 𝕜] (L : Laws I P) (S : ScaleLaws I P) (U : Unscale I P)
    (Q : OppositeProd I P) :
    AntiderivRecHoldsF I P "x" rule58.conditions rule58.body rule58.result rule58.integrals := by
  refine L.reduction (derivative% rule58) rfl (by decide) fun env hc x hF => ?_
  simp only [rule58, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceLT, zpow_ofNat, Int.cast_zero,
      IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "f" = f, env "p" = p at *
  obtain ⟨hq1, rfl, hb1, hb2, -⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hm1 : PowerIs P (a * c + b * d * x ^ 2) n (P.pow (a + b * x) n * P.pow (c + d * x) n) :=
      Q.linear L S U hq1 hb1 hb2 H7 H8
  have hp1 := L.shift (v := a * c + b * d * x ^ 2) (e := n) (r := P.pow (a + b * x) n * P.pow
      (c + d * x) n) 1 0 hm1.1 rfl
      (by push_cast; ring) (by rw [hm1.2] <;> simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, and_true]
  exact ⟨hp1.1, H9⟩

theorem rule58_fractional_real : rule58.HoldsF .real := rule58_reduction Laws.real .real .real .real

theorem rule58_fractional_complex : rule58.HoldsF .complex :=
    rule58_reduction Laws.complex .complex .complex .complex

end

end OSR.Rubi.S1_1_1_3
