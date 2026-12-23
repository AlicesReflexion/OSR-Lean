module

public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.WeakerConditions
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_2.Lemmas
public import OSR.Rubi.C1.S1_2_2_3.Lemmas
public import OSR.Rubi.C1.S1_2_2_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.TrinomialProducts
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_2_3

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule42_real : rule42.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule42.conditions rule42.body rule42.result rule42.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have i4 : intValue? (4 : ℝ) = some 4 := (intValue?_eq _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule42, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rule42, Defined, eval, Interp.real, i2, i4, im1] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun w => by simp [rule42, Defined, eval, recEnv]
  · simp only [rule42, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rule42, eval, recEnv, Interp.real, i2, i4, im1] at hΦ1 hΦ2 ⊢
    refine ((hΦ1.const_mul (env "d")).add (hΦ2.const_mul (env "e"))).congr_deriv ?_
    ring

end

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
              | positivity))

/-- 1.2.2.3 #69 fails over `ℝ` at `q = 1 / 2`, with `1` for every other parameter: the integrand
is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule26_fractional_counterexample_real : ¬rule26.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule26 h (by simp [rule26, List.lookup])
    (fun s => if s = "q" then 1 / 2 else 1)
    (by real_defined [rule26, Toolkit.real_toInt_halves_ne, Toolkit.halves_are_rational])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule26, h0, h0.ne', pow_pos h0 2, Toolkit.real_toInt_halves_ne, Toolkit.halves_are_rational])
  real_defined [rule26, Toolkit.real_toInt_halves_ne, Toolkit.halves_are_rational] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 1.2.2.3 #22, recurrence for `(d + e x²) (a + c x⁴)^p` with `p > 0` a half-integer. -/
theorem rule29_fractional_real : rule29.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule29.conditions
    rule29.body rule29.result
      rule29.integrals
  intro env hcs t hF
  simp [rule29, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two, Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_rpow_four] at *
  obtain ⟨-, hp, -, hni, -⟩ := hcs
  have hp : 0 < p := hp
  have hQ : ∀ᶠ v in 𝓝 t, 0 < a + c * v ^ 4 :=
    hF.mono fun v h => h.resolve_right fun ⟨_, k, hk⟩ => hni k ((Interp.real.toInt?_eq _ _).2 hk)
  have hQ0 := hQ.self_of_nhds
  have k1 : 4 * p + 1 ≠ 0 := ne_of_gt (by linarith)
  have k3 : 4 * p + 3 ≠ 0 := ne_of_gt (by linarith)
  refine ⟨hQ.mono fun v h => Or.inl h,
    fun Φ i1 => ⟨⟨hQ.mono fun v h => Or.inl h, Or.inl ⟨k1, k3⟩⟩, ?_⟩⟩
  have dP := (hasDerivAt_id' t).mul (((hasDerivAt_pow 2 t).const_mul (e * (4 * p + 1))).const_add
    (d * (4 * p + 3)))
  have dQ := ((hasDerivAt_pow 4 t).const_mul c).const_add a
  have dQp := dQ.rpow_const (p := p) (Or.inl hQ0.ne')
  have main := ((dP.mul dQp).mul_const ((4 * p + 1) * (4 * p + 3))⁻¹).add
    (i1.const_mul (2 * p * ((4 * p + 1) * (4 * p + 3))⁻¹))
  refine main.congr_deriv ?_
  have e1 : (a + c * t ^ 4) ^ p = (a + c * t ^ 4) ^ (p - 1) * (a + c * t ^ 4) := by
    rw [Real.rpow_sub_one hQ0.ne']
    field_simp
  simp only [Pi.mul_apply]
  rw [show p + -1 = p - 1 by ring, e1]
  generalize (a + c * t ^ 4) ^ (p - 1) = V
  field_simp
  push_cast
  ring

end

section
open OSR OSR.Calculus

/-- `rubi1223r23` with the condition `a ≠ 0`. -/
def rule30_nondegenerate : CRule :=
  { rule30 with
    id := rule30.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .int (.app2 .mul (.int 2) (.var "p"))] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.3 #23: raising `p` by 1. -/
theorem rubi1223r23Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule30_nondegenerate.conditions
      rule30_nondegenerate.body
        rule30_nondegenerate.result
      rule30_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule30_nondegenerate, rule30, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  have hba := hF
  obtain ⟨hn1, hn2, hl1, hi1, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).fun_mul (((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).fun_neg).const_add _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2 + c * v ^ 4)
    hd1.self_of_nhds (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hd1 h1 hp1
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize hz1 : a + b * t ^ 2 + c * t ^ 4 = z1 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  generalize hw3 : p + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1
  grind

theorem rule30_nondegenerate_fractional_real : rule30_nondegenerate.HoldsF .real
  :=
  rubi1223r23Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule30_nondegenerate_fractional_complex : rule30_nondegenerate.HoldsF
  .complex :=
  rubi1223r23Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi1223r24` with the condition `a ≠ 0`. -/
def rule31_nondegenerate : CRule :=
  { rule31 with
    id := rule31.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .int (.app2 .mul (.int 2) (.var "p"))] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.3 #24: raising `p` by 1. -/
theorem rubi1223r24Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule31_nondegenerate.conditions
      rule31_nondegenerate.body
        rule31_nondegenerate.result
      rule31_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule31_nondegenerate, rule31, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  have hba := hF
  obtain ⟨hn1, hl1, hi1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 4) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).fun_mul ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + c * v ^ 4) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 4).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 4) (p + 1) = P.pow (a + c * t ^ 4) p * (a + c * t ^ 4) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hd1 h1 hp1
  generalize P.pow (a + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + c * t ^ 4) p = W2 at *
  generalize hz1 : a + c * t ^ 4 = z1 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rule31_nondegenerate_fractional_real : rule31_nondegenerate.HoldsF .real
  :=
  rubi1223r24Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule31_nondegenerate_fractional_complex : rule31_nondegenerate.HoldsF
  .complex :=
  rubi1223r24Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi1223r21` with the conditions `c ≠ 0`, `4 p + 1 ≠ 0` and `4 p + 3 ≠ 0`. -/
def rule28_nondegenerate : CRule :=
  { rule28 with
    id := rule28.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.var "p") (.int 0),
    .rat (.var "p"),
    .nint (.var "p"),
    .int (.app2 .mul (.int 2) (.var "p"))] ++ [.ne (.var "c") (.int 0), .ne
      (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.int 1)) (.int 0), .ne (.app2 .add (.app2 .mul
      (.int 4) (.var "p")) (.int 3)) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.3 #21: lowering `p` by 1. -/
theorem rubi1223r21Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule28_nondegenerate.conditions
      rule28_nondegenerate.body
        rule28_nondegenerate.result
      rule28_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule28_nondegenerate, rule28, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  have hba := hF
  obtain ⟨hn1, hn2, ho1, -, -, hi1, hn3, hn4, hn5⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).fun_mul ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2 + c * v ^ 4) hba.self_of_nhds
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = P.pow (a + b * t ^ 2 + c * t ^ 4) p /
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 := by
    rw [K.pow_shift hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hd1 h1 hp1
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize hz1 : a + b * t ^ 2 + c * t ^ 4 = z1 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  generalize hw3 : 4 * p + 1 = w3 at *
  generalize hw4 : 4 * p + 3 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz1
  grind

theorem rule28_nondegenerate_fractional_real : rule28_nondegenerate.HoldsF .real
  :=
  rubi1223r21Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule28_nondegenerate_fractional_complex : rule28_nondegenerate.HoldsF
  .complex :=
  rubi1223r21Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 1.2.2.3 #71: the square root of the quartic is a product of two square roots. -/
theorem rule32_fractional_real : rule32.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule32.conditions
    rule32.body rule32.result
      rule32.integrals
  intro env hcs t hF
  simp [rule32, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_four, Toolkit.real_powDefined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hd, hc⟩ := hcs
  have hp : ∀ᶠ x in 𝓝 t, 0 < a + b * x ^ 2 + c * x ^ 4 :=
    h2.mono fun x h => Toolkit.pos_of_sqrt_ne_zero (Toolkit.base_ne_zero_of_neg_one_power id h)
  have hs := hp.mono fun x h => Toolkit.quartic_factor_signs hc hd h
  have hr : (0 : ℝ) ≤ b ^ 2 + -(4 * a * c) := hd.le
  have hc' : 0 < √(-c) := Real.sqrt_pos.2 (by linarith)
  refine ⟨⟨⟨⟨hr, hs.mono fun x h => h.1.le⟩, hr, hs.mono fun x h => h.2.1.le⟩, ?_⟩,
    fun Φ i => ⟨by linarith, ?_⟩⟩
  · filter_upwards [hs] with x h
    exact Or.inl ⟨(Real.sqrt_pos.2 h.1).ne', (Real.sqrt_pos.2 h.2.1).ne'⟩
  refine (i.const_mul _).congr_deriv ?_
  have he := hs.self_of_nhds.2.2
  have s0 := (Real.sqrt_pos.2 hp.self_of_nhds).ne'
  rw [he]
  field_simp

/-- 1.2.2.3 #72: the square root of the quartic is a product of two square roots. -/
theorem rule33_fractional_real : rule33.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule33.conditions
    rule33.body rule33.result
      rule33.integrals
  intro env hcs t hF
  simp [rule33, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_four, Toolkit.real_powDefined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨ha, hc⟩ := hcs
  have hp : ∀ᶠ x in 𝓝 t, 0 < a + c * x ^ 4 :=
    h2.mono fun x h => Toolkit.pos_of_sqrt_ne_zero (Toolkit.base_ne_zero_of_neg_one_power id h)
  have hs := hp.mono fun x h => split_r hc ha h
  have hr : (0 : ℝ) ≤ -(a * c) := by nlinarith
  have hc' : 0 < √(-c) := Real.sqrt_pos.2 (by linarith)
  refine ⟨⟨⟨⟨hr, hs.mono fun x h => h.1.le⟩, hr, hs.mono fun x h => h.2.1.le⟩, ?_⟩,
    fun Φ i => ⟨by linarith, ?_⟩⟩
  · filter_upwards [hs] with x h
    exact Or.inl ⟨(Real.sqrt_pos.2 h.1).ne', (Real.sqrt_pos.2 h.2.1).ne'⟩
  refine (i.const_mul _).congr_deriv ?_
  have he := hs.self_of_nhds.2.2
  have s0 := (Real.sqrt_pos.2 hp.self_of_nhds).ne'
  rw [he]
  field_simp

/-- 1.2.2.3 #74: the integrand is a combination of the two integrands. -/
theorem rule35_fractional_real : rule35.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule35.conditions
    rule35.body rule35.result
      rule35.integrals
  intro env hcs t hF
  simp [rule35, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_four, Toolkit.real_powDefined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨-, ⟨ha, hl⟩, -⟩ := hcs
  have a0 : a ≠ 0 := Toolkit.base_ne_zero_of_neg_one_power id ha
  have q0 : √(c * a⁻¹) ≠ 0 := (Real.sqrt_pos.2 hl).ne'
  refine ⟨⟨⟨h1, h2⟩, ⟨Or.inl a0, hl.le⟩, h1, h2⟩, fun Φ i1 i2 =>
    ⟨⟨⟨Or.inl a0, hl.le⟩, Or.inl q0⟩, ?_⟩⟩
  have s0 : √(a + b * t ^ 2 + c * t ^ 4) ≠ 0 := Toolkit.base_ne_zero_of_neg_one_power id h2.self_of_nhds
  refine ((i1.const_mul _).fun_add ((i2.const_mul _).fun_neg)).congr_deriv ?_
  generalize √(a + b * t ^ 2 + c * t ^ 4) = S at *
  generalize √(c * a⁻¹) = q at *
  field_simp
  ring

theorem rule49_linear {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule49.conditions rule49.body rule49.result rule49.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule49, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨ha, h1⟩, hr⟩ := hc
  obtain ⟨hW, hW0⟩ := hF
  refine ⟨⟨⟨hW, hW0⟩, ⟨ha, h1⟩, hW, hW0⟩,
    ⟨⟨⟨ha, h1⟩, ⟨ha, h1⟩, hr⟩, ⟨ha, h1⟩, hr⟩, ?_⟩
  generalize I.root (c * a⁻¹) 2 = r at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = W at *
  field_simp
  ring

theorem rule49_fractional_real : rule49.HoldsF .real := rule49_linear Laws.real

theorem rule49_fractional_complex : rule49.HoldsF .complex := rule49_linear Laws.complex

theorem rule50_linear {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule50.conditions rule50.body rule50.result rule50.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule50, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨⟨ha, h1⟩, hr⟩ := hc
  obtain ⟨hW, hW0⟩ := hF
  refine ⟨⟨⟨hW, hW0⟩, ⟨ha, h1⟩, hW, hW0⟩,
    ⟨⟨⟨ha, h1⟩, ⟨ha, h1⟩, hr⟩, ⟨ha, h1⟩, hr⟩, ?_⟩
  generalize I.root (c * a⁻¹) 2 = r at *
  generalize I.root (a + c * x ^ 4) 2 = W at *
  field_simp
  ring

theorem rule50_fractional_real : rule50.HoldsF .real := rule50_linear Laws.real

theorem rule50_fractional_complex : rule50.HoldsF .complex := rule50_linear Laws.complex

/-- 1.2.2.3 #78: the integrand is a combination of the two integrands. -/
theorem rule39_fractional_real : rule39.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule39.conditions
    rule39.body rule39.result
      rule39.integrals
  intro env hcs t hF
  simp [rule39, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_four, Toolkit.real_powDefined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hd, -, hc, -⟩ := hcs
  have c0 := hc.ne'
  refine ⟨⟨⟨h1, h2⟩, hd.le, h1, h2⟩, fun Φ i1 i2 => ⟨⟨hd.le, Or.inl c0⟩, ?_⟩⟩
  have s0 : √(a + b * t ^ 2 + c * t ^ 4) ≠ 0 := Toolkit.base_ne_zero_of_neg_one_power id h2.self_of_nhds
  refine ((i1.const_mul _).fun_add ((i2.const_mul _))).congr_deriv ?_
  generalize √(a + b * t ^ 2 + c * t ^ 4) = S at *
  generalize √(b ^ 2 + -(4 * a * c)) = q at *
  field_simp
  ring

/-- 1.2.2.3 #79: the integrand is a combination of the two integrands. -/
theorem rule40_fractional_real : rule40.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule40.conditions
    rule40.body rule40.result
      rule40.integrals
  intro env hcs t hF
  simp [rule40, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_four, Toolkit.real_powDefined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨-, hc, hd, -⟩ := hcs
  have c0 := hc.ne'
  refine ⟨⟨⟨h1, h2⟩, hd, h1, h2⟩, fun Φ i1 i2 => ⟨⟨hd, Or.inl c0⟩, ?_⟩⟩
  have s0 : √(a + c * t ^ 4) ≠ 0 := Toolkit.base_ne_zero_of_neg_one_power id h2.self_of_nhds
  refine ((i1.const_mul _).fun_add ((i2.const_mul _).fun_neg)).congr_deriv ?_
  generalize √(a + c * t ^ 4) = S at *
  generalize √(-(a * c)) = q at *
  field_simp
  ring

/-- 1.2.2.3 #80: linearity of the integral. -/
theorem rule41_fractional_real : rule41.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule41.conditions
    rule41.body rule41.result
      rule41.integrals
  intro env hcs t hF
  simp [rule41, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_four, Toolkit.real_powDefined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨h1, h2⟩ := hF
  refine ⟨⟨h1, h2⟩, fun Φ i1 i2 => ?_⟩
  refine ((i1.const_mul _).fun_add ((i2.const_mul _))).congr_deriv ?_
  ring

end

end OSR.Rubi.S1_2_2_3

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_2_2_3.rule28_fractional_complex : OSR.Rubi.S1_2_2_3.rule28.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_3.rule28_nondegenerate) rfl [(.ne (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.int 1)) (.int 0)), (.ne (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.int 3)) (.int 0))]
    (by simp [OSR.Rubi.S1_2_2_3.rule28, OSR.Rubi.S1_2_2_3.rule28_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_2_3.rule28])
      have h1 := h (.rat (.var "p")) (by simp [OSR.Rubi.S1_2_2_3.rule28])
      have h2 := h (.nint (.var "p")) (by simp [OSR.Rubi.S1_2_2_3.rule28])
      have h3 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [OSR.Rubi.S1_2_2_3.rule28])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_2_3.rule28_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_2_3.rule28_fractional_real : OSR.Rubi.S1_2_2_3.rule28.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_3.rule28_nondegenerate) rfl [(.ne (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.int 1)) (.int 0)), (.ne (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.int 3)) (.int 0))]
    (by simp [OSR.Rubi.S1_2_2_3.rule28, OSR.Rubi.S1_2_2_3.rule28_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_2_3.rule28])
      have h1 := h (.rat (.var "p")) (by simp [OSR.Rubi.S1_2_2_3.rule28])
      have h2 := h (.nint (.var "p")) (by simp [OSR.Rubi.S1_2_2_3.rule28])
      have h3 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [OSR.Rubi.S1_2_2_3.rule28])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_2_3.rule28_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_2_3.rule30_fractional_complex : OSR.Rubi.S1_2_2_3.rule30.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_3.rule30_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_3.rule30, OSR.Rubi.S1_2_2_3.rule30_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_3.rule30_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_2_3.rule30_fractional_real : OSR.Rubi.S1_2_2_3.rule30.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_3.rule30_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_3.rule30, OSR.Rubi.S1_2_2_3.rule30_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_3.rule30_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_2_3.rule31_fractional_complex : OSR.Rubi.S1_2_2_3.rule31.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_3.rule31_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_3.rule31, OSR.Rubi.S1_2_2_3.rule31_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_3.rule31_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_2_3.rule31_fractional_real : OSR.Rubi.S1_2_2_3.rule31.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_3.rule31_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_2_3.rule31, OSR.Rubi.S1_2_2_3.rule31_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_2_3.rule31_nondegenerate_fractional_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_2_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule44_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule44.conditions rule44.body rule44.result rule44.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule44, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨Hg1, -, ⟨H1, H2⟩, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  refine ⟨⟨⟨H8, H9⟩, (L.root_of_pos _ Hg1).1, H8, H9⟩, ⟨⟨(L.root_of_pos _ Hg1).1,
      mul_ne_zero (by norm_num) (H7)⟩, mul_ne_zero (by norm_num) (H7)⟩, ?_⟩
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X1 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X2 at *
  field_simp
  ring

theorem rule44_fractional_real : rule44.HoldsF .real := rule44_linear Laws.real

theorem rule44_fractional_complex : rule44.HoldsF .complex := rule44_linear Laws.complex

theorem rule46_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule46.conditions rule46.body rule46.result rule46.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule46, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨Hg1, -, ⟨H1, H2⟩, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  refine ⟨⟨⟨H8, H9⟩, (L.root_of_pos _ Hg1).1, H8, H9⟩, ⟨⟨(L.root_of_pos _ Hg1).1,
      mul_ne_zero (by norm_num) (H7)⟩, mul_ne_zero (by norm_num) (H7)⟩, ?_⟩
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X1 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X2 at *
  field_simp
  ring

theorem rule46_fractional_real : rule46.HoldsF .real := rule46_linear Laws.real

theorem rule46_fractional_complex : rule46.HoldsF .complex := rule46_linear Laws.complex

/-- RUBI 1.2.2.3 #70, with -a c ≥ 0. -/
def rule27_nondegenerate : CRule where
  id := "integration.rubi_1_2_2_3_r70_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:70"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["d", "e", "q", "a", "c"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .nint (.var "q"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 0)]
  priority := 202308
  description := "RUBI 1.2.2.3 #70"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:70" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m#70"

theorem rule27_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule27_nondegenerate.conditions rule27_nondegenerate.body rule27_nondegenerate.result rule27_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule27_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c at *
  obtain ⟨H1, -, H2, H3, H4, H5, Hg1⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hn1 : c * (a + c * x ^ 4) ≠ 0 := by
    rw [show c * (a + c * x ^ 4) = c * (a + c * x ^ 4) by ring]
    exact mul_ne_zero (H5) (H7)
  have hn2 : c * x ^ 2 - I.root (-1 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (c * x ^ 2 + I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ (L.root_of_nonneg _ Hg1))
  have hn3 : I.root (-1 * a * c) 2 + -1 * c * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn4 : c * x ^ 2 + I.root (-1 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (c * x ^ 2 - I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ (L.root_of_nonneg _ Hg1))
  have hn5 : I.root (-1 * a * c) 2 + c * x ^ 2 ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : 2 * I.root (-1 * a * c) 2 ≠ 0 := by
    rw [show 2 * I.root (-1 * a * c) 2 = 2 * I.root (-1 * a * c) 2 by ring]
    exact mul_ne_zero (by norm_num) ((L.root_ne (L.root_of_nonneg _ Hg1) (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5))))
  refine ⟨⟨⟨H6, (L.root_of_nonneg _ Hg1), hn3⟩, H6, (L.root_of_nonneg _ Hg1), hn5⟩,
      ⟨⟨(L.root_of_nonneg _ Hg1), hn6⟩, (L.root_of_nonneg _ Hg1), hn6⟩, ?_⟩
  have hx1 : I.root (-1 * a
      * c) 2 ≠ 0 := (L.root_ne (L.root_of_nonneg _ Hg1) (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5)))
  have hs1 := L.root_sq _ (L.root_of_nonneg _ Hg1)
  generalize P.pow (d + e * x ^ 2) q = X1 at *
  generalize I.root (-1 * a * c) 2 = X2 at *
  have hd_hs1 : -c ≠ 0 := by simp only [ne_eq, neg_eq_zero, not_false_eq_true, *]
  obtain rfl : a = X2 ^ 2 / -c := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : X2 + -1 * c * x ^ 2 = D1 at *
  generalize eD2 : X2 + c * x ^ 2 = D2 at *
  generalize eD3 : X2 ^ 2 / -c + c * x ^ 4 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule27_nondegenerate_fractional_real : rule27_nondegenerate.HoldsF .real := rule27_nondegenerate_linear Laws.real

theorem rule27_nondegenerate_fractional_complex : rule27_nondegenerate.HoldsF .complex := rule27_nondegenerate_linear Laws.complex

end

end OSR.Rubi.S1_2_2_3
