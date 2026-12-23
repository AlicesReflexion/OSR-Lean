module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Decide
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_2.Lemmas
public import OSR.Rubi.C1.S1_2_2_2.Lemmas
public import OSR.Rubi.C1.S1_2_2_2.Proofs1
public import OSR.Rubi.C1.S1_2_2_2.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.DefinedCondition
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.OpenSubstitution
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrinomialProducts
public import OSR.Toolkit.WeakerConditions
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_2_2

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- rubi_1_2_2_2_r17 with NeQ[Multiply[a, d, Add[m, 1]], 0]; NeQ[Multiply[a, Power[d, 2]], 0] (numerically checked) -/
def rule26_nondegenerate : CRule where
  id := "integration.rubi_1_2_2_2_r17_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 2))) (.app2 .add (.var "b") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.int 0)]
  priority := 9048
  description := "rubi_1_2_2_2_r17 with NeQ[Multiply[a, d, Add[m, 1]], 0]; NeQ[Multiply[a, Power[d, 2]], 0] (numerically checked)"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:17" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m#17"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.2.2 #17** with `a d (m + 1) ≠ 0` and `a d² ≠ 0`: `(a + b x² + c x⁴) - x² (b + c x²) = a`. -/
theorem rubi1222r17Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" rule26_nondegenerate.conditions rule26_nondegenerate.body rule26_nondegenerate.result rule26_nondegenerate.integrals := by
  intro env hc t hF
  have hW1 : env "a" * env "d" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule26_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hW2 : env "a" * env "d" ^ 2 ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.int 0)) (by simp [rule26_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Toolkit.toInt_two] using h
  have hgm := hc (.gt (.int (-1)) (.var "m")) (by simp [rule26_nondegenerate])
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule26_nondegenerate, Defined, eval, hkm] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hk0 : k < -1 := by
    simp only [Cond.Holds, Defined, eval, true_and] at hgm
    rw [hm] at hgm
    have h' : I.lt ((k : ℚ) : 𝕜) ((((-1 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hgm
    exact_mod_cast (hlt _ _).1 h'
  have hkm1 : I.toInt? (env "m" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hkm2 : I.toInt? (env "m" + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule26_nondegenerate.body →
      env "d" * w ≠ 0 ∧ (env "a" + env "b" * w ^ 2 + env "c" * w ^ 4) ≠ 0 := by
    intro w h
    simp [rule26_nondegenerate, Defined, eval, hkm, Toolkit.toInt_two, Toolkit.toInt_four, Toolkit.toInt_neg_one] at h
    have h1 := h.1 (by omega)
    refine ⟨?_, ?_⟩ <;> first | exact h.2 | (simp only [ne_eq, mul_eq_zero, not_or]; tauto) | tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule26_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hd0, hQ0⟩ := hD w hw
    have hd0' := hd0
    simp only [ne_eq, mul_eq_zero, not_or] at hd0'
    simp [Defined, eval, hkm2, Toolkit.toInt_two, Toolkit.toInt_four, Toolkit.toInt_neg_one, hd0', hQ0]
    first | done | omega | tauto
  · filter_upwards [hF] with w hw
    obtain ⟨hd0, hQ0⟩ := hD w hw
    have hd0' := hd0
    simp only [ne_eq, mul_eq_zero, not_or] at hd0'
    have hW1' := hW1
    have hW2' := hW2
    simp only [ne_eq, mul_eq_zero, not_or, pow_eq_zero_iff, OfNat.ofNat_ne_zero, not_false_eq_true] at hW1' hW2'
    simp [rule26_nondegenerate, Defined, eval, recEnv, hkm1, Toolkit.toInt_two, Toolkit.toInt_neg_one, hd0']
    first | done | tauto | simp_all
  · simp only [rule26_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" * t) ^ (k + 2) * (env "b" + env "c" * t ^ 2) * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4)⁻¹) t := by
      convert hΦ using 1
      simp [eval, hkm2, Toolkit.toInt_two, Toolkit.toInt_four, Toolkit.toInt_neg_one]
      try ring
    have hEF : eval I (Function.update env "x" t) rule26_nondegenerate.body = (env "d" * t) ^ k * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4)⁻¹ := by
      simp [rule26_nondegenerate, eval, hkm, Toolkit.toInt_two, Toolkit.toInt_four, Toolkit.toInt_neg_one]
    set u1 := (env "a" * env "d" * (env "m" + 1))⁻¹ with hu1_def
    set u2 := (env "a" * env "d" ^ 2)⁻¹ with hu2_def
    have hU1 : env "a" * env "d" * (env "m" + 1) * u1 = 1 := by rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hU2 : env "a" * env "d" ^ 2 * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hW2
    have hfun : (fun w => eval I (recEnv env (rule26_nondegenerate.integrals.map (·.1)) Φ "x" w) rule26_nondegenerate.result) =
        fun w => (env "d" * w) ^ (k + 1) * u1 + -1 * u2 * Φ "I1" w := by
      funext w
      simp [rule26_nondegenerate, eval, recEnv, hkm1, Toolkit.toInt_two, Toolkit.toInt_neg_one, hu1_def, hu2_def]
      try ring
    rw [hfun, hEF]
    refine (((HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (Or.inl ht.1)) ((hasDerivAt_id' t).const_mul (env "d"))).mul_const u1).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hFs : (env "d" * t) ^ (k + 2) = (env "d" * t) ^ k * (env "d" * t) ^ 2 := by
      rw [zpow_add₀ ht.1]; norm_cast
    rw [hFs]
    have hA : (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4)⁻¹ = 1 := mul_inv_cancel₀ ht.2
    generalize (env "d" * t) ^ k = C
    generalize (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4)⁻¹ = Ai at hA ⊢
    clear_value u1 u2
    simp only [hm] at hU1 ⊢
    push_cast
    linear_combination C * ((-(((k : 𝕜) + 1) * env "d" * u1)) * hA +
      (Ai * (1 + t ^ 2 * (env "b" + env "c" * t ^ 2) * env "d" ^ 2 * u2)) * hU1 +
      (-(Ai * t ^ 2 * (env "b" + env "c" * t ^ 2) * (((k : 𝕜) + 1) * env "d" * u1))) * hU2)

theorem rule26_nondegenerate_real : rule26_nondegenerate.Holds .real :=
  rubi1222r17Nondeg_holds Interp.real Interp.real_lt_rat

theorem rule26_nondegenerate_complex : rule26_nondegenerate.Holds .complex :=
  rubi1222r17Nondeg_holds Interp.complex Interp.complex_lt_rat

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

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.2 #2: rewriting as the same integral. -/
theorem rubi1222r2_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule2.conditions
      listRule2.body listRule2.result
      listRule2.integrals := by
  intro env hcs t hF
  simp [listRule2, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem listRule2_fractional_real : listRule2.HoldsF .real :=
  rubi1222r2_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule2_fractional_complex : listRule2.HoldsF .complex :=
  rubi1222r2_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1222r4` with the conditions `a ≠ 0` and `p + 1 ≠ 0`. -/
def listRule4_nondegenerate : CRule :=
  { listRule4 with
    id := listRule4.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .nint (.var "p"),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 5)) (.int 0),
    .ne (.var "p") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1))))] ++ [.ne (.var "a") (.int 0), .ne
      (.app2 .add (.var "p") (.int 1)) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.2 #4: closed form. -/
theorem rubi1222r4Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" listRule4_nondegenerate.conditions
      listRule4_nondegenerate.body
        listRule4_nondegenerate.result := by
  intro env hcs t hF
  simp [listRule4_nondegenerate, listRule4, CondF,
    DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, -, he2, hn1, hn2, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬2 * p + 1 = 0 := by grind
  refine ⟨by tauto, ?_⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => d * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * v ^ 2 + c * v ^ 4) hd2.self_of_nhds
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    (((((K.hasDerivAt_comp' (f := fun v => d * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul ((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).const_add _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2 + c * v ^ 4)
    hbb.self_of_nhds (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 hp1 hp2
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize P.pow (d * t) m = W4 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  generalize hw2 : 2 * p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem listRule4_nondegenerate_fractional_real : listRule4_nondegenerate.HoldsF .real :=
  rubi1222r4Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule4_nondegenerate_fractional_complex : listRule4_nondegenerate.HoldsF
  .complex :=
  rubi1222r4Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 1.2.2.2 #28: the square root of the quartic is a product of two square roots. -/
theorem rule34_fractional_real : rule34.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule34.conditions
    rule34.body rule34.result
      rule34.integrals
  intro env hcs t hF
  simp [rule34, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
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

/-- 1.2.2.2 #30: the integrand is a combination of the two integrands. -/
theorem rule36_fractional_real : rule36.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule36.conditions
    rule36.body rule36.result
      rule36.integrals
  intro env hcs t hF
  simp [rule36, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_four, Toolkit.real_powDefined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, Toolkit.real_rootDefined_two_iff] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hd, -, hc⟩ := hcs
  have c0 := hc.ne'
  refine ⟨⟨⟨h1, h2⟩, hd.le, h1, h2⟩, fun Φ i1 i2 => ⟨⟨hd.le, Or.inl c0⟩, ?_⟩⟩
  have s0 : √(a + b * t ^ 2 + c * t ^ 4) ≠ 0 := Toolkit.base_ne_zero_of_neg_one_power id h2.self_of_nhds
  refine ((i1.const_mul _).fun_add ((i2.const_mul _))).congr_deriv ?_
  generalize √(a + b * t ^ 2 + c * t ^ 4) = S at *
  generalize √(b ^ 2 + -(4 * a * c)) = q at *
  field_simp
  ring

/-- 1.2.2.2 #29: the integrand is a combination of the two integrands. -/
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

theorem rule41_linear {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule41.conditions rule41.body rule41.result rule41.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule41, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨ha, h1⟩, hr⟩ := hc
  obtain ⟨hW, hW0⟩ := hF
  refine ⟨⟨⟨hW, hW0⟩, ⟨ha, h1⟩, hW, hW0⟩, ⟨⟨⟨ha, h1⟩, hr⟩, ⟨ha, h1⟩, hr⟩, ?_⟩
  generalize I.root (c * a⁻¹) 2 = r at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = W at *
  field_simp
  ring

theorem rule41_fractional_real : rule41.HoldsF .real := rule41_linear Laws.real

theorem rule41_fractional_complex : rule41.HoldsF .complex := rule41_linear Laws.complex

theorem rule29_linear {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule29.conditions rule29.body rule29.result rule29.integrals := by
  refine L.linear_defined (by decide) fun env hc hv x hF => ?_
  simp only [rule29, Conds, CondVal, Values, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  have h1 : I.rootDefined (a * c⁻¹) 2 := by tauto
  have hc0 : c ≠ 0 := by tauto
  have hT : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := by tauto
  exact ⟨by tauto, by ring⟩

theorem rule29_v2fractional_real : CRule.HoldsFX rule29.heads rule29 .real :=
  ⟨by simp [Supported, rule29.heads], fun E _ =>
    rule29_linear (Laws.realWith E)⟩

theorem rule29_v2fractional_complex : CRule.HoldsFX rule29.heads rule29 .complex :=
  ⟨by simp [Supported, rule29.heads], fun E _ =>
    rule29_linear (Laws.complexWith E)⟩

end

end OSR.Rubi.S1_2_2_2

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_2_2_2.listRule1_complex : OSR.Rubi.S1_2_2_2.listRule1.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_2_2.rule14) rfl []
    (by simp [OSR.Rubi.S1_2_2_2.listRule1, OSR.Rubi.S1_2_2_2.rule14]) (by simp)
    OSR.Rubi.S1_2_2_2.rule14_complex

theorem OSR.Rubi.S1_2_2_2.listRule1_real : OSR.Rubi.S1_2_2_2.listRule1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_2_2.rule14) rfl []
    (by simp [OSR.Rubi.S1_2_2_2.listRule1, OSR.Rubi.S1_2_2_2.rule14]) (by simp)
    OSR.Rubi.S1_2_2_2.rule14_real

theorem OSR.Rubi.S1_2_2_2.rule26_complex : OSR.Rubi.S1_2_2_2.rule26.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_2_2.rule26_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_2_2.rule26, OSR.Rubi.S1_2_2_2.rule26_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_2_2.rule26])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S1_2_2_2.rule26])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S1_2_2_2.rule26])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_2_2.rule26])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_2_2.rule26_nondegenerate_complex

theorem OSR.Rubi.S1_2_2_2.rule26_real : OSR.Rubi.S1_2_2_2.rule26.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_2_2.rule26_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0)), (.ne (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_2_2.rule26, OSR.Rubi.S1_2_2_2.rule26_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_2_2.rule26])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S1_2_2_2.rule26])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S1_2_2_2.rule26])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_2_2.rule26])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_2_2.rule26_nondegenerate_real

theorem OSR.Rubi.S1_2_2_2.listRule4_fractional_complex : OSR.Rubi.S1_2_2_2.listRule4.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_2.listRule4_nondegenerate) rfl [(.ne (.app2 .add (.var "p") (.int 1)) (.int 0))]
    (by simp [OSR.Rubi.S1_2_2_2.listRule4, OSR.Rubi.S1_2_2_2.listRule4_nondegenerate]) (by
      intro env h
      have h0 := h (.nint (.var "p")) (by simp [OSR.Rubi.S1_2_2_2.listRule4])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 5)) (.int 0)) (by simp [OSR.Rubi.S1_2_2_2.listRule4])
      have h2 := h (.ne (.var "p") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S1_2_2_2.listRule4])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_2_2.listRule4_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_2_2.listRule4_fractional_real : OSR.Rubi.S1_2_2_2.listRule4.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_2.listRule4_nondegenerate) rfl [(.ne (.app2 .add (.var "p") (.int 1)) (.int 0))]
    (by simp [OSR.Rubi.S1_2_2_2.listRule4, OSR.Rubi.S1_2_2_2.listRule4_nondegenerate]) (by
      intro env h
      have h0 := h (.nint (.var "p")) (by simp [OSR.Rubi.S1_2_2_2.listRule4])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 5)) (.int 0)) (by simp [OSR.Rubi.S1_2_2_2.listRule4])
      have h2 := h (.ne (.var "p") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S1_2_2_2.listRule4])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_2_2.listRule4_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_2_2.listRule5_fractional_complex : OSR.Rubi.S1_2_2_2.listRule5.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_2_2.rule16) rfl []
    (by simp [OSR.Rubi.S1_2_2_2.listRule5, OSR.Rubi.S1_2_2_2.rule16]) (by simp)
    OSR.Rubi.S1_2_2_2.rule16_fractional_complex

theorem OSR.Rubi.S1_2_2_2.listRule5_fractional_real : OSR.Rubi.S1_2_2_2.listRule5.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_2_2.rule16) rfl []
    (by simp [OSR.Rubi.S1_2_2_2.listRule5, OSR.Rubi.S1_2_2_2.rule16]) (by simp)
    OSR.Rubi.S1_2_2_2.rule16_fractional_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_2_2

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule39_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule39.conditions rule39.body rule39.result rule39.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule39, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨Hg1, -, H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  refine ⟨⟨⟨H4, H5⟩, (L.root_of_pos _ Hg1).1, H4, H5⟩, ⟨⟨(L.root_of_pos _ Hg1).1,
      mul_ne_zero (by norm_num) (H3)⟩, mul_ne_zero (by norm_num) (H3)⟩, ?_⟩
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X1 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X2 at *
  field_simp
  ring

theorem rule39_fractional_real : rule39.HoldsF .real := rule39_linear Laws.real

theorem rule39_fractional_complex : rule39.HoldsF .complex := rule39_linear Laws.complex

theorem rule40_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule40.conditions rule40.body rule40.result rule40.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule40, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨Hg1, -, H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  refine ⟨⟨⟨H4, H5⟩, (L.root_of_pos _ Hg1).1, H4, H5⟩, ⟨⟨(L.root_of_pos _ Hg1).1,
      mul_ne_zero (by norm_num) (H3)⟩, mul_ne_zero (by norm_num) (H3)⟩, ?_⟩
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X1 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X2 at *
  field_simp
  ring

theorem rule40_fractional_real : rule40.HoldsF .real := rule40_linear Laws.real

theorem rule40_fractional_complex : rule40.HoldsF .complex := rule40_linear Laws.complex

/-- RUBI 1.2.2.2 #26, with b^2 - 4 a c ≥ 0. -/
def rule32_nondegenerate : CRule where
  id := "integration.rubi_1_2_2_2_r26_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.int 2) (.int (-1)))) (.app2 .add (.app2 .mul (.var "b") (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.int 1))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.pow (.int 2) (.int (-1)))) (.app2 .add (.app2 .mul (.var "b") (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["d", "m", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ge (.var "m") (.int 2),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := 202250
  description := "RUBI 1.2.2.2 #26"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:26" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m#26"

theorem rule32_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule32_nondegenerate.conditions rule32_nondegenerate.body rule32_nondegenerate.result rule32_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule32_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, -, H2, H3, H4, H5, Hg1⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := d * x) (e := m + -1 * 2) (r := P.pow (d * x) m * ((d
      * x) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn1 : 4 * c * (a + b * x ^ 2 + c * x ^ 4) ≠ 0 := by
    rw [show 4 * c * (a + b * x ^ 2 + c * x ^ 4) = 4 * c * (a + b * x ^ 2 + c * x ^ 4) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H7)
  have hn2 : b + 2 * c * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.root_of_nonneg _ Hg1))
  have hn3 : b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 ≠ 0 := by
    rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 = (1 / 2) * (b + 2 * c
        * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn2)
  have hn4 : b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.root_of_nonneg _ Hg1))
  have hn5 : b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 ≠ 0 := by
    rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 = (1 / 2)
        * (b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn4)
  refine ⟨⟨⟨hp1.1, (L.root_of_nonneg _ Hg1), hn3⟩, hp1.1, (L.root_of_nonneg _ Hg1), hn5⟩,
      ⟨⟨(L.root_of_nonneg _ Hg1), (L.root_ne (L.root_of_nonneg _ Hg1) H1)⟩,
      (L.root_of_nonneg _ Hg1), (L.root_ne (L.root_of_nonneg _ Hg1) H1)⟩, ?_⟩
  have hn8 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by linear_combination d * h)
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne (L.root_of_nonneg _ Hg1) H1)
  have hs1 := L.root_sq _ (L.root_of_nonneg _ Hg1)
  generalize P.pow (d * x) m = X1 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X2 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X2 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b * 2⁻¹ + X2 * 2⁻¹ + c * x ^ 2 = D1 at *
  generalize eD2 : b * 2⁻¹ + -1 * X2 * 2⁻¹ + c * x ^ 2 = D2 at *
  generalize eD3 : (-b ^ 2 + X2 ^ 2) / ((-1) * 4 * c) + b * x ^ 2 + c * x ^ 4 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule32_nondegenerate_fractional_real : rule32_nondegenerate.HoldsF .real := rule32_nondegenerate_linear Laws.real

theorem rule32_nondegenerate_fractional_complex : rule32_nondegenerate.HoldsF .complex := rule32_nondegenerate_linear Laws.complex

/-- Rubi 4.17.3.0 1.2.2.2 #33, with b^2 - 4 a c ≥ 0. -/
def rule33_nondegenerate : CRule where
  id := "integration.release4173_1_2_2_2_r33_nondegenerate"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["d", "m", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := 202251
  description := "Rubi 4.17.3.0 1.2.2.2 #33"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m#33"

theorem rule33_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule33_nondegenerate.conditions rule33_nondegenerate.body rule33_nondegenerate.result rule33_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule33_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5, H6, Hg1⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hn1 : 4 * c * (a + b * x ^ 2 + c * x ^ 4) ≠ 0 := by
    rw [show 4 * c * (a + b * x ^ 2 + c * x ^ 4) = 4 * c * (a + b * x ^ 2 + c * x ^ 4) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (H8)
  have hn2 : b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.root_of_nonneg _ Hg1))
  have hn3 : b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 ≠ 0 := by
    rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 = (1 / 2)
        * (b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn2)
  have hn4 : b + 2 * c * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.root_of_nonneg _ Hg1))
  have hn5 : b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 ≠ 0 := by
    rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 = (1 / 2) * (b + 2 * c
        * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn4)
  refine ⟨⟨⟨H7, (L.root_of_nonneg _ Hg1), hn3⟩, H7, (L.root_of_nonneg _ Hg1), hn5⟩,
      ⟨⟨(L.root_of_nonneg _ Hg1), (L.root_ne (L.root_of_nonneg _ Hg1) H1)⟩,
      (L.root_of_nonneg _ Hg1), (L.root_ne (L.root_of_nonneg _ Hg1) H1)⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne (L.root_of_nonneg _ Hg1) H1)
  have hs1 := L.root_sq _ (L.root_of_nonneg _ Hg1)
  generalize P.pow (d * x) m = X1 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X2 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X2 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b * 2⁻¹ + -1 * X2 * 2⁻¹ + c * x ^ 2 = D1 at *
  generalize eD2 : b * 2⁻¹ + X2 * 2⁻¹ + c * x ^ 2 = D2 at *
  generalize eD3 : (-b ^ 2 + X2 ^ 2) / ((-1) * 4 * c) + b * x ^ 2 + c * x ^ 4 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule33_nondegenerate_fractional_real : rule33_nondegenerate.HoldsF .real := rule33_nondegenerate_linear Laws.real

theorem rule33_nondegenerate_fractional_complex : rule33_nondegenerate.HoldsF .complex := rule33_nondegenerate_linear Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule28_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule28.conditions rule28.body rule28.result rule28.integrals := by
  refine L.reduction (derivative% rule28) rfl (by decide) fun env hc x hF => ?_
  simp only [rule28, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, Ho1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := d * x) (e := m + -1 * 3) (r := P.pow (d * x) m * ((d
      * x) ^ 3)⁻¹) 1 (-3) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d * x) (e := m + -1 * 3 + -1) (r := P.pow (d * x) m * ((d
      * x) ^ 4)⁻¹) 1 (-4) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d * x) (e := m + -1 * 4) (r := P.pow (d * x) m * ((d
      * x) ^ 4)⁻¹) 1 (-4) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2]
  have hn1 : m - 3 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn2 : c * (m + -1 * 3) ≠ 0 := by
    rw [show c * (m + -1 * 3) = (m - 3) * c by ring]
    exact mul_ne_zero (hn1) (H5)
  refine ⟨⟨hp3.1, H7⟩, ⟨⟨hp1.1, hn2⟩, H5⟩, ?_⟩
  have hn3 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by linear_combination d * h)
  have hn4 : m + -1 * 3 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d * x) m = X1 at *
  generalize eD1 : m + -1 * 3 = D1 at *
  generalize eD2 : a + b * x ^ 2 + c * x ^ 4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule28_fractional_real : rule28.HoldsF .real := rule28_reduction Laws.real .real

theorem rule28_fractional_complex : rule28.HoldsF .complex := rule28_reduction Laws.complex .complex

end

end OSR.Rubi.S1_2_2_2

/-! ### Rules with conditions as weak as the formula allows -/

namespace OSR.Rubi.S1_2_2_2

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule30_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule30.conditions rule30.body rule30.result rule30.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule30, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hd, hr0⟩ := hc
  obtain ⟨⟨⟨hc0, hq⟩, -⟩, hr⟩ := id hd
  obtain ⟨hm, hF⟩ := hF
  have hs1 := L.root_sq _ hq
  have hs2 := L.root_sq _ hr
  have hm' := L.shift 1 (-3) hm rfl (e := m + -1 * 3) (by push_cast; ring) rfl
  generalize I.root (2 * I.root (a * c⁻¹) 2 + -1 * b * c⁻¹) 2 = r at *
  generalize I.root (a * c⁻¹) 2 = q at *
  have hf : a + b * x ^ 2 + c * x ^ 4 = c * ((q + -1 * r * x + x ^ 2) * (q + r * x + x ^ 2)) := by
    have h1 : c * (a * c⁻¹) = a := by field_simp
    have h2 : c * (b * c⁻¹) = b := by field_simp
    linear_combination -h1 - x ^ 2 * h2 - c * hs1 + c * x ^ 2 * hs2
  rw [hf] at hF ⊢
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul hF)
  have h2c := mul_ne_zero (mul_ne_zero two_ne_zero hc0) hr0
  refine ⟨?_, ⟨⟨hd, h2c⟩, hd, h2c⟩, ?_⟩
  · exact ⟨⟨⟨hm'.1, ⟨hc0, hq⟩, hd⟩, ⟨⟨hc0, hq⟩, hd⟩, hf2⟩, ⟨hm'.1, ⟨hc0, hq⟩, hd⟩, ⟨⟨hc0, hq⟩, hd⟩, hf1⟩
  have hx := L.pow.ne_zero _ _ hm
  rw [hm'.2]
  clear hd h2c hs1 hs2 hf hm' hF hm
  generalize P.pow x m = X at *
  generalize e1 : q + -1 * r * x + x ^ 2 = D1 at *
  generalize e2 : q + r * x + x ^ 2 = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rule30_fractional_real : rule30.HoldsF .real := rule30_linear Laws.real

theorem rule30_fractional_complex : rule30.HoldsF .complex := rule30_linear Laws.complex

theorem rule31_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule31.conditions rule31.body rule31.result rule31.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule31, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hd, hr0⟩ := hc
  obtain ⟨⟨⟨hc0, hq⟩, -⟩, hr⟩ := id hd
  obtain ⟨hm, hF⟩ := hF
  have hs1 := L.root_sq _ hq
  have hs2 := L.root_sq _ hr
  have hm' := L.shift 1 (-1) hm rfl (e := m + -1 * 1) (by push_cast; ring) rfl
  generalize I.root (2 * I.root (a * c⁻¹) 2 + -1 * b * c⁻¹) 2 = r at *
  generalize I.root (a * c⁻¹) 2 = q at *
  have hf : a + b * x ^ 2 + c * x ^ 4 = c * ((q + -1 * r * x + x ^ 2) * (q + r * x + x ^ 2)) := by
    have h1 : c * (a * c⁻¹) = a := by field_simp
    have h2 : c * (b * c⁻¹) = b := by field_simp
    linear_combination -h1 - x ^ 2 * h2 - c * hs1 + c * x ^ 2 * hs2
  rw [hf] at hF ⊢
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul hF)
  have h2c := mul_ne_zero (mul_ne_zero two_ne_zero hc0) hr0
  refine ⟨?_, ⟨⟨hd, h2c⟩, hd, h2c⟩, ?_⟩
  · exact ⟨⟨hm'.1, ⟨⟨hc0, hq⟩, hd⟩, hf1⟩, hm'.1, ⟨⟨hc0, hq⟩, hd⟩, hf2⟩
  have hx := L.pow.ne_zero _ _ hm
  rw [hm'.2]
  clear hd h2c hs1 hs2 hf hm' hF hm
  generalize P.pow x m = X at *
  generalize e1 : q + -1 * r * x + x ^ 2 = D1 at *
  generalize e2 : q + r * x + x ^ 2 = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rule31_fractional_real : rule31.HoldsF .real := rule31_linear Laws.real

theorem rule31_fractional_complex : rule31.HoldsF .complex := rule31_linear Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule26_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule26.conditions rule26.body rule26.result rule26.integrals := by
  refine L.reduction (derivative% rule26) rfl (by decide) fun env hc x hF => ?_
  simp only [rule26, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, Ho1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := d * x) (e := m + 1) (r := P.pow (d * x) m * (d * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d * x) (e := m + 1 + -1) (r := P.pow (d * x) m) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := d * x) (e := m + 2) (r := P.pow (d * x) m * (d * x) ^ 2) 1 2 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * d * (m + 1) ≠ 0 := by
    rw [show a * d * (m + 1) = a * d * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H2)) (hn1)
  refine ⟨⟨hp3.1, H7⟩, ⟨⟨hp1.1, hn2⟩, mul_ne_zero (H3) (pow_ne_zero _ (H2))⟩, ?_⟩
  have hn3 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d * x) m = X1 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : a + b * x ^ 2 + c * x ^ 4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule26_fractional_real : rule26.HoldsF .real := rule26_reduction Laws.real .real

theorem rule26_fractional_complex : rule26.HoldsF .complex := rule26_reduction Laws.complex .complex

theorem listRule1_subst {𝕂 : Type} [RCLike 𝕂] {I : Interp 𝕂} {P : PowerExt I} (L : Laws I P) :
    AntiderivSubstHoldsF I P listRule1.x listRule1.conditions listRule1.body listRule1.result
        listRule1.integrals listRule1.substs := by
  refine antiderivSubstHoldsF_open (x := "x") (N := "I1") (by decide) fun env _ =>
    ⟨2⁻¹, fun v => v ^ 2, fun v hF => ?_⟩
  simp only [listRule1, L.read] at hF ⊢
  simp [Dom, val, Expr.closed] at hF ⊢
  have e : env "a" + env "b" * v ^ 2 + env "c" * v ^ 4 =
      env "a" + env "b" * v ^ 2 + env "c" * (v ^ 2) ^ 2 := by ring
  rw [e] at hF ⊢
  refine ⟨?_, 2 * v, by simpa using hasDerivAt_pow 2 v, by ring⟩
  have hc : ContinuousAt (fun u => env "a" + env "b" * u + env "c" * u ^ 2) (v ^ 2) := by fun_prop
  exact hc.eventually (L.pow.defined_nhds _ _ hF)

theorem listRule1_fractional_real : listRule1.HoldsF .real := listRule1_subst Laws.real

theorem listRule1_fractional_complex : listRule1.HoldsF .complex := listRule1_subst Laws.complex

end

end OSR.Rubi.S1_2_2_2
