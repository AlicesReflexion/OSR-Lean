module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Decide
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
public import OSR.Rubi.C1.S1_1_3_2.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PowerSuccSubstitution
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.SubstitutionRange
public import OSR.Toolkit.WeakerConditions
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_2

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Integration by parts: `∫ x^m Qᵖ = x^(m+1) Qᵖ/(m+1) - b n p/(m+1) ∫ x^(m+n) Qᵖ⁻¹`, for
`Q = a + b xⁿ` and an integer `p ≥ 1`; the condition `(m + 1)/n + p = 0` gives `m + 1 ≠ 0`. -/
theorem monoBinomByParts_holds [CharZero 𝕜] (I : Interp 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" rule87.conditions rule87.body
      rule87.result rule87.integrals := by
  intro env hcond t hF
  have hgp := hcond (.gt (.var "p") (.int 0)) (by simp [rule87])
  have hE := hcond (.eq (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1))
    (.pow (.var "n") (.int (-1)))) (.var "p")) (.int 0)) (by simp [rule87])
  rcases hkm : I.toInt? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule87, Defined, eval, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rule87, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rule87, Defined, eval, hkp] at h
  have hm := Toolkit.eq_intCast_of_toInt hkm
  have hn := Toolkit.eq_intCast_of_toInt hkn
  have hp := Toolkit.eq_intCast_of_toInt hkp
  have hppos : 0 < p := by
    simp only [Cond.Holds, Defined, eval, true_and] at hgp
    rw [hp] at hgp
    have h' : I.lt ((0 : ℚ) : 𝕜) ((p : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgp
    exact_mod_cast (hlt _ _).1 h'
  have hn0 : (n : 𝕜) ≠ 0 := by
    have := hE.1
    simp [Defined, eval, hn, Toolkit.toInt_neg_one I] at this
    exact_mod_cast this
  have hm1 : (m : 𝕜) + 1 ≠ 0 := by
    intro h0
    have := hE.2.2
    simp [eval, hm, hn, hp, Toolkit.toInt_neg_one I, h0] at this
    exact_mod_cast (show p ≠ 0 by omega) this
  have hn0' : n ≠ 0 := by exact_mod_cast hn0
  have hm1' : m + 1 ≠ 0 := by
    intro h; apply hm1; exact_mod_cast (show ((m + 1 : ℤ) : 𝕜) = 0 by rw [h]; simp)
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = k + 1 := ⟨(p - 1).toNat, by omega⟩
  have T : ∀ (v : 𝕜) (z : ℤ), v = (z : 𝕜) → I.toInt? v = some z :=
    fun v z h => (I.toInt?_eq _ _).2 h
  have e1 : I.toInt? ((m : 𝕜) + 1) = some (m + 1) := T _ _ (by push_cast; ring)
  have e2 : I.toInt? ((m : 𝕜) + n) = some (m + n) := T _ _ (by push_cast; ring)
  have e3 : I.toInt? ((k : 𝕜) + 1 + -1) = some k := T _ _ (by push_cast; ring)
  have e4 : I.toInt? ((k : 𝕜) + 1) = some (k + 1) := T _ _ (by push_cast; ring)
  have e5 : I.toInt? (k : 𝕜) = some k := T _ _ (by push_cast; ring)
  have z1 : ∀ x : 𝕜, x ^ ((k : ℤ) + 1) = x ^ (k + 1) := fun x => by
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have hk0 : ¬ ((k : ℤ) < 0) := by omega
  have hk1 : ¬ ((k : ℤ) + 1 < 0) := by omega
  have hD : ∀ w, Defined I (Function.update env "x" w) rule87.body →
      (m < 0 → w ≠ 0) ∧ (n < 0 → w ≠ 0) := by
    intro w h
    simp [rule87, Defined, eval, hm, hn, hp, I.toInt?_cast, e4, e5, hk0, hk1] at h
    exact h
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule87, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hw' := hD w hw
    simp [Defined, eval, hm, hn, hp, I.toInt?_cast, e2, e3, e4, e5, hk0, hk1, Toolkit.toInt_neg_one I]
    exact ⟨fun h => if hm0 : m < 0 then hw'.1 hm0 else hw'.2 (by omega),
      fun h => hw'.2 h⟩
  · filter_upwards [hF] with w hw
    have hw' := hD w hw
    simp [rule87, Defined, eval, recEnv, hm, hn, hp, I.toInt?_cast, e1, e2, e3, e4, e5,
      hk0, hk1, Toolkit.toInt_neg_one I, hm1]
    exact ⟨fun h => hw'.1 (by omega), hw'.2⟩
  · simp only [rule87, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule87.integrals.map (·.1)) Φ "x" w)
        rule87.result) = fun w =>
          w ^ (m + 1) * (env "a" + env "b" * w ^ n) ^ (k + 1) * ((m : 𝕜) + 1)⁻¹ +
          -1 * env "b" * (n : 𝕜) * ((k : 𝕜) + 1) * ((m : 𝕜) + 1)⁻¹ * Φ "I1" w := by
      funext w
      simp [rule87, eval, recEnv, hm, hn, hp, I.toInt?_cast, e1, e2, e3, e4, e5, z1,
        Toolkit.toInt_neg_one I]
      try ring_nf
      try simp
    rw [hfun]
    have htm : t ≠ 0 ∨ 0 ≤ m + 1 := by
      by_cases h : m < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have htn : t ≠ 0 ∨ 0 ≤ n := by
      by_cases h : n < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    have hX := hasDerivAt_zpow (m + 1) t htm
    have hQd : HasDerivAt (fun w : 𝕜 => env "a" + env "b" * w ^ n)
        (env "b" * ((n : 𝕜) * t ^ (n - 1))) t :=
      ((hasDerivAt_zpow n t htn).const_mul (env "b")).const_add (env "a")
    have hQp := hQd.pow (k + 1)
    simp only [Nat.add_sub_cancel] at hQp
    refine (((hX.mul hQp).mul_const _).add (hΦ.const_mul _)).congr_deriv ?_
    simp [rule87, eval, hm, hn, hp, I.toInt?_cast, e2, e3, e4, e5, z1]
    have hmn : t ^ (m + 1) * t ^ (n - 1) = t ^ (m + n) := by
      rw [Toolkit.zpow_add_of t (m + 1) (n - 1) (by
        by_cases h : t = 0
        · right
          have hm0 : ¬ m < 0 := fun hm0 => ht.1 hm0 h
          have hn0'' : ¬ n < 0 := fun hn0'' => ht.2 hn0'' h
          omega
        · exact Or.inl h)]
      congr 1; ring
    have hPi := mul_inv_cancel₀ hm1
    linear_combination (t ^ m * (env "a" + env "b" * t ^ n) ^ (k + 1)) * hPi +
      (((k : 𝕜) + 1) * (env "a" + env "b" * t ^ n) ^ k * env "b" * (n : 𝕜) * ((m : 𝕜) + 1)⁻¹) * hmn

theorem rule87_real : rule87.Holds .real :=
  monoBinomByParts_holds Interp.real Interp.real_lt_rat

theorem rule87_complex : rule87.Holds .complex :=
  monoBinomByParts_holds Interp.complex Interp.complex_lt_rat

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.3.2 #69.** -/
theorem monoBinomPairByParts_holds [CharZero 𝕜] (I : Interp 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" rule88.conditions rule88.body
      rule88.result rule88.integrals := by
  intro env hc t hF
  have hE1 := hc (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1")
    (.var "b2"))) (.int 0)) (by simp [rule88])
  have hE2 := hc (.eq (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul
    (.int 2) (.var "n")) (.int (-1)))) (.var "p")) (.int 0)) (by simp [rule88])
  have hG := hc (.gt (.var "p") (.int 0)) (by simp [rule88])
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule88, Defined, eval, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule88, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule88, Defined, eval, hkp] at h
  have hm := Toolkit.eq_intCast_of_toInt hkm
  have hn := Toolkit.eq_intCast_of_toInt hkn
  have hp := Toolkit.eq_intCast_of_toInt hkp
  have hab : env "a2" * env "b1" + env "a1" * env "b2" = 0 := by
    simpa [Cond.Holds, Defined, eval] using hE1.2.2
  have hq0 : 0 < q := by
    have h := hG.2.2
    simp only [eval] at h
    rw [hp] at h
    have h' : I.lt ((0 : ℚ) : 𝕜) ((q : ℚ) : 𝕜) := by simpa using h
    exact_mod_cast (hlt _ _).1 h'
  have hE2' := hE2
  obtain ⟨hD2, -, hv2⟩ := hE2'
  simp [Defined, eval, Toolkit.toInt_neg_one] at hD2 hv2
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact hD2 (by rw [hn]; simp)
  have hj0' : (j : 𝕜) ≠ 0 := by exact_mod_cast hj0
  have hk : k = -2 * j * q - 1 := by
    rw [hm, hn, hp] at hv2
    field_simp at hv2
    have h' : ((k + 1 + 2 * j * q : ℤ) : 𝕜) = 0 := by
      push_cast
      linear_combination hv2
    have := (Int.cast_eq_zero (α := 𝕜)).1 h'
    linear_combination this
  subst hk
  have T : ∀ (v : 𝕜) (z : ℤ), v = (z : 𝕜) → I.toInt? v = some z :=
    fun v z h => (I.toInt?_eq _ _).2 h
  have hX : ∀ w, Defined I (Function.update env "x" w) rule88.body → w ≠ 0 := by
    intro w h hw
    subst hw
    simp [rule88, Defined, eval, hkm, hkn, hkp] at h
    obtain ⟨⟨h1, h2, -⟩, -⟩ := h
    nlinarith
  have e1 : I.toInt? (env "m" + 1) = some (-2 * j * q - 1 + 1) := T _ _ (by rw [hm]; push_cast; ring)
  have e2 : I.toInt? (env "m" + 2 * env "n") = some (-2 * j * q - 1 + 2 * j) :=
    T _ _ (by rw [hm, hn]; push_cast; ring)
  have e3 : I.toInt? (env "p" + -1) = some (q - 1) := T _ _ (by rw [hp]; push_cast; ring)
  have e4 : I.toInt? (env "p" - 1) = some (q - 1) := T _ _ (by rw [hp]; push_cast; ring)
  have hm1 : env "m" + 1 ≠ 0 := by
    rw [hm]
    have : ((-2 * j * q - 1 + 1 : ℤ) : 𝕜) ≠ 0 := by
      have : -2 * j * q - 1 + 1 ≠ 0 := by
        have := mul_ne_zero hj0 (ne_of_gt hq0)
        intro h; apply this; linarith
      exact_mod_cast this
    push_cast at this ⊢
    exact this
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule88, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h0 := hX w hw
    simp [Defined, eval, hkn, e2, e3, e4, h0]
    exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  · filter_upwards [hF] with w hw
    have h0 := hX w hw
    simp [rule88, Defined, eval, recEnv, hkn, hkp, e1, Toolkit.toInt_neg_one, h0, hm1]
    exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  · simp only [rule88, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht0 := hX t hF.self_of_nhds
    have hfun : (fun v => eval I (recEnv env (rule88.integrals.map (·.1)) Φ "x" v)
        rule88.result) = fun w =>
          w ^ (-2 * j * q - 1 + 1) * (env "a1" + env "b1" * w ^ j) ^ q *
            (env "a2" + env "b2" * w ^ j) ^ q * (env "m" + 1)⁻¹ +
          -1 * 2 * env "b1" * env "b2" * env "n" * env "p" * (env "m" + 1)⁻¹ * Φ "I1" w := by
      funext w
      simp [rule88, eval, recEnv, hkn, hkp, e1, Toolkit.toInt_neg_one]
    rw [hfun]
    have hN := hasDerivAt_zpow j t (Or.inl ht0)
    have hA := (hN.const_mul (env "b1")).const_add (env "a1")
    have hB := (hN.const_mul (env "b2")).const_add (env "a2")
    have hAq := (hasDerivAt_zpow q _ (Or.inr hq0.le)).comp t hA
    have hBq := (hasDerivAt_zpow q _ (Or.inr hq0.le)).comp t hB
    have hX1 := hasDerivAt_zpow (-2 * j * q - 1 + 1) t (Or.inl ht0)
    refine ((((hX1.mul hAq).mul hBq).mul_const _).add (hΦ.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def]
    have f1 : I.toInt? (-(2 * (j : 𝕜) * q) - 1 + 2 * j) = some (-(2 * j * q) - 1 + 2 * j) :=
      T _ _ (by push_cast; ring)
    have f2 : I.toInt? ((q : 𝕜) + -1) = some (q - 1) := T _ _ (by push_cast; ring)
    have f3 : I.toInt? (-(2 * (j : 𝕜) * q) - 1) = some (-(2 * j * q) - 1) :=
      T _ _ (by push_cast; ring)
    simp [rule88, eval, hkm, hkn, hkp, e2, e3, e4, hm, hn, hp, I.toInt?_cast,
      f1, f2, f3]
    have hq0' : (q : 𝕜) ≠ 0 := by exact_mod_cast hq0.ne'
    have r1 : (t ^ (2 * j * q))⁻¹ = t ^ (-(2 * j * q) - 1) * t := by
      rw [← zpow_neg, ← zpow_add_one₀ ht0]; ring_nf
    have r2 : t ^ (j - 1) = t ^ j * t⁻¹ := zpow_sub_one₀ ht0 j
    have r3 : t ^ (-(2 * j * q) - 1 + 2 * j) = t ^ (-(2 * j * q) - 1) * t ^ j * t ^ j := by
      rw [zpow_add₀ ht0, show 2 * j = j + j by ring, zpow_add₀ ht0]; ring
    have r4 : ∀ A : 𝕜, A ^ q = A ^ (q - 1) * A := fun A => by
      have := Toolkit.zpow_add_one_of A (q - 1) (Or.inr (by omega))
      rwa [sub_add_cancel] at this
    rw [r1, r2, r3, r4 (env "a1" + env "b1" * t ^ j), r4 (env "a2" + env "b2" * t ^ j)]
    field_simp
    linear_combination (-((env "a1" + env "b1" * t ^ j) ^ (q - 1) *
      (env "a2" + t ^ j * env "b2") ^ (q - 1) * t ^ j)) * hab

theorem rule88_real : rule88.Holds .real :=
  monoBinomPairByParts_holds Interp.real Interp.real_lt_rat

theorem rule88_complex : rule88.Holds .complex :=
  monoBinomPairByParts_holds Interp.complex Interp.complex_lt_rat

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.3.2 #72: lowering `p` by 1. -/
theorem rubi1132r72_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule91.conditions
      rule91.body rule91.result
      rule91.integrals := by
  intro env hcs t hF
  simp [rule91, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨⟨hn1, -⟩, ho1, hn2⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow x n) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => c * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * P.pow v n)
    hbc.self_of_nhds (((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * P.pow t n) (p + (-1)) = P.pow (a + b * P.pow t n) p /
    (a + b * P.pow t n) ^ 1 := by
    rw [K.pow_shift hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (c * t) (m + 1) = P.pow (c * t) m * (c * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * P.pow t n) (p + (-1)) = W1 at *
  generalize P.pow (a + b * P.pow t n) p = W2 at *
  generalize P.pow (c * t) (m + 1) = W3 at *
  generalize P.pow (c * t) m = W4 at *
  generalize P.pow t n = W5 at *
  have hba_c : c ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * W5 = z3 at *
  generalize hw1 : m + n * p + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rule91_fractional_real : rule91.HoldsF .real :=
  rubi1132r72_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule91_fractional_complex : rule91.HoldsF .complex :=
  rubi1132r72_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1132r76` with the condition `a ≠ 0`. -/
def rule93_nondegenerate : CRule :=
  { rule93 with
    id := rule93.id ++ "_nondegenerate"
    conditions := [.int (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))),
    .gt (.int (-1)) (.var "p")] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.3.2 #76: raising `p` by 1. -/
theorem rubi1132r76Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule93_nondegenerate.conditions
      rule93_nondegenerate.body
        rule93_nondegenerate.result
      rule93_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule93_nondegenerate, rule93, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨⟨hn1, -⟩, hl1, hn2⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow x n) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => c * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * P.pow v n)
    hd1.self_of_nhds (((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * P.pow t n) (p + 1) = P.pow (a + b * P.pow t n) p * (a + b * P.pow t n)
    ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c * t) (m + 1) = P.pow (c * t) m * (c * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * P.pow t n) (p + 1) = W1 at *
  generalize P.pow (a + b * P.pow t n) p = W2 at *
  generalize P.pow (c * t) (m + 1) = W3 at *
  generalize P.pow (c * t) m = W4 at *
  generalize P.pow t n = W5 at *
  have hba_c : c ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * W5 = z3 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rule93_nondegenerate_fractional_real : rule93_nondegenerate.HoldsF .real
  :=
  rubi1132r76Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule93_nondegenerate_fractional_complex : rule93_nondegenerate.HoldsF
  .complex :=
  rubi1132r76Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

/-! Rules whose substitution is `y = x ^ (m + 1)`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule83_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule83.x rule83.conditions rule83.body rule83.result
      rule83.integrals rule83.substs :=
  antiderivSubstHoldsF_power_succ K A "m" (by decide) (fun _ hc => (K.int_over_succ (hc _
  (List.mem_of_getElem? (i := 0) rfl))).1)
    fun env hc v hv => .factor_mul (fun _ => eval_power_self) (.pow (.app2 _ (.var rfl) (.app2 _
    (.var rfl) (.power_over K A hv (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 0) rfl)))
    trivial rfl))) (.var rfl) (by decide))

theorem rule83_fractional_real : CRule.HoldsF rule83 .real :=
  rule83_substF PowerCalc.real PowerAlg.real

theorem rule83_fractional_complex : CRule.HoldsF rule83 .complex :=
  rule83_substF PowerCalc.complex PowerAlg.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule100_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule100.conditions rule100.body rule100.result rule100.integrals :=
        by
  refine L.reduction (derivative% rule100) rfl (by decide) fun env hc x hF => ?_
  simp only [rule100, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨-, ⟨H1, Ho1⟩, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7, H8⟩ := hF
  have hp1 := L.shift₂ (v := x) (e := m + -1 * n + 1) (r := P.pow x m * (P.pow x n)⁻¹
      * x) 1 (-1) 1 H6 H7
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift₂ (v := x) (e := m + -1 * n + 1 + -1) (r := P.pow x m
      * (P.pow x n)⁻¹) 1 (-1) 0 H6 H7
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift₂ (v := x) (e := m + -1 * n) (r := P.pow x m * (P.pow x n)⁻¹) 1 (-1) 0 H6 H7
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp2.2, hp3.2]
  have hn1 : m - n + 1 ≠ 0 := fun h => Ho1 ⟨1, by
    rw [show (m + 1) * n⁻¹ = 1 by
      have h : m + 1 = 1 * n := by linear_combination 1 * h
      field_simp; linear_combination h]; push_cast; rfl⟩
  have hn2 : b * (m + -1 * n + 1) ≠ 0 := by
    rw [show b * (m + -1 * n + 1) = b * (m - n + 1) by ring]
    exact mul_ne_zero (H4) (hn1)
  refine ⟨⟨hp3.1, H7, H8⟩, ⟨⟨hp1.1, hn2⟩, H4⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H7)
  have hn3 : m + -1 * n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  generalize eD1 : m + -1 * n + 1 = D1 at *
  generalize eD2 : a + b * X2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule100_fractional_real : rule100.HoldsF .real := rule100_reduction Laws.real

theorem rule100_fractional_complex : rule100.HoldsF .complex := rule100_reduction Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule101_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule101.conditions rule101.body rule101.result rule101.integrals :=
        by
  refine L.reduction (derivative% rule101) rfl (by decide) fun env hc x hF => ?_
  simp only [rule101, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨-, ⟨H1, Ho1⟩, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7, H8⟩ := hF
  have hp1 := L.shift (v := x) (e := m + 1) (r := P.pow x m * x) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := m + 1 + -1) (r := P.pow x m) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift₂ (v := x) (e := m + n) (r := P.pow x m * P.pow x n) 1 1 0 H6 H7
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp2.2, hp3.2]
  have hn1 : m + 1 ≠ 0 := fun h => Ho1 ⟨0, by
    rw [show (m + 1) * n⁻¹ = 0 by
      have h : m + 1 = 0 * n := by linear_combination 1 * h
      field_simp; linear_combination h]; push_cast; rfl⟩
  have hn2 : a * (m + 1) ≠ 0 := by
    rw [show a * (m + 1) = a * (m + 1) by ring]
    exact mul_ne_zero (H3) (hn1)
  refine ⟨⟨hp3.1, H7, H8⟩, ⟨⟨hp1.1, hn2⟩, H3⟩, ?_⟩
  have hn3 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : a + b * X2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule101_fractional_real : rule101.HoldsF .real := rule101_reduction Laws.real

theorem rule101_fractional_complex : rule101.HoldsF .complex := rule101_reduction Laws.complex

end

/-! Rules of 1.1.3 and 4.1.3 with one more condition over ℝ -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule97_nondegenerate_fractional_real : CRule.HoldsF rule97_nondegenerate .real :=
  antiderivSubstHoldsF_deriv (by decide) fun env H₀ => by
    have ha₀ : env "a" ≠ 0 := value_ne_zero (e := .var "a") (H₀ _ (List.mem_of_getElem? (i := 2)
      rfl))
    have hb₀ : env "b" ≠ 0 := value_ne_zero (e := .var "b") (H₀ _ (List.mem_of_getElem? (i := 3)
      rfl))
    have hn₀ : env "n" ≠ 0 := value_ne_zero (e := .var "n") (H₀ _ (List.mem_of_getElem? (i := 4)
      rfl))
    have he : ((∃ k : ℤ, env "n" * 2⁻¹ = k) ∨ ¬ ∃ k : ℤ, env "n" = k) ∨ (¬ ∃ k : ℤ, env "m" = k) ∨ (∃ k : ℤ, env "p" = k) ∨
        env "a" < 0 ∧ 0 < env "b" := by
      have h := (RealRule.cond_pair (a := "a") (b := "b")).1
        ⟨H₀ _ (List.mem_of_getElem? (i := 6) rfl), H₀ _ (List.mem_of_getElem? (i := 7) rfl)⟩
      rw [RealRule.cond_even_or₂ (m := "m") (n := "n") (p := "p")] at h
      tauto
    have hk : ∃ k : ℤ, (env "m" + 1) * (env "n")⁻¹ + env "p" = k := by
      simpa [evalF, RealRule.pow_eq, Real.rpow_neg_one] using RealRule.int (H₀ _
        (List.mem_of_getElem? (i := 0) rfl))
    refine ⟨fun w => env "a" ^ ((env "m" + 1) * (env "n")⁻¹ + env "p") * (env "n")⁻¹ * (w ^ env "m"
      * (w ^ env "n") ^ env "p" * (w ^ (env "m" + env "n" * env "p"))⁻¹), fun v => v ^ env "n" *
      (env "a" + env "b" * v ^ env "n")⁻¹, fun v hF => ?_⟩
    dsimp only [rule97_nondegenerate] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_nat, RealRule.def_quarter, RealRule.def_root,
      RealRule.def_funs, RealRule.def_ratios, RealRule.def_pow, evalF, RealRule.casts,
      RealRule.pow_eq, RealRule.evals, RealRule.eval_ratios, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    obtain ⟨k₀, k₁, k₂⟩ := hF
    have hv : v ≠ 0 := k₁.elim (fun h => h.ne') fun h => h.1
    have hP' : v ^ env "n" ≠ 0 := RealRule.rpow_ne (k₁.symm.imp_left And.right) hv
    have hP := RealRule.quotient_base (he.elim (fun h => .inl (RealRule.even_pow_pos h k₁)) fun h =>
      h.imp_left fun h => Real.rpow_pos_of_pos (RealRule.pos_of_not_int h k₀) _) hP' k₂
    have hQ : env "a" + env "b" * v ^ env "n" ≠ 0 := k₂.elim (fun h => h.ne') fun h => h.1
    obtain ⟨q₁, q₂⟩ := RealRule.quotient_power hP k₂
    have hy : v ^ env "n" * (env "a" + env "b" * v ^ env "n")⁻¹ ≠ 0 := mul_ne_zero hP'
      (inv_ne_zero hQ)
    have q₃ : (v ^ env "n" * (env "a" + env "b" * v ^ env "n")⁻¹) ^ env "p" ≠ 0 := fun h =>
      RealRule.rpow_ne (hP.symm.imp_left And.right) hP' (by rw [← q₁, h, zero_mul])
    have hD := RealRule.hasStrictDerivAt_quotient (a := env "a") (b := env "b") (n := env "n") hv hQ
    have hD₀ : env "n" * v ^ env "n" * v⁻¹ * env "a" * ((env "a" + env "b" * v ^ env "n") ^ 2)⁻¹ ≠ 0
      := mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero hn₀ hP') (inv_ne_zero hv)) ha₀) (inv_ne_zero (pow_ne_zero 2 hQ))
    have e₁ : 1 + -1 * env "b" * (v ^ env "n" * (env "a" + env "b" * v ^ env "n")⁻¹) = env "a" *
      (env "a" + env "b" * v ^ env "n")⁻¹ := by
      field_simp
      ring
    have h₁ : env "a" * (env "a" + env "b" * v ^ env "n")⁻¹ ≠ 0 := mul_ne_zero ha₀ (inv_ne_zero hQ)
    obtain ⟨r₁, r₂⟩ := RealRule.rpow_rpow_int k₁ hn₀ hk
    have r₃ : v ^ (env "m" + env "n" * env "p") ≠ 0 := RealRule.rpow_ne (r₁.symm.imp_left fun h =>
      h.2) hv
    obtain ⟨s₁, s₂⟩ := RealRule.rpow_int_sub (q := (env "m" + 1) * (env "n")⁻¹ + -1) q₂ hk (by ring)
    have hk₁ : ∃ k : ℤ, (env "m" + 1) * (env "n")⁻¹ + env "p" + 1 = k := hk.imp' (· + 1) fun k h =>
      by
      rw [h]
      push_cast
      rfl
    have a₁ := RealRule.rpow_ne (.inl hk) ha₀
    have a₂ := RealRule.rpow_ne (.inl hk) hQ
    have a₃ : env "a" ^ ((env "m" + 1) * (env "n")⁻¹ + env "p") * ((env "a" + env "b" * v ^ env "n")
      ^ ((env "m" + 1) * (env "n")⁻¹ + env "p"))⁻¹ * (env "a" * (env "a" + env "b" * v ^ env "n")⁻¹)
      ≠ 0 := mul_ne_zero (mul_ne_zero a₁ (inv_ne_zero a₂)) h₁
    rw [e₁, Real.rpow_add_one h₁, RealRule.div_int hk]
    refine ⟨RealRule.hasDerivAt_weight hv hP' r₃ rfl, ⟨k₁, k₁, hQ⟩, fun E hE hx => ?_,
      ⟨⟨hn₀, s₁⟩, ⟨hn₀, .inr ⟨h₁, hk₁⟩⟩, a₃⟩, _, hD, hD₀, ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hE "n" (by decide) (by
      decide), hE "p" (by decide) (by decide), hE "m" (by decide) (by decide)]
      refine ⟨⟨⟨⟨⟨⟨hn₀, .inr ⟨ha₀, hk⟩⟩, k₀⟩, k₁, k₂⟩, ⟨k₁, k₁, hQ⟩, q₂⟩, r₁, mul_ne_zero hn₀ r₃⟩,
        ?_⟩
      rw [← q₁, mul_inv]
      ring
    · rw [s₂, RealRule.div_int hk, r₂, ← q₁]
      generalize (v ^ env "n" * (env "a" + env "b" * v ^ env "n")⁻¹) ^ env "p" = Z at *
      generalize (env "a" + env "b" * v ^ env "n") ^ env "p" = R at *
      generalize (env "a" + env "b" * v ^ env "n") ^ ((env "m" + 1) * (env "n")⁻¹ + env "p") = V at
        *
      generalize env "a" ^ ((env "m" + 1) * (env "n")⁻¹ + env "p") = A at *
      generalize v ^ (env "m" + env "n" * env "p") = D at *
      generalize v ^ env "m" = E at *
      generalize env "a" + env "b" * v ^ env "n" = Q at *
      have := hP'
      generalize v ^ env "n" = P at *
      field_simp

/-- The range of the rule is exact: with RUBI's conditions, it holds for these parameters only. -/
theorem rule97_nondegenerate_range (env : String → ℝ)
    (H₀ : ∀ c ∈ rule97.conditions, CondF Interp.real PowerExt.real env c) :
    AntiderivSubstAt Interp.real PowerExt.real "x" env rule97.body rule97.result
        rule97.integrals rule97.substs ↔
      ((∃ k : ℤ, env "n" * 2⁻¹ = k) ∨ ¬ ∃ k : ℤ, env "n" = k) ∨ (¬ ∃ k : ℤ, env "m" = k) ∨ (∃ k : ℤ, env "p" = k) ∨
        env "a" < 0 ∧ 0 < env "b" := by
  constructor
  · intro h
    by_contra hr
    simp only [not_or] at hr
    have ha₀ : env "a" ≠ 0 := value_ne_zero (e := .var "a") (H₀ _ (List.mem_of_getElem? (i := 2)
      rfl))
    have hb₀ : env "b" ≠ 0 := value_ne_zero (e := .var "b") (H₀ _ (List.mem_of_getElem? (i := 3)
      rfl))
    obtain ⟨v, hv, h₁, h₂⟩ := RealRule.exists_neg_quotient (not_or.2 hr.1) ha₀ hb₀ hr.2.2.2
    have hd := AntiderivSubstAt.defined h (t := v) (by
      filter_upwards [RealRule.eventually_quotient (not_or.2 hr.1) hv h₂] with w hw
      dsimp only [rule97]
      simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_bin,
        RealRule.def_pow, evalF, RealRule.pow_eq, Function.update_self, Function.update_of_ne,
        true_and, ne_eq]
      exact ⟨.inr ⟨hw.1, not_not.1 hr.2.1⟩, hw.2.1, .inl hw.2.2⟩)
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int,
      RealRule.def_bin, RealRule.def_inv, RealRule.def_pow, evalF, RealRule.casts,
      RealRule.pow_eq, RealRule.evals, Function.update_self, Function.update_of_ne, true_and,
      and_true, mul_one, ne_eq] at hd
    have hy := RealRule.quotient_neg h₁ h₂
    obtain ⟨k, hk⟩ : ∃ k : ℤ, (env "m" + 1) * (env "n")⁻¹ + env "p" = k := by
      simpa [evalF, RealRule.pow_eq, Real.rpow_neg_one] using RealRule.int (H₀ _
        (List.mem_of_getElem? (i := 0) rfl))
    obtain ⟨i, hi⟩ := (hd.1.2.resolve_left hy.not_gt).2
    exact hr.2.2.1 ⟨k - i - 1, by push_cast; linarith⟩
  · intro h
    refine antiderivSubstHoldsF_iff.1 rule97_nondegenerate_fractional_real env fun c hc => ?_
    obtain ⟨h₁, h₂⟩ := (RealRule.cond_pair (a := "a") (b := "b")).2 (Or.imp_left
      (RealRule.cond_even_or₂ (m := "m") (n := "n") (p := "p")).2 (by tauto))
    simp only [rule97_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact H₀ _ (List.mem_of_getElem? (i := 0) rfl)
    · exact H₀ _ (List.mem_of_getElem? (i := 1) rfl)
    · exact H₀ _ (List.mem_of_getElem? (i := 2) rfl)
    · exact H₀ _ (List.mem_of_getElem? (i := 3) rfl)
    · exact H₀ _ (List.mem_of_getElem? (i := 4) rfl)
    · exact H₀ _ (List.mem_of_getElem? (i := 5) rfl)
    · exact h₁
    · exact h₂

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule87_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule87.conditions rule87.body rule87.result rule87.integrals := by
  refine L.reduction (derivative% rule87) rfl (by decide) fun env hc x hF => ?_
  simp only [rule87, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
      Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
      Int.cast_one, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨H2, hq1⟩, Hg1⟩ := hc
  obtain rfl : m = -(n * p) - 1 := by linear_combination n * hq1 - (m + 1) * mul_inv_cancel₀ H2
  obtain ⟨H3, H4, H5⟩ := hF
  have hp1 := L.shift (v := x) (e := (-(n * p) - 1) + 1) (r := P.pow x
      (-(n * p) - 1) * x) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := (-(n * p) - 1) + 1 + -1) (r := P.pow x
      (-(n * p) - 1)) 1 0 H3 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift₂ (v := x) (e := (-(n * p) - 1) + n) (r := P.pow x n * P.pow x
      (-(n * p) - 1)) 1 1 0 H4 H3
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hp5 := L.shift (v := a + b * P.pow x n) (e := p + -1) (r := P.pow (a + b * P.pow x n) p *
      (a + b * P.pow x n)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * P.pow x n) (e := p + -1 * 1) (r := P.pow
      (a + b * P.pow x n) p * (a + b * P.pow x n)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2, hp6.2]
  have hn1 : (-(n * p) - 1) + 1 ≠ 0 := by
    rw [show (-(n * p) - 1) + 1 = (-1) * n * p by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) ((L.root_of_pos _ Hg1).2)
  refine ⟨⟨hp4.1, H4, hp6.1⟩, ⟨⟨⟨hp1.1, H4, H5⟩, hn1⟩, hn1⟩, ?_⟩
  have hx1 : p ≠ 0 := (L.root_of_pos _ Hg1).2
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hx3 : a + b * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow x n = X1 at *
  generalize P.pow x (-(n * p) - 1) = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : (-(n * p) - 1) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule87_fractional_real : rule87.HoldsF .real := rule87_reduction Laws.real

theorem rule87_fractional_complex : rule87.HoldsF .complex := rule87_reduction Laws.complex

theorem rule88_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule88.conditions rule88.body rule88.result rule88.integrals := by
  refine L.reduction (derivative% rule88) rfl (by decide) fun env hc x hF => ?_
  simp only [rule88, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
      Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
      Int.cast_one, Int.cast_ofNat, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p, env "a2" = a2,
      env "b2" = b2 at *
  obtain ⟨hq1, ⟨H1, hq2⟩, Hg1⟩ := hc
  have H3 : n ≠ 0 := (mul_ne_zero_iff.1 H1).2
  obtain rfl : m = (-1) * 2 * n * p - 1 := by
      linear_combination (2 * n) * hq2 - (m + 1) * mul_inv_cancel₀ H1
  obtain ⟨⟨H4, H5, H6⟩, H7, H8⟩ := hF
  have hp1 := L.shift (v := x) (e := ((-1) * 2 * n * p - 1) + 1) (r := P.pow x
      ((-1) * 2 * n * p - 1) * x) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := ((-1) * 2 * n * p - 1) + 1 + -1) (r := P.pow x
      ((-1) * 2 * n * p - 1)) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift₂ (v := x) (e := ((-1) * 2 * n * p - 1) + 2 * n) (r := P.pow x
      ((-1) * 2 * n * p - 1) * P.pow x n ^ 2) 1 2 0 H4 H5
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hp5 := L.shift (v := a1 + b1 * P.pow x n) (e := p + -1) (r := P.pow
      (a1 + b1 * P.pow x n) p * (a1 + b1 * P.pow x n)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a2 + b2 * P.pow x n) (e := p + -1) (r := P.pow
      (a2 + b2 * P.pow x n) p * (a2 + b2 * P.pow x n)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := a1 + b1 * P.pow x n) (e := p + -1 * 1) (r := P.pow
      (a1 + b1 * P.pow x n) p * (a1 + b1 * P.pow x n)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := a2 + b2 * P.pow x n) (e := p + -1 * 1) (r := P.pow
      (a2 + b2 * P.pow x n) p * (a2 + b2 * P.pow x n)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : ((-1) * 2 * n * p - 1) + 1 ≠ 0 := by
    rw [show ((-1) * 2 * n * p - 1) + 1 = (-2) * n * p by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) ((L.root_of_pos _ Hg1).2)
  refine ⟨⟨⟨hp4.1, H5, hp7.1⟩, H5, hp8.1⟩, ⟨⟨⟨⟨hp1.1, H5, H6⟩, H5, H8⟩, hn1⟩, hn1⟩, ?_⟩
  refine eq_of_relation (n * p * P.pow x ((-1) * 2 * n * p - 1) * P.pow x n * P.pow
      (a1 + b1 * P.pow x n) p *
    P.pow (a2 + b2 * P.pow x n) p / ((a1 + b1 * P.pow x n) * (a2 + b2 * P.pow x n) *
        ((-1) * 2 * n * p - 1 + 1))) hq1 ?_
  have hx1 : p ≠ 0 := (L.root_of_pos _ Hg1).2
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx3 : a1 + b1 * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hx4 : a2 + b2 * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow x n = X1 at *
  generalize P.pow x ((-1) * 2 * n * p - 1) = X2 at *
  generalize P.pow (a1 + b1 * X1) p = X3 at *
  generalize P.pow (a2 + b2 * X1) p = X4 at *
  generalize eD1 : a1 + b1 * X1 = D1 at *
  generalize eD2 : a2 + b2 * X1 = D2 at *
  generalize eD3 : ((-1) * 2 * n * p - 1) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule88_fractional_real : rule88.HoldsF .real := rule88_reduction Laws.real

theorem rule88_fractional_complex : rule88.HoldsF .complex := rule88_reduction Laws.complex

end

end OSR.Rubi.S1_1_3_2

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_1_3_2.rule93_fractional_complex : OSR.Rubi.S1_1_3_2.rule93.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_3_2.rule93_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_3_2.rule93, OSR.Rubi.S1_1_3_2.rule93_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_3_2.rule93_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_3_2.rule93_fractional_real : OSR.Rubi.S1_1_3_2.rule93.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_3_2.rule93_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_3_2.rule93, OSR.Rubi.S1_1_3_2.rule93_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_3_2.rule93_nondegenerate_fractional_real
