module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.LinearCombination
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.QuadraticToolkit
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_2_1_2.Lemmas
public import OSR.Rubi.C1.S1_2_1_2.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.Statements
public import OSR.Toolkit.LiteralSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_1_2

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

/-- RUBI 1.2.1.2 #104 with a non-degeneracy condition -/
def listRule104_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_2_r104_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:104"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["a", "c", "d", "e", "m", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
    .ne (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int 0)]
  priority := 73104
  description := "RUBI 1.2.1.2 #104 with a non-degeneracy condition"
  provenance := Helpers.integrationRec47_migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:104" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#104"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.2 #104** with `(m + 1) (c d² + a e²) ≠ 0`. -/
theorem rubi1212r104Nondeg_holds [CharZero 𝕜] (I : Interp 𝕜) :
    AntiderivRecHolds I "x" listRule104_nondegenerate.conditions listRule104_nondegenerate.body listRule104_nondegenerate.result listRule104_nondegenerate.integrals := by
  intro env hc t hF
  have hW : (env "m" + 1) * (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int 0)) (by simp [listRule104_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Toolkit.toInt_two] using h
  have h2 : env "m" + 2 * env "p" + 3 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [listRule104_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hP : (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2) ≠ 0 := right_ne_zero_of_mul hW
  have h2P : (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2) ≠ 0 := hP
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule104_nondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule104_nondegenerate, Defined, eval, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkm1 : I.toInt? (env "m" + 1) = some (k + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) listRule104_nondegenerate.body →
      (k < 0 → (env "d" + env "e" * w) ≠ 0) ∧ (q < 0 → (env "a" + env "c" * w ^ 2) ≠ 0) := by
    intro w h
    simp [listRule104_nondegenerate, Defined, eval, hkm, hkp, Toolkit.toInt_two] at h
    tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule104_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hD w hw
    simp [Defined, eval, hkm1, hkp, Toolkit.toInt_two]
    exact ⟨fun h => h1 (by omega), h2⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hD w hw
    simp [listRule104_nondegenerate, Defined, eval, recEnv, hkm1, hkp1, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    exact ⟨⟨⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩, left_ne_zero_of_mul hW, hP⟩, hP⟩
  · simp only [listRule104_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (listRule104_nondegenerate.integrals.map (·.1)) Φ "x" w) listRule104_nondegenerate.result) =
        fun w => env "e" * (env "d" + env "e" * w) ^ (k + 1) * (env "a" + env "c" * w ^ 2) ^ (q + 1) * ((env "m" + 1) * (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2))⁻¹ +
          (env "c" * env "d") * (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2)⁻¹ * Φ "I1" w := by
      funext w
      simp [listRule104_nondegenerate, eval, recEnv, hkm1, hkp1, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    rw [hfun]
    have hA : (env "d" + env "e" * t) ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k + 1 < 0
      · exact Or.inl (ht.1 (by omega))
      · exact Or.inr (by omega)
    have hA0 : (env "d" + env "e" * t) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hB : (env "a" + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2 (by omega))
      · exact Or.inr (by omega)
    have hB0 : (env "a" + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    have hQ : HasDerivAt (fun w => env "a" + env "c" * w ^ 2) (env "c" * (↑2 * t ^ (2 - 1) * 1)) t :=
      (((hasDerivAt_id' t).pow 2).const_mul (env "c")).const_add (env "a")
    have hEF : eval I (Function.update env "x" t) listRule104_nondegenerate.body =
        (env "d" + env "e" * t) ^ k * (env "a" + env "c" * t ^ 2) ^ q := by
      simp [listRule104_nondegenerate, eval, hkm, hkp, Toolkit.toInt_two]
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (k + 1) * (env "a" + env "c" * t ^ 2) ^ q) t := by
      convert hΦ using 1
      simp [eval, hkm1, hkp, Toolkit.toInt_two]
    rw [hEF]
    refine (((((HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hA)
      (((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d"))).const_mul (env "e")).mul
        (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hB) hQ)).mul_const _).add
          (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    rw [Toolkit.zpow_add_one_of _ _ hA0, Toolkit.zpow_add_one_of _ _ hB0]
    generalize (env "d" + env "e" * t) ^ k = X
    generalize (env "a" + env "c" * t ^ 2) ^ q = Y
    simp only [hm, hp] at h2 hW ⊢
    push_cast at hW ⊢
    set u := (((k : 𝕜) + 1) * (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2))⁻¹ with hu_def
    have hu : ((k : 𝕜) + 1) * (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2) * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    set v := (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2)⁻¹ with hv_def
    have hv : (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2) * v = 1 := by rw [hv_def]; exact mul_inv_cancel₀ h2P
    have huv : 2 * ((q : 𝕜) + 1) * u + v = 0 := by
      have h0 : (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2) * (2 * ((q : 𝕜) + 1) * u + v) = 0 := by
        linear_combination ((env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2) * u) * h2 - hu + hv
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd h h2P
      · exact h
    linear_combination (X * Y) * hu + (X * Y * env "c" * u * (env "e" * t - env "d") * (env "d" + env "e" * t)) * h2 + (X * Y * env "c" * env "d" * (env "d" + env "e" * t)) * huv

theorem listRule104_nondegenerate_real : listRule104_nondegenerate.Holds .real :=
  rubi1212r104Nondeg_holds Interp.real

theorem listRule104_nondegenerate_complex : listRule104_nondegenerate.Holds .complex :=
  rubi1212r104Nondeg_holds Interp.complex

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

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- #104: the case `b = 0` of #103. -/
theorem rubi1212r104Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule104_nondegenerate.conditions
      listRule104_nondegenerate.body
      listRule104_nondegenerate.result
        listRule104_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule104_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h2, hm, h1, -⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m + 1) (p' := p + 1) (1) (1) hD0 hQ0
    (hasDerivAt_binomial a c t) (by simp) (by simp)).const_mul
      (e * ((m + 1) * (c * d ^ 2 + a * e ^ 2))⁻¹)).add
    (hΦ.const_mul (c * d * (c * d ^ 2 + a * e ^ 2)⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_one m hDn]
  have hk0 := mul_inv_cancel₀ (a := (m + 1) * (c * d ^ 2 + a * e ^ 2)) (mul_ne_zero h1 h2)
  generalize ((m + 1) * (c * d ^ 2 + a * e ^ 2))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ (a := c * d ^ 2 + a * e ^ 2) (h2)
  generalize (c * d ^ 2 + a * e ^ 2)⁻¹ = k1 at hk1 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  obtain rfl : m = -2 * p - 3 := by linear_combination hm
  clear * - hk0 hk1 hDi hQi 
  grind

theorem listRule104_nondegenerate_fractional_real : listRule104_nondegenerate.HoldsF .real :=
  rubi1212r104Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule104_nondegenerate_fractional_complex : listRule104_nondegenerate.HoldsF .complex
  :=
  rubi1212r104Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem listRule128_fractional_real : CRule.HoldsF listRule128 .real :=
  antiderivSubstHoldsF_linear PowerCalc.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem listRule128_fractional_complex : CRule.HoldsF listRule128 .complex :=
  antiderivSubstHoldsF_linear PowerCalc.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end

end OSR.Rubi.S1_2_1_2

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_1_2

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule119_isolated [CharZero 𝕜] (L : NearLaws I P) :
    ExcludedIsolatedF I P "x" listRule119.conditions listRule119.body listRule119.excluded := by
  refine L.isolated fun env hc x hN => ?_
  simp only [listRule119, Conds, CondVal, Dom, val, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  have hn1 : -e ≠ 0 := fun h => H3 (by linear_combination -h)
  refine (eventually_ne_zero_linear (d) (b := -e) hn1 x).mono fun y h => ?_
  exact fun h0 => h (by linear_combination h0)

theorem listRule119_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" listRule119.conditions (away listRule119.body listRule119.excluded) listRule119.result listRule119.integrals := by
  refine L.linear_near listRule119.excluded (by decide) fun env hc x hN => ?_
  simp only [listRule119, Away, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨⟨H6, H7⟩, Hx⟩ := hF
  replace H6 := H6.resolve_left (Laws.not_int 1 4 (by decide) (by norm_num))
  have hn1 : -d + e * x ≠ 0 := fun h => Hx (by linear_combination -1 * h)
  have hn2 : d + e * x ≠ 0 := fun h => H7 (by linear_combination P.pow (a + c * x ^ 2) (1 * 4⁻¹) * h)
  have hn3 : (d ^ 2 + -1 * e ^ 2 * x ^ 2) * P.pow (a + c * x ^ 2) (1 * 4⁻¹) ≠ 0 := by
    rw [show (d ^ 2 + -1 * e ^ 2 * x ^ 2) * P.pow (a + c * x ^ 2) (1 * 4⁻¹) = (-1) * P.pow (a + c
        * x ^ 2) (1 * 4⁻¹) * (-d + e * x) * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ((L.pow_ne H6))) (hn1)) (hn2)
  refine ⟨⟨⟨Or.inr H6, hn3⟩, Or.inr H6, hn3⟩, ?_⟩
  have hx1 : P.pow (a + c * x ^ 2) (1 * 4⁻¹) ≠ 0 := (L.pow_ne H6)
  have hn4 : d ^ 2 + -1 * e ^ 2 * x ^ 2 ≠ 0 := by
    rw [show d ^ 2 + -1 * e ^ 2 * x ^ 2 = (-1) * (-d + e * x) * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hn5 : d + e * x ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (a + c * x ^ 2) (1 * 4⁻¹) = X1 at *
  generalize eD1 : d ^ 2 + -1 * e ^ 2 * x ^ 2 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem listRule119_v2fractional_real : CRule.HoldsFX listRule119.heads listRule119 .real :=
  ⟨by simp [Supported, listRule119.heads], fun E _ => ⟨listRule119_isolated (NearLaws.realWith E),
      listRule119_linear (NearLaws.realWith E)⟩⟩

theorem listRule119_v2fractional_complex : CRule.HoldsFX listRule119.heads listRule119 .complex :=
  ⟨by simp [Supported, listRule119.heads],
      fun E _ => ⟨listRule119_isolated (NearLaws.complexWith E),
      listRule119_linear (NearLaws.complexWith E)⟩⟩

theorem listRule120_isolated [CharZero 𝕜] (L : NearLaws I P) :
    ExcludedIsolatedF I P "x" listRule120.conditions listRule120.body listRule120.excluded := by
  refine L.isolated fun env hc x hN => ?_
  simp only [listRule120, Conds, CondVal, Dom, val, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  have hn1 : -e ≠ 0 := fun h => H3 (by linear_combination -h)
  refine (eventually_ne_zero_linear (d) (b := -e) hn1 x).mono fun y h => ?_
  exact fun h0 => h (by linear_combination h0)

theorem listRule120_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" listRule120.conditions (away listRule120.body listRule120.excluded) listRule120.result listRule120.integrals := by
  refine L.linear_near listRule120.excluded (by decide) fun env hc x hN => ?_
  simp only [listRule120, Away, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hN ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨⟨H6, H7⟩, Hx⟩ := hF
  replace H6 := H6.resolve_left (Laws.not_int 3 4 (by decide) (by norm_num))
  have hn1 : -d + e * x ≠ 0 := fun h => Hx (by linear_combination -1 * h)
  have hn2 : d + e * x ≠ 0 := fun h => H7 (by linear_combination P.pow (a + c * x ^ 2) (3 * 4⁻¹) * h)
  have hn3 : (d ^ 2 + -1 * e ^ 2 * x ^ 2) * P.pow (a + c * x ^ 2) (3 * 4⁻¹) ≠ 0 := by
    rw [show (d ^ 2 + -1 * e ^ 2 * x ^ 2) * P.pow (a + c * x ^ 2) (3 * 4⁻¹) = (-1) * P.pow (a + c
        * x ^ 2) (3 * 4⁻¹) * (-d + e * x) * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ((L.pow_ne H6))) (hn1)) (hn2)
  refine ⟨⟨⟨Or.inr H6, hn3⟩, Or.inr H6, hn3⟩, ?_⟩
  have hx1 : P.pow (a + c * x ^ 2) (3 * 4⁻¹) ≠ 0 := (L.pow_ne H6)
  have hn4 : d ^ 2 + -1 * e ^ 2 * x ^ 2 ≠ 0 := by
    rw [show d ^ 2 + -1 * e ^ 2 * x ^ 2 = (-1) * (-d + e * x) * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hn5 : d + e * x ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (a + c * x ^ 2) (3 * 4⁻¹) = X1 at *
  generalize eD1 : d ^ 2 + -1 * e ^ 2 * x ^ 2 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem listRule120_v2fractional_real : CRule.HoldsFX listRule120.heads listRule120 .real :=
  ⟨by simp [Supported, listRule120.heads], fun E _ => ⟨listRule120_isolated (NearLaws.realWith E),
      listRule120_linear (NearLaws.realWith E)⟩⟩

theorem listRule120_v2fractional_complex : CRule.HoldsFX listRule120.heads listRule120 .complex :=
  ⟨by simp [Supported, listRule120.heads],
      fun E _ => ⟨listRule120_isolated (NearLaws.complexWith E),
      listRule120_linear (NearLaws.complexWith E)⟩⟩

theorem listRule125_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" listRule125.conditions listRule125.body listRule125.result listRule125.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule125, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, zpow_ofNat,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨-, -, ha, hc', -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h3 : I.lt 0 (-1 * c) := by
    rw [neg_one_mul]
    exact L.lt_neg _ hc'
  have h4 := (L.root_of_pos _ h3).1
  have h5 := L.root_sq _ h4
  have h6 := (L.root_of_pos _ ha).1
  have h7 := L.root_sq _ h6
  have h8 := L.root_lt _ ha
  generalize I.root (-1 * c) 2 = r at *
  generalize I.root a 2 = s at *
  have h9 : a + c * x ^ 2 = (s + r * x) * (s + -1 * r * x) := by
    linear_combination -h7 + x ^ 2 * h5
  rw [h9] at h2 ⊢
  have h12 := L.conj (s + r * x) (s + -1 * r * x) s s p (.inr ⟨h8, h8⟩) (by ring)
  obtain ⟨h13, h14⟩ := h12.1.1 h2
  exact ⟨⟨⟨h1, ⟨h6, h4⟩, h13⟩, ⟨h6, h4⟩, h14⟩, by rw [h12.2 h2]; ring⟩

theorem listRule125_fractional_real : listRule125.HoldsF .real := listRule125_linear NearLaws.real

theorem listRule125_fractional_complex : listRule125.HoldsF .complex := listRule125_linear NearLaws.complex

theorem listRule126_isolated [CharZero 𝕜] (L : NearLaws I P) :
    ExcludedIsolatedF I P "x" listRule126.conditions listRule126.body listRule126.excluded := by
  refine L.isolated fun env hc x hN => ?_
  simp only [listRule126, Conds, CondVal, Dom, val, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, zpow_ofNat, Int.cast_neg,
    Int.cast_one, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, -, ⟨k1, rfl⟩, -, H2, H3, H4, H5⟩ := hc
  have hn1 : -e ≠ 0 := fun h => H3 (by linear_combination -h)
  refine (eventually_ne_zero_linear (d) (b := -e) hn1 x).mono fun y h => ?_
  exact fun h0 => h (by linear_combination h0)

theorem listRule126_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" listRule126.conditions (away listRule126.body listRule126.excluded) listRule126.result listRule126.integrals := by
  refine L.linear_near listRule126.excluded (by decide) fun env hc x hN => ?_
  simp only [listRule126, Away, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, -, ⟨k1, rfl⟩, -, H2, H3, H4, H5⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨⟨H6, H7⟩, Hx⟩ := hF
  have hp1 := L.int_pow (v := d + e * x) (e := (k1 : 𝕜)) (r := (d + e
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn2 : -d + e * x ≠ 0 := fun h => Hx (by linear_combination -1 * h)
  have hn3 : d ^ 2 + -1 * e ^ 2 * x ^ 2 ≠ 0 := by
    rw [show d ^ 2 + -1 * e ^ 2 * x ^ 2 = (-1) * (-d + e * x) * (d + e * x) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) ((L.pow.ne_zero _ _ H6))
  have hn1 : d * (d ^ 2 + -1 * e ^ 2 * x ^ 2)⁻¹ + -1 * e * x * (d ^ 2 + -1 * e ^ 2
      * x ^ 2)⁻¹ ≠ 0 := by
    rw [show d * (d ^ 2 + -1 * e ^ 2 * x ^ 2)⁻¹ + -1 * e * x * (d ^ 2 + -1 * e ^ 2
        * x ^ 2)⁻¹ = (1) / ((d + e
        * x)) by (rw [one_div]; refine eq_inv_of_mul_eq_one_left ?_; generalize eD : d ^ 2 + -1 * e ^ 2 * x ^ 2 = D at *; field_simp; linear_combination eD)]
    exact div_ne_zero (one_ne_zero) ((L.pow.ne_zero _ _ H6))
  have hp2 := L.int_pow (v := d * (d ^ 2 + -1 * e ^ 2 * x ^ 2)⁻¹ + -1 * e * x * (d ^ 2 + -1
      * e ^ 2 * x ^ 2)⁻¹) (e := -1 * (k1 : 𝕜)) (r := (d + e * x) ^ k1) (-k1) (hn1)
      (by push_cast; ring) (by
      rw [show d * (d ^ 2 + -1 * e ^ 2 * x ^ 2)⁻¹ + -1 * e * x * (d ^ 2 + -1 * e ^ 2
          * x ^ 2)⁻¹ = (d + e * x) ^ (-1 : ℤ) by (rw [zpow_neg_one]; refine eq_inv_of_mul_eq_one_left ?_; generalize eD : d ^ 2 + -1 * e ^ 2 * x ^ 2 = D at *; field_simp; linear_combination eD), ← zpow_mul (d + e * x), show (-1 : ℤ) * (-k1) = k1 by ring])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨H7, ⟨hn3, hn3⟩, hp2.1⟩, ?_⟩
  ring

theorem listRule126_v2fractional_real : CRule.HoldsFX listRule126.heads listRule126 .real :=
  ⟨by simp [Supported, listRule126.heads], fun E _ => ⟨listRule126_isolated (NearLaws.realWith E),
      listRule126_linear (NearLaws.realWith E)⟩⟩

theorem listRule126_v2fractional_complex : CRule.HoldsFX listRule126.heads listRule126 .complex :=
  ⟨by simp [Supported, listRule126.heads],
      fun E _ => ⟨listRule126_isolated (NearLaws.complexWith E),
      listRule126_linear (NearLaws.complexWith E)⟩⟩

/-- RUBI 1.2.1.2 #129, with b^2 - 4 a c ≥ 0. -/
def listRule129_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_2_r129_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:129"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.int 2) (.int (-1))))))) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.pow (.int 2) (.int (-1)))))))) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))]
  independent := ["d", "e", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := 201700
  description := "RUBI 1.2.1.2 #129"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:129" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#129"

theorem listRule129_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule129_nondegenerate.conditions listRule129_nondegenerate.body listRule129_nondegenerate.result listRule129_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule129_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5, H6, Hg1⟩ := hc
  have hn1 : 4 * c * (a + b * x + c * x ^ 2) ≠ 0 := by
    rw [show 4 * c * (a + b * x + c * x ^ 2) = 4 * c * (a + b * x + c * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (hF)
  have hn2 : b + 2 * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.root_of_nonneg _ Hg1))
  have hn3 : b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ≠ 0 := by
    rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x = (1 / 2) * (b + 2
        * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn2)
  have hn4 : b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.root_of_nonneg _ Hg1))
  have hn5 : b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ≠ 0 := by
    rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x = (1 / 2) * (b + 2 * c
        * x + I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn4)
  refine ⟨⟨⟨(L.root_of_nonneg _ Hg1), hn3⟩, (L.root_of_nonneg _ Hg1), hn5⟩,
      ⟨⟨(L.root_of_nonneg _ Hg1), (L.root_of_nonneg _ Hg1),
      (L.root_ne (L.root_of_nonneg _ Hg1) H2)⟩, (L.root_of_nonneg _ Hg1), (L.root_of_nonneg _ Hg1),
      (L.root_ne (L.root_of_nonneg _ Hg1) H2)⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne (L.root_of_nonneg _ Hg1) H2)
  have hs1 := L.root_sq _ (L.root_of_nonneg _ Hg1)
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X1 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X1 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b * 2⁻¹ + -1 * X1 * 2⁻¹ + c * x = D1 at *
  generalize eD2 : b * 2⁻¹ + X1 * 2⁻¹ + c * x = D2 at *
  generalize eD3 : (-b ^ 2 + X1 ^ 2) / ((-1) * 4 * c) + b * x + c * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem listRule129_nondegenerate_fractional_real : listRule129_nondegenerate.HoldsF .real := listRule129_nondegenerate_linear Laws.real

theorem listRule129_nondegenerate_fractional_complex : listRule129_nondegenerate.HoldsF .complex := listRule129_nondegenerate_linear Laws.complex

/-- RUBI 1.2.1.2 #130, with -a c ≥ 0. -/
def listRule130_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_2_r130_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:130"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.int (-1))))) (.var "I1")) (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.int (-1))))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.app2 .mul (.var "c") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))]
  independent := ["d", "e", "a", "c"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 0)]
  priority := 201701
  description := "RUBI 1.2.1.2 #130"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:130" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#130"

theorem listRule130_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule130_nondegenerate.conditions listRule130_nondegenerate.body listRule130_nondegenerate.result listRule130_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule130_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, Hg1⟩ := hc
  have hn1 : c * (a + c * x ^ 2) ≠ 0 := by
    rw [show c * (a + c * x ^ 2) = c * (a + c * x ^ 2) by ring]
    exact mul_ne_zero (H4) (hF)
  have hn2 : c * x - I.root (-1 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (c * x + I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ (L.root_of_nonneg _ Hg1))
  have hn3 : -1 * I.root (-1 * a * c) 2 + c * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : c * x + I.root (-1 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (c * x - I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ (L.root_of_nonneg _ Hg1))
  have hn5 : I.root (-1 * a * c) 2 + c * x ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : 2 * I.root (-1 * a * c) 2 ≠ 0 := by
    rw [show 2 * I.root (-1 * a * c) 2 = 2 * I.root (-1 * a * c) 2 by ring]
    exact mul_ne_zero (by norm_num) ((L.root_ne (L.root_of_nonneg _ Hg1) (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4))))
  refine ⟨⟨⟨(L.root_of_nonneg _ Hg1), hn3⟩, (L.root_of_nonneg _ Hg1), hn5⟩,
      ⟨⟨(L.root_of_nonneg _ Hg1), hn6⟩, (L.root_of_nonneg _ Hg1), hn6⟩, ?_⟩
  have hx1 : I.root (-1 * a
      * c) 2 ≠ 0 := (L.root_ne (L.root_of_nonneg _ Hg1) (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)))
  have hs1 := L.root_sq _ (L.root_of_nonneg _ Hg1)
  generalize I.root (-1 * a * c) 2 = X1 at *
  have hd_hs1 : -c ≠ 0 := by simp only [ne_eq, neg_eq_zero, not_false_eq_true, *]
  obtain rfl : a = X1 ^ 2 / -c := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : -1 * X1 + c * x = D1 at *
  generalize eD2 : X1 + c * x = D2 at *
  generalize eD3 : X1 ^ 2 / -c + c * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem listRule130_nondegenerate_fractional_real : listRule130_nondegenerate.HoldsF .real := listRule130_nondegenerate_linear Laws.real

theorem listRule130_nondegenerate_fractional_complex : listRule130_nondegenerate.HoldsF .complex := listRule130_nondegenerate_linear Laws.complex

end

end OSR.Rubi.S1_2_1_2
