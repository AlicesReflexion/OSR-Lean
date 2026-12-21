module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_3_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.IntegrationRec33
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_4

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem pfMonoBinomPair_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule42.conditions rule42.body
      rule42.result rule42.integrals := by
  intro env hc t hF
  have hK := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul
    (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule42])
  have hKv : env "b" * env "c" + -(env "a" * env "d") ≠ 0 := by simpa [eval] using hK.2.2
  rcases hkm : I.toInt? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule42, Defined, eval, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rule42, Defined, eval, hkn] at h
  have hD : ∀ w, Defined I (Function.update env "x" w) rule42.body →
      (m < 0 → env "e" ≠ 0 ∧ w ≠ 0) ∧ (n < 0 → w ≠ 0) ∧ env "a" + env "b" * w ^ n ≠ 0 ∧
        env "c" + env "d" * w ^ n ≠ 0 := by
    intro w h
    simp [rule42, Defined, eval, hkm, hkn, Toolkit.integrationRec33_toInt?_neg_one] at h
    exact h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule42, List.mem_cons, List.not_mem_nil, or_false] at hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hD w hw
    rcases hi with rfl | rfl <;> simp [Defined, eval, hkm, hkn, Toolkit.integrationRec33_toInt?_neg_one]
    · exact ⟨h1, h2, h3⟩
    · exact ⟨h1, h2, h4⟩
  · exact Eventually.of_forall fun _ => by
      simp [rule42, Defined, eval, recEnv, Toolkit.integrationRec33_toInt?_neg_one, hKv]
  · simp only [rule42, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule42.integrals.map (·.1)) Φ "x" w)
        rule42.result) = fun w =>
          env "b" * (env "b" * env "c" + -(env "a" * env "d"))⁻¹ * Φ "I1" w +
            -env "d" * (env "b" * env "c" + -(env "a" * env "d"))⁻¹ * Φ "I2" w := by
      funext w
      simp [rule42, eval, recEnv, Toolkit.integrationRec33_toInt?_neg_one]
    rw [hfun]
    refine ((hΦ.1.const_mul _).add (hΦ.2.const_mul _)).congr_deriv ?_
    obtain ⟨-, -, h3, h4⟩ := hD t hF.self_of_nhds
    simp [rule42, eval, hkm, hkn, Toolkit.integrationRec33_toInt?_neg_one]
    field_simp
    ring

theorem rule42_real : rule42.Holds .real := pfMonoBinomPair_holds Interp.real

theorem rule42_complex : rule42.Holds .complex :=
  pfMonoBinomPair_holds Interp.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.3.4 #44: splitting into two integrals. -/
theorem rubi1134r44_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule41.conditions
      rule41.body rule41.result
      rule41.integrals := by
  intro env hcs t hF
  simp [rule41, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hn1, hi1, ho1, -, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbi : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) n :=
    hba.mono fun x h => K.defined_toInt (K.ne_zero _ _ h) hi1
  have hbi0 := hba0
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-n)) :=
    (hba.and hbi).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (-1) (0) (m + (-n)) h h2
      (by push_cast; ring)).1
  have hmi : (∃ k : ℤ, n = k) ∨ I.lt 0 e :=
    Or.inl <| Exists.imp (fun k hk => (I.toInt?_eq _ _).1 hk) hi1
  obtain ⟨hme, hmp⟩ := al.mul_base e t n hmi hbi.self_of_nhds hbb.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hmew := al.ne_zero _ _ hme
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬a + b * P.pow x (n) = 0 ∨ P.powDefined (a + b * P.pow x n) (-1) := by
    filter_upwards [hba, hbb, hbc, hbi] with x hba hbb hbc hbi
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := hbc.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbi0 := K.ne_zero _ _ hbi
    have hbbw := al.ne_zero _ _ hbb
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬c + d * P.pow x (n) = 0 ∨ P.powDefined (c + d * P.pow x n) (-1) := by
    filter_upwards [hba, hbb, hbc, hbi] with x hba hbb hbc hbi
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := hbc.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbi0 := K.ne_zero _ _ hbi
    have hbbw := al.ne_zero _ _ hbb
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hbiw := al.ne_zero _ _ hbi.self_of_nhds
  have hp1 : P.pow (e * t) (m + (-n)) = P.pow (e * t) m * (P.pow (e * t) n)⁻¹ := by
    have h := (PowerAlg.combo K al (1) (-1) (0) (m + (-n)) hba.self_of_nhds hbi.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1]
  simp only [hmp]
  clear hba hbb hbc hbi hd1 h1 h2 hp1
  generalize P.pow (e * t) (m + (-n)) = W1 at *
  generalize P.pow (e * t) m = W2 at *
  generalize P.pow t n = W3 at *
  generalize P.pow e n = W4 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz4 : a + b * W3 = z4 at *
  generalize hz5 : c + d * W3 = z5 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz4 hz5
  grind

theorem rule41_fractional_real : rule41.HoldsF .real :=
  rubi1134r44_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real OrdCalc.real

theorem rule41_fractional_complex : rule41.HoldsF .complex :=
  rubi1134r44_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex
    OrdCalc.complex

end

end OSR.Rubi.S1_1_3_4
