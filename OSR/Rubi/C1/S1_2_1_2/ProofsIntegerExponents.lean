module

public import OSR.Rubi.C1.S1_2_1_2.Stated
public import OSR.SymDeriv
public import OSR.Toolkit.General

@[expose] public section

/-!
# Rubi section 1.2.1.2, rule 69 with integer exponents

RUBI's result contains d^(m - 1).  As an integer power it has a value for d = 0 and m > 1 too, which the
statement for all exponents leaves out.
-/

namespace OSR.Rubi.S1_2_1_2

open OSR OSR.Calculus OSR.Rubi.Stated.Common Filter Topology

/-- integration.rubi_1_2_1_2_r69 for integer exponents, with d = 0 allowed. -/
def listRule69_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_2_r69_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:69"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.var "m")) (.pow (.var "d") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "m")) (.pow (.var "d") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["a", "c", "d", "e", "m", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "p"),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 18012
  description := "RUBI 1.2.1.2 #69"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:69" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#69"

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem listRule69_nondegenerate_holds (I : Interp 𝕜) (hI : ∀ k : ℤ, I.lt ((0 : ℤ) : 𝕜) (k : 𝕜) → 0 < k) :
    AntiderivRecHolds I "x" listRule69_nondegenerate.conditions listRule69_nondegenerate.body
      listRule69_nondegenerate.result listRule69_nondegenerate.integrals := by
  intro env hc t hF
  simp only [listRule69_nondegenerate, List.forall_mem_cons, Cond.Holds, eval, Defined, true_and] at hc hF
  obtain ⟨⟨m, hm⟩, hm0, ⟨p, hp⟩, hcp, -⟩ := hc
  have hm' := (I.toInt?_eq _ _).1 hm
  have hp' := (I.toInt?_eq _ _).1 hp
  rw [hm'] at hm0
  have hm1 : 0 ≤ m - 1 := by have := hI m hm0; omega
  have e2 : I.toInt? (2 : 𝕜) = some 2 := by simpa using I.toInt?_cast 2
  have en : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using I.toInt?_cast (-1)
  have em : I.toInt? ((m : 𝕜) + -1) = some (m - 1) := by
    simpa [sub_eq_add_neg] using I.toInt?_cast (m - 1)
  have ep : I.toInt? ((p : 𝕜) + 1) = some (p + 1) := by simpa using I.toInt?_cast (p + 1)
  have hm2 : m < 1 → env "d" ≠ 0 := fun h => absurd h (by omega)
  have hm3 : ∀ v : 𝕜, m < 0 → env "d" + env "e" * v ≠ 0 := fun _ h => absurd h (by omega)
  have hcp' : ((2 : 𝕜) ≠ 0 ∧ env "c" ≠ 0) ∧ (p : 𝕜) + 1 ≠ 0 := by
    simpa [hp', mul_eq_zero, not_or] using hcp
  have base : ∀ᶠ v in 𝓝 t, p < 0 → env "a" + env "c" * v ^ 2 ≠ 0 := by
    filter_upwards [hF] with v hv hneg
    simpa [hp', I.toInt?_cast, e2, hneg, zpow_ofNat] using hv.2.2
  have base1 : ∀ᶠ v in 𝓝 t, p + 1 < 0 → env "a" + env "c" * v ^ 2 ≠ 0 :=
    base.mono fun v hv h => hv (by omega)
  refine ⟨?_, fun Φ hΦ => ?_⟩
  · simp only [listRule69_nondegenerate, List.mem_singleton, forall_eq]
    filter_upwards [base] with v hv
    simpa [Defined, eval, hm', hp', em, I.toInt?_cast, e2, zpow_ofNat] using
      And.intro (And.intro (hm3 v) hm2) hv
  · have h1 := hΦ ("I1", _) (List.mem_singleton.2 rfl)
    refine ⟨?_, ?_⟩
    · filter_upwards [base1] with v hv
      simpa [listRule69_nondegenerate, recEnv, Defined, eval, hm', hp', em, ep, en, I.toInt?_cast, e2,
        zpow_ofNat] using And.intro (And.intro hm2 hv) hcp'
    · have hQ : HasDerivAt (fun v : 𝕜 => env "a" + env "c" * v ^ 2) (env "c" * (2 * t)) t := by
        simpa using ((hasDerivAt_pow 2 t).const_mul (env "c")).const_add (env "a")
      have hP := (hasDerivAt_zpow (p + 1) (env "a" + env "c" * t ^ 2) (by
        by_cases h : p < 0
        · exact Or.inl (base.self_of_nhds h)
        · exact Or.inr (by omega))).comp t hQ
      obtain ⟨⟨h20, hc0⟩, hp1⟩ := hcp'
      simp [listRule69_nondegenerate, recEnv, eval, hm', hp', em, ep, en, I.toInt?_cast, e2,
        zpow_ofNat] at h1 ⊢
      have h3 := ((hP.const_mul (env "e" * (m : 𝕜) * env "d" ^ (m - 1))).mul_const
        (((p : 𝕜) + 1)⁻¹ * ((env "c")⁻¹ * 2⁻¹))).add h1
      refine (h3.congr_deriv ?_)
      rw [show p + 1 - 1 = p by ring]
      push_cast
      field_simp
      ring

theorem listRule69_nondegenerate_real : listRule69_nondegenerate.Holds .real :=
  listRule69_nondegenerate_holds Interp.real fun k h => by
    have h' : ((0 : ℤ) : ℝ) < (k : ℝ) := h
    exact_mod_cast h'

theorem listRule69_nondegenerate_complex : listRule69_nondegenerate.Holds .complex :=
  listRule69_nondegenerate_holds Interp.complex fun k h => by
    have h' : (((0 : ℤ) : ℂ)).re < ((k : ℂ)).re := h.2.2
    simpa using h'

end OSR.Rubi.S1_2_1_2
