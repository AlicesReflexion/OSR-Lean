module

public import OSR.Rubi.C3.S3_1_5.Stated3
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolyLog

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.5: proofs (core v2 layout, docs/core-v2.md)

Rules with `PolyLog[k, e x^q]` (`PolyLogCalc`, in `OSR.Toolkit.PolyLog`).  Over ℂ the integrands of
#38 and #39 are also defined where `c x^n` is on the branch cut of `ln`, and there the logarithm in
the result has no derivative; so those two proofs are over ℝ only. -/

namespace OSR.Rubi.S3_1_5

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {L : 𝕜 → 𝕜 → 𝕜} {D : Set 𝕜}

theorem rule54_holdsF (lc : PolyLogCalc I L D) :
    AntiderivRecHoldsF I P "x" rule54.conditions rule54.body
      rule54.result rule54.integrals := by
  intro env _ t hF
  simp [rule54, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, lc.head, lc.dom] at hF ⊢
  exact hF

theorem rule54_v2fractional_real :
    CRule.HoldsFX rule54.heads rule54 .real :=
  ⟨polyLog_supported_real, fun _ hE => rule54_holdsF (PolyLogCalc.real hE)⟩

theorem rule54_v2fractional_complex :
    CRule.HoldsFX rule54.heads rule54 .complex :=
  ⟨polyLog_supported_complex, fun _ hE => rule54_holdsF (PolyLogCalc.complex hE)⟩

/-- RUBI 3.1.5 #38, strengthened: `q ≠ 0` is appended. -/
def rule55_nondegenerate : CRule where
  id := "integration.rubi_3_1_5_r38_nondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "k"), (.app2 .mul (.var "e") (.pow (.var "x") (.var "q")))])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "k") (.int 1)), (.app2 .mul (.var "e") (.pow (.var "x") (.var "q")))])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.var "q") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "p")) (.pow (.var "q") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "k") (.int 1)), (.app2 .mul (.var "e") (.pow (.var "x") (.var "q")))])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.var "x") (.int (-1)))))]
  independent := ["k", "e", "q", "a", "b", "c", "n", "p"]
  conditions := [.gt (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 203536
  description := "RUBI 3.1.5 #38"
  provenance := migrated "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:38" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#38"

/-- The heads `rule55_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule55_nondegenerate.heads : List OSR.HeadSem := rule55.heads

theorem rule55_nondegenerate_holdsF (K : PowerCalc I P) (lc : PolyLogCalc I L D)
    (A : PowerAlg I P) (G : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule55_nondegenerate.conditions rule55_nondegenerate.body
      rule55_nondegenerate.result rule55_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule55_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "k" = k, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨-, hq0⟩ := hcs
  obtain ⟨⟨⟨hq, hD⟩, ⟨hn, hl⟩, hp⟩, hx⟩ := hF
  have ht := K.ne_zero _ _ hq.self_of_nhds
  have hu := K.ne_zero _ _ hp.self_of_nhds
  have hcn := G.ln_ne _ hl.self_of_nhds
  have hc := left_ne_zero_of_mul hcn
  have hxn := right_ne_zero_of_mul hcn
  have hlog : HasDerivAt (fun v => a + b * I.ln (c * P.pow v n)) (b * n / t) t := by
    refine (((chain (f := fun v => c * P.pow v n) (G.ln _ hl.self_of_nhds)
      ((K.hasDerivAt_var hn.self_of_nhds).const_mul c)).const_mul b).const_add a).congr_deriv ?_
    field_simp
  have hp' := hp.mono fun _ h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hL := lc.hasDerivAt_pow (s := k) K hq.self_of_nhds hD.self_of_nhds
    (A.ne_zero _ _ hq.self_of_nhds)
  have H := ((hL.fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * I.ln (c * P.pow v n))
    hp.self_of_nhds hlog)).mul_const q⁻¹).fun_add (hΦ.const_mul (-(b * n * p * q⁻¹)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; ring)
  rw [K.pow_add_neg_one p hu]
  field_simp
  ring

theorem rule55_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule55_nondegenerate.heads rule55_nondegenerate .real :=
  ⟨polyLog_supported_real, fun E hE => rule55_nondegenerate_holdsF (PowerCalc.realWith E) (PolyLogCalc.real hE)
    (PowerAlg.realWith E) (LogCalc.realWith E)⟩

theorem rule55_fails [CharZero 𝕜] (K : PowerCalc I P) (lc : PolyLogCalc I L D) (h0 : (0 : 𝕜) ∈ D)
    (hl : I.lnDefined 1 ∧ I.ln 1 = 0) (ho : I.lt 0 1) :
    ¬ AntiderivRecHoldsF I P "x" rule55.conditions rule55.body
      rule55.result rule55.integrals := by
  have hi : ∀ u : 𝕜, u ≠ 0 → P.powDefined u 0 ∧ P.powDefined u 1 ∧ P.powDefined u (-1) ∧
      P.powDefined u (-2) :=
    fun u hu => ⟨by simpa using K.int_defined u 0 hu, K.defined_one hu, K.defined_neg_one hu,
      by simpa using K.int_defined u (-2) hu⟩
  have h1 := hi 1 one_ne_zero
  have hP0 : ∀ u : 𝕜, P.pow u 0 = 1 := fun u => by simpa using K.pow_int u 0
  have h3 : ∀ p, ¬ P.powDefined 0 p := fun p h => K.ne_zero _ _ h rfl
  refine not_antiderivRecHoldsF_result
    (fun s => if s = "q" then 0 else if s = "e" then 0 else if s = "n" then 0 else 1) 1 ?_ ?_ (fun Φ => ?_)
  · simp [rule55, CondF, DefinedF, evalF, ho]
  · filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1 : 𝕜) ≠ 0)] with v hv
    have hv' := hi v hv
    simp [rule55, DefinedF, DefinedArgsF, evalF, evalArgsF, lc.dom, h0, h1, hl, hv, hv', hP0]
  · simp [rule55, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, lc.dom, h0, h1, h3, hl, hP0]

/-- 3.1.5 #38 fails over `ℝ` at `q = e = n = 0` and the other metavariables `1`: the integrand is
defined, and the result divides by `q`. -/
theorem rule55_v2fractional_counterexample_real : ¬ CRule.HoldsFX rule55.heads rule55 .real := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := admits_nonempty HeadSem.real rule55.heads hsup
  exact rule55_fails (PowerCalc.realWith E) (PolyLogCalc.real hE)
    (by simp) (by simp [Interp.withExt, Interp.real])
    (by simp [Interp.withExt, Interp.real]) (h E hE)

/-- 3.1.5 #38 fails over `ℂ` at `q = e = n = 0` and the other metavariables `1`: the integrand is
defined, and the result divides by `q`. -/
theorem rule55_v2fractional_counterexample_complex : ¬ CRule.HoldsFX rule55.heads rule55 .complex := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := admits_nonempty HeadSem.complex rule55.heads hsup
  exact rule55_fails (PowerCalc.complexWith E) (PolyLogCalc.complex hE)
    (by simp [Heads.polyLogPlane]) (by simp [Interp.withExt, Interp.complex])
    (by simp [Interp.withExt, Interp.complex]) (h E hE)

/-- RUBI 3.1.5 #39, strengthened: `b ≠ 0` and `n ≠ 0` are appended. -/
def rule56_nondegenerate : CRule where
  id := "integration.rubi_3_1_5_r39_nondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "k"), (.app2 .mul (.var "e") (.pow (.var "x") (.var "q")))])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "k"), (.app2 .mul (.var "e") (.pow (.var "x") (.var "q")))])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "q")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "k") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .mul (.var "e") (.pow (.var "x") (.var "q")))])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.var "x") (.int (-1)))))]
  independent := ["k", "e", "q", "a", "b", "c", "n", "p"]
  conditions := [.gt (.int (-1)) (.var "p"),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 203537
  description := "RUBI 3.1.5 #39"
  provenance := migrated "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:39" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#39"

/-- The heads `rule56_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule56_nondegenerate.heads : List OSR.HeadSem := rule56.heads

theorem rule56_nondegenerate_holdsF (K : PowerCalc I P) (lc : PolyLogCalc I L D)
    (A : PowerAlg I P) (G : LogCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule56_nondegenerate.conditions rule56_nondegenerate.body
      rule56_nondegenerate.result rule56_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule56_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "k" = k, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨hp1, hb, hn0⟩ := hcs
  obtain ⟨⟨⟨hq, hD⟩, ⟨hn, hl⟩, hp⟩, hx⟩ := hF
  have ht := K.ne_zero _ _ hq.self_of_nhds
  have hu := K.ne_zero _ _ hp.self_of_nhds
  have hcn := G.ln_ne _ hl.self_of_nhds
  have hc := left_ne_zero_of_mul hcn
  have hxn := right_ne_zero_of_mul hcn
  have hlog : HasDerivAt (fun v => a + b * I.ln (c * P.pow v n)) (b * n / t) t := by
    refine (((chain (f := fun v => c * P.pow v n) (G.ln _ hl.self_of_nhds)
      ((K.hasDerivAt_var hn.self_of_nhds).const_mul c)).const_mul b).const_add a).congr_deriv ?_
    field_simp
  have hp' := hp.mono fun _ h => K.defined_add_one h
  have hp0 : p + 1 ≠ 0 := fun h => oc.ne _ _ hp1 (by linear_combination h)
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hL := lc.hasDerivAt_pow (s := k + -1) K hq.self_of_nhds hD.self_of_nhds
    (A.ne_zero _ _ hq.self_of_nhds)
  rw [neg_add_cancel_right] at hL
  have H := ((hL.fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * I.ln (c * P.pow v n))
    hp'.self_of_nhds hlog)).mul_const ((p + 1)⁻¹ * (n⁻¹ * b⁻¹))).fun_add
    (hΦ.const_mul (-(q * ((p + 1)⁻¹ * (n⁻¹ * b⁻¹)))))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; ring)
  rw [K.pow_add_one p hu]
  field_simp
  ring

theorem rule56_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule56_nondegenerate.heads rule56_nondegenerate .real :=
  ⟨polyLog_supported_real, fun E hE => rule56_nondegenerate_holdsF (PowerCalc.realWith E) (PolyLogCalc.real hE)
    (PowerAlg.realWith E) (LogCalc.realWith E) ⟨OrdCalc.real.ne, OrdCalc.real.trans⟩⟩

theorem rule56_fails [CharZero 𝕜] (K : PowerCalc I P) (lc : PolyLogCalc I L D) (h0 : (0 : 𝕜) ∈ D)
    (hl : I.lnDefined 1 ∧ I.ln 1 = 0) (ho : I.lt (-2) (-1)) :
    ¬ AntiderivRecHoldsF I P "x" rule56.conditions rule56.body
      rule56.result rule56.integrals := by
  have hi : ∀ u : 𝕜, u ≠ 0 → P.powDefined u 0 ∧ P.powDefined u 1 ∧ P.powDefined u (-1) ∧
      P.powDefined u (-2) :=
    fun u hu => ⟨by simpa using K.int_defined u 0 hu, K.defined_one hu, K.defined_neg_one hu,
      by simpa using K.int_defined u (-2) hu⟩
  have h1 := hi 1 one_ne_zero
  have hP0 : ∀ u : 𝕜, P.pow u 0 = 1 := fun u => by simpa using K.pow_int u 0
  have h3 : ∀ p, ¬ P.powDefined 0 p := fun p h => K.ne_zero _ _ h rfl
  refine not_antiderivRecHoldsF_result
    (fun s => if s = "b" then 0 else if s = "e" then 0 else if s = "n" then 0 else if s = "q" then 0 else if s = "p" then -2 else 1) 1 ?_ ?_ (fun Φ => ?_)
  · simp [rule56, CondF, DefinedF, evalF, ho]
  · filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1 : 𝕜) ≠ 0)] with v hv
    have hv' := hi v hv
    simp [rule56, DefinedF, DefinedArgsF, evalF, evalArgsF, lc.dom, h0, h1, hl, hv, hv', hP0]
  · simp [rule56, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, lc.dom, h0, h1, h3, hl, hP0]

/-- 3.1.5 #39 fails over `ℝ` at `p = -2`, `b = e = n = q = 0`, and the other metavariables `1`: the integrand is
defined, and the result divides by `b n (p + 1)`. -/
theorem rule56_v2fractional_counterexample_real : ¬ CRule.HoldsFX rule56.heads rule56 .real := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := admits_nonempty HeadSem.real rule56.heads hsup
  exact rule56_fails (PowerCalc.realWith E) (PolyLogCalc.real hE)
    (by simp) (by simp [Interp.withExt, Interp.real])
    (by simp [Interp.withExt, Interp.real]) (h E hE)

/-- 3.1.5 #39 fails over `ℂ` at `p = -2`, `b = e = n = q = 0`, and the other metavariables `1`: the integrand is
defined, and the result divides by `b n (p + 1)`. -/
theorem rule56_v2fractional_counterexample_complex : ¬ CRule.HoldsFX rule56.heads rule56 .complex := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := admits_nonempty HeadSem.complex rule56.heads hsup
  exact rule56_fails (PowerCalc.complexWith E) (PolyLogCalc.complex hE)
    (by simp [Heads.polyLogPlane]) (by simp [Interp.withExt, Interp.complex])
    (by simp [Interp.withExt, Interp.complex]) (h E hE)

theorem rule58_holdsF (lc : PolyLogCalc I L D) :
    AntiderivRecHoldsF I P "x" rule58.conditions rule58.body
      rule58.result rule58.integrals := by
  intro env _ t hF
  simp [rule58, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, lc.head, lc.dom] at hF ⊢
  exact hF

theorem rule58_v2fractional_real :
    CRule.HoldsFX rule58.heads rule58 .real :=
  ⟨polyLog_supported_real, fun _ hE => rule58_holdsF (PolyLogCalc.real hE)⟩

theorem rule58_v2fractional_complex :
    CRule.HoldsFX rule58.heads rule58 .complex :=
  ⟨polyLog_supported_complex, fun _ hE => rule58_holdsF (PolyLogCalc.complex hE)⟩

end

end OSR.Rubi.S3_1_5
