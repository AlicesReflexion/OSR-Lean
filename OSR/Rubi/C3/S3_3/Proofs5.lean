module

public import OSR.Rubi.C3.S3_3.Stated3
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolyLog

@[expose] public section
noncomputable section

/-! # Rubi section 3.3: proofs (core v2 layout, docs/core-v2.md)

The logarithm integrand is the derivative of a dilogarithm (`PolyLogCalc`, in
`OSR.Toolkit.PolyLog`).  Over ℂ the integrand is also defined where the argument of its logarithm is on the branch cut of
`ln`, and there `PolyLog` is not defined; so the proof is over ℝ only. -/

namespace OSR.Rubi.S3_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {L : 𝕜 → 𝕜 → 𝕜} {D : Set 𝕜}

/-- RUBI 3.3 #3, strengthened: `n ≠ 0` is appended. -/
def rule3_nondegenerate : CRule where
  id := "integration.rubi_3_3_r3_nondegenerate"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:3"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app1 .ln (.app2 .mul (.var "c") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "e")) (.pow (.var "x") (.var "n")))]))) (.pow (.var "n") (.int (-1))))
  independent := ["c", "d", "e", "n"]
  conditions := [.eq (.app2 .mul (.var "c") (.var "d")) (.int 1),
    .ne (.var "n") (.int 0)]
  priority := 203617
  description := "RUBI 3.3 #3"
  provenance := migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:3" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#3"

/-- The heads `rule3_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule3_nondegenerate.heads : List OSR.HeadSem := rule3.heads

theorem rule3_nondegenerate_holdsF (K : PowerCalc I P) (lc : PolyLogCalc I L D)
    (A : PowerAlg I P) (hlD : ∀ z, I.lnDefined z → 1 - z ∈ D) :
    AntiderivHoldsUnderF I P "x" rule3_nondegenerate.conditions rule3_nondegenerate.body
      rule3_nondegenerate.result := by
  intro env hcs t hF
  simp [rule3_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨hcd, hn⟩ := hcs
  obtain ⟨⟨hp, hl⟩, hx⟩ := hF
  have ht := K.ne_zero _ _ hp.self_of_nhds
  have hD : ∀ᶠ x in 𝓝 t, -(c * e * P.pow x n) ∈ D := hl.mono fun x hx => by
    have := hlD _ hx
    rwa [show 1 - c * (d + e * P.pow x n) = -(c * e * P.pow x n) by linear_combination -hcd]
      at this
  refine ⟨⟨⟨hp, hD⟩, Or.inl hn⟩, ?_⟩
  have hL := lc.hasDerivAt_pow (e := -(c * e)) (s := 1) K hp.self_of_nhds
    (by simpa using hD.self_of_nhds) (A.ne_zero _ _ hp.self_of_nhds)
  simp only [neg_mul] at hL
  rw [one_add_one_eq_two, lc.one _ hD.self_of_nhds,
    show 1 - -(c * e * P.pow t n) = c * (d + e * P.pow t n) by linear_combination -hcd] at hL
  refine ((hL.mul_const n⁻¹).fun_neg).congr_deriv ?_
  field_simp

theorem rule3_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule3_nondegenerate.heads rule3_nondegenerate .real :=
  ⟨polyLog_supported_real, fun E hE => rule3_nondegenerate_holdsF (PowerCalc.realWith E) (PolyLogCalc.real hE)
    (PowerAlg.realWith E) (fun z hz => show 1 - z < 1 from by linarith [show 0 < z from hz])⟩

theorem rule3_fails [CharZero 𝕜] (K : PowerCalc I P) (lc : PolyLogCalc I L D) (h0 : (0 : 𝕜) ∈ D)
    (hl : I.lnDefined 1 ∧ I.ln 1 = 0) :
    ¬ AntiderivHoldsUnderF I P "x" rule3.conditions rule3.body
      rule3.result := by
  have hi : ∀ u : 𝕜, u ≠ 0 → P.powDefined u 0 ∧ P.powDefined u 1 ∧ P.powDefined u (-1) ∧
      P.powDefined u (-2) :=
    fun u hu => ⟨by simpa using K.int_defined u 0 hu, K.defined_one hu, K.defined_neg_one hu,
      by simpa using K.int_defined u (-2) hu⟩
  have h1 := hi 1 one_ne_zero
  have hP0 : ∀ u : 𝕜, P.pow u 0 = 1 := fun u => by simpa using K.pow_int u 0
  have h3 : ∀ p, ¬ P.powDefined 0 p := fun p h => K.ne_zero _ _ h rfl
  refine not_antiderivHoldsUnderF_result
    (fun s => if s = "n" then 0 else if s = "e" then 0 else 1) 1 ?_ ?_ ?_
  · simp [rule3, CondF, DefinedF, evalF]
  · filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1 : 𝕜) ≠ 0)] with v hv
    have hv' := hi v hv
    simp [rule3, DefinedF, DefinedArgsF, evalF, evalArgsF, lc.dom, h0, h1, hl, hv, hv', hP0]
  · simp [rule3, DefinedF, DefinedArgsF, evalF, evalArgsF, lc.dom, h0, h1, h3, hl, hP0]

/-- 3.3 #3 fails over `ℝ` at `n = e = 0` and `c = d = 1`: the integrand is
defined, and the result divides by `n`. -/
theorem rule3_v2fractional_counterexample_real : ¬ CRule.HoldsFX rule3.heads rule3 .real := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := admits_nonempty HeadSem.real rule3.heads hsup
  exact rule3_fails (PowerCalc.realWith E) (PolyLogCalc.real hE)
    (by simp) (by simp [Interp.withExt, Interp.real]) (h E hE)

/-- 3.3 #3 fails over `ℂ` at `n = e = 0` and `c = d = 1`: the integrand is
defined, and the result divides by `n`. -/
theorem rule3_v2fractional_counterexample_complex : ¬ CRule.HoldsFX rule3.heads rule3 .complex := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := admits_nonempty HeadSem.complex rule3.heads hsup
  exact rule3_fails (PowerCalc.complexWith E) (PolyLogCalc.complex hE)
    (by simp [Heads.polyLogPlane]) (by simp [Interp.withExt, Interp.complex]) (h E hE)

end

end OSR.Rubi.S3_3
