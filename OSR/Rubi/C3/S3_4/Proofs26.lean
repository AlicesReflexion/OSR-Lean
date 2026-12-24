module

public import OSR.Rubi.C3.S3_4.Proofs5
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.BranchCutPolyLog

@[expose] public section
noncomputable section

/-! # Rubi section 3.4: `Li₂(1 - p/q)`, off the branch cut of the logarithm over ℂ (core v2 layout, docs/core-v2.md)

The conditions are on `u + 0 (...)^(-1)`, which is `u` where the integrand has a value. -/

namespace OSR.Rubi.S3_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- RUBI 3.4 #30 over ℂ, off the branch cut of `ln(p/q)`, where `p/q` is not constant. -/
def rule1_nonconstant : CRule := {rule1 with
  id := rule1.id ++ "_nonconstant"
  conditions := rule1.conditions ++ onFunctions [Heads.nonconstantSymbol]
    [((.app2 .mul (.fn "p" (.args [(.var "x")])) (.pow (.fn "q" (.args [(.var "x")])) (.int (-1)))),
        (.pow (.app2 .mul (.fn "p" (.args [(.var "x")])) (.fn "q" (.args [(.var "x")]))) (.int (-1))))]
  offCutComplex := [(.app2 .mul (.fn "p" (.args [(.var "x")])) (.pow (.fn "q" (.args [(.var "x")])) (.int (-1))))]}

noncomputable def rule1_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.polyLog, OSR.Heads.derivative, OSR.Heads.agree, OSR.Heads.nonconstant]

theorem rule1_nonconstant_v2fractional_complex : CRule.HoldsFX rule1_nonconstant.heads
    rule1_nonconstant .complex :=
  holdsFX_offCut (by decide) (by simp [Supported, rule1_nonconstant.heads, Heads.polyQ, Heads.polyLog, Heads.derivative, Heads.agree, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have K := PowerCalc.complexWith E
      have dn := readsNonconstant_complex (by simp [rule1_nonconstant.heads]) hE
      have hD := readsDerivative_complex (by simp [rule1_nonconstant.heads]) hE
      have ha := readsAgree_complex (by simp [rule1_nonconstant.heads]) hE
      have hpoly : ∀ f, (Interp.complex.withExt E).ext.pred ⟨"rubi1", "PolyQ"⟩ [f] [] ↔ Heads.IsPoly f :=
        fun f => hE Heads.polyQ (by simp [rule1_nonconstant.heads]) _ rfl [f] []
      refine cutThin_of_varies (x := "x") fun env hc t ht e he => ?_
      simp [rule1_nonconstant, rule1, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF,
        evalFns, evalBodies, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, K.pow_neg_one, dn _, hD.val, hD.dom, ha _ _, hpoly] at hc ht he
      obtain ⟨-, -, ⟨-, pp, hp⟩, ⟨-, pq, hq⟩, -, -, -, nu⟩ := hc
      obtain ⟨-, ⟨dp, dq, q0⟩, u0⟩ := ht
      have q0 := q0.mono fun v h => h.elim id (K.ne_zero _ _)
      have u0 := u0.mono fun v (h : _ ≠ 0) => h
      have p0 := u0.mono fun v h => left_ne_zero_of_mul h
      have Du : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (Interp.complex.withExt E).ext.fn "p" [v] * ((Interp.complex.withExt E).ext.fn "q" [v])⁻¹) v := by
        filter_upwards [q0] with v hv
        have hp' : ∀ v, (Interp.complex.withExt E).ext.fn "p" [v] = pp.eval v := fun v => (hp v).2
        have hq' : ∀ v, (Interp.complex.withExt E).ext.fn "q" [v] = pq.eval v := fun v => (hq v).2
        simp only [hp', hq'] at hv ⊢
        exact (Polynomial.differentiableAt pp).fun_mul ((Polynomial.differentiableAt pq).fun_inv hv)
      have Nu := Filter.not_eventually.2 (nu t dp dq q0 dp dq p0 q0)
      subst he
      exact ⟨(dp.and (dq.and q0)).mono fun v h => by simp [DefinedF, DefinedArgsF, evalF, evalArgsF, h],
          (Varies.of_nonconstant Du Nu).congr fun v => by simp [evalF, evalArgsF, K.pow_neg_one]⟩)
    fun E hE => antiderivHoldsUnderF_append (rule1_holdsF (Laws.offLog E).pow
      (PolyLogCalc.offLog (hE.single (by simp [rule1_nonconstant.heads])))
      (readsDerivative_complex (by simp [rule1_nonconstant.heads]) hE).offLog
      (readsAgree_complex (by simp [rule1_nonconstant.heads]) hE).offLog
      (fun f => hE Heads.polyQ (by simp [rule1_nonconstant.heads]) _ rfl [f] [])
      (fun z hz => ⟨(ln_offLog_polyLog z hz).1, (ln_offLog_polyLog z hz).2.1⟩)
      (Heads.differentiableAt_complexPolyLog 2 (.inr (by simp))))

/-- What the condition of `rule1_nonconstant` leaves out: where `p/q` is constant around a point, the
integrand of RUBI 3.4 #30 is 0 there, by the condition on `k`. -/
theorem rule1_constant_complex {E : Ext ℂ} (hE : E.Admits HeadSem.complex rule1.heads)
    {env : String → ℂ} {t : ℂ}
    (hcs : ∀ c ∈ rule1.conditions, CondF (Interp.complex.withExt E) (PowerExt.complexWith E) env c)
    (hF : ∀ᶠ v in 𝓝 t, DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E)
      (Function.update env "x" v) rule1.body)
    (hc : ∀ᶠ v in 𝓝 t, E.fn "p" [v] * (E.fn "q" [v])⁻¹ = E.fn "p" [t] * (E.fn "q" [t])⁻¹) :
    evalF (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" t)
      rule1.body = 0 := by
  have K := PowerCalc.complexWith E
  have hD := readsDerivative_complex (by simp [rule1.heads]) hE
  have ha := readsAgree_complex (by simp [rule1.heads]) hE
  simp [rule1, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalBodies, K.pow_neg_one, hD.val,
    hD.dom, ha _ _, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere] at hcs hF ⊢
  generalize env "m" = m at *
  obtain ⟨⟨n, hn⟩, -, -, -, ⟨⟨-, hk, -⟩, hag⟩, m0⟩ := hcs
  obtain ⟨⟨hP, hPm⟩, ⟨hp1, hq1, hq2⟩, hL⟩ := hF
  have hq3 := hq2.mono fun v hv => K.ne_of_closed_neg_one hv
  obtain rfl : m = n := ((Interp.complex.withExt E).toInt?_eq _ _).1 hn
  have hd := (hasDerivAt_const t (E.fn "p" [t] * (E.fn "q" [t])⁻¹)).congr_of_eventuallyEq hc
  have hag := hag t
  simp only [hn] at hag
  have hag := hag hP.self_of_nhds n rfl (fun _ => K.ne_zero _ _ hPm.self_of_nhds)
    hp1.self_of_nhds hq1.self_of_nhds hq3.self_of_nhds hk t hp1.self_of_nhds hq1.self_of_nhds
    hq3.self_of_nhds hp1 hq1 hq3 hd.differentiableAt
  rw [K.pow_int]
  have hag := hag.trans ((congrArg (E.fn "k" [(n : ℂ)] * ·) hd.deriv).trans (mul_zero _))
  refine (mul_eq_zero.1 hag).imp_right fun h => ?_
  have h : 1 + -(E.fn "p" [t] * (E.fn "q" [t])⁻¹) = 0 := h
  have h1 : E.fn "p" [t] * (E.fn "q" [t])⁻¹ = 1 := by
    linear_combination -h
  exact (congrArg Complex.log h1).trans Complex.log_one

end

end OSR.Rubi.S3_4
