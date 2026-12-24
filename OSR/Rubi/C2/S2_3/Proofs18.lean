module

public import OSR.Rubi.C2.S2_3.Stated10
public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Toolkit.ErrorIntegrals
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.IntegralFunctionsAffine
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SquareRootCalc

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: proofs of the rules with wider conditions -/

namespace OSR.Rubi.S2_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {GE : 𝕜 → 𝕜}

theorem rule11_complexCoefficients_holdsF [CharZero 𝕜] (K : PowerCalc I P) (C : FunCalc I) (B : ExpBase I
    P) (Q : RootCalc I) (S : SignCalc I) (hE : IsErf I GE) :
    AntiderivHoldsUnderF I P "x" rule11_complexCoefficients.conditions rule11_complexCoefficients.body
        rule11_complexCoefficients.result := by
  intro env hcs t hF
  simp [rule11_complexCoefficients, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hE.head,
    hE.dom, I.toInt?_eq, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hd, h1, hRt⟩ := hcs
  have hr : I.rootDefined (-(b * I.ln F)) 2 := by tauto
  have hr0 : I.root (-(b * I.ln F)) 2 ≠ 0 := by tauto
  have hl' : I.lnDefined F := by tauto
  have hb : b ≠ 0 := fun h => hr0 (pow_eq_zero_iff two_ne_zero |>.1 ((Q.sq _ hr).trans (by simp [h])))
  obtain ⟨hl, hX⟩ := B.of_deriv_two (q := fun v => a + b * (c + d * v) ^ 2)
    (r := fun v => 2 * b * d * (c + d * v)) (t := t)
    (.of_forall fun v => ((((hasDerivAt_add_mul c d v).fun_pow 2).const_mul b).const_add
        a).congr_deriv
      (by push_cast; ring)) ((hasDerivAt_add_mul c d t).const_mul _) (by simp [hb, hd]) hF
  have hsq := Q.sq _ hr
  have hA := (hX a).1
  have hpi := S.rootPi
  have hpi0 := S.rootPi_ne
  refine ⟨by from_hyps, ?_⟩
  have H := hE.comp ((hasDerivAt_add_mul c d t).mul_const (I.root (-(b * I.ln F)) 2))
  refine ((H.const_mul _).mul_const _).congr_deriv ?_
  have hE' : I.exp (I.ln F * (a + b * (c + d * t) ^ 2)) = I.exp (I.ln F * a) *
      (I.exp (((c + d * t) * I.root (-(b * I.ln F)) 2) ^ 2))⁻¹ := by
    rw [← C.exp_neg, ← C.exp_add]
    congr 1
    linear_combination (c + d * t) ^ 2 * hsq
  rw [(hX _).2, (hX _).2, hE']
  have h2 := C.exp_ne (((c + d * t) * I.root (-(b * I.ln F)) 2) ^ 2)
  generalize I.exp (((c + d * t) * I.root (-(b * I.ln F)) 2) ^ 2) = v at *
  generalize I.root (-(b * I.ln F)) 2 = r at *
  field_simp

theorem rule11_complexCoefficients_v2fractional_real : CRule.HoldsFX rule11_complexCoefficients.heads
    rule11_complexCoefficients .real :=
  ⟨by simp [Supported, rule11_complexCoefficients.heads, Heads.erf],
    fun E hE => rule11_complexCoefficients_holdsF (PowerCalc.realWith E) (FunCalc.realWith E)
        (ExpBase.real E) (RootCalc.real E) (SignCalc.real E)
      (IsErf.real (by simp [rule11_complexCoefficients.heads]) hE)⟩

theorem rule11_complexCoefficients_v2fractional_complex : CRule.HoldsFX rule11_complexCoefficients.heads
    rule11_complexCoefficients .complex :=
  ⟨by simp [Supported, rule11_complexCoefficients.heads, Heads.erf],
    fun E hE => rule11_complexCoefficients_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E)
        (ExpBase.complex E) (RootCalc.complex E) (SignCalc.complex E)
      (IsErf.complex (by simp [rule11_complexCoefficients.heads]) hE)⟩

theorem rule81_complexCoefficients_holdsF [CharZero 𝕜] (K : PowerCalc I P) (C : FunCalc I) (B : ExpBase I
    P) (Q : RootCalc I) (S : SignCalc I) (hE : IsErf I GE) :
    AntiderivHoldsUnderF I P "x" rule81_complexCoefficients.conditions rule81_complexCoefficients.body
        rule81_complexCoefficients.result := by
  intro env hcs t hF
  simp [rule81_complexCoefficients, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hE.head,
    hE.dom, I.toInt?_eq, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b at *
  obtain ⟨hb, h1, hRa, hRb⟩ := hcs
  have hr : I.rootDefined (-(b * I.ln F)) 2 := by tauto
  have hr0 : I.root (-(b * I.ln F)) 2 ≠ 0 := by tauto
  have hs : I.rootDefined (-(a * I.ln F)) 2 := by tauto
  have hs0 : I.root (-(a * I.ln F)) 2 ≠ 0 := by tauto
  have hl' : I.lnDefined F := by tauto
  have h2' : (2 : 𝕜) ≠ 0 := two_ne_zero
  obtain ⟨hF1, hF2⟩ := hF
  have ht : ∀ᶠ x in 𝓝 t, x ≠ 0 := hF1.mono fun x h => h.elim id fun h h0 =>
    K.ne_zero _ _ h (by simp [h0])
  have ht0 := ht.self_of_nhds
  have ht' : ∀ᶠ x in 𝓝 t, ¬x = 0 ∨ P.powDefined x (-1) := ht.mono fun _ => .inl
  simp only [K.pow_ofNat] at hF2 ⊢
  have hq : ∀ v ≠ 0, HasDerivAt (fun v => (a + b * v ^ 4) * (v ^ 2)⁻¹)
      (2 * b * v - 2 * a * (v ^ 3)⁻¹) v := fun v hv => by
    refine ((((hasDerivAt_pow 4 v).const_mul b).const_add a).fun_mul
      ((hasDerivAt_pow 2 v).fun_inv (pow_ne_zero 2 hv))).congr_deriv ?_
    push_cast
    field_simp
    ring
  obtain ⟨hl, hX⟩ := (B.rigid F _ t (hq t ht0).continuousAt hF2).resolve_left fun hc => hb (by
    have e1 : ∀ᶠ v in 𝓝 t, b * v ^ 4 = a := by
      filter_upwards [hc.eventually_nhds, ht] with v h h0
      have := (hq v h0).unique ((hasDerivAt_const v _).congr_of_eventuallyEq h)
      field_simp at this
      linear_combination (1 / 2 : 𝕜) * this
    have e2 := (((hasDerivAt_pow 4 t).const_mul b).congr_of_eventuallyEq
      (e1.mono fun v h => h.symm)).unique (hasDerivAt_const t a)
    simpa [ht0] using e2)
  have hr2 := Q.sq _ hr
  have hs2 := Q.sq _ hs
  have hpi := S.rootPi
  have hpi0 := S.rootPi_ne
  generalize I.root (-(a * I.ln F)) 2 = p at *
  generalize I.root (-(b * I.ln F)) 2 = q at *
  refine ⟨by from_hyps, ?_⟩
  have H1 := hE.comp (((square_deriv' (a := p) (b := q) (t := t))).fun_mul (hasDerivAt_inv ht0))
  have H2 := hE.comp ((((hasDerivAt_pow 2 t).const_mul q).fun_neg.const_add p).fun_mul
    (hasDerivAt_inv ht0))
  refine (((H1.const_mul _).mul_const _).fun_add ((H2.const_mul _).mul_const _).fun_neg).congr_deriv
      ?_
  have hE1 : I.exp (I.ln F * ((a + b * t ^ 4) * (t ^ 2)⁻¹)) = I.exp (2 * p * q) *
      (I.exp (((p + q * t ^ 2) * t⁻¹) ^ 2))⁻¹ := by
    rw [← C.exp_neg, ← C.exp_add]
    congr 1
    field_simp
    linear_combination hs2 + t ^ 4 * hr2
  have hE2 : I.exp (I.ln F * ((a + b * t ^ 4) * (t ^ 2)⁻¹)) = I.exp (-(2 * p * q)) *
      (I.exp (((p + -(q * t ^ 2)) * t⁻¹) ^ 2))⁻¹ := by
    rw [← C.exp_neg, ← C.exp_add]
    congr 1
    field_simp
    linear_combination hs2 + t ^ 4 * hr2
  rw [(hX _).2]
  have p1 := C.exp_ne (((p + q * t ^ 2) * t⁻¹) ^ 2)
  have p2 := C.exp_ne (((p + -(q * t ^ 2)) * t⁻¹) ^ 2)
  generalize I.exp (((p + q * t ^ 2) * t⁻¹) ^ 2) = v1 at *
  generalize I.exp (((p + -(q * t ^ 2)) * t⁻¹) ^ 2) = v2 at *
  generalize I.exp (I.ln F * ((a + b * t ^ 4) * (t ^ 2)⁻¹)) = v3 at *
  have hE1' : I.exp (2 * p * q) = v3 * v1 := by rw [hE1]; field_simp
  have hE2' : I.exp (-(2 * p * q)) = v3 * v2 := by rw [hE2]; field_simp
  rw [hE1', hE2']
  push_cast
  field_simp
  ring

theorem rule81_complexCoefficients_v2fractional_real : CRule.HoldsFX rule81_complexCoefficients.heads
    rule81_complexCoefficients .real :=
  ⟨by simp [Supported, rule81_complexCoefficients.heads, Heads.erf],
    fun E hE => rule81_complexCoefficients_holdsF (PowerCalc.realWith E) (FunCalc.realWith E)
        (ExpBase.real E) (RootCalc.real E) (SignCalc.real E)
      (IsErf.real (by simp [rule81_complexCoefficients.heads]) hE)⟩

theorem rule81_complexCoefficients_v2fractional_complex : CRule.HoldsFX rule81_complexCoefficients.heads
    rule81_complexCoefficients .complex :=
  ⟨by simp [Supported, rule81_complexCoefficients.heads, Heads.erf],
    fun E hE => rule81_complexCoefficients_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E)
        (ExpBase.complex E) (RootCalc.complex E) (SignCalc.complex E)
      (IsErf.complex (by simp [rule81_complexCoefficients.heads]) hE)⟩

end OSR.Rubi.S2_3
