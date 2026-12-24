module

public import OSR.Rubi.C2.S2_3.Stated2
public import OSR.Rubi.C2.S2_3.Stated7
public import OSR.Toolkit.ExponentialRules
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReadsDerivative

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: `F ^ u` times a function that makes the integrand a derivative -/

namespace OSR.Rubi.S2_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- RUBI 2.3 #105 -/
theorem rule106_holdsF (K : PowerCalc I P) (C : FunCalc I) (B : ExpBase I P) (hD : ReadsDerivative I) :
    AntiderivHoldsUnderF I P "x" rule106.conditions rule106.body rule106.result := by
  intro env hcs t hF
  clear hcs
  simp [rule106, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, evalBodies, eval, evalArgs, Defined,
    DefinedArgs, DefinedSomewhere, K.pow_neg_one, hD.val, hD.dom,
    -eventually_and, -mul_inv_rev] at hF ⊢
  have h := hF.self_of_nhds
  have h1 := h.1.2.2.1.2.1.self_of_nhds.2.1.2.2
  have hL := h.1.2.2.1.2.1.self_of_nhds.2.2
  have hy := h.1.2.2.2.2.elim id (K.ne_zero _ _)
  refine ⟨hF.mono fun v h => ?_, ?_⟩
  · have h3 := h.1.2.2.1.2.1.self_of_nhds
    exact ⟨h.1.1, h3.1, h3.2.1, .inl h3.2.2⟩
  · refine ((B.deriv_pow C h1.2.hasDerivAt (hF.mono fun v h => h.1.1.2)).mul
      h.1.2.2.1.2.2.hasDerivAt).congr_deriv ?_
    generalize deriv (fun v => I.ext.fn "v" [v] * I.ext.fn "y" [v] *
      (I.ln (env "F") * deriv (fun v => I.ext.fn "u" [v]) v)⁻¹) t = D
    have h4 := hL.1
    have h5 := hL.2
    field_simp

/-- The leading coefficient of a polynomial with a degree is not 0. -/
theorem leading_ne_zero {E : Ext 𝕜} (hC : E.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : E.Gives Heads.exponent.sym Heads.exponMeaning) {f : PFun 𝕜}
    (h : E.bindDefined Heads.exponent.sym [f] []) :
    E.bind Heads.coefficient.sym [f.val] [E.bind Heads.exponent.sym [f.val] []] ≠ 0 := by
  have h1 := (hX.2 _ _).1 h
  rw [(coeff_eq hC h1.1 _ (expon_eq hX f)).2]
  exact Polynomial.leadingCoeff_ne_zero.2 h1.2

/-- RUBI 2.3 #106 -/
theorem rule107_holdsF (K : PowerCalc I P) (C : FunCalc I) (B : ExpBase I P)
    (hD : ReadsDerivative I)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning)
    (hI : I.ext.Gives Heads.identity.sym Heads.identityMeaning) :
    AntiderivHoldsUnderF I P "x" rule107.conditions rule107.body rule107.result := by
  intro env hcs t hF
  simp only [rule107, List.forall_mem_cons, condF_pred] at hcs
  obtain ⟨⟨-, -, hu⟩, ⟨-, -, hv⟩, ⟨-, -, hw⟩, hn, ⟨-, -, hid⟩, -⟩ := hcs
  simp [CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, evalBodies, eval, evalArgs,
    Defined, DefinedArgs, DefinedSomewhere, rule107, K.pow_neg_one, hD.val, hD.dom, -eventually_and] at hu hv hw hn hid hF ⊢
  obtain ⟨pu, hu⟩ := (hP _ _).1 hu
  obtain ⟨pv, hv⟩ := (hP _ _).1 hv
  replace hid := (hI _ _).1 hid
  have hz := leading_ne_zero hC hX hn.2.1.2
  simp only [Heads.coefficient, Heads.exponent] at hz
  have h0 := hF.self_of_nhds
  have h1 := hid t
  have du : DifferentiableAt 𝕜 (fun v => I.ext.fn "u" [v]) t := h1.2.1.1.1.2.2.2
  have dv : DifferentiableAt 𝕜 (fun v => I.ext.fn "v" [v]) t := h1.2.1.1.2.2.2
  refine ⟨hF.mono fun v h => ?_, ?_⟩
  · have h2 := hid v
    exact ⟨⟨⟨h2.2.1.2, h2.1.2, .inl hz⟩, h.1.1⟩, h.1.2.1, K.defined_add_one h.1.2.2⟩
  · have h3 := ((B.deriv_pow C du.hasDerivAt (hF.mono fun v h => h.1.1.2)).mul
      (deriv_pow_comp K dv.hasDerivAt (K.defined_add_one h0.1.2.2)))
    have h4 := h1.2.2
    simp only at h4
    have hv0 := K.ne_zero _ _ h0.1.2.2
    have h5 := K.pow_add_one (env "n") hv0
    clear hid hn h1 hF hP hC hX hI hu hv hw hD
    generalize deriv (fun v => I.ext.fn "v" [v]) t = v' at *
    generalize deriv (fun v => I.ext.fn "u" [v]) t = u' at *
    generalize I.ext.bind ⟨"rubi1", "Coeff"⟩ [fun v => I.ext.fn "w" [v]]
      [I.ext.bind ⟨"rubi1", "Expon"⟩ [fun v => I.ext.fn "w" [v]] []] = c at *
    generalize I.ext.bind ⟨"rubi1", "Coeff"⟩ _ [I.ext.bind ⟨"rubi1", "Expon"⟩ _ []] = z at *
    have h6 := (h3.const_mul (c * z⁻¹)).congr_of_eventuallyEq
      (.of_forall fun v => (mul_assoc (c * z⁻¹) (P.pow (env "F") (I.ext.fn "u" [v]))
        (P.pow (I.ext.fn "v" [v]) (env "n" + 1))))
    refine h6.congr_deriv ?_
    rw [h5]
    field_simp
    linear_combination -P.pow (env "F") (I.ext.fn "u" [t]) * P.pow (I.ext.fn "v" [t]) (env "n") * h4

theorem rule106_v2fractional_real : rule106.HoldsFX rule106.heads .real :=
  ⟨by simp [Supported, rule106.heads, Heads.derivative], fun E hE =>
    rule106_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (ExpBase.real E)
      (readsDerivative_real (by simp [rule106.heads]) hE)⟩

theorem rule106_v2fractional_complex : rule106.HoldsFX rule106.heads .complex :=
  ⟨by simp [Supported, rule106.heads, Heads.derivative], fun E hE =>
    rule106_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (ExpBase.complex E)
      (readsDerivative_complex (by simp [rule106.heads]) hE)⟩

theorem rule107_v2fractional_real : rule107.HoldsFX rule107.heads .real :=
  ⟨by simp [Supported, rule107.heads, Heads.derivative, Heads.polyQ, Heads.coefficient, Heads.exponent,
      Heads.identity], fun E hE =>
    rule107_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (ExpBase.real E)
      (readsDerivative_real (by simp [rule107.heads]) hE) (hE Heads.polyQ (by simp [rule107.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule107.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule107.heads]) _ rfl)
      (hE Heads.identity (by simp [rule107.heads]) _ rfl)⟩

theorem rule107_v2fractional_complex : rule107.HoldsFX rule107.heads .complex :=
  ⟨by simp [Supported, rule107.heads, Heads.derivative, Heads.polyQ, Heads.coefficient, Heads.exponent,
      Heads.identity], fun E hE =>
    rule107_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (ExpBase.complex E)
      (readsDerivative_complex (by simp [rule107.heads]) hE) (hE Heads.polyQ (by simp [rule107.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule107.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule107.heads]) _ rfl)
      (hE Heads.identity (by simp [rule107.heads]) _ rfl)⟩

end OSR.Rubi.S2_3
