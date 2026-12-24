module

public import OSR.Rubi.C8.S8_3.Lemmas
public import OSR.Rubi.C8.S8_6.Lemmas
public import OSR.Rubi.C8.S8_9.Lemmas
public import OSR.Rubi.C8.S8_9.Lemmas2
public import OSR.Rubi.C8.S8_9.Proofs6
public import OSR.Rubi.C8.S8_9.Stated
public import OSR.Rubi.C8.S8_9.Stated3
public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Toolkit.ElementaryDerivatives
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 8.9 over ℂ: results with `ExpIntegralEi`, `Gamma[s, z]`, and `ln` of `ProductLog`

The integrand has a value where the argument of the function in the result is a negative real number.
There the result has no value, or jumps, so these points are left out (`offCutComplex`).  They contain
no open set, because the product logarithm is constant near no point (`Varies.productLog`). -/

namespace OSR.Rubi.S8_9

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem cpow_ne_zero_of {u : ℂ} (hu : u ≠ 0) (p : ℂ) : u ^ p ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero hu]
  exact Complex.exp_ne_zero _

private theorem complexPow (u p : ℂ) : PowerExt.complex.pow u p = u ^ p := rfl

private theorem withExt_exp (E : Ext ℂ) (z : ℂ) : (Interp.complex.withExt E).exp z = Complex.exp z := rfl

local notation "W" => Heads.complexProductLog

theorem _root_.OSR.Toolkit.Varies.productLog {t : ℂ} {z : ℂ → ℂ} (h : Varies t z)
    (hD : ∀ᶠ v in 𝓝 t, z v ∈ Heads.productLogPlane) : Varies t fun v => W (z v) := by
  obtain ⟨z', h⟩ := h
  refine ⟨fun v => 1 / (Complex.exp (W (z v)) * (1 + W (z v))) * z' v, ?_⟩
  filter_upwards [h, nhdsWithin_le_nhds hD] with v hv hDv
  exact ⟨(Heads.hasDerivAt_complexProductLog hDv).comp v hv.1, mul_ne_zero (one_div_ne_zero
    (mul_ne_zero (Complex.exp_ne_zero _) (Heads.one_add_complexProductLog_ne_zero hDv))) hv.2⟩

/-- `W (a v ^ n)` is constant near no point. -/
theorem varies_productLog_monomial {t a n : ℂ} (ha : a ≠ 0) (hn : n ≠ 0)
    (hp : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane ∨ (v ≠ 0 ∧ ∃ k : ℤ, n = k))
    (hD : ∀ᶠ v in 𝓝 t, a * v ^ n ∈ Heads.productLogPlane) : Varies t fun v => W (a * v ^ n) :=
  (((Varies.var t).pow hn hp).const_mul ha).productLog hD

/-- `Ei (k W(z))' = e^(k W) z' / (z (1 + W))`. -/
theorem hasDerivAt_ei_productLog {t k z' : ℂ} {z : ℂ → ℂ} (hz : HasDerivAt z z' t)
    (hD : z t ∈ Heads.productLogPlane) (hk : k * W (z t) ∈ Complex.slitPlane) :
    HasDerivAt (fun v => Heads.complexExpIntegralEi (k * W (z v)))
      (Complex.exp (W (z t)) ^ (-1 : ℤ) * Complex.exp (k * W (z t)) * z' /
        (W (z t) * (1 + W (z t)))) t := by
  have h0 := Complex.slitPlane_ne_zero hk
  have hk0 := left_ne_zero_of_mul h0
  have hW := right_ne_zero_of_mul h0
  refine ((Heads.hasDerivAt_complexExpIntegralEi hk).comp t
    (((Heads.hasDerivAt_complexProductLog hD).comp t hz).const_mul k)).congr_deriv ?_
  have h1 := Heads.one_add_complexProductLog_ne_zero hD
  have h2 := Complex.exp_ne_zero (W (z t))
  field_simp

/-- `v ^ m Γ(s + 1, k W) (c W) ^ p / (e^(m W) (k W) ^ s)` with `s = m + p`, `k = -(m + 1)`, and
`W = W(a v)`: the factors of `Γ` are locally constant. -/
theorem hasDerivAt_gamma_productLog {t a c m p : ℂ} (hm : m + 1 ≠ 0) (ha : a ≠ 0)
    (h1 : t ∈ Complex.slitPlane ∨ (t ≠ 0 ∧ ∃ k : ℤ, m = k))
    (hD : a * t ∈ Heads.productLogPlane)
    (hc : c * W (a * t) ∈ Complex.slitPlane ∨ (c * W (a * t) ≠ 0 ∧ ∃ k : ℤ, p = k))
    (hk : -(m + 1) * W (a * t) ∈ Complex.slitPlane) :
    HasDerivAt (fun v => v ^ m * complexIncompleteGamma (m + p + 1) (-(m + 1) * W (a * v)) *
        (c * W (a * v)) ^ p * (a * (m + 1) * Complex.exp (m * W (a * v)) *
          (-(m + 1) * W (a * v)) ^ (m + p))⁻¹)
      (t ^ m * (c * W (a * t)) ^ p * (1 + W (a * t))⁻¹) t := by
  have K := PowerCalc.complex
  have h0 := Complex.slitPlane_ne_zero hk
  have hW := right_ne_zero_of_mul h0
  have h2 := Heads.one_add_complexProductLog_ne_zero hD
  have hE := Complex.exp_ne_zero (W (a * t))
  have hzt := Heads.complexProductLog_mul_exp (a * t)
  have ht : t ≠ 0 := h1.elim Complex.slitPlane_ne_zero And.left
  have hw : HasDerivAt (fun v => W (a * v)) (W (a * t) / (t * (1 + W (a * t)))) t := by
    refine ((Heads.hasDerivAt_complexProductLog hD).comp t
      ((hasDerivAt_id' t).const_mul a)).congr_deriv ?_
    field_simp
    linear_combination -hzt
  have d1 : HasDerivAt (fun v : ℂ => v ^ m) (m * t ^ m / t) t := K.hasDerivAt_var h1
  have d2 : HasDerivAt (fun v => (c * W (a * v)) ^ p) _ t := K.hasDerivAt_comp' hc (hw.const_mul c)
  have d3 : HasDerivAt (fun v => (-(m + 1) * W (a * v)) ^ (m + p)) _ t :=
    K.hasDerivAt_comp' (.inl hk) (hw.const_mul (-(m + 1)))
  have d4 := (hasDerivAt_complexIncompleteGamma (a := m + p + 1) (.inl hk)).comp t
    (hw.const_mul (-(m + 1)))
  have d5 := (hw.const_mul m).cexp
  have e4 : Complex.exp (-(-(m + 1) * W (a * t))) =
      Complex.exp (m * W (a * t)) * Complex.exp (W (a * t)) := by
    rw [← Complex.exp_add]; ring_nf
  rw [add_sub_cancel_right, e4] at d4
  have hP : (-(m + 1) * W (a * t)) ^ (m + p) ≠ 0 := cpow_ne_zero_of h0 _
  have hF := Complex.exp_ne_zero (m * W (a * t))
  have hc0 : c * W (a * t) ≠ 0 := hc.elim Complex.slitPlane_ne_zero And.left
  have hc1 := left_ne_zero_of_mul hc0
  refine (((d1.fun_mul d4).fun_mul d2).fun_mul (((d5.const_mul (a * (m + 1))).fun_mul
    d3).fun_inv (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hm) hF) hP))).congr_deriv ?_
  simp only [Function.comp, complexPow]
  generalize complexIncompleteGamma (m + p + 1) _ = G
  generalize (-(m + 1) * W (a * t)) ^ (m + p) = Q at *
  generalize (c * W (a * t)) ^ p = R at *
  generalize t ^ m = T at *
  generalize Complex.exp (m * W (a * t)) = F at *
  generalize Complex.exp (W (a * t)) = X at *
  generalize W (a * t) = w at *
  have ha' : a = w * X / t := by field_simp; linear_combination -hzt
  subst ha'
  field_simp
  ring

/-- `Γ(p + 1, -W) (c W) ^ p / (b (-W) ^ p)` with `W = W(a + b v)`. -/
theorem hasDerivAt_gamma_productLog_linear {t a b c p : ℂ} (hb : b ≠ 0)
    (hD : a + b * t ∈ Heads.productLogPlane)
    (hc : c * W (a + b * t) ∈ Complex.slitPlane ∨ (c * W (a + b * t) ≠ 0 ∧ ∃ k : ℤ, p = k))
    (hk : -W (a + b * t) ∈ Complex.slitPlane) :
    HasDerivAt (fun v => complexIncompleteGamma (p + 1) (-W (a + b * v)) *
        (c * W (a + b * v)) ^ p * (b * (-W (a + b * v)) ^ p)⁻¹)
      ((c * W (a + b * t)) ^ p * (1 + W (a + b * t))⁻¹) t := by
  have K := PowerCalc.complex
  have h0 := Complex.slitPlane_ne_zero hk
  have hW := neg_ne_zero.1 h0
  have h2 := Heads.one_add_complexProductLog_ne_zero hD
  have hE := Complex.exp_ne_zero (W (a + b * t))
  have hw : HasDerivAt (fun v => W (a + b * v))
      (b / (Complex.exp (W (a + b * t)) * (1 + W (a + b * t)))) t := by
    refine ((Heads.hasDerivAt_complexProductLog hD).comp t
      (((hasDerivAt_id' t).const_mul b).const_add a)).congr_deriv ?_
    field_simp
  have d2 : HasDerivAt (fun v => (c * W (a + b * v)) ^ p) _ t := K.hasDerivAt_comp' hc (hw.const_mul c)
  have d3 : HasDerivAt (fun v => (-W (a + b * v)) ^ p) _ t := K.hasDerivAt_comp' (.inl hk) hw.fun_neg
  have d4 := (hasDerivAt_complexIncompleteGamma (a := p + 1) (.inl hk)).comp t hw.fun_neg
  rw [add_sub_cancel_right, neg_neg] at d4
  have hP : (-W (a + b * t)) ^ p ≠ 0 := cpow_ne_zero_of h0 _
  have hc0 : c * W (a + b * t) ≠ 0 := hc.elim Complex.slitPlane_ne_zero And.left
  have hc1 := left_ne_zero_of_mul hc0
  refine ((d4.fun_mul d2).fun_mul ((d3.const_mul b).fun_inv (mul_ne_zero hb hP))).congr_deriv ?_
  simp only [Function.comp, complexPow]
  generalize complexIncompleteGamma (p + 1) _ = G
  generalize (-W (a + b * t)) ^ p = Q at *
  generalize (c * W (a + b * t)) ^ p = R at *
  generalize Complex.exp (W (a + b * t)) = X at *
  generalize W (a + b * t) = w at *
  field_simp
  ring

/-- `a ^ p Ei(-p W(a v ^ n))` for an integer `p` with `m + n p = -1`. -/
theorem hasDerivAt_ei_productLog_monomial {t a n m d : ℂ} {p : ℤ} (hm : m + n * p = -1)
    (hd : d ≠ 0) (hn : n ≠ 0) (h1 : t ∈ Complex.slitPlane ∨ (t ≠ 0 ∧ ∃ k : ℤ, n = k))
    (hD : a * t ^ n ∈ Heads.productLogPlane) (hk : -(p : ℂ) * W (a * t ^ n) ∈ Complex.slitPlane) :
    HasDerivAt (fun v => a ^ p * Heads.complexExpIntegralEi (-(p : ℂ) * W (a * v ^ n)) * (d * n)⁻¹)
      (t ^ m * W (a * t ^ n) ^ p * (d * (1 + W (a * t ^ n)))⁻¹) t := by
  have ht : t ≠ 0 := h1.elim Complex.slitPlane_ne_zero And.left
  have hW := right_ne_zero_of_mul (Complex.slitPlane_ne_zero hk)
  have h2 := Heads.one_add_complexProductLog_ne_zero hD
  have hzt := Heads.complexProductLog_mul_exp (a * t ^ n)
  have hT : t ^ n ≠ 0 := cpow_ne_zero_of ht _
  have d1 : HasDerivAt (fun v : ℂ => a * v ^ n) (a * (n * t ^ n / t)) t :=
    (PowerCalc.complex.hasDerivAt_var h1).const_mul a
  refine (((hasDerivAt_ei_productLog d1 hD hk).const_mul (a ^ p)).mul_const (d * n)⁻¹).congr_deriv ?_
  have e1 : t ^ m = t⁻¹ * ((t ^ n) ^ p)⁻¹ := by
    rw [show m = -1 - n * p by linear_combination hm, Complex.cpow_sub _ _ ht, Complex.cpow_neg_one,
      Complex.cpow_mul_int, div_eq_mul_inv]
  have e2 : Complex.exp (-(p : ℂ) * W (a * t ^ n)) = (Complex.exp (W (a * t ^ n)) ^ p)⁻¹ := by
    rw [neg_mul, Complex.exp_neg, Complex.exp_int_mul]
  have hX := Complex.exp_ne_zero (W (a * t ^ n))
  have e3 : a ^ p * (t ^ n) ^ p = W (a * t ^ n) ^ p * Complex.exp (W (a * t ^ n)) ^ p := by
    rw [← mul_zpow, ← mul_zpow, hzt]
  rw [e1, e2, zpow_neg_one]
  have h3 := zpow_ne_zero p hX
  have h4 := zpow_ne_zero p hT
  have h5 : a * t ^ n = W (a * t ^ n) * Complex.exp (W (a * t ^ n)) := hzt.symm
  generalize W (a * t ^ n) = w at *
  generalize Complex.exp w = X at *
  generalize t ^ n = T at *
  generalize X ^ p = Xp at *
  generalize w ^ p = wp at *
  generalize T ^ p = Tp at *
  generalize a ^ p = ap at *
  field_simp
  linear_combination a * T * e3 + wp * Xp * h5

/-- What a rule over ℂ off its cuts has to show, in terms of `ℂ`. -/
theorem holdsFX_offCut_antideriv {hs : List HeadSem} {r : CRule} {e : Expr}
    (hr : r = { r with shape := .antideriv, x := "x", excluded := [], offCutComplex := [e] })
    (hsup : Supported HeadSem.complex hs)
    (h : ∀ E : Ext ℂ, E.Admits HeadSem.complex hs → ∀ env : String → ℂ,
      (∀ c ∈ r.conditions, CondF (Interp.complex.withExt E) (PowerExt.complexWith E) env c) → ∀ t : ℂ,
      (∀ᶠ v in 𝓝 t, DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E)
        (Function.update env "x" v) r.body) →
      ((∀ᶠ v in 𝓝 t, DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E)
        (Function.update env "x" v) e) ∧ Varies t fun v => evalF (Interp.complex.withExt E)
          (PowerExt.complexWith E) (Function.update env "x" v) e) ∧
      ((∀ᶠ v in 𝓝 t, evalF (Interp.complex.withExt E) (PowerExt.complexWith E)
        (Function.update env "x" v) e ∈ Complex.slitPlane) →
        (∀ᶠ v in 𝓝 t, DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E)
          (Function.update env "x" v) r.result) ∧
        HasDerivAt (fun v => evalF (Interp.complex.withExt E) (PowerExt.complexWith E)
            (Function.update env "x" v) r.result)
          (evalF (Interp.complex.withExt E) (PowerExt.complexWith E)
            (Function.update env "x" t) r.body) t)) : r.HoldsFX hs .complex := by
  rw [hr]
  refine ⟨hsup, fun E hE => ⟨cutThin_of_varies fun env hcs t hF e' he => ?_,
    antiderivHoldsUnderF_cutAway half_complex fun env hcs t hF => ?_⟩⟩
  · obtain rfl := List.mem_singleton.1 he
    exact (h E hE env hcs t hF).1
  · exact (h E hE env hcs t (hF.mono fun v hv => hv.1)).2
      (hF.mono fun v hv => (hv.2 e (List.mem_singleton.2 rfl)).2)

/-- RUBI 8.9 #14, over ℂ off the cut of `Ei`. -/
theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex := by
  refine holdsFX_offCut_antideriv rfl
    (by simp [Supported, rule14.heads, Heads.productLog, Heads.expIntegralEi]) fun E hE env hcs t hF => ?_
  have K := PowerCalc.complexWith E
  have wc := ProductLogCalc.complex (E := E) (hE.single (by simp [rule14.heads]))
  have ei := S8_3.expIntegralEiCalc_complex (E := E) (hE.single (by simp [rule14.heads]))
  simp [rule14, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, wc.head, wc.dom, ei.head,
    ei.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb, hd⟩ := hcs
  obtain ⟨hD, -⟩ := hF
  refine ⟨⟨hD, (((Varies.var t).const_mul hb).const_add a).productLog hD⟩, fun hS => ⟨⟨⟨hD, hS⟩,
    .inl ⟨hb, hd⟩⟩, ?_⟩⟩
  have hDt := hD.self_of_nhds
  have hw := Complex.slitPlane_ne_zero hS.self_of_nhds
  have hw1 := Heads.one_add_complexProductLog_ne_zero hDt
  have hX := Complex.exp_ne_zero (W (a + b * t))
  have H := hasDerivAt_ei_productLog (k := 1) (((hasDerivAt_id' t).const_mul b).const_add a) hDt
    (by simpa using hS.self_of_nhds)
  simp only [one_mul] at H
  refine (H.mul_const (d⁻¹ * b⁻¹)).congr_deriv ?_
  rw [show d + d * W (a + b * t) = d * (1 + W (a + b * t)) by ring]
  field_simp

/-- RUBI 8.9 #18, over ℂ off the cut of `Γ(p + 1, z)` and `z ^ p`. -/
theorem rule18_v2fractional_complex : CRule.HoldsFX rule18.heads rule18 .complex := by
  refine holdsFX_offCut_antideriv rfl
    (by simp [Supported, rule18.heads, Heads.productLog, Heads.incompleteGamma]) fun E hE env hcs t hF => ?_
  have K := PowerCalc.complexWith E
  have wc := ProductLogCalc.complex (E := E) (hE.single (by simp [rule18.heads]))
  have gc := S8_6.IncompleteGammaCalc.complex (E := E) (hE.single (by simp [rule18.heads]))
  simp [rule18, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, wc.head, wc.dom, gc.head,
    gc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d at *
  casesm* _ ∧ _
  have hD : ∀ᶠ x in 𝓝 t, a + b * x ∈ Heads.productLogPlane := ‹_›
  have hp : ∀ᶠ x in 𝓝 t, (PowerExt.complexWith E).powDefined (c * W (a + b * x)) p := ‹_›
  have hb : b ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  have hV := (((Varies.var t).const_mul hb).const_add a).productLog hD
  refine ⟨⟨hD, (hV.const_mul (neg_ne_zero.2 one_ne_zero)).congr fun v => by simp⟩, fun hS => ?_⟩
  have h2 : ∀ᶠ x in 𝓝 t, -W (a + b * x) ∈ GammaDomain (p + 1) := hS.mono fun x h => .inl h
  have h3 : ∀ᶠ x in 𝓝 t, (PowerExt.complexWith E).powDefined (-W (a + b * x)) p :=
    hS.mono fun x h => .inl h
  have h4 : ∀ᶠ x in 𝓝 t, (PowerExt.complexWith E).pow (-W (a + b * x)) p ≠ 0 := hS.mono fun x h => by
    simpa [PowerExt.complexWith, Complex.cpow_eq_zero_iff] using
      fun h0 => absurd h0 (neg_ne_zero.1 (Complex.slitPlane_ne_zero h))
  have h6 : ∀ᶠ x in 𝓝 t, (¬b = 0 ∧ ¬d = 0) ∧ ¬(PowerExt.complexWith E).pow (-W (a + b * x)) p = 0 ∨
      (PowerExt.complexWith E).powDefined (b * d * (PowerExt.complexWith E).pow (-W (a + b * x)) p) (-1) :=
    h4.mono fun x h => .inl ⟨⟨hb, hd⟩, h⟩
  refine ⟨by from_hyps, ?_⟩
  refine ((hasDerivAt_gamma_productLog_linear hb hD.self_of_nhds hp.self_of_nhds
    hS.self_of_nhds).mul_const d⁻¹).congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall fun v => ?_)
  · rw [show d + d * W (a + b * t) = d * (1 + W (a + b * t)) by ring, mul_inv]
    simp only [PowerExt.complexWith]
    ring
  · simp only [PowerExt.complexWith, mul_inv]
    ring

/-- RUBI 8.9 #42, over ℂ off the cut of `Γ(m + p + 1, z)` and `z ^ (m + p)`. -/
theorem rule42_v2fractional_complex : CRule.HoldsFX rule42.heads rule42 .complex := by
  refine holdsFX_offCut_antideriv rfl
    (by simp [Supported, rule42.heads, Heads.productLog, Heads.incompleteGamma]) fun E hE env hcs t hF => ?_
  have K := PowerCalc.complexWith E
  have wc := ProductLogCalc.complex (E := E) (hE.single (by simp [rule42.heads]))
  have gc := S8_6.IncompleteGammaCalc.complex (E := E) (hE.single (by simp [rule42.heads]))
  simp [rule42, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, wc.head, wc.dom, gc.head, gc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "m" = m at *
  casesm* _ ∧ _
  have hD : ∀ᶠ x in 𝓝 t, a * x ∈ Heads.productLogPlane := ‹_›
  have hm : ∀ᶠ x in 𝓝 t, (PowerExt.complexWith E).powDefined x m := ‹_›
  have ha : a ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  have hm1 : m + 1 ≠ 0 := fun h => ‹¬m = -1› (by linear_combination h)
  have hp : ∀ᶠ x in 𝓝 t, (PowerExt.complexWith E).powDefined (c * W (a * x)) p := ‹_›
  have e0 : -1 + -m = -(m + 1) := by ring
  rw [e0]
  refine ⟨⟨hD, (((Varies.var t).const_mul ha).productLog hD).const_mul (neg_ne_zero.2 hm1)⟩, fun hS => ?_⟩
  have h2 : ∀ᶠ x in 𝓝 t, -(m + 1) * W (a * x) ∈ GammaDomain (m + p + 1) := hS.mono fun x h => .inl h
  have h3 : ∀ᶠ x in 𝓝 t, (PowerExt.complexWith E).powDefined (-(m + 1) * W (a * x)) (m + p) :=
    hS.mono fun x h => .inl h
  have h6 : ∀ᶠ x in 𝓝 t, (((¬a = 0 ∧ ¬d = 0) ∧ ¬m + 1 = 0) ∧
      ¬(Interp.complex.withExt E).exp (m * W (a * x)) = 0) ∧
      ¬(PowerExt.complexWith E).pow (-(m + 1) * W (a * x)) (m + p) = 0 ∨
      (PowerExt.complexWith E).powDefined (a * d * (m + 1) * (Interp.complex.withExt E).exp (m * W (a * x)) *
        (PowerExt.complexWith E).pow (-(m + 1) * W (a * x)) (m + p)) (-1) :=
    hS.mono fun x h => .inl ⟨⟨⟨⟨ha, hd⟩, hm1⟩, Complex.exp_ne_zero _⟩,
      cpow_ne_zero_of (Complex.slitPlane_ne_zero h) _⟩
  refine ⟨by from_hyps, ?_⟩
  refine ((hasDerivAt_gamma_productLog hm1 ha hm.self_of_nhds hD.self_of_nhds hp.self_of_nhds
    hS.self_of_nhds).mul_const d⁻¹).congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall fun v => ?_)
  · rw [show d + d * W (a * t) = d * (1 + W (a * t)) by ring, mul_inv]
    simp only [PowerExt.complexWith]
    ring
  · simp only [PowerExt.complexWith, withExt_exp, mul_inv]
    ring

/-- RUBI 8.9 #32, over ℂ off the cut of `Γ(m + 1, z)` and `z ^ m`. -/
theorem rule32_v2fractional_complex : CRule.HoldsFX rule32.heads rule32 .complex := by
  refine holdsFX_offCut_antideriv rfl
    (by simp [Supported, rule32.heads, Heads.productLog, Heads.incompleteGamma]) fun E hE env hcs t hF => ?_
  have K := PowerCalc.complexWith E
  have wc := ProductLogCalc.complex (E := E) (hE.single (by simp [rule32.heads]))
  have gc := S8_6.IncompleteGammaCalc.complex (E := E) (hE.single (by simp [rule32.heads]))
  simp [rule32, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, wc.head, wc.dom, gc.head, gc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "d" = d, env "m" = m at *
  casesm* _ ∧ _
  have hD : ∀ᶠ x in 𝓝 t, a * x ∈ Heads.productLogPlane := ‹_›
  have hm : ∀ᶠ x in 𝓝 t, (PowerExt.complexWith E).powDefined x m := ‹_›
  have ha : a ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  have hm1 : m + 1 ≠ 0 := fun h => ‹∀ x : ℤ, ¬(Interp.complex.withExt E).toInt? m = some x› (-1)
    (((Interp.complex.withExt E).toInt?_eq _ _).2 (by
    push_cast
    linear_combination h))
  have e0 : -1 + -m = -(m + 1) := by ring
  rw [e0]
  refine ⟨⟨hD, (((Varies.var t).const_mul ha).productLog hD).const_mul (neg_ne_zero.2 hm1)⟩, fun hS => ?_⟩
  have h2 : ∀ᶠ x in 𝓝 t, -(m + 1) * W (a * x) ∈ GammaDomain (m + 1) := hS.mono fun x h => .inl h
  have h3 : ∀ᶠ x in 𝓝 t, (PowerExt.complexWith E).powDefined (-(m + 1) * W (a * x)) (m) :=
    hS.mono fun x h => .inl h
  have h6 : ∀ᶠ x in 𝓝 t, (((¬a = 0 ∧ ¬d = 0) ∧ ¬m + 1 = 0) ∧
      ¬(Interp.complex.withExt E).exp (m * W (a * x)) = 0) ∧
      ¬(PowerExt.complexWith E).pow (-(m + 1) * W (a * x)) m = 0 ∨
      (PowerExt.complexWith E).powDefined (a * d * (m + 1) * (Interp.complex.withExt E).exp (m * W (a * x)) *
        (PowerExt.complexWith E).pow (-(m + 1) * W (a * x)) m) (-1) :=
    hS.mono fun x h => .inl ⟨⟨⟨⟨ha, hd⟩, hm1⟩, Complex.exp_ne_zero _⟩,
      cpow_ne_zero_of (Complex.slitPlane_ne_zero h) _⟩
  refine ⟨by from_hyps, ?_⟩
  refine ((hasDerivAt_gamma_productLog (c := 1) (p := 0) hm1 ha hm.self_of_nhds hD.self_of_nhds
    (.inr ⟨by simpa using right_ne_zero_of_mul (Complex.slitPlane_ne_zero hS.self_of_nhds), 0, by simp⟩)
    hS.self_of_nhds).mul_const d⁻¹).congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall fun v => ?_)
  · rw [show d + d * W (a * t) = d * (1 + W (a * t)) by ring, mul_inv]
    simp only [PowerExt.complexWith, Complex.cpow_zero]
    ring
  · simp only [PowerExt.complexWith, withExt_exp, mul_inv, add_zero, Complex.cpow_zero]
    ring

/-- RUBI 8.9 #33, over ℂ off the cut of `ln` in the result. -/
theorem rule33_v2fractional_complex : CRule.HoldsFX rule33.heads rule33 .complex := by
  refine holdsFX_offCut_antideriv rfl
    (by simp [Supported, rule33.heads, Heads.productLog]) fun E hE env hcs t hF => ?_
  have K := PowerCalc.complexWith E
  have wc := ProductLogCalc.complex (E := E) (hE.single (by simp [rule33.heads]))
  simp [rule33, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "n" = n, env "d" = d at *
  casesm* _ ∧ _
  have hd : d ≠ 0 := ‹_›
  have ha : a ≠ 0 := ‹_›
  have hn0 : n ≠ 0 := ‹_›
  have hn : ∀ᶠ x in 𝓝 t, (PowerExt.complexWith E).powDefined x n := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, a * (PowerExt.complexWith E).pow x n ∈ Heads.productLogPlane := ‹_›
  refine ⟨⟨⟨hn, hD⟩, varies_productLog_monomial ha hn0 hn hD⟩, fun hS => ⟨⟨⟨⟨hn, hD⟩,
    hS.mono fun x h => Complex.slitPlane_ne_zero h⟩, .inl ⟨hd, hn0⟩⟩, ?_⟩⟩
  have hw := Complex.slitPlane_ne_zero hS.self_of_nhds
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  have hz := wc.arg_ne _ hD.self_of_nhds hw
  have h1 := wc.one_add_ne _ hD.self_of_nhds
  refine (((Complex.hasDerivAt_log hS.self_of_nhds).comp t ((wc.deriv _ hD.self_of_nhds hw).comp t
    ((K.hasDerivAt_var hn.self_of_nhds).const_mul a))).mul_const (n⁻¹ * d⁻¹)).congr_deriv ?_
  have hT := right_ne_zero_of_mul hz
  rw [show d + d * W (a * (PowerExt.complexWith E).pow t n) =
    d * (1 + W (a * (PowerExt.complexWith E).pow t n)) by ring]
  field_simp

/-- RUBI 8.9 #23, over ℂ off the cut of `Ei`. -/
theorem rule23_v2fractional_complex : CRule.HoldsFX rule23.heads rule23 .complex := by
  refine holdsFX_offCut_antideriv rfl
    (by simp [Supported, rule23.heads, Heads.productLog, Heads.expIntegralEi]) fun E hE env hcs t hF => ?_
  have K := PowerCalc.complexWith E
  have wc := ProductLogCalc.complex (E := E) (hE.single (by simp [rule23.heads]))
  have ei := S8_3.expIntegralEiCalc_complex (E := E) (hE.single (by simp [rule23.heads]))
  simp [rule23, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, wc.head, wc.dom, ei.head, ei.dom,
    (Interp.complex.withExt E).toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "n" = n, env "p" = p, env "d" = d at *
  casesm* _ ∧ _
  obtain ⟨k, rfl⟩ := ‹∃ k : ℤ, p = k›
  have hD : ∀ᶠ x in 𝓝 t, a * (PowerExt.complexWith E).pow x n ∈ Heads.productLogPlane := ‹_›
  have hn : ∀ᶠ x in 𝓝 t, (PowerExt.complexWith E).powDefined x n := ‹_›
  have hd : d ≠ 0 := ‹_›
  have ha : a ≠ 0 := ‹_›
  have hn0 : n ≠ 0 := ‹_›
  have hk0 : (k : ℂ) ≠ 0 := ‹_›
  have hA : (PowerExt.complexWith E).powDefined a k := .inr ⟨ha, k, rfl⟩
  refine ⟨⟨⟨hn, hD⟩, ((varies_productLog_monomial ha hn0 hn hD).const_mul (neg_ne_zero.2 hk0)).congr
    fun v => by simp only [neg_mul]; rfl⟩, fun hS => ⟨⟨⟨hA, ⟨hn, hD⟩, hS⟩, .inl ⟨hd, hn0⟩⟩, ?_⟩⟩
  refine (hasDerivAt_ei_productLog_monomial (m := 0) (by rw [zero_add]; exact ‹n * (k : ℂ) = -1›) hd hn0
    hn.self_of_nhds hD.self_of_nhds (by rw [neg_mul]; exact hS.self_of_nhds)).congr_deriv ?_ |>.congr_of_eventuallyEq
      (.of_forall fun v => ?_)
  · simp only [PowerExt.complexWith, Complex.cpow_intCast, mul_add, mul_one, Complex.cpow_zero, one_mul]
  · simp only [PowerExt.complexWith, Complex.cpow_intCast, mul_inv, neg_mul]
    ring

/-- RUBI 8.9 #37, over ℂ off the cut of `Ei`. -/
theorem rule37_v2fractional_complex : CRule.HoldsFX rule37.heads rule37 .complex := by
  refine holdsFX_offCut_antideriv rfl
    (by simp [Supported, rule37.heads, Heads.productLog, Heads.expIntegralEi]) fun E hE env hcs t hF => ?_
  have K := PowerCalc.complexWith E
  have wc := ProductLogCalc.complex (E := E) (hE.single (by simp [rule37.heads]))
  have ei := S8_3.expIntegralEiCalc_complex (E := E) (hE.single (by simp [rule37.heads]))
  simp [rule37, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, wc.head, wc.dom, ei.head, ei.dom,
    (Interp.complex.withExt E).toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "n" = n, env "p" = p, env "d" = d, env "m" = m at *
  casesm* _ ∧ _
  obtain ⟨k, rfl⟩ := ‹∃ k : ℤ, p = k›
  have hD : ∀ᶠ x in 𝓝 t, a * (PowerExt.complexWith E).pow x n ∈ Heads.productLogPlane := ‹_›
  have hn : ∀ᶠ x in 𝓝 t, (PowerExt.complexWith E).powDefined x n := ‹_›
  have hd : d ≠ 0 := ‹_›
  have ha : a ≠ 0 := ‹_›
  have hn0 : n ≠ 0 := ‹_›
  have hk0 : (k : ℂ) ≠ 0 := ‹_›
  have hA : (PowerExt.complexWith E).powDefined a k := .inr ⟨ha, k, rfl⟩
  refine ⟨⟨⟨hn, hD⟩, ((varies_productLog_monomial ha hn0 hn hD).const_mul (neg_ne_zero.2 hk0)).congr
    fun v => by simp only [neg_mul]; rfl⟩, fun hS => ⟨⟨⟨hA, ⟨hn, hD⟩, hS⟩, .inl ⟨hd, hn0⟩⟩, ?_⟩⟩
  refine (hasDerivAt_ei_productLog_monomial ‹m + n * (k : ℂ) = -1› hd hn0 hn.self_of_nhds hD.self_of_nhds
    (by rw [neg_mul]; exact hS.self_of_nhds)).congr_deriv ?_ |>.congr_of_eventuallyEq
      (.of_forall fun v => ?_)
  · simp only [PowerExt.complexWith, Complex.cpow_intCast, mul_add, mul_one]
  · simp only [PowerExt.complexWith, Complex.cpow_intCast, mul_inv, neg_mul]
    ring

end

end OSR.Rubi.S8_9
