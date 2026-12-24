module

public import OSR.Rubi.C2.S2_3.Stated
public import OSR.Rubi.C2.S2_3.Stated2
public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.ExponentialRules
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionExponent
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: rules with a closed form, and reductions -/

namespace OSR.Rubi.S2_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The derivative of `(c + d x)^p F^(a + b (c + d x)^n)`. -/
theorem deriv_pow_mul_exp (K : PowerCalc I P) (C : FunCalc I) (B : ExpBase I P)
    {F a b c d n p t : 𝕜} (hp : P.powDefined (c + d * t) p) (hn : P.powDefined (c + d * t) n)
    (h : ∀ᶠ v in 𝓝 t, P.powDefined F (a + b * P.pow (c + d * v) n)) :
    HasDerivAt (fun v => P.pow (c + d * v) p * P.pow F (a + b * P.pow (c + d * v) n))
      (d * P.pow (c + d * t) p / (c + d * t) * P.pow F (a + b * P.pow (c + d * t) n) *
        (p + b * n * I.ln F * P.pow (c + d * t) n)) t :=
  ((deriv_monomial K hp).fun_mul
    (B.deriv_pow C (((deriv_monomial K hn).const_mul b).const_add a) h)).congr_deriv (by ring)

/-- RUBI 2.3 #13 -/
theorem rule15_holdsF (K : PowerCalc I P) (A : PowerAlg I P) (C : FunCalc I) (B : ExpBase I P) :
    AntiderivHoldsUnderF I P "x" rule15.conditions rule15.body rule15.result := by
  intro env hcs t hF
  simp [rule15, CondF, DefinedF, evalF, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨rfl, hde, hb, hf, hn, h1⟩ := hcs
  have hE := hF.mono fun _ h => h.1
  have hC := hF.mono fun _ h => h.2.1
  have hU := hF.mono fun _ h => h.2.2
  have hC0 := hC.self_of_nhds
  have hu := K.ne_zero _ _ hC0
  have hz := K.ne_zero _ _ hE.self_of_nhds
  have hd : d ≠ 0 := by
    rintro rfl
    have : c = 0 := by simpa [hf] using hde
    simp [this] at hu
  have hX := B.monomial K A hb hd hn hC0 hU
  have hL := B.ln_ne _ hX.1 h1
  have hE' := hE.mono fun v h => K.defined_add_one h
  simp only [neg_add_cancel_right] at hE'
  have hN := A.ne_zero _ _ hC0
  refine ⟨?_, ?_⟩
  · filter_upwards [hE', hC, hU] with v h1 h2 h3
    have h4 := A.ne_zero _ _ h2
    have := hX.1
    simp [*]
  · have d1 := deriv_monomial K hC0
    have dE := HasExp.deriv C hX ((d1.const_mul b).const_add a)
    have dN := ((((d1.const_mul (b * f * n))).mul_const (I.ln F)).fun_inv (by simp [hb, hf, hn, hL, hN]))
    refine (((K.hasDerivAt_affine hE'.self_of_nhds).fun_mul dE).fun_mul dN).congr_deriv ?_
    rw [K.pow_add_neg_one n hz]
    have hef : e + f * t = f / d * (c + d * t) := by
      field_simp
      linear_combination hde
    generalize P.pow (e + f * t) n = V
    generalize P.pow F _ = W
    generalize P.pow (c + d * t) n = Y at *
    rw [hef] at hz ⊢
    generalize c + d * t = z at *
    field_simp
    ring

/-- RUBI 2.3 #1 -/
theorem listRule1_holdsF (K : PowerCalc I P) (C : FunCalc I) (B : ExpBase I P) :
    AntiderivHoldsUnderF I P "x" listRule1.conditions listRule1.body listRule1.result := by
  intro env hcs t hF
  simp [listRule1, CondF, DefinedF, evalF, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hc, hb, hn, h1⟩ := hcs
  have hl : HasDerivAt (fun v => c * (a + b * v)) (c * b) t :=
    (hasStrictDerivAt_affine a b t).hasDerivAt.const_mul c
  have hX : HasExp I P F := B.of_deriv hl (by simp [hb, hc]) (hF.mono fun _ h => h.1)
  have hL := B.ln_ne _ hX.1 h1
  have h0 : b * c * n * I.ln F ≠ 0 := by simp [hb, hc, hn, hL]
  refine ⟨hF.mono fun v h => ?_, ?_⟩
  · have := hX.1
    simp [*]
  have hE := HasExp.deriv C hX hl
  refine ((deriv_pow_comp K hE hF.self_of_nhds.2).mul_const _).congr_deriv ?_
  have h2 := HasExp.ne_zero C hX (c * (a + b * t))
  field_simp

open Toolkit.Statements in
/-- RUBI 2.3 #98, release 4.17.3 -/
theorem rule98_holdsF (K : PowerCalc I P) (A : PowerAlg I P) (C : FunCalc I) (B : ExpBase I P) :
    AntiderivHoldsUnderF I P "x" rule98.conditions rule98.body rule98.result := by
  intro env hcs t hF
  simp [rule98, lp47NestedExponential_input, lp47NestedExponential_mul, lp47NestedExponential_den,
    lp47NestedExponential_v, Toolkit.Statements.u, CondF, DefinedF, evalF, K.pow_neg_one,
    -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m,
    env "n" = n at *
  obtain ⟨hmn, hd, hc, hb, hn, hm, h1⟩ := hcs
  have h0 := hF.self_of_nhds
  have hu := K.ne_zero _ _ h0.1.1
  have hN := A.ne_zero _ _ h0.1.1
  have hW := A.ne_zero _ _ h0.1.2
  have d1 := deriv_pow_comp K ((deriv_monomial K h0.1.1).const_mul c) h0.1.2
  have d2 : HasDerivAt (fun v => P.pow (c * P.pow (a + b * v) n) m)
      (b * P.pow (c * P.pow (a + b * t) n) m / (a + b * t)) t := d1.congr_deriv (by
    field_simp
    linear_combination hmn)
  have hX : HasExp I P F := B.of_deriv (d2.const_mul d) (by simp [hd, hb, hW, hu])
    (hF.mono fun _ h => h.2)
  have hL := B.ln_ne _ hX.1 h1
  refine ⟨hF.mono fun v h => ?_, ?_⟩
  · have := A.ne_zero _ _ h.1.2
    have := hX.1
    simp [*]
  · have hl := (hasStrictDerivAt_affine a b t).hasDerivAt
    refine ((hl.fun_mul (HasExp.deriv C hX (d2.const_mul d))).fun_mul
      (((d2.const_mul (b * d)).mul_const (I.ln F)).fun_inv (by simp [hb, hd, hL, hW]))).congr_deriv ?_
    generalize P.pow F _ = V
    generalize P.pow (c * P.pow (a + b * t) n) m = W at *
    generalize a + b * t = z at *
    field_simp
    ring

/-- RUBI 2.3 #16 and #17 -/
theorem rule18_holdsF (K : PowerCalc I P) (A : PowerAlg I P) (C : FunCalc I) (B : ExpBase I P) :
    AntiderivRecHoldsF I P "x" rule18.conditions rule18.body rule18.result rule18.integrals := by
  intro env hcs t hF
  simp [rule18, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m,
    env "n" = n at *
  obtain ⟨hb, hd, hn, h1⟩ := hcs
  have h0 := hF.self_of_nhds
  have hX := B.monomial K A hb hd hn h0.2.1 (hF.mono fun _ h => h.2.2)
  have hL := B.ln_ne _ hX.1 h1
  have key : ∀ v, P.powDefined (c + d * v) m → P.powDefined (c + d * v) n →
      P.powDefined (c + d * v) (m + -n) ∧ P.powDefined (c + d * v) (m + -n + 1) ∧
        P.pow (c + d * v) (m + -n) * P.pow (c + d * v) n = P.pow (c + d * v) m := fun v h2 h3 => by
    obtain ⟨h4, h5⟩ := A.combo K 1 (-1) 0 (m + -n) h2 h3 (by push_cast; ring)
    refine ⟨h4, K.defined_add_one h4, ?_⟩
    have := A.ne_zero _ _ h3
    rw [h5]
    field_simp
  refine ⟨hF.mono fun v h => ⟨(key v h.1 h.2.1).1, h.2⟩, fun Φ hΦ => ⟨hF.mono fun v h => ?_, ?_⟩⟩
  · have := (key v h.1 h.2.1).2.1
    have := hX.1
    simp [*]
  · obtain ⟨h4, h5, h6⟩ := key t h0.1 h0.2.1
    refine (((deriv_pow_mul_exp K C B h5 h0.2.1 (hF.mono fun _ h => h.2.2)).mul_const _).fun_add
      (hΦ.const_mul _)).congr_deriv ?_
    have hu := K.ne_zero _ _ h4
    rw [K.pow_add_one _ hu, ← h6]
    field_simp
    ring

/-- RUBI 2.3 #18 and #19 -/
theorem rule20_holdsF (K : PowerCalc I P) (A : PowerAlg I P) (C : FunCalc I) (B : ExpBase I P) :
    AntiderivRecHoldsF I P "x" rule20.conditions rule20.body rule20.result rule20.integrals := by
  intro env hcs t hF
  simp [rule20, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m,
    env "n" = n at *
  obtain ⟨hd, hm, hL⟩ := hcs
  have hm1 : m + 1 ≠ 0 := fun h => hm (eq_neg_of_add_eq_zero_left h)
  have h0 := hF.self_of_nhds
  refine ⟨hF.mono fun v h => ⟨(A.add _ _ _ h.1 h.2.1).1, h.2⟩, fun Φ hΦ => ⟨hF.mono fun v h => ?_, ?_⟩⟩
  · have := K.defined_add_one h.1
    simp [*]
  · refine ((((deriv_pow_mul_exp K C B (K.defined_add_one h0.1) h0.2.1 (hF.mono fun _ h =>
      h.2.2)).mul_const (d * (m + 1))⁻¹).fun_add
        (hΦ.const_mul (-(b * n * I.ln F * (m + 1)⁻¹)))).congr_deriv ?_).congr_of_eventuallyEq
        (.of_forall fun v => by ring)
    have hu := K.ne_zero _ _ h0.1
    rw [K.pow_add_one _ hu, (A.add _ _ _ h0.1 h0.2.1).2]
    field_simp
    ring

/-- The derivative of `e X(x) E(x) ln(d x)^(n + 1)/(n + 1)`, with `x X' = μ X` and `E' = l E`. -/
theorem deriv_mul_exp_ln (K : PowerCalc I P) (C : FunCalc I) {X E : 𝕜 → 𝕜}
    {Y d e f g h l μ n t : 𝕜} (hX : HasDerivAt X (μ * Y) t) (hY : X t = t * Y)
    (hE : HasDerivAt E (E t * l) t) (hL : LogAt I P (d * t)) (hn : P.powDefined (I.ln (d * t)) n)
    (h0 : n + 1 ≠ 0) (h1 : e * μ = f * h * (n + 1)) (h2 : g * h * (n + 1) = e * l) :
    HasDerivAt (fun v => e * X v * E v * P.pow (I.ln (d * v)) (n + 1) * (n + 1)⁻¹)
      (Y * E t * P.pow (I.ln (d * t)) n * (e + h * (f + g * t) * I.ln (d * t))) t := by
  have hz := hL.ne_zero C
  have hu := K.ne_zero _ _ hn
  have hl := deriv_pow_comp K (LogAt.comp ((hasStrictDerivAt_id t).const_mul d) hL).hasDerivAt
    (K.defined_add_one hn)
  refine ((((hX.const_mul e).fun_mul hE).fun_mul hl).mul_const _).congr_deriv ?_
  simp only [id]
  rw [K.pow_add_one _ hu, hY]
  have ht : t ≠ 0 := right_ne_zero_of_mul hz
  have hd : d ≠ 0 := left_ne_zero_of_mul hz
  clear hl hL hE hX
  generalize P.pow (I.ln (d * t)) n = V
  generalize I.ln (d * t) = L at *
  generalize E t = W
  field_simp
  linear_combination Y * W * V * L * h1 - Y * W * V * L * t * h2

variable {F' : Expr}

/-- RUBI 2.3 #6 -/
theorem listRule6_offCut (K : PowerCalc I P) (C : FunCalc I) (B : ExpBase I P)
    (O : OffCuts I P listRule6.body F' [.app2 .mul (.var "d") (.var "x")]) :
    AntiderivHoldsUnderF I P "x" listRule6.conditions F' listRule6.result := by
  intro env hcs t hF
  rw [O.val]
  replace hF := O.eventually hF
  simp [listRule6, CondF, DefinedF, evalF, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "n" = n at *
  obtain ⟨he1, ⟨hL, he2⟩, hnn⟩ := hcs
  have h0 := hF.self_of_nhds
  have hq := HasDerivAt.const_mul 1 (hasDerivAt_id' t)
  have hE := B.deriv_pow C (F := F) (((((hasDerivAt_id' t).const_mul b).const_add a).const_mul c)) (hF.mono fun _ h => h.1.1.1)
  have hn1 : n + 1 ≠ 0 := fun h => hnn (eq_neg_of_add_eq_zero_left h)
  refine ⟨hF.mono fun v h => ?_, ?_⟩
  · have := K.defined_add_one h.1.1.2.2
    simp [*]
  · refine (deriv_mul_exp_ln (d := d) (f := f) (g := g) (h := h) (n := n) K C (X := fun v => v) (μ := 1) (Y := 1) ((hasDerivAt_id' t).congr_deriv (by simp)) (by simp)  hE h0.2 h0.1.1.2.2 hn1 ?_ ?_).congr_deriv ?_
    · linear_combination he1
    · linear_combination he2
    · simp

/-- RUBI 2.3 #7 -/
theorem listRule7_offCut (K : PowerCalc I P) (C : FunCalc I) (B : ExpBase I P)
    (O : OffCuts I P listRule7.body F' [.app2 .mul (.var "d") (.var "x")]) :
    AntiderivHoldsUnderF I P "x" listRule7.conditions F' listRule7.result := by
  intro env hcs t hF
  rw [O.val]
  replace hF := O.eventually hF
  simp [listRule7, CondF, DefinedF, evalF, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "m" = m, env "n" = n at *
  obtain ⟨he1, ⟨hL, he2⟩, hnn⟩ := hcs
  have h0 := hF.self_of_nhds
  have hq := HasDerivAt.const_mul 1 (hasDerivAt_id' t)
  have hE := B.deriv_pow C (F := F) (((((hasDerivAt_id' t).const_mul b).const_add a).const_mul c)) (hF.mono fun _ h => h.1.1.1.2)
  have hn1 : n + 1 ≠ 0 := fun h => hnn (eq_neg_of_add_eq_zero_left h)
  refine ⟨hF.mono fun v h => ?_, ?_⟩
  · have := K.defined_add_one h.1.1.1.1
    have := K.defined_add_one h.1.1.2.2
    simp [*]
  · refine (deriv_mul_exp_ln (d := d) (f := f) (g := g) (h := h) (n := n) K C (X := fun v => P.pow v (m + 1)) (μ := m + 1) (Y := P.pow t m) ((deriv_pow_comp K (hasDerivAt_id' t) (K.defined_add_one h0.1.1.1.1)).congr_deriv (by rw [K.pow_add_one _ (K.ne_zero _ _ h0.1.1.1.1)]; have := K.ne_zero _ _ h0.1.1.1.1; field_simp)) (by rw [K.pow_add_one _ (K.ne_zero _ _ h0.1.1.1.1)]; ring)  hE h0.2 h0.1.1.2.2 hn1 ?_ ?_).congr_deriv ?_
    · linear_combination he1
    · linear_combination he2
    · simp

/-- RUBI 2.3 #7, release 4.17.3 -/
theorem rule7_offCut (K : PowerCalc I P) (C : FunCalc I) (B : ExpBase I P)
    (O : OffCuts I P rule7.body F' [.app2 .mul (.var "d") (.var "x")]) :
    AntiderivHoldsUnderF I P "x" rule7.conditions F' rule7.result := by
  intro env hcs t hF
  rw [O.val]
  replace hF := O.eventually hF
  simp [rule7, CondF, DefinedF, evalF, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "v0" = v0, env "v1" = v1, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "n" = n at *
  obtain ⟨he1, ⟨hL, he2⟩, hnn, -⟩ := hcs
  have h0 := hF.self_of_nhds
  have hq := HasDerivAt.const_mul 1 (hasDerivAt_id' t)
  have hE := B.deriv_pow C (F := F) (((hasDerivAt_id' t).const_mul v1).const_add v0) (hF.mono fun _ h => h.1.1.1)
  have hn1 : n + 1 ≠ 0 := fun h => hnn (eq_neg_of_add_eq_zero_left h)
  refine ⟨hF.mono fun v h => ?_, ?_⟩
  · have := K.defined_add_one h.1.1.2.2
    simp [*]
  · refine (deriv_mul_exp_ln (d := d) (f := f) (g := g) (h := h) (n := n) K C (X := fun v => v) (μ := 1) (Y := 1) ((hasDerivAt_id' t).congr_deriv (by simp)) (by simp)  hE h0.2 h0.1.1.2.2 hn1 ?_ ?_).congr_deriv ?_
    · linear_combination he1
    · linear_combination he2
    · simp

/-- RUBI 2.3 #8, release 4.17.3 -/
theorem rule8_offCut (K : PowerCalc I P) (C : FunCalc I) (B : ExpBase I P)
    (O : OffCuts I P rule8.body F' [.app2 .mul (.var "d") (.var "x")]) :
    AntiderivHoldsUnderF I P "x" rule8.conditions F' rule8.result := by
  intro env hcs t hF
  rw [O.val]
  replace hF := O.eventually hF
  simp [rule8, CondF, DefinedF, evalF, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "v0" = v0, env "v1" = v1, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "m" = m, env "n" = n at *
  obtain ⟨he1, ⟨hL, he2⟩, hnn, -⟩ := hcs
  have h0 := hF.self_of_nhds
  have hq := HasDerivAt.const_mul 1 (hasDerivAt_id' t)
  have hE := B.deriv_pow C (F := F) (((hasDerivAt_id' t).const_mul v1).const_add v0) (hF.mono fun _ h => h.1.1.1.2)
  have hn1 : n + 1 ≠ 0 := fun h => hnn (eq_neg_of_add_eq_zero_left h)
  refine ⟨hF.mono fun v h => ?_, ?_⟩
  · have := K.defined_add_one h.1.1.1.1
    have := K.defined_add_one h.1.1.2.2
    simp [*]
  · refine (deriv_mul_exp_ln (d := d) (f := f) (g := g) (h := h) (n := n) K C (X := fun v => P.pow v (m + 1)) (μ := m + 1) (Y := P.pow t m) ((deriv_pow_comp K (hasDerivAt_id' t) (K.defined_add_one h0.1.1.1.1)).congr_deriv (by rw [K.pow_add_one _ (K.ne_zero _ _ h0.1.1.1.1)]; have := K.ne_zero _ _ h0.1.1.1.1; field_simp)) (by rw [K.pow_add_one _ (K.ne_zero _ _ h0.1.1.1.1)]; ring)  hE h0.2 h0.1.1.2.2 hn1 ?_ ?_).congr_deriv ?_
    · linear_combination he1
    · linear_combination he2
    · simp

theorem listRule6_v2fractional_real : listRule6.HoldsFX listRule6.heads .real :=
  ⟨by simp [Supported, listRule6.heads], fun E _ => listRule6_offCut (PowerCalc.realWith E) (FunCalc.realWith E)
    (ExpBase.real E) (.real E fun _ h _ he => List.mem_singleton.1 he ▸ h.2.2.2.2)⟩

theorem listRule6_v2fractional_complex : listRule6.HoldsFX listRule6.heads .complex :=
  ⟨by simp [Supported, listRule6.heads], fun E _ => ⟨cutThin_of_moves (by decide),
    listRule6_offCut (PowerCalc.complexWith E) (FunCalc.complexWith E) (ExpBase.complex E) (.complex E _ _)⟩⟩

theorem listRule7_v2fractional_real : listRule7.HoldsFX listRule7.heads .real :=
  ⟨by simp [Supported, listRule7.heads], fun E _ => listRule7_offCut (PowerCalc.realWith E) (FunCalc.realWith E)
    (ExpBase.real E) (.real E fun _ h _ he => List.mem_singleton.1 he ▸ h.2.2.2.2)⟩

theorem listRule7_v2fractional_complex : listRule7.HoldsFX listRule7.heads .complex :=
  ⟨by simp [Supported, listRule7.heads], fun E _ => ⟨cutThin_of_moves (by decide),
    listRule7_offCut (PowerCalc.complexWith E) (FunCalc.complexWith E) (ExpBase.complex E) (.complex E _ _)⟩⟩

theorem rule7_v2fractional_real : rule7.HoldsFX rule7.heads .real :=
  ⟨by simp [Supported, rule7.heads], fun E _ => rule7_offCut (PowerCalc.realWith E) (FunCalc.realWith E)
    (ExpBase.real E) (.real E fun _ h _ he => List.mem_singleton.1 he ▸ h.2.2.2.2)⟩

theorem rule7_v2fractional_complex : rule7.HoldsFX rule7.heads .complex :=
  ⟨by simp [Supported, rule7.heads], fun E _ => ⟨cutThin_of_moves (by decide),
    rule7_offCut (PowerCalc.complexWith E) (FunCalc.complexWith E) (ExpBase.complex E) (.complex E _ _)⟩⟩

theorem rule8_v2fractional_real : rule8.HoldsFX rule8.heads .real :=
  ⟨by simp [Supported, rule8.heads], fun E _ => rule8_offCut (PowerCalc.realWith E) (FunCalc.realWith E)
    (ExpBase.real E) (.real E fun _ h _ he => List.mem_singleton.1 he ▸ h.2.2.2.2)⟩

theorem rule8_v2fractional_complex : rule8.HoldsFX rule8.heads .complex :=
  ⟨by simp [Supported, rule8.heads], fun E _ => ⟨cutThin_of_moves (by decide),
    rule8_offCut (PowerCalc.complexWith E) (FunCalc.complexWith E) (ExpBase.complex E) (.complex E _ _)⟩⟩

/-! ### The theorems over ℝ and ℂ -/

theorem rule15_fractional_real : rule15.HoldsF .real :=
  rule15_holdsF PowerCalc.real PowerAlg.real FunCalc.real (ExpBase.real .none)

theorem rule15_fractional_complex : rule15.HoldsF .complex :=
  rule15_holdsF PowerCalc.complex PowerAlg.complex FunCalc.complex (ExpBase.complex .none)

theorem listRule1_fractional_real : listRule1.HoldsF .real :=
  listRule1_holdsF PowerCalc.real FunCalc.real (ExpBase.real .none)

theorem listRule1_fractional_complex : listRule1.HoldsF .complex :=
  listRule1_holdsF PowerCalc.complex FunCalc.complex (ExpBase.complex .none)

theorem rule98_fractional_real : rule98.HoldsF .real :=
  rule98_holdsF PowerCalc.real PowerAlg.real FunCalc.real (ExpBase.real .none)

theorem rule98_fractional_complex : rule98.HoldsF .complex :=
  rule98_holdsF PowerCalc.complex PowerAlg.complex FunCalc.complex (ExpBase.complex .none)

theorem rule18_fractional_real : rule18.HoldsF .real :=
  rule18_holdsF PowerCalc.real PowerAlg.real FunCalc.real (ExpBase.real .none)

theorem rule18_fractional_complex : rule18.HoldsF .complex :=
  rule18_holdsF PowerCalc.complex PowerAlg.complex FunCalc.complex (ExpBase.complex .none)

theorem rule19_fractional_real : rule19.HoldsF .real :=
  rule18_holdsF PowerCalc.real PowerAlg.real FunCalc.real (ExpBase.real .none)

theorem rule19_fractional_complex : rule19.HoldsF .complex :=
  rule18_holdsF PowerCalc.complex PowerAlg.complex FunCalc.complex (ExpBase.complex .none)

theorem rule20_v2fractional_real : rule20.HoldsFX rule20.heads .real :=
  ⟨by simp [Supported, rule20.heads], fun E _ => rule20_holdsF (PowerCalc.realWith E)
    (PowerAlg.realWith E) (FunCalc.realWith E) (ExpBase.real E)⟩

theorem rule20_v2fractional_complex : rule20.HoldsFX rule20.heads .complex :=
  ⟨by simp [Supported, rule20.heads], fun E _ => rule20_holdsF (PowerCalc.complexWith E)
    (PowerAlg.complexWith E) (FunCalc.complexWith E) (ExpBase.complex E)⟩

theorem rule21_v2fractional_real : rule21.HoldsFX rule21.heads .real :=
  ⟨by simp [Supported, rule21.heads], fun E _ => rule20_holdsF (PowerCalc.realWith E)
    (PowerAlg.realWith E) (FunCalc.realWith E) (ExpBase.real E)⟩

theorem rule21_v2fractional_complex : rule21.HoldsFX rule21.heads .complex :=
  ⟨by simp [Supported, rule21.heads], fun E _ => rule20_holdsF (PowerCalc.complexWith E)
    (PowerAlg.complexWith E) (FunCalc.complexWith E) (ExpBase.complex E)⟩

/-! ### Proofs written by a script -/

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- RUBI 2.3, `release4173_2_3_r1` -/
theorem rule1_reduction [CharZero 𝕜] (L : Laws I P) (K : ExpBase I P) :
    AntiderivRecHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals := by
  refine L.reduction_exp (derivative% rule1) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule1, Conds, CondVal, Doms, Dom, val, withHoles,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Bool.and_false,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero,
    Smooth, ExpSmooth] at hc hF hN ⊢
  generalize env "F" = F, env "v0" = v0, env "v1" = v1, env "n" = n at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := P.pow F (v0 + v1 * x)) (e := n + -1) (r := P.pow (P.pow F (v0 + v1 * x)) n * (P.pow F (v0 + v1 * x))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  obtain ⟨hb1, hb1p⟩ := K.defined F v0 v1 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.1) (Or.inl H1)
  have hn1 : I.ln F ≠ 0 := K.ln_ne _ hb1 (sub_ne_zero.1 (sub_ne_zero.2 H3))
  have hn2 : n * I.ln F * v1 ≠ 0 := by
    rw [show n * I.ln F * v1 = I.ln F * n * v1 by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (H2)) (H1)
  refine ⟨⟨⟨⟨H4, H5⟩, hb1, hn2⟩, fun h => absurd h (by decide), ⟨fun _ => ⟨rfl, hb1, hb1p⟩, fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  have hx1 : P.pow F (v0 + v1 * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow F (v0 + v1 * x) = X1 at *
  generalize P.pow X1 n = X2 at *
  generalize I.ln F = X3 at *
  field_simp

theorem rule1_fractional_real : rule1.HoldsF .real :=
  (rule1_reduction Laws.real (.real .none)).noIntegrals

theorem rule1_fractional_complex : rule1.HoldsF .complex :=
  (rule1_reduction Laws.complex (.complex .none)).noIntegrals


/-- RUBI 2.3, `release4173_2_3_r4` -/
theorem rule4_reduction [CharZero 𝕜] (L : Laws I P) (K : ExpBase I P) :
    AntiderivRecHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals := by
  refine L.reduction_exp (derivative% rule4) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule4, Conds, CondVal, Doms, Dom, val, withHoles,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Bool.and_false,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero,
    Smooth, ExpSmooth] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "F" = F, env "v0" = v0, env "v1" = v1 at *
  obtain ⟨⟨H1, hq1⟩, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : e * g ≠ 0 := by
    rw [show e * g = e * g by ring]
    exact mul_ne_zero (H3) (H5)
  obtain rfl : m = (-(d * g * I.ln F * v1) + e * f * I.ln F * v1 - e * g) / (e * g) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (-(d * g * I.ln F * v1) + e * f * I.ln F * v1 - e * g) / (e * g) + 1) (r := P.pow (d + e * x) ((-(d * g * I.ln F * v1) + e * f * I.ln F * v1 - e * g) / (e * g)) * (d + e * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := (-(d * g * I.ln F * v1) + e * f * I.ln F * v1 - e * g) / (e * g) + 1 + -1) (r := P.pow (d + e * x) ((-(d * g * I.ln F * v1) + e * f * I.ln F * v1 - e * g) / (e * g))) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  obtain ⟨hb1, hb1p⟩ := K.defined F v0 v1 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.2) (Or.inl H2)
  have hn2 : I.ln F ≠ 0 := K.ln_ne _ hb1 (sub_ne_zero.1 (sub_ne_zero.2 H6))
  have hn3 : v1 * e * I.ln F ≠ 0 := by
    rw [show v1 * e * I.ln F = e * I.ln F * v1 by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (hn2)) (H2)
  refine ⟨⟨⟨⟨hp1.1, H8⟩, hb1, hn3⟩, fun h => absurd h (by decide), ⟨fun h => absurd h (by decide), fun _ => ⟨rfl, hb1, hb1p⟩⟩, fun h => absurd h (by decide)⟩, ?_⟩
  generalize I.ln F = X1 at *
  generalize P.pow F (v0 + v1 * x) = X2 at *
  generalize P.pow (d + e * x) ((-(d * g * X1 * v1) + e * f * X1 * v1 - e * g) / (e * g)) = X3 at *
  field_simp
  ring

theorem rule4_fractional_real : rule4.HoldsF .real :=
  (rule4_reduction Laws.real (.real .none)).noIntegrals

theorem rule4_fractional_complex : rule4.HoldsF .complex :=
  (rule4_reduction Laws.complex (.complex .none)).noIntegrals


/-- RUBI 2.3, `rubi_2_3_r8` -/
theorem rule9_reduction [CharZero 𝕜] (L : Laws I P) (K : ExpBase I P) :
    AntiderivRecHoldsF I P "x" rule9.conditions rule9.body rule9.result rule9.integrals := by
  refine L.reduction_exp (derivative% rule9) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule9, Conds, CondVal, Doms, Dom, val, withHoles,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Bool.and_false,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_one,
    Int.cast_zero,
    Smooth, ExpSmooth] at hc hF hN ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3⟩ := hc
  have hn1 : b * d ≠ 0 := by
    rw [show b * d = b * d by ring]
    exact mul_ne_zero (H1) (H2)
  obtain ⟨hb1, hb1p⟩ := K.defined F (a + b * c) (b * d) 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv) (Or.inl hn1)
  have hn2 : I.ln F ≠ 0 := K.ln_ne _ hb1 (sub_ne_zero.1 (sub_ne_zero.2 H3))
  have hn3 : b * d * I.ln F ≠ 0 := by
    rw [show b * d * I.ln F = b * d * I.ln F by ring]
    exact mul_ne_zero (mul_ne_zero (H1) (H2)) (hn2)
  refine ⟨⟨⟨hF, hb1, hn3⟩, fun h => absurd h (by decide), fun _ => ⟨rfl, hb1, hb1p⟩, fun h => absurd h (by decide)⟩, ?_⟩
  generalize P.pow F (a + b * (c + d * x)) = X1 at *
  generalize I.ln F = X2 at *
  field_simp

theorem rule9_fractional_real : rule9.HoldsF .real :=
  (rule9_reduction Laws.real (.real .none)).noIntegrals

theorem rule9_fractional_complex : rule9.HoldsF .complex :=
  (rule9_reduction Laws.complex (.complex .none)).noIntegrals


/-- RUBI 2.3, `rubi_2_3_r90` -/
theorem listRule90_reduction [CharZero 𝕜] (L : Laws I P) (K : ExpBase I P) :
    AntiderivRecHoldsF I P "x" listRule90.conditions listRule90.body listRule90.result listRule90.integrals := by
  refine L.reduction_exp (derivative% listRule90) rfl (by decide) fun env hc x hF hN => ?_
  simp only [listRule90, Conds, CondVal, Doms, Dom, val, withHoles,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Bool.and_false,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero,
    Smooth, ExpSmooth] at hc hF hN ⊢
  generalize env "u0" = u0, env "u1" = u1, env "m" = m, env "F" = F, env "c" = c, env "v0" = v0, env "v1" = v1, env "w0" = w0, env "w1" = w1 at *
  obtain ⟨H1, H2, H3, ⟨H4, hq1⟩, H5, H6, H7⟩ := hc
  have hn1 : u1 * w1 ≠ 0 := by
    rw [show u1 * w1 = u1 * w1 by ring]
    exact mul_ne_zero (H1) (H3)
  obtain rfl : m = (-(c * I.ln F * u0 * v1 * w1) + c * I.ln F * u1 * v1 * w0 - u1 * w1) / (u1 * w1) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := u0 + u1 * x) (e := (-(c * I.ln F * u0 * v1 * w1) + c * I.ln F * u1 * v1 * w0 - u1 * w1) / (u1 * w1) + 1) (r := P.pow (u0 + u1 * x) ((-(c * I.ln F * u0 * v1 * w1) + c * I.ln F * u1 * v1 * w0 - u1 * w1) / (u1 * w1)) * (u0 + u1 * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := u0 + u1 * x) (e := (-(c * I.ln F * u0 * v1 * w1) + c * I.ln F * u1 * v1 * w0 - u1 * w1) / (u1 * w1) + 1 + -1) (r := P.pow (u0 + u1 * x) ((-(c * I.ln F * u0 * v1 * w1) + c * I.ln F * u1 * v1 * w0 - u1 * w1) / (u1 * w1))) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn2 : c * v1 ≠ 0 := by
    rw [show c * v1 = c * v1 by ring]
    exact mul_ne_zero (H6) (H2)
  obtain ⟨hb1, hb1p⟩ := K.defined F (c * v0) (c * v1) 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.2) (Or.inl hn2)
  have hn3 : I.ln F ≠ 0 := K.ln_ne _ hb1 (sub_ne_zero.1 (sub_ne_zero.2 H7))
  have hn4 : v1 * c * u1 * I.ln F ≠ 0 := by
    rw [show v1 * c * u1 * I.ln F = c * I.ln F * u1 * v1 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H6) (hn3)) (H1)) (H2)
  refine ⟨⟨⟨⟨hp1.1, H9⟩, hb1, hn4⟩, fun h => absurd h (by decide), ⟨fun h => absurd h (by decide), fun _ => ⟨rfl, hb1, hb1p⟩⟩, fun h => absurd h (by decide)⟩, ?_⟩
  generalize I.ln F = X1 at *
  generalize P.pow F (c * (v0 + v1 * x)) = X2 at *
  generalize P.pow (u0 + u1 * x) ((-(c * X1 * u0 * v1 * w1) + c * X1 * u1 * v1 * w0 - u1 * w1) / (u1 * w1)) = X3 at *
  field_simp
  ring

theorem listRule90_fractional_real : listRule90.HoldsF .real :=
  (listRule90_reduction Laws.real (.real .none)).noIntegrals

theorem listRule90_fractional_complex : listRule90.HoldsF .complex :=
  (listRule90_reduction Laws.complex (.complex .none)).noIntegrals


/-- RUBI 2.3, `rubi_2_3_r39` -/
theorem rule43_reduction [CharZero 𝕜] (L : Laws I P) (K : ExpBase I P) :
    AntiderivRecHoldsF I P "x" rule43.conditions rule43.body rule43.result rule43.integrals := by
  refine L.reduction_exp (derivative% rule43) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule43, Conds, CondVal, Doms, Dom, val, withHoles,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Bool.and_false,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    Smooth, ExpSmooth] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "F" = F, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hq1, H1, H2, H3, H4⟩ := hc
  obtain rfl : b = 2 * c * d / e := (eq_div_iff (H1)).2 (by linear_combination hq1)
  obtain ⟨hb1, hb1p⟩ := K.defined F a (2 * c * d / e) c x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv) (Or.inr H3)
  have hn1 : I.ln F ≠ 0 := K.ln_ne _ hb1 (sub_ne_zero.1 (sub_ne_zero.2 H4))
  have hn2 : 2 * c * I.ln F ≠ 0 := by
    rw [show 2 * c * I.ln F = 2 * c * I.ln F by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hn1)
  refine ⟨⟨⟨hF, hb1, hn2⟩, fun h => absurd h (by decide), fun _ => ⟨rfl, hb1, hb1p⟩, fun h => absurd h (by decide)⟩, ?_⟩
  generalize P.pow F (a + 2 * c * d / e * x + c * x ^ 2) = X1 at *
  generalize I.ln F = X2 at *
  field_simp

theorem rule43_fractional_real : rule43.HoldsF .real :=
  (rule43_reduction Laws.real (.real .none)).noIntegrals

theorem rule43_fractional_complex : rule43.HoldsF .complex :=
  (rule43_reduction Laws.complex (.complex .none)).noIntegrals

end

end OSR.Rubi.S2_3
