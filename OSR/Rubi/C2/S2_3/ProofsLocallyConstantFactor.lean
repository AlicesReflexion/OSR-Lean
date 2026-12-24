module

public import OSR.Rubi.C2.S2_3.StatedConstantFactor
public import OSR.Rubi.C2.S2_3.StatedLocallyConstantFactor
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.ReductionExponent

@[expose] public section

/-!
# Rubi section 2.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S2_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule54_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (B : ExpBase I P) :
    AntiderivRecHoldsF I P "x" rule54.conditions rule54.body rule54.result rule54.integrals := by
  refine L.slope_rule _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rule54] at hc hF ⊢
  have hG : I.lnDefined (env "G") ∧ ∀ p, P.powDefined (env "G") p :=
    B.defined (env "G") (env "h" * env "f") (env "h" * env "g") 0 x (hN.mono fun v hv => by
      slope_values [rule54] at hv
      convert hv.1.1 using 1; ring) (.inl (by grind))
  have hB : I.lnDefined (env "F") ∧ ∀ p, P.powDefined (env "F") p :=
    B.defined (env "F") (env "e" * env "c") (env "e" * env "d") 0 x (hN.mono fun v hv => by
      slope_values [rule54] at hv
      convert hv.2.1.1 using 1; ring) (.inl (by grind))
  generalize env "F" = F, env "G" = G, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e, env "f" = f, env "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨h2, h3⟩, ⟨h4, h5⟩, h6⟩ := hF
  have e1 := L.alg.ne_zero _ _ h2
  have e2 := L.alg.ne_zero _ _ h4
  have e3 := L.alg.ne_zero _ _ h5
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem rule54_fractional_real : rule54.HoldsF .real :=
  rule54_holdsF (Laws.real) (ExpBase.real .none)

theorem rule54_fractional_complex : rule54.HoldsF .complex :=
  rule54_holdsF (Laws.complex) (ExpBase.complex .none)

theorem rule103_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (B : ExpBase I P) {F' : Expr}
    (hB : Bases I P rule103.conditions rule103.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F")
        (.app2 .add (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x")))
        (.app2 .mul (.int (-1)) (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))))),
        (.var "n"))]) :
    AntiderivRecHoldsF I P "x" rule103.conditions F' rule103.result rule103.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule103] at hc hF hz ⊢
  have B1 := B.of_deriv (q := fun v => env "v0" + env "v1" * v) (t := x) (q' := env "v1")
    ((((hasDerivAt_id' x).const_mul (env "v1")).const_add (env "v0")).congr_deriv (by simp))
    hc.2.1 (hN.mono fun v hv => by slope_values [rule103] at hv; exact hv.1.1)
  have B2 := B.of_deriv (q := fun v => env "w0" + env "w1" * v) (t := x) (q' := env "w1")
    ((((hasDerivAt_id' x).const_mul (env "w1")).const_add (env "w0")).congr_deriv (by simp))
    hc.2.2.1 (hN.mono fun v hv => by slope_values [rule103] at hv; exact hv.1.2)
  generalize env "F" = F, env "a" = a, env "b" = b, env "n" = n, env "u" = u, env "v0" = v0, env
      "v1" = v1, env "w0" = w0, env "w1" = w1 at *
  obtain ⟨⟨hF1, hF2⟩, hF3⟩ := hF
  have u0 := L.pow.ne_zero _ _ hF3
  have w0' := L.pow.ne_zero _ _ hz
  have h4 := L.alg.ne_zero _ _ hz
  have h5 := L.alg.ne_zero _ _ hF3
  have h6 := L.alg.ne_zero _ _ (B1.2 (n * (v0 + v1 * x))).1
  have V0 := L.fn.exp_ne (I.ln F * (v0 + v1 * x))
  have W0 := L.fn.exp_ne (I.ln F * (w0 + w1 * x))
  have eZ : I.exp (I.ln F * (w0 + w1 * x + -1 * (v0 + v1 * x))) =
      I.exp (I.ln F * (w0 + w1 * x)) * (I.exp (I.ln F * (v0 + v1 * x)))⁻¹ := by
    rw [← L.fn.exp_neg, ← L.fn.exp_add]
    congr 1
    ring
  refine ⟨⟨(B1.2 _).1, (B1.2 _).1, hz⟩, ⟨⟨⟨⟨hF1, hF2⟩, u0, ⟨B1.1, fun p => (B1.2 p).1⟩,
    B2.1, fun p => (B2.2 p).1⟩, hF3⟩, ⟨(B1.2 _).1, h6, B1.1, fun p => (B1.2 p).1⟩,
    ⟨(B1.2 _).1, w0', B1.1, fun p => (B1.2 p).1⟩, hz⟩, ?_, ?_⟩
  · rw [(B1.2 (v0 + v1 * x)).2, (B2.2 (w0 + w1 * x)).2] at u0 ⊢
    rw [(B1.2 (w0 + w1 * x + -1 * (v0 + v1 * x))).2, eZ] at w0' ⊢
    generalize P.pow F (n * (v0 + v1 * x)) = Y at *
    generalize I.exp (I.ln F * (v0 + v1 * x)) = V at *
    generalize I.exp (I.ln F * (w0 + w1 * x)) = W at *
    have e : a + b * (W * V⁻¹) = (a * V + b * W) * V⁻¹ := by field_simp
    rw [e]
    generalize hU : a * V + b * W = U at *
    obtain rfl | a0 := eq_or_ne U 0
    · exact absurd rfl u0
    field_simp
    rw [← hU]
    ring
  · generalize P.pow F (n * (v0 + v1 * x)) = X1 at *
    generalize P.pow (a + b * P.pow F (w0 + w1 * x + -1 * (v0 + v1 * x))) n = X2 at *
    field_simp

theorem rule103_v2fractional_real : CRule.HoldsFX rule103.heads rule103 .real := by
  refine ⟨by simp [Supported, rule103.heads], fun E _ => rule103_holdsF (Laws.realWith E) (.real E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule103] at hc hx ⊢
  have B := ExpBase.real E
  have B1 := B.of_deriv (q := fun v => env "v0" + env "v1" * v) (t := x) (q' := env "v1")
    ((((hasDerivAt_id' x).const_mul (env "v1")).const_add (env "v0")).congr_deriv (by simp))
    hc.2.1 (hF.mono fun v hv => by slope_values [rule103] at hv; exact hv.1.1)
  have B2 := B.of_deriv (q := fun v => env "w0" + env "w1" * v) (t := x) (q' := env "w1")
    ((((hasDerivAt_id' x).const_mul (env "w1")).const_add (env "w0")).congr_deriv (by simp))
    hc.2.2.1 (hF.mono fun v hv => by slope_values [rule103] at hv; exact hv.1.2)
  generalize env "F" = F, env "a" = a, env "b" = b, env "n" = n, env "u" = u, env "v0" = v0, env
      "v1" = v1, env "w0" = w0, env "w1" = w1 at *
  refine defined_of_eq_mul hx.2 (Real.exp_pos (Real.log F * (v0 + v1 * x))) ?_
  rw [(B1.2 (v0 + v1 * x)).2, (B2.2 (w0 + w1 * x)).2, (B1.2 _).2]
  have e1 : (Interp.real.withExt E).exp ((Interp.real.withExt E).ln F * (w0 + w1 * x)) = Real.exp
      (Real.log F * (v0 + v1 * x)) *
      (Interp.real.withExt E).exp ((Interp.real.withExt E).ln F *
        (w0 + w1 * x + -1 * (v0 + v1 * x))) := by
    refine .trans ?_ (Real.exp_add _ _)
    refine congrArg Real.exp ?_
    change Real.log F * _ = _ + Real.log F * _
    ring
  rw [e1]
  change _ * Real.exp (Real.log F * _) + _ = _
  ring

theorem rule103_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule103.conditions rule103.body rule103.offCutComplex := by
  have B := ExpBase.complex E
  refine cutThin_of_condition (.ne (.app2 .add (.var "w1") (.app2 .mul (.int (-1)) (.var "v1")))
      (.int 0))
    (cutThin_bases fun env hc t t0 hF e he => ?_) fun env hc hn t hF v e he => ?_
  · obtain ⟨h1, hc⟩ := hc
    slope_values [rule103] at hc h1
    simp only [rule103, List.mem_cons, List.not_mem_nil, or_false] at he
    obtain rfl := he
    have B1 := B.of_deriv (q := fun v => env "v0" + env "v1" * v) (t := t) (q' := env "v1")
      ((((hasDerivAt_id' t).const_mul (env "v1")).const_add (env "v0")).congr_deriv (by simp))
      hc.2.1 (hF.mono fun v hv => by slope_values [rule103] at hv; exact hv.1.1)
    have B2 := B.of_deriv (q := fun v => env "w0" + env "w1" * v) (t := t) (q' := env "w1")
      ((((hasDerivAt_id' t).const_mul (env "w1")).const_add (env "w0")).congr_deriv (by simp))
      hc.2.2.1 (hF.mono fun v hv => by slope_values [rule103] at hv; exact hv.1.2)
    refine ⟨.of_forall fun v => ?_, (varies_exp t (env "a")
      (Complex.log (env "F") * (env "w0" + -1 * env "v0"))
      hc.2.2.2.2.1 (b := Complex.log (env "F") * (env "w1" + -1 * env "v1")) (mul_ne_zero
        (B.ln_ne _ B1.1 hc.2.2.2.2.2.1) h1)).congr fun v => ?_⟩
    · slope_values [rule103]
      exact (B1.2 _).1
    · slope_values [rule103]
      rw [(B1.2 _).2]
      refine congrArg (fun y => env "a" + env "b" * Complex.exp y) ?_
      change Complex.log (env "F") * _ = _
      ring
  · slope_values [rule103] at hc hn
    simp only [rule103, List.mem_cons, List.not_mem_nil, or_false] at he
    obtain rfl := he
    have B1 := B.of_deriv (q := fun v => env "v0" + env "v1" * v) (t := t) (q' := env "v1")
      ((((hasDerivAt_id' t).const_mul (env "v1")).const_add (env "v0")).congr_deriv (by simp))
      hc.2.1 (hF.mono fun v hv => by slope_values [rule103] at hv; exact hv.1.1)
    have B2 := B.of_deriv (q := fun v => env "w0" + env "w1" * v) (t := t) (q' := env "w1")
      ((((hasDerivAt_id' t).const_mul (env "w1")).const_add (env "w0")).congr_deriv (by simp))
      hc.2.2.1 (hF.mono fun v hv => by slope_values [rule103] at hv; exact hv.1.2)
    have L := Laws.complexWith E
    have ic := hc.2.2.2.2.2.2
    have h := (L.read _ _).2.1 (ic.resolve_left hn)
    slope_values [rule103] at h
    have hn' := not_not.1 hn
    have hs := h.2.resolve_right fun h => hc.1 h.2
    refine ⟨by slope_values [rule103]; exact (B1.2 _).1, ?_⟩
    slope_values [rule103]
    convert hs using 4
    linear_combination v * hn'

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule103_v2fractional_complex : CRule.HoldsFX rule103.heads rule103 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule103.heads]) rule103_cut (.inl rfl)
    fun E => rule103_holdsF (Laws.complexWith E) (.complex E)
      (bases_complex E _ _ _ _ _ (by simp [rule103]))

theorem rule104_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (B : ExpBase I P) {F' : Expr}
    (hB : Bases I P rule104.conditions rule104.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .exp
        (.app2 .add (.app2 .mul (.app1 .ln (.var "G")) (.app2 .add (.var "w0")
        (.app2 .mul (.var "w1") (.var "x")))) (.app2 .mul
        (.app2 .mul (.int (-1)) (.app1 .ln (.var "F"))) (.app2 .add (.var "v0")
        (.app2 .mul (.var "v1") (.var "x")))))))), (.var "n"))]) :
    AntiderivRecHoldsF I P "x" rule104.conditions F' rule104.result rule104.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule104] at hc hF hz ⊢
  have B1 := B.of_deriv (q := fun v => env "v0" + env "v1" * v) (t := x) (q' := env "v1")
    ((((hasDerivAt_id' x).const_mul (env "v1")).const_add (env "v0")).congr_deriv (by simp))
    hc.2.1 (hN.mono fun v hv => by slope_values [rule104] at hv; exact hv.1.1)
  have B2 := B.of_deriv (q := fun v => env "w0" + env "w1" * v) (t := x) (q' := env "w1")
    ((((hasDerivAt_id' x).const_mul (env "w1")).const_add (env "w0")).congr_deriv (by simp))
    hc.2.2.1 (hN.mono fun v hv => by slope_values [rule104] at hv; exact hv.1.2)
  generalize env "F" = F, env "G" = G, env "a" = a, env "b" = b, env "n" = n, env "u" = u, env "v0"
      = v0, env "v1" = v1, env "w0" = w0, env "w1" = w1 at *
  obtain ⟨⟨hF1, hF2⟩, hF3⟩ := hF
  have u0 := L.pow.ne_zero _ _ hF3
  have w0' := L.pow.ne_zero _ _ hz
  have h4 := L.alg.ne_zero _ _ hz
  have h5 := L.alg.ne_zero _ _ hF3
  have h6 := L.alg.ne_zero _ _ (B1.2 (n * (v0 + v1 * x))).1
  have V0 := L.fn.exp_ne (I.ln F * (v0 + v1 * x))
  have W0 := L.fn.exp_ne (I.ln G * (w0 + w1 * x))
  have eZ : I.exp (I.ln G * (w0 + w1 * x) + -1 * I.ln F * (v0 + v1 * x)) =
      I.exp (I.ln G * (w0 + w1 * x)) * (I.exp (I.ln F * (v0 + v1 * x)))⁻¹ := by
    rw [L.fn.exp_add, ← L.fn.exp_neg]
    congr 2
    ring
  refine ⟨⟨(B1.2 _).1, ⟨B2.1, B1.1⟩, hz⟩, ⟨⟨⟨⟨hF1, hF2⟩, u0, ⟨B1.1, fun p => (B1.2 p).1⟩,
    B2.1, fun p => (B2.2 p).1⟩, hF3⟩, ⟨(B1.2 _).1, h6, B1.1, fun p => (B1.2 p).1⟩,
    ⟨⟨B2.1, B1.1⟩, w0'⟩, hz⟩, ?_, ?_⟩
  · rw [(B1.2 (v0 + v1 * x)).2, (B2.2 (w0 + w1 * x)).2] at u0 ⊢
    rw [eZ] at w0' ⊢
    generalize P.pow F (n * (v0 + v1 * x)) = Y at *
    generalize I.exp (I.ln F * (v0 + v1 * x)) = V at *
    generalize I.exp (I.ln G * (w0 + w1 * x)) = W at *
    have e : a + b * (W * V⁻¹) = (a * V + b * W) * V⁻¹ := by field_simp
    rw [e]
    generalize hU : a * V + b * W = U at *
    obtain rfl | a0 := eq_or_ne U 0
    · exact absurd rfl u0
    field_simp
    rw [← hU]
    ring
  · generalize P.pow F (n * (v0 + v1 * x)) = X1 at *
    generalize P.pow (a + b * I.exp (I.ln G * (w0 + w1 * x) + -1 * I.ln F * (v0 + v1 * x))) n =
      X2 at *
    field_simp

theorem rule104_v2fractional_real : CRule.HoldsFX rule104.heads rule104 .real := by
  refine ⟨by simp [Supported, rule104.heads], fun E _ => rule104_holdsF (Laws.realWith E) (.real E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule104] at hc hx ⊢
  have B := ExpBase.real E
  have B1 := B.of_deriv (q := fun v => env "v0" + env "v1" * v) (t := x) (q' := env "v1")
    ((((hasDerivAt_id' x).const_mul (env "v1")).const_add (env "v0")).congr_deriv (by simp))
    hc.2.1 (hF.mono fun v hv => by slope_values [rule104] at hv; exact hv.1.1)
  have B2 := B.of_deriv (q := fun v => env "w0" + env "w1" * v) (t := x) (q' := env "w1")
    ((((hasDerivAt_id' x).const_mul (env "w1")).const_add (env "w0")).congr_deriv (by simp))
    hc.2.2.1 (hF.mono fun v hv => by slope_values [rule104] at hv; exact hv.1.2)
  generalize env "F" = F, env "G" = G, env "a" = a, env "b" = b, env "n" = n, env "u" = u, env "v0"
      = v0, env "v1" = v1, env "w0" = w0, env "w1" = w1 at *
  refine defined_of_eq_mul hx.2 (Real.exp_pos (Real.log F * (v0 + v1 * x))) ?_
  rw [(B1.2 (v0 + v1 * x)).2, (B2.2 (w0 + w1 * x)).2]
  have e1 : (Interp.real.withExt E).exp ((Interp.real.withExt E).ln G * (w0 + w1 * x)) = Real.exp
      (Real.log F * (v0 + v1 * x)) *
      (Interp.real.withExt E).exp ((Interp.real.withExt E).ln G * (w0 + w1 * x) + -1 *
        (Interp.real.withExt E).ln F * (v0 + v1 * x)) := by
    refine .trans ?_ (Real.exp_add _ _)
    refine congrArg Real.exp ?_
    change Real.log G * _ = _ + (Real.log G * _ + -1 * Real.log F * _)
    ring
  rw [e1]
  change _ * Real.exp (Real.log F * _) + _ = _
  ring

theorem rule104_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule104.conditions rule104.body rule104.offCutComplex := by
  have B := ExpBase.complex E
  refine cutThin_of_condition (.ne (.app2 .add (.app2 .mul (.app1 .ln (.var "G")) (.var "w1"))
      (.app2 .mul
    (.app2 .mul (.int (-1)) (.app1 .ln (.var "F"))) (.var "v1"))) (.int 0))
    (cutThin_bases fun env hc t t0 hF e he => ?_) fun env hc hn t hF v e he => ?_
  · obtain ⟨h1, hc⟩ := hc
    slope_values [rule104] at hc h1
    simp only [rule104, List.mem_cons, List.not_mem_nil, or_false] at he
    obtain rfl := he
    have B1 := B.of_deriv (q := fun v => env "v0" + env "v1" * v) (t := t) (q' := env "v1")
      ((((hasDerivAt_id' t).const_mul (env "v1")).const_add (env "v0")).congr_deriv (by simp))
      hc.2.1 (hF.mono fun v hv => by slope_values [rule104] at hv; exact hv.1.1)
    have B2 := B.of_deriv (q := fun v => env "w0" + env "w1" * v) (t := t) (q' := env "w1")
      ((((hasDerivAt_id' t).const_mul (env "w1")).const_add (env "w0")).congr_deriv (by simp))
      hc.2.2.1 (hF.mono fun v hv => by slope_values [rule104] at hv; exact hv.1.2)
    refine ⟨.of_forall fun v => ?_, (varies_exp t (env "a")
      (Complex.log (env "G") * env "w0" + -1 * Complex.log (env "F") * env "v0")
      hc.2.2.2.2.1 (b := Complex.log (env "G") * env "w1" + -1 * Complex.log (env "F") * env "v1")
        h1.2).congr fun v => ?_⟩
    · slope_values [rule104]
      exact ⟨B2.1, B1.1⟩
    · slope_values [rule104]
      refine congrArg (fun y => env "a" + env "b" * Complex.exp y) ?_
      change Complex.log (env "G") * _ + -1 * Complex.log (env "F") * _ = _
      ring
  · slope_values [rule104] at hc hn
    simp only [rule104, List.mem_cons, List.not_mem_nil, or_false] at he
    obtain rfl := he
    have B1 := B.of_deriv (q := fun v => env "v0" + env "v1" * v) (t := t) (q' := env "v1")
      ((((hasDerivAt_id' t).const_mul (env "v1")).const_add (env "v0")).congr_deriv (by simp))
      hc.2.1 (hF.mono fun v hv => by slope_values [rule104] at hv; exact hv.1.1)
    have B2 := B.of_deriv (q := fun v => env "w0" + env "w1" * v) (t := t) (q' := env "w1")
      ((((hasDerivAt_id' t).const_mul (env "w1")).const_add (env "w0")).congr_deriv (by simp))
      hc.2.2.1 (hF.mono fun v hv => by slope_values [rule104] at hv; exact hv.1.2)
    have L := Laws.complexWith E
    have ic := hc.2.2.2.2.2.2.2
    have h := (L.read _ _).2.1 (ic.resolve_left hn)
    slope_values [rule104] at h
    have hn' := not_and_not_right.1 hn ⟨B2.1, B1.1⟩
    have hs := h.2.resolve_right fun h => hc.1 h.2
    refine ⟨by slope_values [rule104]; exact ⟨B2.1, B1.1⟩, ?_⟩
    slope_values [rule104]
    rw [(B1.2 _).2, (B2.2 _).2, ← L.fn.exp_neg, ← L.fn.exp_add] at hs
    convert hs using 4
    linear_combination v * hn'

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule104_v2fractional_complex : CRule.HoldsFX rule104.heads rule104 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule104.heads]) rule104_cut (.inl rfl)
    fun E => rule104_holdsF (Laws.complexWith E) (.complex E)
      (bases_complex E _ _ _ _ _ (by simp [rule104]))

end OSR.Rubi.S2_3
