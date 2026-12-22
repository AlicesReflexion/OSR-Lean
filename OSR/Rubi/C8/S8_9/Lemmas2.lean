module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.C8.S8_6.Lemmas
public import OSR.Rubi.C8.S8_9.Lemmas
public import OSR.Toolkit.IncompleteGamma
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PowerSubstitution

@[expose] public section

/-! # Rubi section 8.9: more lemmas (core v2 layout, docs/core-v2.md)

Square roots and integer powers of the product logarithm, the incomplete gamma function at
positive arguments (over ℝ), and the substitution `u = W(x)`. -/

namespace OSR.Rubi.S8_9

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {W : 𝕜 → 𝕜} {D : Set 𝕜}

/-- The derivative of `√(c W(a xⁿ))`. -/
theorem root_deriv (wc : ProductLogCalc I W D) (K : PowerCalc I P) (Q : RootCalc I)
    {a c n p t : 𝕜} (hn : P.powDefined t n) (hD : a * P.pow t n ∈ D)
    (hp : P.powDefined (c * W (a * P.pow t n)) p)
    (hr : I.rootDefined (c * W (a * P.pow t n)) 2) :
    HasDerivAt (fun v => I.root (c * W (a * P.pow v n)) 2)
      (I.root (c * W (a * P.pow t n)) 2 * n * (2 * t * (1 + W (a * P.pow t n)))⁻¹) t := by
  have h1 := K.ne_zero _ _ hp
  have hw := right_ne_zero_of_mul h1
  have hc := left_ne_zero_of_mul h1
  have hz := wc.arg_ne _ hD hw
  have hT := right_ne_zero_of_mul hz
  have ha := left_ne_zero_of_mul hz
  have h0 := K.ne_zero _ _ hn
  have h2 := wc.one_add_ne _ hD
  have h3 := Q.sq _ hr
  have h4 : I.root (c * W (a * P.pow t n)) 2 ≠ 0 := fun h => h1 (by rw [← h3, h]; simp)
  have H := (Q.deriv _ hr h1).comp t (((wc.deriv _ hD hw).comp t
    ((K.hasDerivAt_var hn).const_mul a)).const_mul c)
  refine H.congr_deriv ?_
  have h5 : (I.root (c * W (a * P.pow t n)) 2)⁻¹ =
      I.root (c * W (a * P.pow t n)) 2 * (c * W (a * P.pow t n))⁻¹ := by
    nth_rewrite 3 [← h3]
    field_simp
  rw [h5]
  field_simp

/-- `W(z)^k = z^k e^(-k W(z))`. -/
theorem pow_eq_mul_exp (wc : ProductLogCalc I W D) (C : FunCalc I) {z : 𝕜} (hD : z ∈ D) (k : ℤ) :
    W z ^ k = z ^ k * (I.exp (W z) ^ k)⁻¹ := by
  have h := zpow_ne_zero k (C.exp_ne (W z))
  conv_rhs => rw [← wc.mul_exp z hD, mul_zpow]
  rw [wc.mul_exp z hD]
  field_simp

/-- Powers of positive numbers, and the incomplete gamma function at positive arguments. -/
structure GammaPos (I : Interp 𝕜) (P : PowerExt I) (Γ : 𝕜 → 𝕜 → 𝕜) (DG : 𝕜 → Set 𝕜) : Prop where
  nhds : ∀ z, I.lt 0 z → ∀ᶠ w in 𝓝 z, I.lt 0 w
  mem : ∀ s z, I.lt 0 z → z ∈ DG s
  deriv : ∀ s z, I.lt 0 z → HasDerivAt (Γ s) (-(P.pow z (s + -1) * I.exp (-z))) z
  defined : ∀ z p, I.lt 0 z → P.powDefined z p
  mul : ∀ z s p, I.lt 0 z → P.powDefined (z * s) p → P.pow (z * s) p = P.pow z p * P.pow s p
  right : ∀ z s p, I.lt 0 z → P.powDefined (z * s) p → P.powDefined s p
  exp : ∀ u p, P.powDefined (I.exp u) p ∧ P.pow (I.exp u) p = I.exp (p * u)
  exp_pos : ∀ u, I.lt 0 (I.exp u)

theorem GammaPos.real {E : Ext ℝ} (hE : E.Admits HeadSem.real [Heads.incompleteGamma]) :
    GammaPos (Interp.real.withExt E) (PowerExt.realWith E) realIncompleteGamma
      RealGammaDomain where
  nhds z h := lt_mem_nhds h
  mem s z h := .inl h
  deriv s z h := sub_eq_add_neg s 1 ▸ hasDerivAt_realIncompleteGamma (.inl h)
  defined z p h := .inl h
  mul z s p h hp := by
    have h : 0 < z := h
    rcases hp with hp | ⟨-, k, rfl⟩
    · exact Real.mul_rpow h.le (pos_of_mul_pos_right hp h.le).le
    · change (z * s) ^ (k : ℝ) = z ^ (k : ℝ) * s ^ (k : ℝ)
      rw [Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, mul_zpow]
  right z s p h hp := by
    have h : 0 < z := h
    rcases hp with hp | ⟨h0, k, hk⟩
    · exact .inl (pos_of_mul_pos_right hp h.le)
    · exact .inr ⟨right_ne_zero_of_mul h0, k, hk⟩
  exp u p := ⟨.inl (Real.exp_pos u), by
    change Real.exp u ^ p = Real.exp (p * u)
    rw [← Real.exp_mul, mul_comm]⟩
  exp_pos u := Real.exp_pos u

/-- `W' z = 1 / (e^W (1 + W))` also at `z = 0`, and `W` is open where it is defined. -/
structure ProductLogOpen (I : Interp 𝕜) (W : 𝕜 → 𝕜) (D : Set 𝕜) : Prop where
  deriv : ∀ z ∈ D, HasDerivAt W (1 / (I.exp (W z) * (1 + W z))) z
  map_nhds : ∀ z ∈ D, map W (𝓝 z) = 𝓝 (W z)

theorem map_nhds_of_deriv {F : Type} [RCLike F] {f f' : F → F} {D : Set F} (hD : IsOpen D)
    (h : ∀ z ∈ D, HasDerivAt f (f' z) z) (hc : ∀ z ∈ D, ContinuousAt f' z)
    (h0 : ∀ z ∈ D, f' z ≠ 0) : ∀ z ∈ D, map f (𝓝 z) = 𝓝 (f z) := fun z hz =>
  (hasStrictDerivAt_of_hasDerivAt_of_continuousAt
    (Filter.mem_of_superset (hD.mem_nhds hz) fun w hw => h w hw) (hc z hz)).map_nhds_eq
      (h0 z hz)

theorem ProductLogOpen.real (E : Ext ℝ) : ProductLogOpen (Interp.real.withExt E)
    Heads.realProductLog {x | -Real.exp (-1) < x} := by
  have h1 : ∀ z, -Real.exp (-1) < z → 1 + Heads.realProductLog z ≠ 0 := fun z hz => by
    linarith [Heads.neg_one_lt_realProductLog hz]
  have h2 : ∀ z, -Real.exp (-1) < z → Real.exp (Heads.realProductLog z) *
      (1 + Heads.realProductLog z) ≠ 0 := fun z hz => mul_ne_zero (Real.exp_pos _).ne' (h1 z hz)
  refine ⟨fun z hz => Heads.hasDerivAt_realProductLog hz,
    map_nhds_of_deriv (isOpen_lt continuous_const continuous_id)
      (fun z hz => Heads.hasDerivAt_realProductLog hz) (fun z hz => ?_)
      fun z hz => one_div_ne_zero (h2 z hz)⟩
  have hc := (Heads.hasDerivAt_realProductLog hz).continuousAt
  exact continuousAt_const.div (hc.rexp.mul (continuousAt_const.add hc)) (h2 z hz)

theorem ProductLogOpen.complex (E : Ext ℂ) : ProductLogOpen (Interp.complex.withExt E)
    Heads.complexProductLog Heads.productLogPlane := by
  have h2 : ∀ z ∈ Heads.productLogPlane, Complex.exp (Heads.complexProductLog z) *
      (1 + Heads.complexProductLog z) ≠ 0 := fun z hz =>
    mul_ne_zero (Complex.exp_ne_zero _) (Heads.one_add_complexProductLog_ne_zero hz)
  have ho : IsOpen Heads.productLogPlane :=
    (isOpen_lt continuous_const Complex.continuous_re).union
      (isOpen_ne_fun Complex.continuous_im continuous_const)
  refine ⟨fun z hz => Heads.hasDerivAt_complexProductLog hz,
    map_nhds_of_deriv ho (fun z hz => Heads.hasDerivAt_complexProductLog hz) (fun z hz => ?_)
      fun z hz => one_div_ne_zero (h2 z hz)⟩
  have hc := (Heads.hasDerivAt_complexProductLog hz).continuousAt
  exact continuousAt_const.div (hc.cexp.mul (continuousAt_const.add hc)) (h2 z hz)

theorem realProductLog_pos {z : ℝ} (h : 0 < z) : 0 < Heads.realProductLog z := by
  have h1 := Heads.realProductLog_mul_exp ((neg_lt_zero.2 (Real.exp_pos (-1))).trans h)
  exact (mul_pos_iff_of_pos_right (Real.exp_pos _)).1 (h1.symm ▸ h)

theorem lt_neg_productLog_arg {m a x : ℝ} (hm : ∀ k : ℤ, ¬m = k) (ha : a * (m + 1) < 0)
    (hx : 0 < x ∨ (x ≠ 0 ∧ ∃ k : ℤ, m = k)) (hD : -Real.exp (-1) < a * x) :
    0 < (-1 + -m) * Heads.realProductLog (a * x) := by
  have h0 : 0 < x := hx.resolve_right fun h => h.2.elim hm
  have h1 := Heads.realProductLog_mul_exp hD
  have h2 := Real.exp_pos (Heads.realProductLog (a * x))
  have h3 : 0 < (-1 + -m) * Heads.realProductLog (a * x) *
      Real.exp (Heads.realProductLog (a * x)) := by
    rw [mul_assoc, h1]
    nlinarith
  exact (mul_pos_iff_of_pos_right h2).1 h3

end OSR.Rubi.S8_9
