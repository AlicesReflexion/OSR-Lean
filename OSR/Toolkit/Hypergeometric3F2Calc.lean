module

public import OSR.Heads.HypergeometricPFQ
public import OSR.Toolkit.Hypergeometric2F1Calc
public import OSR.FractionalPower.InverseFunctions
public import OSR.Toolkit.LinearCombination

@[expose] public section

/-!
# `₃F₂(1, s, s; s + 1/2, s + 1; z)` in rules, over ℝ and ℂ

`Hyp3F2Calc` reads the head.  `Hyp3F2Calc.inverse_sine` is the derivative that RUBI's integrals of
`x^m arcsin(c x)/√(d + e x²)` and its variants need.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `I` reads `HypergeometricPFQ[{1, s, s}, {s + 1/2, s + 1}, z]` as `T s z`, and
`Hypergeometric2F1` as `F`. -/
structure Hyp3F2Calc {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) (P : PowerExt I)
    (T : 𝕜 → 𝕜 → 𝕜) (F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜) (Off : 𝕜 → Prop) : Prop
    extends Hyp2F1Calc I P F Off where
  head3 : ∀ a s s' c d z,
    I.ext.head ⟨"rubi1", "HypergeometricPFQ"⟩ [3, a, s, s', c, d, z] = T s z
  dom3 : ∀ {s c d z : 𝕜}, ¬NonposInt s → ¬NonposInt (s - 1 / 2) → Off z → c = s + 1 / 2 → d = s + 1 →
    I.ext.headDefined ⟨"rubi1", "HypergeometricPFQ"⟩ [3, 1, s, s, c, d, z]
  deriv3 : ∀ {s z : 𝕜}, ¬NonposInt s → ¬NonposInt (s - 1 / 2) → Off z → ∃ T', HasDerivAt (T s) T' z ∧
    z * T' + s * T s z =
      s * (P.pow (1 - z) (-(1 / 2)) * F (1 / 2) (s - 1 / 2) (s - 1 / 2 + 1) z)

namespace Hyp3F2Calc

theorem real {E : Ext ℝ} {l : List HeadSem} (hl : Heads.hypergeometric2F1 ∈ l)
    (hl' : Heads.hypergeometricPFQ ∈ l) (hE : E.Admits HeadSem.real l) :
    Hyp3F2Calc (Interp.real.withExt E) (PowerExt.realWith E) realHypergeometric3F2
      realHypergeometric2F1 (· < 1) := by
  have h := hE Heads.hypergeometricPFQ hl' _ rfl
  simp only [Ext.Gives, Heads.hypergeometricPFQ] at h
  exact ⟨.real hl hE, fun a s s' c d z => (h _).1.trans (if_pos rfl),
    fun h1 h2 h3 h4 h5 => (h _).2.2 (.inr ⟨rfl, rfl, rfl, h4, h5, h1, h2, h3⟩),
    fun h1 h2 h3 => realHypergeometric3F2_deriv h1 h2 h3⟩

theorem complex {E : Ext ℂ} {l : List HeadSem} (hl : Heads.hypergeometric2F1 ∈ l)
    (hl' : Heads.hypergeometricPFQ ∈ l) (hE : E.Admits HeadSem.complex l) :
    Hyp3F2Calc (Interp.complex.withExt E) (PowerExt.complexWith E) hypergeometric3F2
      hypergeometric2F1 (fun z => 1 - z ∈ Complex.slitPlane) := by
  have h := hE Heads.hypergeometricPFQ hl' _ rfl
  simp only [Ext.Gives, Heads.hypergeometricPFQ] at h
  exact ⟨.complex hl hE, fun a s s' c d z => (h _).1.trans (if_pos rfl),
    fun h1 h2 h3 h4 h5 => (h _).2.2 (.inr ⟨rfl, rfl, rfl, h4, h5, h1, h2, h3⟩),
    fun h1 h2 h3 => hypergeometric3F2_deriv h1 h2 h3⟩

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {T : 𝕜 → 𝕜 → 𝕜} {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

/-- A continuous function with a constant square that is not 0 is constant near each point. -/
theorem _root_.OSR.Toolkit.eventually_eq_of_sq {g : 𝕜 → 𝕜} {t C : 𝕜} (hg : ContinuousAt g t)
    (h : ∀ᶠ v in 𝓝 t, g v ^ 2 = C) (h0 : C ≠ 0) : ∀ᶠ v in 𝓝 t, g v = g t := by
  have h1 := h.self_of_nhds
  have h2 : g t ≠ 0 := fun e => h0 (by rw [← h1, e]; ring)
  have h3 : g t + g t ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero h2
  filter_upwards [h, (hg.add_const (g t)).eventually_ne h3] with v h4 h5
  have h6 : (g v - g t) * (g v + g t) = 0 := by linear_combination h4 - h1
  exact sub_eq_zero.1 ((mul_eq_zero.1 h6).resolve_right h5)

/-- `x^(m+1) A(x) ₂F₁(1/2, (m+1)/2; (m+3)/2; k x²)/(m+1) - b x^(m+2) ₃F₂(…; k x²)/((m+1)(m+2))` for a
function `A` with `A' = b (1 - k x²)^(-1/2)`, where `u` stands for `f x`: its derivative is
`x^m A(x) (1 - k x²)^(-1/2)`. -/
theorem inverse_sine (H : Hyp3F2Calc I P T F Off) (K : PowerCalc I P) {A : 𝕜 → 𝕜}
    {b f k m t : 𝕜} (hf : f ≠ 0) (hm : ∀ j : ℤ, m ≠ j) (hp : P.powDefined (f * t) m)
    (hz : Off (k * t ^ 2)) (hA : HasDerivAt A (b * P.pow (1 - k * t ^ 2) (-(1 / 2))) t) :
    HasDerivAt (fun v => P.pow (f * v) (m + 1) * (f * (m + 1))⁻¹ * A v *
        F (1 / 2) ((m + 1) / 2) ((m + 1) / 2 + 1) (k * v ^ 2) -
      b * P.pow (f * v) (m + 2) * (f ^ 2 * (m + 1) * (m + 2))⁻¹ * T ((m + 2) / 2) (k * v ^ 2))
      (P.pow (f * t) m * A t * P.pow (1 - k * t ^ 2) (-(1 / 2))) t := by
  have hu0 := K.ne_zero _ _ hp
  have ht : t ≠ 0 := right_ne_zero_of_mul hu0
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have e1 : m + 1 ≠ 0 := fun h => hm (-1) (by push_cast; linear_combination h)
  have e2 : m + 2 ≠ 0 := fun h => hm (-2) (by push_cast; linear_combination h)
  have n1 : ¬NonposInt ((m + 1) / 2) := not_nonposInt.2 fun j h => hm (-(2 * j) - 1) (by
    push_cast; field_simp at h; linear_combination h)
  have n2 : ¬NonposInt ((m + 2) / 2) := not_nonposInt.2 fun j h => hm (-(2 * j) - 2) (by
    push_cast; field_simp at h; linear_combination h)
  have e3 : (m + 2) / 2 - 1 / 2 = (m + 1) / 2 := by ring
  have hk : HasDerivAt (fun v => k * v ^ 2) (k * (2 * t)) t :=
    ((hasDerivAt_pow 2 t).const_mul k).congr_deriv (by norm_num)
  have hu : HasDerivAt (fun v => f * v) f t := ((hasDerivAt_id' t).const_mul f).congr_deriv (mul_one f)
  have p1 : P.powDefined (f * t) (m + 1) := by simpa using K.shift_defined _ _ 1 hp
  have p2 : P.powDefined (f * t) (m + 2) := by simpa using K.shift_defined _ _ 2 hp
  have q1 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) := by
    simpa using K.pow_add_int (f * t) m 1 hu0
  have q2 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 := by
    have := K.pow_add_int (f * t) m 2 hu0
    push_cast at this
    exact this.trans (by norm_cast)
  have d1 := chain (f := fun v => f * v) (K.deriv _ _ p1) hu
  have d2 := chain (f := fun v => f * v) (K.deriv _ _ p2) hu
  rw [add_sub_cancel_right] at d1
  rw [show m + 2 - 1 = m + 1 by ring] at d2
  obtain ⟨F', hF, eF⟩ := H.deriv (1 / 2) ((m + 1) / 2) (k * t ^ 2) n1 (.inl hz)
  obtain ⟨T', hT, eT⟩ := H.deriv3 (s := (m + 2) / 2) n2 (e3 ▸ n1) hz
  rw [e3] at eT
  have hF' := chain (f := fun v => k * v ^ 2) hF hk
  have hT' := chain (f := fun v => k * v ^ 2) hT hk
  refine ((((d1.mul_const _).fun_mul hA).fun_mul hF').fun_sub
    (((d2.const_mul b).mul_const _).fun_mul hT')).congr_deriv ?_
  rw [q1, q2]
  generalize P.pow (f * t) m = W at *
  generalize P.pow (1 - k * t ^ 2) (-(1 / 2)) = r at *
  generalize F (1 / 2) ((m + 1) / 2) ((m + 1) / 2 + 1) (k * t ^ 2) = X at *
  generalize T ((m + 2) / 2) (k * t ^ 2) = Y at *
  generalize A t = a at *
  field_simp
  linear_combination 2 * W * a * (m + 2) * eF - 2 * W * b * t * eT

/-- `inverse_sine` with factors `R` and `Q` that are constant near `t`, as the quotients of square
roots in RUBI's results are. -/
theorem scaled_inverse_sine (H : Hyp3F2Calc I P T F Off) (K : PowerCalc I P) {A R Q : 𝕜 → 𝕜}
    {b f k m t : 𝕜} (hf : f ≠ 0) (hm : ∀ j : ℤ, m ≠ j) (hp : P.powDefined (f * t) m)
    (hz : Off (k * t ^ 2)) (hA : HasDerivAt A (b * P.pow (1 - k * t ^ 2) (-(1 / 2))) t)
    (hR : ∀ᶠ v in 𝓝 t, R v = R t) (hQ : ∀ᶠ v in 𝓝 t, Q v = Q t) (hRQ : Q t = -(R t * b)) :
    HasDerivAt (fun v => P.pow (f * v) (m + 1) * (f * (m + 1))⁻¹ * R v * A v *
        F (1 / 2) ((m + 1) / 2) ((m + 1) / 2 + 1) (k * v ^ 2) +
      P.pow (f * v) (m + 2) * (f ^ 2 * (m + 1) * (m + 2))⁻¹ * Q v * T ((m + 2) / 2) (k * v ^ 2))
      (P.pow (f * t) m * A t * (R t * P.pow (1 - k * t ^ 2) (-(1 / 2)))) t := by
  refine (((H.inverse_sine K hf hm hp hz hA).const_mul (R t)).congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [hR, hQ] with v h1 h2
  rw [h1, h2, hRQ]
  ring

end Hyp3F2Calc

/-! ### Square roots in these rules -/

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem Laws.pow_neg_half (L : Laws I P) {u : 𝕜} (h : I.rootDefined u 2) (h0 : u ≠ 0) :
    P.pow u (-(1 / 2)) = (I.root u 2)⁻¹ := by
  have h1 := L.pow.pow_add_int u 2⁻¹ (-1) h0
  have h2 := L.root_sq u h
  have h3 : I.root u 2 ≠ 0 := fun e => h0 (by rw [← h2, e]; ring)
  rw [show (2⁻¹ : 𝕜) + ((-1 : ℤ) : 𝕜) = -(1 / 2) by push_cast; ring, L.pow_half u h0,
    zpow_neg_one] at h1
  rw [h1]
  nth_rw 2 [← h2]
  field_simp

/-- Where `√(1 - z)` has a value and is not 0, `z` is off the cut `[1, ∞)`. -/
theorem CutCalc.of_root {Off : 𝕜 → Prop} (H : CutCalc I P Off) (L : Laws I P) {z : 𝕜}
    (h : I.rootDefined (1 - z) 2) (h0 : 1 - z ≠ 0) : Off z := by
  have h1 := H.off _ (1 / 2) (L.root_pow _ _ h h0) fun k hk => by
    have h2 : ((1 : ℤ) : 𝕜) = ((2 * k : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hk
    have h3 := Int.cast_injective h2
    omega
  simpa using h1

/-- `√u/√(d u)` is constant near a point where `u` is not 0. -/
theorem root_ratio (ic : InvCalc I) {u w : 𝕜 → 𝕜} {u' w' d t : 𝕜} (hu : HasDerivAt u u' t)
    (hw : HasDerivAt w w' t) (hud : ∀ᶠ v in 𝓝 t, I.rootDefined (u v) 2)
    (hwd : ∀ᶠ v in 𝓝 t, I.rootDefined (w v) 2) (e : ∀ v, w v = d * u v) (hd : d ≠ 0)
    (h0 : u t ≠ 0) :
    ∀ᶠ v in 𝓝 t, I.root (u v) 2 * (I.root (w v) 2)⁻¹ = I.root (u t) 2 * (I.root (w t) 2)⁻¹ := by
  have h1 : w t ≠ 0 := by rw [e]; exact mul_ne_zero hd h0
  have h2 := ((ic.root _ hud.self_of_nhds h0).comp t hu).continuousAt
  have h3 := ((ic.root _ hwd.self_of_nhds h1).comp t hw).continuousAt
  refine eventually_eq_of_sq (C := d⁻¹)
    (h2.mul (h3.inv₀ (ic.root_ne hwd.self_of_nhds h1))) ?_ (inv_ne_zero hd)
  filter_upwards [hud, hwd, hu.continuousAt.eventually_ne h0] with v g1 g2 g3
  rw [mul_pow, inv_pow, ic.root_sq _ g1, ic.root_sq _ g2, e]
  field_simp

end

/-! ### The rules -/

namespace Hyp3F2Calc

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {T : 𝕜 → 𝕜 → 𝕜} {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

/-- The two functions in RUBI's results have a value for `z` off the cut. -/
theorem domains (H : Hyp3F2Calc I P T F Off) {m z : 𝕜} (hm : ∀ j : ℤ, m ≠ j) (hz : Off z) :
    Hypergeometric2F1Domain Off 2⁻¹ ((1 + m) * 2⁻¹) ((3 + m) * 2⁻¹) z ∧
      I.ext.headDefined ⟨"rubi1", "HypergeometricPFQ"⟩
        [3, 1, 1 + m * 2⁻¹, 1 + m * 2⁻¹, 3 * 2⁻¹ + m * 2⁻¹, 2 + m * 2⁻¹, z] := by
  have n1 : ¬NonposInt ((1 + m) * 2⁻¹) := not_nonposInt.2 fun j h => hm (-(2 * j) - 1) (by
    push_cast; field_simp at h; linear_combination h)
  have n2 : ¬NonposInt (1 + m * 2⁻¹) := not_nonposInt.2 fun j h => hm (-(2 * j) - 2) (by
    push_cast; field_simp at h; linear_combination h)
  refine ⟨.inl ⟨by ring, n1, .inl hz⟩, H.dom3 n2 ?_ hz (by ring) (by ring)⟩
  rwa [show 1 + m * 2⁻¹ - 1 / 2 = (1 + m) * 2⁻¹ by ring]

/-- `scaled_inverse_sine` with the terms as the rules have them. -/
theorem normal_form (H : Hyp3F2Calc I P T F Off) (L : Laws I P) {A R Q : 𝕜 → 𝕜} {B f k m t : 𝕜}
    (hf : f ≠ 0) (hm : ∀ j : ℤ, m ≠ j) (hp : P.powDefined (f * t) m)
    (hr : I.rootDefined (1 + -(k * t ^ 2)) 2) (h0 : 1 + -(k * t ^ 2) ≠ 0)
    (hA : HasDerivAt A (B * (I.root (1 + -(k * t ^ 2)) 2)⁻¹) t)
    (hR : ∀ᶠ v in 𝓝 t, R v = R t) (hQ : ∀ᶠ v in 𝓝 t, Q v = Q t) (hRQ : Q t = -(R t * B)) :
    HasDerivAt (fun v => P.pow (f * v) (m + 1) * ((m + 1)⁻¹ * f⁻¹) * R v * A v *
        F 2⁻¹ ((1 + m) * 2⁻¹) ((3 + m) * 2⁻¹) (k * v ^ 2) +
      P.pow (f * v) (m + 2) * ((m + 2)⁻¹ * ((m + 1)⁻¹ * (f ^ 2)⁻¹)) * Q v *
        T (1 + m * 2⁻¹) (k * v ^ 2))
      (P.pow (f * t) m * A t * (R t * (I.root (1 + -(k * t ^ 2)) 2)⁻¹)) t := by
  have e : 1 + -(k * t ^ 2) = 1 - k * t ^ 2 := by ring
  rw [e] at hr h0 hA ⊢
  rw [← L.pow_neg_half hr h0] at hA ⊢
  have h := H.scaled_inverse_sine L.pow hf hm hp (H.toCutCalc.of_root L hr h0) hA hR hQ hRQ
  rw [show (1 / 2 : 𝕜) = 2⁻¹ by ring, show (m + 1) / 2 + 1 = (3 + m) * 2⁻¹ by ring,
    show (m + 1) / 2 = (1 + m) * 2⁻¹ by ring, show (m + 2) / 2 = 1 + m * 2⁻¹ by ring] at h
  rw [show (1 / 2 : 𝕜) = 2⁻¹ by ring]
  refine h.congr_of_eventuallyEq (.of_forall fun v => ?_)
  simp only [mul_inv]
  ring

end Hyp3F2Calc

end OSR.Toolkit
