module

public import OSR.Heads.AppellF1
public import OSR.Toolkit.Hypergeometric2F1Calc

@[expose] public section

/-!
# `AppellF1` in rule proofs

`AppellF1Calc I P F Off` collects what the proofs of the rules with `AppellF1` use, for the real and
the complex interpretation: `F` is the function and `Off z` says that `z` is off the cut `[1, ∞)`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

structure AppellF1Calc {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) (P : PowerExt I)
    (F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜) (Off : 𝕜 → Prop) : Prop extends CutCalc I P Off where
  head : ∀ a b₁ b₂ c x y,
    I.ext.head ⟨"rubi1", "AppellF1"⟩ [a, b₁, b₂, c, x, y] = F a b₁ b₂ x y
  dom : ∀ a b₁ b₂ c x y, I.ext.headDefined ⟨"rubi1", "AppellF1"⟩ [a, b₁, b₂, c, x, y] ↔
    AppellF1Domain Off a b₁ b₂ c x y
  deriv : ∀ a b₁ b₂ k₁ k₂ s, ¬NonposInt a → Off (k₁ * s) ∨ NonposInt b₁ →
    Off (k₂ * s) ∨ NonposInt b₂ →
    ∃ F', HasDerivAt (fun s => F a b₁ b₂ (k₁ * s) (k₂ * s)) F' s ∧
      s * F' + a * F a b₁ b₂ (k₁ * s) (k₂ * s) =
        a * (P.pow (1 - k₁ * s) (-b₁) * P.pow (1 - k₂ * s) (-b₂))

namespace AppellF1Calc

theorem real {E : Ext ℝ} {l : List HeadSem} (hl : Heads.appellF1 ∈ l)
    (hE : E.Admits HeadSem.real l) :
    AppellF1Calc (Interp.real.withExt E) (PowerExt.realWith E) realAppellF1 (· < 1) := by
  have h := hE Heads.appellF1 hl _ rfl
  simp only [Ext.Gives, Heads.appellF1] at h
  exact ⟨.real E, fun a b₁ b₂ c x y => (h _).1, fun a b₁ b₂ c x y => (h _).2,
    fun a b₁ b₂ k₁ k₂ s ha h₁ h₂ => realAppellF1_deriv ha h₁ h₂⟩

theorem complex {E : Ext ℂ} {l : List HeadSem} (hl : Heads.appellF1 ∈ l)
    (hE : E.Admits HeadSem.complex l) :
    AppellF1Calc (Interp.complex.withExt E) (PowerExt.complexWith E) appellF1
      (fun z => 1 - z ∈ Complex.slitPlane) := by
  have h := hE Heads.appellF1 hl _ rfl
  simp only [Ext.Gives, Heads.appellF1] at h
  exact ⟨.complex E, fun a b₁ b₂ c x y => (h _).1, fun a b₁ b₂ c x y => (h _).2,
    fun a b₁ b₂ k₁ k₂ s ha h₁ h₂ => appellF1_deriv ha h₁ h₂⟩

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

/-- A factor `y` in front of the function, where `y' = a σ` and `y w' = σ w`. -/
theorem mul_left (H : AppellF1Calc I P F Off) {a b₁ b₂ k₁ k₂ t σ w' : 𝕜} {y w : 𝕜 → 𝕜}
    (ha : ¬NonposInt a) (h₁ : Off (k₁ * w t) ∨ NonposInt b₁) (h₂ : Off (k₂ * w t) ∨ NonposInt b₂)
    (hy : HasDerivAt y (a * σ) t) (hw : HasDerivAt w w' t) (hσ : y t * w' = σ * w t) :
    HasDerivAt (fun v => y v * F a b₁ b₂ (k₁ * w v) (k₂ * w v))
      (a * σ * (P.pow (1 - k₁ * w t) (-b₁) * P.pow (1 - k₂ * w t) (-b₂))) t := by
  obtain ⟨F', h1, h2⟩ := H.deriv a b₁ b₂ k₁ k₂ (w t) ha h₁ h₂
  refine (hy.fun_mul (h1.comp t hw)).congr_deriv ?_
  simp only [Function.comp]
  linear_combination σ * h2 + F' * hσ

/-- The exponents `p` of a factor `u^p` for which the rules are proved: `p` is not an integer and
`l > 0`, where `1 - z = l u`, or `p = 0, 1, 2, …`. -/
theorem exponent (H : AppellF1Calc I P F Off) {l p : 𝕜} (h₁ : (∃ k : ℤ, p = k) ∨ I.lt 0 l)
    (h₂ : (∀ k : ℤ, p ≠ k) ∨ I.lt 0 p ∨ p = 0) :
    ((∀ k : ℤ, p ≠ k) ∧ I.lt 0 l) ∨ ∃ n : ℕ, p = n := by
  by_cases hp : ∀ k : ℤ, p ≠ k
  · exact .inl ⟨hp, h₁.resolve_left fun ⟨k, hk⟩ => hp k hk⟩
  · right
    rcases h₂.resolve_left hp with h | rfl
    · push Not at hp
      obtain ⟨k, rfl⟩ := hp
      rcases le_or_gt k 0 with hk | hk
      · refine absurd ⟨(-k).toNat, ?_⟩ (H.pos _ h)
        have : (((-k).toNat : ℤ) : 𝕜) = ((-k : ℤ) : 𝕜) := by rw [Int.toNat_of_nonneg (by omega)]
        rw [← Int.cast_natCast, this]
        push_cast
        ring
      · exact ⟨k.toNat, by rw [← Int.cast_natCast, Int.toNat_of_nonneg hk.le]⟩
    · exact ⟨0, by simp⟩

/-- A power of `u` in terms of `1 - z = l u`. -/
theorem scaled (K : PowerCalc I P) (H : AppellF1Calc I P F Off) (A : PowerAlg I P) {l p u z : 𝕜}
    (hl : l ≠ 0) (h : ((∀ k : ℤ, p ≠ k) ∧ I.lt 0 l) ∨ ∃ n : ℕ, p = n) (hd : P.powDefined u p)
    (hz : 1 - z = l * u) :
    (Off z ∨ NonposInt (-p)) ∧ P.powDefined l p ∧ P.pow l p ≠ 0 ∧
      P.pow (1 - z) p = P.pow l p * P.pow u p := by
  rw [hz]
  rcases h with ⟨hp, hl'⟩ | ⟨n, rfl⟩
  · have h1 := H.scale _ _ _ hl' hd
    obtain ⟨h2, h3⟩ := A.mul_base l u p (.inr hl') h1 hd
    refine ⟨.inl ?_, h2, A.ne_zero _ _ h2, h3⟩
    have := H.off _ _ h1 hp
    rwa [← hz, sub_sub_cancel] at this
  · have e : ∀ u, P.pow u (n : 𝕜) = u ^ n := fun u => by simpa using K.pow_int u n
    refine ⟨.inr ⟨n, rfl⟩, by simpa using K.int_defined l n hl, ?_, ?_⟩
    · rw [e]; exact pow_ne_zero n hl
    · rw [e, e, e, mul_pow]

/-- `scaled` for `u = a + b w`, with `a^p` instead of `(1/a)^p`. -/
theorem factor (K : PowerCalc I P) (H : AppellF1Calc I P F Off) (A : PowerAlg I P) {a b p w : 𝕜}
    (ha : a ≠ 0) (h : ((∀ k : ℤ, p ≠ k) ∧ I.lt 0 a) ∨ ∃ n : ℕ, p = n)
    (hd : P.powDefined (a + b * w) p) :
    (Off (-(b * w * a⁻¹)) ∨ NonposInt (-p)) ∧ P.powDefined a p ∧
      P.pow (a + b * w) p = P.pow a p * P.pow (1 - -(b * w * a⁻¹)) p := by
  have e : 1 - -(b * w * a⁻¹) = a⁻¹ * (a + b * w) := by field_simp; ring
  rcases h with ⟨hp, ha'⟩ | ⟨n, rfl⟩
  · obtain ⟨h1, h2, h3⟩ := H.split A ha' hd
    exact ⟨(scaled K H A (inv_ne_zero ha) (.inl ⟨hp, (H.inv_pos a ha').1⟩) hd e).1, h2, by rw [e, h3]⟩
  · have e' : ∀ u, P.pow u (n : 𝕜) = u ^ n := fun u => by simpa using K.pow_int u n
    refine ⟨.inr ⟨n, rfl⟩, by simpa using K.int_defined a n ha, ?_⟩
    rw [e, e', e', e', ← mul_pow, mul_inv_cancel_left₀ ha]

/-- `∫ σ (a + b w)^p (c + d w)^q`, where `y' = B σ` and `y w' = σ w`. -/
theorem binom (K : PowerCalc I P) (H : AppellF1Calc I P F Off) (A : PowerAlg I P)
    {a b c d B p q σ t w' : 𝕜} {w y : 𝕜 → 𝕜} (ha : a ≠ 0) (hc : c ≠ 0)
    (hp : ((∀ k : ℤ, p ≠ k) ∧ I.lt 0 a) ∨ ∃ n : ℕ, p = n)
    (hq : ((∀ k : ℤ, q ≠ k) ∧ I.lt 0 c) ∨ ∃ n : ℕ, q = n)
    (hB : ¬NonposInt B) (h₁ : P.powDefined (a + b * w t) p)
    (h₂ : P.powDefined (c + d * w t) q) (hy : HasDerivAt y (B * σ) t)
    (hw : HasDerivAt w w' t) (hσ : y t * w' = σ * w t) :
    HasDerivAt (fun v => P.pow a p * P.pow c q *
        (y v * F B (-p) (-q) (-(b * w v * a⁻¹)) (-(d * w v * c⁻¹))))
      (B * σ * (P.pow (a + b * w t) p * P.pow (c + d * w t) q)) t := by
  obtain ⟨o₁, -, e₁⟩ := factor K H A ha hp h₁
  obtain ⟨o₂, -, e₂⟩ := factor K H A hc hq h₂
  have e : ∀ b a v : 𝕜, -(b * w v * a⁻¹) = -(b * a⁻¹) * w v := fun b a v => by ring
  rw [e₁, e₂]
  simp only [e] at o₁ o₂ ⊢
  refine ((H.mul_left (b₁ := -p) (b₂ := -q) hB o₁ o₂ hy hw hσ).const_mul
    (P.pow a p * P.pow c q)).congr_deriv ?_
  rw [neg_neg, neg_neg]
  ring

end AppellF1Calc

theorem appellF1_supported_real : Supported HeadSem.real [Heads.appellF1] := by
  simp [Supported, Heads.appellF1]

theorem appellF1_supported_complex : Supported HeadSem.complex [Heads.appellF1] := by
  simp [Supported, Heads.appellF1]

end OSR.Toolkit
