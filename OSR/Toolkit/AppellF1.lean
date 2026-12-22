module

public import OSR.Toolkit.Hypergeometric2F1

@[expose] public section

/-!
# Appell's `F₁(a; b₁, b₂; a + 1; x, y)`

RUBI uses `AppellF1[a, b₁, b₂, c, x, y]` with `c = a + 1`.  Then it is
`a ∫₀¹ t^(a-1) (1 - t x)^(-b₁) (1 - t y)^(-b₂) dt` for `Re a > 0` (DLMF 16.15.1), and
`OSR.Toolkit.rayIntegral` continues it to the other `a`, except `0, -1, -2, …`.
Along a line `(k₁ s, k₂ s)` it solves `s F' + a F = a (1 - k₁ s)^(-b₁) (1 - k₂ s)^(-b₂)`.
-/

namespace OSR.Toolkit

open Filter Topology Set

theorem rayIntegralAux_const_mul (N : ℕ) (c : ℂ) : ∀ (B : ℂ) (f : ℂ → ℂ) (z : ℂ),
    rayIntegralAux N B (fun w => c * f w) z = c * rayIntegralAux N B f z := by
  induction N with
  | zero =>
    intro B f z
    simp only [rayIntegralAux]
    rw [show (fun t : ℝ => (t : ℂ) ^ (B - 1) * (c * f (t * z))) =
      fun t : ℝ => c * ((t : ℂ) ^ (B - 1) * f (t * z)) by funext t; ring,
      intervalIntegral.integral_const_mul]
    ring
  | succ N ih =>
    intro B f z
    have h : deriv (fun w => c * f w) = fun w => c * deriv f w := by
      funext w; exact deriv_const_mul_field c
    simp only [rayIntegralAux, h, ih]
    ring

theorem rayIntegralAux_comp_mul (N : ℕ) (s : ℂ) : ∀ (B : ℂ) (f : ℂ → ℂ) (z : ℂ),
    rayIntegralAux N B (fun w => f (s * w)) z = rayIntegralAux N B f (s * z) := by
  induction N with
  | zero =>
    intro B f z
    simp only [rayIntegralAux]
    simp only [mul_left_comm]
  | succ N ih =>
    intro B f z
    have h : deriv (fun w => f (s * w)) = fun w => s * deriv f (s * w) := by
      funext w
      simpa using deriv_comp_mul_left s f w
    simp only [rayIntegralAux, h, rayIntegralAux_const_mul, ih]
    ring

/-- Where `F₁(a; b₁, b₂; c; x, y)` is defined here; `Off z` says that `z` is not on the cut
`[1, ∞)`. -/
def AppellF1Domain {𝕜 : Type} [Field 𝕜] (Off : 𝕜 → Prop) (a b₁ b₂ c x y : 𝕜) : Prop :=
  c = a + 1 ∧ ¬NonposInt a ∧ (Off x ∨ NonposInt b₁) ∧ (Off y ∨ NonposInt b₂)

/-- `F₁(a; b₁, b₂; a + 1; x, y)`. -/
noncomputable def appellF1 (a b₁ b₂ x y : ℂ) : ℂ :=
  rayIntegral a (fun w => (1 - x * w) ^ (-b₁) * (1 - y * w) ^ (-b₂)) 1

/-- The real function, the real part of the complex one, which is real there. -/
noncomputable def realAppellF1 (a b₁ b₂ x y : ℝ) : ℝ := (appellF1 a b₁ b₂ x y).re

theorem appellF1_line (a b₁ b₂ k₁ k₂ s : ℂ) : appellF1 a b₁ b₂ (k₁ * s) (k₂ * s) =
    rayIntegral a (fun w => (1 - k₁ * w) ^ (-b₁) * (1 - k₂ * w) ^ (-b₂)) s := by
  have h := rayIntegralAux_comp_mul ⌈1 - a.re⌉₊ s a
    (fun w => (1 - k₁ * w) ^ (-b₁) * (1 - k₂ * w) ^ (-b₂)) 1
  rw [mul_one] at h
  simpa only [appellF1, rayIntegral, mul_assoc] using h

theorem appellF1_symm (a b₁ b₂ x y : ℂ) : appellF1 a b₁ b₂ x y = appellF1 a b₂ b₁ y x := by
  simp only [appellF1, mul_comm]

/-- With `b₂ = 0` the function is `₂F₁`. -/
theorem appellF1_zero (a b x y : ℂ) :
    appellF1 a b 0 x y = hypergeometric2F1 b a (a + 1) x := by
  have h := appellF1_line a b 0 1 y x
  have h' : appellF1 a b 0 x y = appellF1 a b 0 (1 * x) (y * x) := by simp [appellF1]
  rw [h', h]
  simp [hypergeometric2F1]

theorem exists_ray_region₂ {b₁ b₂ k₁ k₂ s : ℂ}
    (h₁ : 1 - k₁ * s ∈ Complex.slitPlane ∨ NonposInt b₁)
    (h₂ : 1 - k₂ * s ∈ Complex.slitPlane ∨ NonposInt b₂) :
    ∃ U : Set ℂ, IsOpen U ∧
      DifferentiableOn ℂ (fun w => (1 - k₁ * w) ^ (-b₁) * (1 - k₂ * w) ^ (-b₂)) U ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * s ∈ U) ∧
      ∀ w ∈ U, (1 - k₁ * w ∈ Complex.slitPlane ∨ NonposInt b₁) ∧
        (1 - k₂ * w ∈ Complex.slitPlane ∨ NonposInt b₂) := by
  obtain ⟨U₁, o₁, d₁, s₁, r₁⟩ := exists_ray_region h₁
  obtain ⟨U₂, o₂, d₂, s₂, r₂⟩ := exists_ray_region h₂
  refine ⟨(fun w => k₁ * w) ⁻¹' U₁ ∩ (fun w => k₂ * w) ⁻¹' U₂,
    (o₁.preimage (by fun_prop)).inter (o₂.preimage (by fun_prop)), ?_, fun t ht => ⟨?_, ?_⟩,
    fun w hw => ⟨r₁ _ hw.1, r₂ _ hw.2⟩⟩
  · have m₁ : MapsTo (fun w => k₁ * w) ((fun w => k₁ * w) ⁻¹' U₁ ∩ (fun w => k₂ * w) ⁻¹' U₂) U₁ :=
      fun w hw => hw.1
    have m₂ : MapsTo (fun w => k₂ * w) ((fun w => k₁ * w) ⁻¹' U₁ ∩ (fun w => k₂ * w) ⁻¹' U₂) U₂ :=
      fun w hw => hw.2
    exact (d₁.comp (by fun_prop) m₁).mul (d₂.comp (by fun_prop) m₂)
  · have := s₁ t ht
    rwa [mul_left_comm] at this
  · have := s₂ t ht
    rwa [mul_left_comm] at this

/-- The first-order equation along a line through the origin. -/
theorem appellF1_deriv {a b₁ b₂ k₁ k₂ s : ℂ} (ha : ¬NonposInt a)
    (h₁ : 1 - k₁ * s ∈ Complex.slitPlane ∨ NonposInt b₁)
    (h₂ : 1 - k₂ * s ∈ Complex.slitPlane ∨ NonposInt b₂) :
    ∃ F', HasDerivAt (fun s => appellF1 a b₁ b₂ (k₁ * s) (k₂ * s)) F' s ∧
      s * F' + a * appellF1 a b₁ b₂ (k₁ * s) (k₂ * s) =
        a * ((1 - k₁ * s) ^ (-b₁) * (1 - k₂ * s) ^ (-b₂)) := by
  obtain ⟨U, hU, hf, hz, -⟩ := exists_ray_region₂ h₁ h₂
  simp only [appellF1_line]
  exact rayIntegral_deriv (not_nonposInt.1 ha) hU hf hz

private theorem realRegion {b k s : ℝ} (h : k * s < 1 ∨ NonposInt b) :
    1 - (k : ℂ) * s ∈ Complex.slitPlane ∨ NonposInt (b : ℂ) := by
  rw [← Complex.ofReal_mul]
  exact h.imp one_sub_ofReal_mem.2 nonposInt_ofReal.2

private theorem realPow {b k s : ℝ} (h : 1 - (k : ℂ) * s ∈ Complex.slitPlane ∨ NonposInt (b : ℂ)) :
    (1 - (k : ℂ) * s) ^ (-(b : ℂ)) = (((1 - k * s) ^ (-b) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul] at h ⊢
  exact one_sub_cpow_ofReal (h.imp one_sub_ofReal_mem.1 nonposInt_ofReal.1)

/-- The complex function extends the real one. -/
theorem appellF1_ofReal {a b₁ b₂ c x y : ℝ}
    (h : AppellF1Domain (fun x : ℝ => x < 1) a b₁ b₂ c x y) :
    appellF1 a b₁ b₂ x y = realAppellF1 a b₁ b₂ x y := by
  obtain ⟨-, -, h₁, h₂⟩ := h
  obtain ⟨U, hU, hf, hz, hr⟩ := exists_ray_region₂ (s := ((1 : ℝ) : ℂ))
    (realRegion (k := x) (s := 1) (by simpa using h₁))
    (realRegion (k := y) (s := 1) (by simpa using h₂))
  have h1 := rayIntegral_im (B := a) (x := 1) hU hf (fun s hs => by
    rw [realPow (hr _ hs).1, realPow (hr _ hs).2, ← Complex.ofReal_mul, Complex.ofReal_im]) hz
  exact Complex.ext rfl (by simpa [appellF1] using h1)

theorem realAppellF1_deriv {a b₁ b₂ k₁ k₂ s : ℝ} (ha : ¬NonposInt a)
    (h₁ : k₁ * s < 1 ∨ NonposInt b₁) (h₂ : k₂ * s < 1 ∨ NonposInt b₂) :
    ∃ F', HasDerivAt (fun s => realAppellF1 a b₁ b₂ (k₁ * s) (k₂ * s)) F' s ∧
      s * F' + a * realAppellF1 a b₁ b₂ (k₁ * s) (k₂ * s) =
        a * ((1 - k₁ * s) ^ (-b₁) * (1 - k₂ * s) ^ (-b₂)) := by
  obtain ⟨F', h1, h2⟩ := appellF1_deriv (a := a) (nonposInt_ofReal.not.2 ha) (realRegion h₁)
    (realRegion h₂)
  refine ⟨F'.re, ?_, ?_⟩
  · have := h1.real_of_complex
    unfold realAppellF1
    push_cast
    exact this
  · rw [realPow (realRegion h₁), realPow (realRegion h₂)] at h2
    have := congrArg Complex.re h2
    simpa [realAppellF1, ← Complex.ofReal_mul] using this

end OSR.Toolkit
