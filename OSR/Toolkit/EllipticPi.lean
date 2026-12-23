module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import OSR.Heads.EllipticPi

@[expose] public section

/-!
# `EllipticPi` in proofs of rules, over ℝ

The derivative of `Π(n; g v | m)` for the amplitudes `g v = e + f v` and `g v = arcsin (q v)`, in
terms of the factors of the integrand: `w v` is `1 - n sin² (g v)` times a constant `A ≠ 0`, and
`s v` is `1 - m sin² (g v)` times a constant `D > 0`.
-/

namespace OSR.Toolkit

open OSR Filter Topology Heads

theorem ReadsPi.real {E : Ext ℝ} (hE : E.Admits HeadSem.real [Heads.ellipticPi]) (n φ m : ℝ) :
    (Interp.real.withExt E).ext.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = realEllipticPi n φ m ∧
      ((Interp.real.withExt E).ext.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔
        RealEllipticPiDomain n φ m) := by
  have h := hE Heads.ellipticPi (by simp) _ rfl
  simp only [Ext.Gives, Heads.ellipticPi] at h
  exact h [n, φ, m]

theorem ellipticPi_supported_real : Supported HeadSem.real [Heads.ellipticPi] := by
  simp [Supported, Heads.ellipticPi]

theorem affine_Pi {e f n m A D t : ℝ} {g w s : ℝ → ℝ} (hA : A ≠ 0) (hD : 0 < D) (hn : n ≠ 1)
    (hm : m < 1) (hg : ∀ v, g v = e + f * v) (hw : ∀ v, w v = A * (1 - n * Real.sin (g v) ^ 2))
    (hs : ∀ v, s v = D * (1 - m * Real.sin (g v) ^ 2)) (h : ∀ᶠ v in 𝓝 t, w v ≠ 0) :
    (∀ᶠ v in 𝓝 t, RealEllipticPiDomain n (g v) m) ∧
      HasDerivAt (fun v => realEllipticPi n (g v) m) (A / w t * (√D / √(s t)) * f) t := by
  have h1 : ∀ᶠ v in 𝓝 t, RealEllipticPiDomain n (g v) m := h.mono fun v hv =>
    ⟨realEllipticDomain_of_lt_one hm _, fun h0 => hv (by rw [hw, h0, mul_zero]),
      fun h0 => (hn h0).elim⟩
  have hgd : HasDerivAt g f t := by
    rw [show g = fun v => e + f * v from funext hg]
    simpa using ((hasDerivAt_id t).const_mul f).const_add e
  have h2 := h1.self_of_nhds
  refine ⟨h1, (HasDerivAt.comp (h₂ := fun z => realEllipticPi n z m) t
    (hasDerivAt_realEllipticPi h2) hgd).congr_deriv ?_⟩
  rw [hw, hs, Real.sqrt_mul hD.le]
  have := h2.2.1
  have := (Real.sqrt_pos.2 h2.1.pos).ne'
  have := (Real.sqrt_pos.2 hD).ne'
  field_simp

theorem arcsin_Pi {q n m A C D t : ℝ} {w r s : ℝ → ℝ} (hA : A ≠ 0) (hC : 0 < C) (hD : 0 < D)
    (hw : ∀ v, w v = A * (1 - n * (q * v) ^ 2)) (hr : ∀ v, r v = C * (1 - (q * v) ^ 2))
    (hs : ∀ v, s v = D * (1 - m * (q * v) ^ 2))
    (h : ∀ᶠ v in 𝓝 t, w v ≠ 0 ∧ 0 < r v ∧ 0 < s v) :
    (∀ᶠ v in 𝓝 t, -1 ≤ q * v ∧ q * v ≤ 1) ∧
      (∀ᶠ v in 𝓝 t, RealEllipticPiDomain n (Real.arcsin (q * v)) m) ∧
      HasDerivAt (fun v => realEllipticPi n (Real.arcsin (q * v)) m)
        (A / w t * (√C / √(r t)) * (√D / √(s t)) * q) t := by
  have key : ∀ᶠ v in 𝓝 t, (-1 < q * v ∧ q * v < 1) ∧
      RealEllipticPiDomain n (Real.arcsin (q * v)) m := by
    refine h.mono fun v ⟨h1, h2, h3⟩ => ?_
    rw [hr] at h2
    rw [hs] at h3
    have h2 : 0 < 1 - (q * v) ^ 2 := pos_of_mul_pos_right h2 hC.le
    have h3 : 0 < 1 - m * (q * v) ^ 2 := pos_of_mul_pos_right h3 hD.le
    have hy := abs_lt.1 ((sq_lt_one_iff_abs_lt_one (q * v)).1 (by linarith))
    have hsin := Real.sin_arcsin hy.1.le hy.2.le
    have hd : RealEllipticDomain (Real.arcsin (q * v)) m :=
      realEllipticDomain_of_abs_le (Real.neg_pi_div_two_le_arcsin _)
        (Real.arcsin_le_pi_div_two _) (by rwa [hsin])
    have h0 : 1 - n * Real.sin (Real.arcsin (q * v)) ^ 2 ≠ 0 := by
      rw [hsin]
      exact right_ne_zero_of_mul (hw v ▸ h1)
    have hl : |Real.arcsin (q * v)| < Real.pi / 2 := abs_lt.2
      ⟨Real.neg_pi_div_two_lt_arcsin.2 hy.1, Real.arcsin_lt_pi_div_two.2 hy.2⟩
    exact ⟨hy, hd, h0, fun _ => hl⟩
  refine ⟨key.mono fun v h => ⟨h.1.1.le, h.1.2.le⟩, key.mono fun v h => h.2, ?_⟩
  obtain ⟨hy, hd⟩ := key.self_of_nhds
  have hq : HasDerivAt (fun v => q * v) q t := by simpa using (hasDerivAt_id t).const_mul q
  have ha : HasDerivAt (fun v => Real.arcsin (q * v)) (1 / √(1 - (q * t) ^ 2) * q) t :=
    HasDerivAt.comp (h := fun v => q * v) t (Real.hasDerivAt_arcsin hy.1.ne' hy.2.ne) hq
  refine (HasDerivAt.comp (h := fun v => Real.arcsin (q * v))
    (h₂ := fun z => realEllipticPi n z m) t (hasDerivAt_realEllipticPi hd) ha).congr_deriv ?_
  have h1 := hd.2.1
  have h2 := hd.1.pos
  rw [Real.sin_arcsin hy.1.le hy.2.le] at h1 h2 ⊢
  have h3 : 0 < 1 - (q * t) ^ 2 := by nlinarith [hy.1, hy.2]
  rw [hw, hr, hs, Real.sqrt_mul hC.le, Real.sqrt_mul hD.le]
  have := (Real.sqrt_pos.2 h2).ne'
  have := (Real.sqrt_pos.2 h3).ne'
  have := (Real.sqrt_pos.2 hC).ne'
  have := (Real.sqrt_pos.2 hD).ne'
  field_simp

end OSR.Toolkit
