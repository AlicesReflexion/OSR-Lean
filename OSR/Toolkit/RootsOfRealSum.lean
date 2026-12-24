module

public import OSR.Toolkit.EllipticRoot
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.RealRootSigns

@[expose] public section

/-!
# The product of two square roots whose arguments have a real sum

If `u + v` is real, `√u √v = √(u v)` wherever both roots have a value and are not 0: over ℂ the
imaginary parts of `u` and `v` are opposite, so the sum of the arguments stays between `-π` and `π`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `√u √v = √(u v)` if `u + v` is real. -/
structure RealSumRoots (I : Interp 𝕜) : Prop where
  mul : ∀ u v : 𝕜, (I.lt 0 ((u + v) ^ 2) ∨ (u + v) ^ 2 = 0) → I.rootDefined u 2 → I.rootDefined v 2 →
    I.root u 2 ≠ 0 → I.root v 2 ≠ 0 →
    I.rootDefined (u * v) 2 ∧ I.root (u * v) 2 = I.root u 2 * I.root v 2
  split : ∀ u v : 𝕜, (I.lt 0 (u + v) ∨ u + v = 0) → I.rootDefined (u * v) 2 → I.root (u * v) 2 ≠ 0 →
    I.rootDefined u 2 ∧ I.rootDefined v 2 ∧ I.root (u * v) 2 = I.root u 2 * I.root v 2

theorem RealSumRoots.real : RealSumRoots Interp.real where
  mul u v _ hu hv _ _ := by
    simp only [real_rootDefined_two, real_root_two] at *
    exact ⟨mul_nonneg hu hv, Real.sqrt_mul hu v⟩
  split u v h hd h0 := by
    simp only [real_rootDefined_two, real_root_two] at *
    have hs : 0 ≤ u + v := h.elim le_of_lt ge_of_eq
    have hp : 0 < u * v := Real.sqrt_ne_zero'.1 h0
    have hu : 0 ≤ u := by
      by_contra hu
      have hu := not_le.1 hu
      nlinarith [neg_of_mul_pos_right hp hu.le]
    exact ⟨hu, by nlinarith, Real.sqrt_mul hu v⟩

private theorem ne_of_root {u : ℂ} (h : FnC.sqrt u ≠ 0) : u ≠ 0 := by
  rintro rfl
  exact h (by simp [FnC.sqrt])

/-- Two numbers with positive real parts whose squares have a real sum have a product with a
positive real part. -/
private theorem mul_re_pos {p q : ℂ} (hp : 0 < p.re) (hq : 0 < q.re) (h : (p ^ 2 + q ^ 2).im = 0) :
    0 < (p * q).re := by
  simp only [pow_two, Complex.add_im, Complex.mul_im, Complex.mul_re] at *
  have h1 : p.im = -(q.re * q.im) / p.re := by field_simp; linarith
  rw [h1, show p.re * q.re - -(q.re * q.im) / p.re * q.im = p.re * q.re + q.re * q.im ^ 2 / p.re by ring]
  positivity

private theorem root_mul {u v : ℂ} (h : (u + v).im = 0) (hu : u ∈ Complex.slitPlane)
    (hv : v ∈ Complex.slitPlane) :
    u * v ∈ Complex.slitPlane ∧ FnC.sqrt (u * v) = FnC.sqrt u * FnC.sqrt v := by
  have sq : ∀ u : ℂ, FnC.sqrt u ^ 2 = u := fun u => by simp [FnC.sqrt]
  have hp := mul_re_pos (sqrt_pos_re hu) (sqrt_pos_re hv) (by rw [sq, sq]; exact h)
  have hm : (FnC.sqrt u * FnC.sqrt v) ^ 2 = u * v := by rw [mul_pow, sq, sq]
  refine ⟨?_, sqrt_eq hp hm⟩
  rw [← hm]
  generalize FnC.sqrt u * FnC.sqrt v = w at hp
  rw [Complex.mem_slitPlane_iff, pow_two, Complex.mul_re, Complex.mul_im]
  by_cases hi : w.im = 0
  · left; rw [hi]; nlinarith
  · right
    rw [show w.re * w.im + w.im * w.re = 2 * (w.re * w.im) by ring]
    exact mul_ne_zero two_ne_zero (mul_ne_zero hp.ne' hi)

theorem RealSumRoots.complex : RealSumRoots Interp.complex where
  mul u v h hu hv hu0 hv0 := by
    simp only [Interp.complex, intValue?_two_complex, true_and] at *
    have hu := hu.resolve_right (ne_of_root hu0)
    have hv := hv.resolve_right (ne_of_root hv0)
    have hi : (u + v).im = 0 := by
      rcases h with h | h
      · have h1 : 0 < ((u + v) ^ 2).re := by simpa using h.2.2
        have h2 : ((u + v) ^ 2).im = 0 := h.2.1
        simp only [pow_two, Complex.mul_re, Complex.mul_im] at h1 h2
        by_contra hi
        have : (u + v).re = 0 := (mul_eq_zero.1 (by linarith : (u + v).re * (u + v).im = 0)).resolve_right hi
        rw [this] at h1
        nlinarith [mul_self_nonneg (u + v).im]
      · rw [pow_eq_zero_iff two_ne_zero] at h
        simp [h]
    exact (root_mul hi hu hv).imp_left .inl
  split u v h hd h0 := by
    simp only [Interp.complex, intValue?_two_complex, true_and] at *
    have hp := hd.resolve_right (ne_of_root h0)
    have hs : (u + v).im = 0 ∧ 0 ≤ (u + v).re := by
      rcases h with h | h
      · exact ⟨h.2.1, by simpa using h.2.2.le⟩
      · simp [h]
    have key : ∀ u v : ℂ, u * v ∈ Complex.slitPlane → (u + v).im = 0 → 0 ≤ (u + v).re →
        u ∈ Complex.slitPlane := by
      intro u v hp hi hr
      by_contra hu
      simp only [Complex.mem_slitPlane_iff, not_or, not_lt, not_not, Complex.mul_re, Complex.mul_im,
        Complex.add_im, Complex.add_re] at *
      rw [hu.2] at hp hi
      have hv : v.im = 0 := by linarith
      rw [hv] at hp
      rcases hp with hp | hp
      · nlinarith
      · simp at hp
    have hu := key u v hp hs.1 hs.2
    have hv := key v u (by rwa [mul_comm]) (by rw [add_comm]; exact hs.1) (by rw [add_comm]; exact hs.2)
    exact ⟨.inl hu, .inl hv, (root_mul hs.1 hu hv).2⟩

variable {I : Interp 𝕜} {P : PowerExt I}

/-- The same for powers with a half-integer exponent. -/
theorem RealSumRoots.pow_mul [CharZero 𝕜] (R : RealSumRoots I) (L : Laws I P) {u v q : 𝕜} (t : ℤ)
    (hq : q = t + 2⁻¹) (h : I.lt 0 ((u + v) ^ 2) ∨ (u + v) ^ 2 = 0) (hu : P.powDefined u q)
    (hv : P.powDefined v q) :
    P.powDefined (u * v) q ∧ P.pow (u * v) q = P.pow u q * P.pow v q := by
  have key : ∀ w, P.powDefined w q → I.rootDefined w 2 ∧ w ≠ 0 := fun w hw =>
    ⟨L.root_of_half w q (t + 1) hw (by rw [hq]; push_cast; ring), L.pow.ne_zero _ _ hw⟩
  have half : ∀ w, w ≠ 0 → I.rootDefined w 2 → P.pow w q = I.root w 2 * w ^ t := fun w hw hd => by
    have h1 := (L.shift (e := q) 1 t (L.root_pow w 2⁻¹ hd hw) rfl (by rw [hq]; ring) rfl).2
    rw [← L.pow_half w hw, h1, zpow_one]
  obtain ⟨hu1, hu0⟩ := key u hu
  obtain ⟨hv1, hv0⟩ := key v hv
  obtain ⟨h1, h2⟩ := R.mul u v h hu1 hv1 (L.root_ne hu1 hu0) (L.root_ne hv1 hv0)
  have h0 := mul_ne_zero hu0 hv0
  exact ⟨L.root_pow _ _ h1 h0, by rw [half _ h0 h1, half u hu0 hu1, half v hv0 hv1, h2, mul_zpow]; ring⟩

end OSR.Toolkit
