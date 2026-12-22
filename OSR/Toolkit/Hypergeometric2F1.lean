module

public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import OSR.Toolkit.RayIntegral

@[expose] public section

/-!
# `₂F₁(a, b; b + 1; z)`, continued to the plane cut along `[1, ∞)`

RUBI uses `Hypergeometric2F1[a, b, c, z]` with `c = b + 1` or `c = a + 1`.  For these the function is
a solution of a first-order equation, `z F' + b F = b (1 - z)^(-a)`, and an integral along the segment
`[0, z]` (`OSR.Toolkit.rayIntegral`).  `hypergeometric2F1_eq` says that it is Mathlib's `₂F₁`, the sum
of the power series, for `‖z‖ < 1`.
-/

namespace OSR.Toolkit

open Filter Topology Set

/-- The first parameter is `0, -1, -2, …`: the function is a polynomial. -/
def NonposInt {𝕜 : Type} [Field 𝕜] (a : 𝕜) : Prop := ∃ n : ℕ, a = -n

/-- Where `₂F₁(a, b; c; z)` is defined here; `Off z` says that `z` is not on the cut. -/
def Hypergeometric2F1Domain {𝕜 : Type} [Field 𝕜] (Off : 𝕜 → Prop) (a b c z : 𝕜) : Prop :=
  (c = b + 1 ∧ ¬NonposInt b ∧ (Off z ∨ NonposInt a)) ∨
    (c = a + 1 ∧ ¬NonposInt a ∧ (Off z ∨ NonposInt b))

/-- `₂F₁(a, b; c; z)` for `c = b + 1` or `c = a + 1`. -/
noncomputable def hypergeometric2F1 (a b c z : ℂ) : ℂ :=
  open Classical in
  if c = b + 1 then rayIntegral b (fun w => (1 - w) ^ (-a)) z
  else rayIntegral a (fun w => (1 - w) ^ (-b)) z

/-- The real function, the real part of the complex one, which is real there. -/
noncomputable def realHypergeometric2F1 (a b c x : ℝ) : ℝ := (hypergeometric2F1 a b c x).re

/-- `(1 - w)^(-a)` is holomorphic near the segment `[0, z]`. -/
theorem exists_ray_region {a z : ℂ} (h : 1 - z ∈ Complex.slitPlane ∨ NonposInt a) :
    ∃ U : Set ℂ, IsOpen U ∧ DifferentiableOn ℂ (fun w => (1 - w) ^ (-a)) U ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * z ∈ U) ∧
      ∀ w ∈ U, 1 - w ∈ Complex.slitPlane ∨ NonposInt a := by
  rcases h with h | ⟨n, rfl⟩
  · refine ⟨(fun w => 1 - w) ⁻¹' Complex.slitPlane,
      Complex.isOpen_slitPlane.preimage (by fun_prop), fun w hw => ?_, fun t ht => ?_,
      fun w hw => Or.inl hw⟩
    · exact ((differentiableAt_id.const_sub 1).cpow_const hw).differentiableWithinAt
    · have := Complex.starConvex_one_slitPlane h (sub_nonneg.2 ht.2) ht.1 (by ring)
      simp only [mem_preimage]
      convert this using 1
      simp only [Complex.real_smul]
      push_cast
      ring
  · refine ⟨univ, isOpen_univ, ?_, fun _ _ => mem_univ _, fun _ _ => Or.inr ⟨n, rfl⟩⟩
    have : (fun w : ℂ => (1 - w) ^ (- -(n : ℂ))) = fun w => (1 - w) ^ n := by
      funext w; rw [neg_neg, Complex.cpow_natCast]
    rw [this]
    fun_prop

theorem hypergeometric2F1_symm {a b c : ℂ} (z : ℂ) (h : c = b + 1 ∨ c = a + 1) :
    hypergeometric2F1 a b c z = hypergeometric2F1 b a c z := by
  unfold hypergeometric2F1
  by_cases h1 : c = b + 1 <;> by_cases h2 : c = a + 1
  · obtain rfl : a = b := by linear_combination h1 - h2
    rfl
  · simp [h1, h2, show ¬b = a from fun h => h2 (h ▸ h1)]
  · simp [h1, h2, show ¬a = b from fun h => h1 (h ▸ h2)]
  · tauto

theorem not_nonposInt {𝕜 : Type} [Field 𝕜] {b : 𝕜} : ¬NonposInt b ↔ ∀ m : ℕ, b ≠ -m := by
  simp [NonposInt]

/-- The first-order equation. -/
theorem hypergeometric2F1_deriv {a b z : ℂ} (hb : ¬NonposInt b)
    (h : 1 - z ∈ Complex.slitPlane ∨ NonposInt a) :
    ∃ F', HasDerivAt (hypergeometric2F1 a b (b + 1)) F' z ∧
      z * F' + b * hypergeometric2F1 a b (b + 1) z = b * (1 - z) ^ (-a) := by
  obtain ⟨U, hU, hf, hz, -⟩ := exists_ray_region h
  have := rayIntegral_deriv (not_nonposInt.1 hb) hU hf hz
  have e : hypergeometric2F1 a b (b + 1) = rayIntegral b (fun w => (1 - w) ^ (-a)) := by
    funext w; simp [hypergeometric2F1]
  rwa [e]

theorem nonposInt_ofReal {a : ℝ} : NonposInt (a : ℂ) ↔ NonposInt a := by
  simp only [NonposInt]
  exact exists_congr fun n => by rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_inj]

theorem one_sub_ofReal_mem {x : ℝ} : 1 - (x : ℂ) ∈ Complex.slitPlane ↔ x < 1 := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_mem_slitPlane, sub_pos]

theorem one_sub_cpow_ofReal {a x : ℝ} (h : x < 1 ∨ NonposInt a) :
    (1 - (x : ℂ)) ^ (-(a : ℂ)) = (((1 - x) ^ (-a) : ℝ) : ℂ) := by
  rcases h with h | ⟨n, rfl⟩
  · rw [Complex.ofReal_cpow (sub_pos.2 h).le]; push_cast; rfl
  · push_cast
    rw [neg_neg, neg_neg, Complex.cpow_natCast, Real.rpow_natCast]
    push_cast
    rfl

/-- The complex function extends the real one. -/
theorem hypergeometric2F1_ofReal {a b c x : ℝ}
    (h : Hypergeometric2F1Domain (fun x : ℝ => x < 1) a b c x) :
    hypergeometric2F1 a b c x = realHypergeometric2F1 a b c x := by
  have key : ∀ {a b : ℝ}, (x < 1 ∨ NonposInt a) →
      (hypergeometric2F1 a b ((b : ℂ) + 1) x).im = 0 := fun {a b} h => by
    obtain ⟨U, hU, hf, hz, hr⟩ := exists_ray_region (a := (a : ℂ)) (z := (x : ℂ))
      (h.imp one_sub_ofReal_mem.2 nonposInt_ofReal.2)
    simp only [hypergeometric2F1, if_true]
    exact rayIntegral_im hU hf (fun y hy => by
      rw [one_sub_cpow_ofReal ((hr _ hy).imp one_sub_ofReal_mem.1 nonposInt_ofReal.1),
        Complex.ofReal_im]) hz
  have h1 : (hypergeometric2F1 a b c x).im = 0 := by
    rcases h with ⟨rfl, -, h⟩ | ⟨rfl, -, h⟩
    · simpa using key h
    · rw [hypergeometric2F1_symm _ (Or.inr (by push_cast; rfl))]
      simpa using key h
  exact Complex.ext rfl (by simpa using h1)

theorem realHypergeometric2F1_deriv {a b x : ℝ} (hb : ¬NonposInt b) (h : x < 1 ∨ NonposInt a) :
    ∃ F', HasDerivAt (realHypergeometric2F1 a b (b + 1)) F' x ∧
      x * F' + b * realHypergeometric2F1 a b (b + 1) x = b * (1 - x) ^ (-a) := by
  obtain ⟨F', h1, h2⟩ := hypergeometric2F1_deriv (a := a) (b := b) (z := x)
    (nonposInt_ofReal.not.2 hb) (h.imp one_sub_ofReal_mem.2 nonposInt_ofReal.2)
  refine ⟨F'.re, ?_, ?_⟩
  · have := h1.real_of_complex
    unfold realHypergeometric2F1
    push_cast
    exact this
  rw [one_sub_cpow_ofReal h] at h2
  have := congrArg Complex.re h2
  simpa [realHypergeometric2F1, ← Complex.ofReal_mul] using this

theorem iteratedDeriv_one_sub_cpow (a : ℂ) (n : ℕ) : ∀ w ∈ Metric.ball (0 : ℂ) 1,
    iteratedDeriv n (fun w => (1 - w) ^ (-a)) w =
      (ascPochhammer ℂ n).eval a * (1 - w) ^ (-a - n) := by
  induction n with
  | zero => intro w _; simp
  | succ n ih =>
    intro w hw
    have hs : 1 - w ∈ Complex.slitPlane := Or.inl (by
      have := (Complex.re_le_norm w).trans_lt (mem_ball_zero_iff.1 hw)
      simpa using this)
    have h1 := ((hasDerivAt_id w).const_sub 1).cpow_const (c := -a - n) hs
    rw [iteratedDeriv_succ, (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hw) ih).deriv_eq]
    refine (h1.const_mul _).deriv.trans ?_
    rw [ascPochhammer_succ_eval, show -a - ((n + 1 : ℕ) : ℂ) = -a - n - 1 by push_cast; ring]
    simp only [id]
    ring

theorem ascPochhammer_ratio {b : ℂ} (hb : ¬NonposInt b) (n : ℕ) :
    (ascPochhammer ℂ n).eval b * ((ascPochhammer ℂ n).eval (b + 1))⁻¹ = b * (b + n)⁻¹ := by
  have h := not_nonposInt.1 hb
  have h0 : ∀ m : ℕ, b + m ≠ 0 := fun m e => h m (eq_neg_of_add_eq_zero_left e)
  have hp : ∀ n : ℕ, (ascPochhammer ℂ n).eval (b + 1) ≠ 0 ∧
      (ascPochhammer ℂ n).eval b * (b + n) = b * (ascPochhammer ℂ n).eval (b + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : b + 1 + n ≠ 0 := by have := h0 (n + 1); push_cast at this; convert this using 1; ring
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
      refine ⟨mul_ne_zero ih.1 h1, ?_⟩
      push_cast
      linear_combination (b + (n + 1)) * ih.2
  obtain ⟨h1, h2⟩ := hp n
  have := h0 n
  field_simp
  linear_combination h2

/-- For `‖z‖ < 1` the function is the sum of the hypergeometric series. -/
theorem hypergeometric2F1_eq {a b c z : ℂ} (hb : ¬NonposInt b) (hc : c = b + 1) (hz : ‖z‖ < 1) :
    hypergeometric2F1 a b c z = ₂F₁ a b c z := by
  subst hc
  set F := hypergeometric2F1 a b (b + 1)
  set f := fun w : ℂ => (1 - w) ^ (-a)
  have hB : IsOpen (Metric.ball (0 : ℂ) 1) := Metric.isOpen_ball
  have hs : ∀ w ∈ Metric.ball (0 : ℂ) 1, 1 - w ∈ Complex.slitPlane := fun w hw => Or.inl (by
    have := (Complex.re_le_norm w).trans_lt (mem_ball_zero_iff.1 hw)
    simpa using this)
  have hF : DifferentiableOn ℂ F (Metric.ball 0 1) := fun w hw =>
    let ⟨_, h, _⟩ := hypergeometric2F1_deriv (a := a) hb (Or.inl (hs w hw))
    h.differentiableAt.differentiableWithinAt
  have hf : DifferentiableOn ℂ f (Metric.ball 0 1) := fun w hw =>
    ((differentiableAt_id.const_sub 1).cpow_const (hs w hw)).differentiableWithinAt
  have hd : ∀ (g : ℂ → ℂ), DifferentiableOn ℂ g (Metric.ball 0 1) → ∀ n : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (iteratedDeriv n g) (iteratedDeriv (n + 1) g w) w := fun g hg n w hw => by
    rw [iteratedDeriv_succ]
    refine DifferentiableOn.hasDerivAt (s := Metric.ball 0 1) ?_ (hB.mem_nhds hw)
    induction n with
    | zero => simpa using hg
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv hB
  -- the equation, differentiated `n` times
  have key : ∀ n : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) 1, w * iteratedDeriv (n + 1) F w +
      (b + n) * iteratedDeriv n F w = b * iteratedDeriv n f w := by
    intro n
    induction n with
    | zero =>
      intro w hw
      obtain ⟨F', h1, h2⟩ := hypergeometric2F1_deriv (a := a) hb (Or.inl (hs w hw))
      have h3 : iteratedDeriv (0 + 1) F w = F' := by rw [zero_add, iteratedDeriv_one]; exact h1.deriv
      rw [h3, iteratedDeriv_zero, iteratedDeriv_zero, Nat.cast_zero, add_zero]
      exact h2
    | succ n ih =>
      intro w hw
      have h1 := ((hasDerivAt_id w).mul (hd F hF (n + 1) w hw)).add ((hd F hF n w hw).const_mul (b + n))
      have h2 := (hd f hf n w hw).const_mul b
      have h3 := h1.unique (h2.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hB.mem_nhds hw) ih))
      simp only [id] at h3
      push_cast
      linear_combination h3
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simp
  have hT := Complex.hasSum_taylorSeries_on_ball (c := 0) (r := 1) (z := z) (f := F)
    (by simpa using hF) (by simpa using hz)
  rw [ordinaryHypergeometric_eq_tsum]
  refine hT.tsum_eq.symm.trans (tsum_congr fun n => ?_)
  have h1 := key n 0 h0
  rw [iteratedDeriv_one_sub_cpow a n 0 h0] at h1
  have h2 : b + n ≠ 0 := fun e => not_nonposInt.1 hb n (eq_neg_of_add_eq_zero_left e)
  have h3 : iteratedDeriv n F 0 = b * (b + n)⁻¹ * (ascPochhammer ℂ n).eval a := by
    field_simp
    simpa [mul_comm] using h1
  rw [h3, ← ascPochhammer_ratio hb n]
  simp only [smul_eq_mul, sub_zero]
  ring

end OSR.Toolkit
