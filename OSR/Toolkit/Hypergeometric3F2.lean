module

public import OSR.Toolkit.Hypergeometric2F1

@[expose] public section

/-!
# `₃F₂(1, s, s; s + 1/2, s + 1; z)`, continued to the plane cut along `[1, ∞)`

RUBI uses `HypergeometricPFQ` with one upper parameter more than lower ones only in this form.  There
`z F' + s F = s ₂F₁(1, s; s + 1/2; z)`, and by Euler's transformation (DLMF 15.8.1)
`₂F₁(1, s; s + 1/2; z) = (1 - z)^(-1/2) ₂F₁(1/2, s - 1/2; s + 1/2; z)`, where the last function has
`c = b + 1` (`OSR.Toolkit.hypergeometric2F1`).  So `F` is an integral along the segment `[0, z]`.
`hypergeometric3F2_hasSum` says that it is the sum of the power series for `‖z‖ < 1`.
-/

namespace OSR.Toolkit

open Filter Topology Set

/-- `(1 - z)^(-1/2) ₂F₁(1/2, s - 1/2; s + 1/2; z)`, which is `₂F₁(1, s; s + 1/2; z)`. -/
noncomputable def eulerForm (s z : ℂ) : ℂ :=
  (1 - z) ^ (-(1 / 2 : ℂ)) * hypergeometric2F1 (1 / 2) (s - 1 / 2) (s - 1 / 2 + 1) z

/-- `₃F₂(1, s, s; s + 1/2, s + 1; z)`. -/
noncomputable def hypergeometric3F2 (s : ℂ) : ℂ → ℂ := rayIntegral s (eulerForm s)

/-- The real function, the real part of the complex one, which is real there. -/
noncomputable def realHypergeometric3F2 (s x : ℝ) : ℝ := (hypergeometric3F2 s x).re

theorem half_not_nonposInt_complex : ¬NonposInt (1 / 2 : ℂ) := by
  rintro ⟨n, h⟩
  have h1 : ((1 + 2 * n : ℕ) : ℂ) = 0 := by push_cast; linear_combination 2 * h
  have := Nat.cast_eq_zero.1 h1
  omega

theorem eulerForm_differentiableAt {s z : ℂ} (hs : ¬NonposInt (s - 1 / 2))
    (h : 1 - z ∈ Complex.slitPlane) : DifferentiableAt ℂ (eulerForm s) z := by
  obtain ⟨F', h1, -⟩ := hypergeometric2F1_deriv (a := 1 / 2) hs (.inl h)
  exact ((differentiableAt_id.const_sub 1).cpow_const h).mul h1.differentiableAt

/-- The first-order equation. -/
theorem hypergeometric3F2_deriv {s z : ℂ} (hs : ¬NonposInt s) (hs' : ¬NonposInt (s - 1 / 2))
    (h : 1 - z ∈ Complex.slitPlane) :
    ∃ F', HasDerivAt (hypergeometric3F2 s) F' z ∧
      z * F' + s * hypergeometric3F2 s z = s * eulerForm s z := by
  obtain ⟨U, hU, -, hz, hr⟩ := exists_ray_region (a := 1 / 2) (.inl h)
  exact rayIntegral_deriv (not_nonposInt.1 hs) hU (fun w hw => (eulerForm_differentiableAt hs'
    ((hr w hw).resolve_right half_not_nonposInt_complex)).differentiableWithinAt) hz

/-! ### Over ℝ -/

theorem eulerForm_im {s y : ℝ} (hs : ¬NonposInt (s - 1 / 2)) (h : y < 1) :
    (eulerForm s y).im = 0 := by
  have h1 := one_sub_cpow_ofReal (a := 1 / 2) (.inl h)
  have h2 := hypergeometric2F1_ofReal (a := 1 / 2) (b := s - 1 / 2) (c := s - 1 / 2 + 1) (x := y)
    (.inl ⟨rfl, hs, .inl h⟩)
  push_cast at h1 h2
  rw [eulerForm, h1, h2, ← Complex.ofReal_mul]
  exact Complex.ofReal_im _

theorem hypergeometric3F2_ofReal {s x : ℝ} (hs' : ¬NonposInt (s - 1 / 2)) (h : x < 1) :
    hypergeometric3F2 s x = realHypergeometric3F2 s x := by
  have hs1 : ¬NonposInt ((s : ℂ) - 1 / 2) := by
    have := nonposInt_ofReal.not.2 hs'
    push_cast at this
    exact this
  obtain ⟨U, hU, -, hz, hr⟩ := exists_ray_region (a := 1 / 2) (.inl (one_sub_ofReal_mem.2 h))
  have hr' := fun w hw => (hr w hw).resolve_right half_not_nonposInt_complex
  refine Complex.ext rfl ?_
  rw [Complex.ofReal_im]
  exact rayIntegral_im hU
    (fun w hw => (eulerForm_differentiableAt hs1 (hr' w hw)).differentiableWithinAt)
    (fun y hy => eulerForm_im hs' (one_sub_ofReal_mem.1 (hr' y hy))) hz

theorem realHypergeometric3F2_deriv {s x : ℝ} (hs : ¬NonposInt s) (hs' : ¬NonposInt (s - 1 / 2))
    (h : x < 1) :
    ∃ F', HasDerivAt (realHypergeometric3F2 s) F' x ∧ x * F' + s * realHypergeometric3F2 s x =
      s * ((1 - x) ^ (-(1 / 2 : ℝ)) *
        realHypergeometric2F1 (1 / 2) (s - 1 / 2) (s - 1 / 2 + 1) x) := by
  have hs1 := nonposInt_ofReal.not.2 hs'
  push_cast at hs1
  obtain ⟨F', h1, h2⟩ := hypergeometric3F2_deriv (nonposInt_ofReal.not.2 hs) hs1
    (one_sub_ofReal_mem.2 h)
  refine ⟨F'.re, h1.real_of_complex, ?_⟩
  have h3 := one_sub_cpow_ofReal (a := 1 / 2) (.inl h)
  have h4 := hypergeometric2F1_ofReal (a := 1 / 2) (b := s - 1 / 2) (c := s - 1 / 2 + 1) (x := x)
    (.inl ⟨rfl, hs', .inl h⟩)
  push_cast at h3 h4
  rw [eulerForm, h3, h4, hypergeometric3F2_ofReal hs' h] at h2
  have h5 := congrArg Complex.re h2
  simpa [Complex.add_re, Complex.mul_re] using h5

/-! ### The power series -/

local notation "B" => Metric.ball (0 : ℂ) 1

theorem one_sub_mem_of_ball {w : ℂ} (hw : w ∈ B) : 1 - w ∈ Complex.slitPlane := .inl (by
  have := (Complex.re_le_norm w).trans_lt (mem_ball_zero_iff.1 hw)
  simpa using this)

theorem hasDerivAt_iteratedDeriv {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g B) (n : ℕ) :
    ∀ w ∈ B, HasDerivAt (iteratedDeriv n g) (iteratedDeriv (n + 1) g w) w := fun w hw => by
  rw [iteratedDeriv_succ]
  refine DifferentiableOn.hasDerivAt (s := B) ?_ (Metric.isOpen_ball.mem_nhds hw)
  induction n with
  | zero => simpa using hg
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv Metric.isOpen_ball

/-- The derivatives of `w g(w)`. -/
theorem iteratedDeriv_id_mul {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g B) (n : ℕ) :
    ∀ w ∈ B, iteratedDeriv (n + 1) (fun w => w * g w) w =
      w * iteratedDeriv (n + 1) g w + (n + 1) * iteratedDeriv n g w := by
  induction n with
  | zero =>
    intro w hw
    have h := hasDerivAt_iteratedDeriv hg 0 w hw
    simp only [iteratedDeriv_zero] at h
    rw [zero_add, iteratedDeriv_one, ((hasDerivAt_id' w).fun_mul h).deriv]
    simp
    ring
  | succ n ih =>
    intro w hw
    have e : iteratedDeriv (n + 1) (fun w => w * g w) =ᶠ[𝓝 w] fun w =>
        w * iteratedDeriv (n + 1) g w + (n + 1) * iteratedDeriv n g w :=
      eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) ih
    rw [iteratedDeriv_succ, e.deriv_eq, (((hasDerivAt_id' w).fun_mul
      (hasDerivAt_iteratedDeriv hg (n + 1) w hw)).fun_add
      ((hasDerivAt_iteratedDeriv hg n w hw).const_mul ((n : ℂ) + 1))).deriv]
    push_cast
    ring

theorem contDiffAt_ball {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g B) (n : ℕ) : ContDiffAt ℂ n g 0 :=
  (hg.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))).contDiffAt

/-- `z F' + b F = f` between the derivatives at 0. -/
theorem iteratedDeriv_of_ode {F f : ℂ → ℂ} {b : ℂ} (hF : DifferentiableOn ℂ F B)
    (h : ∀ w ∈ B, w * deriv F w + b * F w = f w) (n : ℕ) :
    (n + b) * iteratedDeriv n F 0 = iteratedDeriv n f 0 := by
  have h0 : (0 : ℂ) ∈ B := Metric.mem_ball_self one_pos
  have hF' := hF.deriv Metric.isOpen_ball
  have e : f =ᶠ[𝓝 0] (fun w => w * deriv F w) + fun w => b * F w :=
    eventually_of_mem (Metric.isOpen_ball.mem_nhds h0) fun w hw => (h w hw).symm
  have h1 : ContDiffAt ℂ n (fun w => w * deriv F w) 0 := contDiffAt_id.mul (contDiffAt_ball hF' n)
  have h2 : ContDiffAt ℂ n (fun w => b * F w) 0 := contDiffAt_const.mul (contDiffAt_ball hF n)
  rw [e.iteratedDeriv_eq, iteratedDeriv_add h1 h2, iteratedDeriv_const_mul_field]
  cases n with
  | zero => simp
  | succ n =>
    rw [iteratedDeriv_id_mul hF' n 0 h0, ← iteratedDeriv_succ', ← iteratedDeriv_succ']
    push_cast
    ring

theorem eulerForm_differentiableOn {s : ℂ} (hs : ¬NonposInt (s - 1 / 2)) :
    DifferentiableOn ℂ (eulerForm s) B := fun _ hw =>
  (eulerForm_differentiableAt hs (one_sub_mem_of_ball hw)).differentiableWithinAt

/-- The equation of `₂F₁(1, s; s + 1/2; z)`. -/
theorem eulerForm_ode {s w : ℂ} (hs : ¬NonposInt (s - 1 / 2)) (hw : 1 - w ∈ Complex.slitPlane) :
    w * deriv (eulerForm s) w + (s - 1 / 2) * eulerForm s w =
      (s - 1 / 2) + w * (w * deriv (eulerForm s) w + s * eulerForm s w) := by
  obtain ⟨F', h1, h2⟩ := hypergeometric2F1_deriv (a := 1 / 2) hs (.inl hw)
  have h0 : 1 - w ≠ 0 := Complex.slitPlane_ne_zero hw
  have h3 : HasDerivAt (fun w : ℂ => (1 - w) ^ (-(1 / 2 : ℂ)))
      (1 / 2 * ((1 - w) ^ (-(1 / 2 : ℂ)) * (1 - w)⁻¹)) w := by
    refine (((hasDerivAt_id' w).const_sub 1).cpow_const hw).congr_deriv ?_
    rw [Complex.cpow_sub _ _ h0, Complex.cpow_one]
    ring
  have h4 : (1 - w) ^ (-(1 / 2 : ℂ)) * (1 - w) ^ (-(1 / 2 : ℂ)) = (1 - w)⁻¹ := by
    rw [← Complex.cpow_add _ _ h0, ← Complex.cpow_neg_one]
    norm_num
  have h5 : HasDerivAt (eulerForm s) _ w := h3.fun_mul h1
  rw [h5.deriv]
  simp only [eulerForm]
  generalize hypergeometric2F1 (1 / 2) (s - 1 / 2) (s - 1 / 2 + 1) w = K at *
  generalize (1 - w) ^ (-(1 / 2 : ℂ)) = r at *
  have h6 : (1 - w) * (1 - w)⁻¹ = 1 := mul_inv_cancel₀ h0
  linear_combination (1 - w) * r * h2 + (s - 1 / 2) * (1 - w) * h4 +
    (s - 1 / 2 + w / 2 * r * K) * h6

/-- The derivatives of `₂F₁(1, s; s + 1/2; z)` at 0. -/
theorem iteratedDeriv_eulerForm {s : ℂ} (hs : ¬NonposInt (s - 1 / 2)) (n : ℕ) :
    iteratedDeriv n (eulerForm s) 0 * (ascPochhammer ℂ n).eval (s + 1 / 2) =
      n.factorial * (ascPochhammer ℂ n).eval s := by
  have h0 : (0 : ℂ) ∈ B := Metric.mem_ball_self one_pos
  have hE := eulerForm_differentiableOn hs
  have hE' := hE.deriv Metric.isOpen_ball
  have hG : DifferentiableOn ℂ (fun w => w * deriv (eulerForm s) w + s * eulerForm s w) B :=
    (differentiableOn_id.mul hE').add (hE.const_mul s)
  have h1 := iteratedDeriv_of_ode hE fun w hw => eulerForm_ode hs (one_sub_mem_of_ball hw)
  have h2 := iteratedDeriv_of_ode hE (b := s) fun w _ => rfl
  induction n with
  | zero =>
    have h3 := h1 0
    have h4 : s - 1 / 2 ≠ 0 := by simpa using not_nonposInt.1 hs 0
    simp only [Nat.cast_zero, zero_add, iteratedDeriv_zero, zero_mul, add_zero] at h3
    simpa using mul_left_cancel₀ h4 (h3.trans (mul_one _).symm)
  | succ n ih =>
    have h3 := h1 (n + 1)
    have e : iteratedDeriv (n + 1) (fun w => (s - 1 / 2) +
        w * (w * deriv (eulerForm s) w + s * eulerForm s w)) 0 =
        (n + 1) * ((n + s) * iteratedDeriv n (eulerForm s) 0) := by
      rw [iteratedDeriv_const_add (Nat.succ_pos n), iteratedDeriv_id_mul hG n 0 h0, h2 n]
      simp
    rw [e] at h3
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Nat.factorial_succ]
    push_cast at h3 ⊢
    linear_combination (ascPochhammer ℂ n).eval (s + 1 / 2) * h3 + ((n : ℂ) + 1) * (n + s) * ih

theorem ascPochhammer_ne_zero {s : ℂ} (hs : ¬NonposInt s) (n : ℕ) :
    (ascPochhammer ℂ n).eval s ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_ne_zero ih fun h => not_nonposInt.1 hs n (eq_neg_of_add_eq_zero_left h)

/-- For `‖z‖ < 1`, `hypergeometric3F2 s z` is the sum of the series of
`₃F₂(1, s, s; s + 1/2, s + 1; z)`. -/
theorem hypergeometric3F2_hasSum {s z : ℂ} (hs : ¬NonposInt s) (hs' : ¬NonposInt (s - 1 / 2))
    (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (ascPochhammer ℂ n).eval 1 * (ascPochhammer ℂ n).eval s *
      (ascPochhammer ℂ n).eval s / ((ascPochhammer ℂ n).eval (s + 1 / 2) *
        (ascPochhammer ℂ n).eval (s + 1) * n.factorial) * z ^ n) (hypergeometric3F2 s z) := by
  have hF : DifferentiableOn ℂ (hypergeometric3F2 s) B := fun w hw =>
    let ⟨_, h, _⟩ := hypergeometric3F2_deriv hs hs' (one_sub_mem_of_ball hw)
    h.differentiableAt.differentiableWithinAt
  have h1 := iteratedDeriv_of_ode hF (b := s) (f := fun w => s * eulerForm s w) fun w hw => by
    obtain ⟨F', h, h'⟩ := hypergeometric3F2_deriv hs hs' (one_sub_mem_of_ball hw)
    rw [h.deriv]
    exact h'
  have h2 := Complex.hasSum_taylorSeries_on_ball hF (mem_ball_zero_iff.2 hz)
  refine h2.congr_fun fun n => ?_
  have h3 := h1 n
  rw [iteratedDeriv_const_mul_field] at h3
  have h4 := iteratedDeriv_eulerForm hs' n
  have h5 : (ascPochhammer ℂ n).eval (s + 1 / 2) ≠ 0 := ascPochhammer_ne_zero (fun ⟨m, h⟩ =>
    hs' ⟨m + 1, by push_cast; linear_combination h⟩) n
  have h6 : (ascPochhammer ℂ n).eval (s + 1) ≠ 0 := ascPochhammer_ne_zero (fun ⟨m, h⟩ =>
    hs ⟨m + 1, by push_cast; linear_combination h⟩) n
  have h7 : (n : ℂ) + s ≠ 0 := fun h => not_nonposInt.1 hs n (by linear_combination h)
  have h8 := ascPochhammer_ratio hs n
  have h9 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h10 : (ascPochhammer ℂ n).eval 1 = n.factorial := by
    simpa using ascPochhammer_eval_one ℂ n
  have h11 : (ascPochhammer ℂ n).eval s * (n + s) = s * (ascPochhammer ℂ n).eval (s + 1) := by
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff h6 (by rwa [add_comm])] at h8
    linear_combination h8
  rw [sub_zero, smul_eq_mul, smul_eq_mul, h10]
  generalize iteratedDeriv n (hypergeometric3F2 s) 0 = G at *
  generalize iteratedDeriv n (eulerForm s) 0 = E at *
  generalize (ascPochhammer ℂ n).eval s = p at *
  generalize (ascPochhammer ℂ n).eval (s + 1 / 2) = q at *
  generalize (ascPochhammer ℂ n).eval (s + 1) = r at *
  have h12 : G * (q * r) = n.factorial * p * p := by
    refine mul_left_cancel₀ h7 ?_
    linear_combination q * r * h3 + s * r * h4 - n.factorial * p * h11
  field_simp
  linear_combination -z ^ n * h12

end OSR.Toolkit
