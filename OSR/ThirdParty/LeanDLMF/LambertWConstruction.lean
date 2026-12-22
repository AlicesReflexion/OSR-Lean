/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.md in this folder.
Authors: Bastiaan J Braams

Modified for OSR-Lean: see NOTICE.md in this folder.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.InnerProductSpace.Basic
public import OSR.ThirdParty.LeanDLMF.LambertWLogMap

/-!
# Construction of the Lambert W branches

This file constructs the integer branches of the Lambert W function. The map
`w ↦ w + log w` is a biholomorphism from the slit plane onto the plane with the two half-lines
`Im ζ = ±π`, `Re ζ ≤ -1` removed; its inverse (Wright's omega function off its cuts) gives
`W_k(z) = ω(log z + 2πik)` on the slit plane. On the negative real axis the values are the
upper-side limits; on `[-1/e, 0)` for `k ∈ {0, -1}` these are the real inverses of `y e^y`.

The map `w ↦ w + log w`, its inverse and the level-curve profile that proves its bijectivity
live in `OSR.ThirdParty.LeanDLMF.LambertWLogMap`. Continuity at the branch point and on the cuts
follows from a compactness argument with a unique solution over the limit point.

## Main definitions

* `lambertBranchValue`: the upper-side branch values `W_k(z)`.

## Main results

* `lambertBranchValue_mul_exp`: the inverse equation `W e^W = z`.
* `differentiableAt_lambertBranchValue_of_mem_slitPlane`,
  `differentiableAt_lambertBranchValue_zero`: holomorphy of the branches.

-/

public section

open Complex Filter Set

open scoped Topology Real ComplexConjugate

noncomputable section

namespace OSR.ThirdParty.LeanDLMF

/-! ### The branch values -/

/-- Upper-side values of the Lambert branch `W_k`: Wright's inverse of `w + log w` evaluated
at `log z + 2πik` off the cuts, and the real inverses of `y e^y` on the remaining cut pieces. -/
@[expose]
def lambertBranchValue (k : ℤ) (z : ℂ) : ℂ :=
  open Classical in if z = 0 then 0
  else if Complex.log z + 2 * π * I * k ∈ lambertOmegaDomain then
    lambertLogMapInv (Complex.log z + 2 * π * I * k)
  else if k = 0 then (lambertRealUpper z.re : ℂ) else (lambertRealLower z.re : ℂ)

/-- The defining equation of `lambertBranchValue`. -/
theorem lambertBranchValue_def (k : ℤ) (z : ℂ) :
    lambertBranchValue k z = open Classical in if z = 0 then 0 else if Complex.log z + 2 * π * I *
        k ∈ lambertOmegaDomain then lambertLogMapInv (Complex.log z + 2 * π * I * k) else if k = 0
            then (lambertRealUpper z.re : ℂ) else (lambertRealLower z.re : ℂ) := rfl

/-- The real part of `log z + 2πik`. -/
lemma re_log_add_two_pi_mul_I_mul (k : ℤ) (z : ℂ) :
    (Complex.log z + 2 * π * I * k).re = Real.log ‖z‖ := by
  simp [Complex.log_re]

/-- The imaginary part of `log z + 2πik`. -/
lemma im_log_add_two_pi_mul_I_mul (k : ℤ) (z : ℂ) :
    (Complex.log z + 2 * π * I * k).im = arg z + 2 * π * k := by
  simp [Complex.log_im]

/-- Outside `lambertOmegaDomain` the argument lies on `[-1/e, 0)` and `k ∈ {0, -1}`. -/
lemma of_log_add_not_mem_lambertOmegaDomain {k : ℤ} {z : ℂ} (hz : z ≠ 0)
    (h : Complex.log z + 2 * π * I * k ∉ lambertOmegaDomain) :
    z.im = 0 ∧ z.re < 0 ∧ -Real.exp (-1) ≤ z.re ∧ (k = 0 ∨ k = -1) := by
  simp only [lambertOmegaDomain, mem_ofPred_eq, not_or, not_lt, not_not,
    re_log_add_two_pi_mul_I_mul,
    im_log_add_two_pi_mul_I_mul] at h
  obtain ⟨hre, him⟩ := h
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnz : ‖z‖ ≤ Real.exp (-1) := (Real.log_le_iff_le_exp hn).mp hre
  have ha1 := neg_pi_lt_arg z
  have ha2 := arg_le_pi z
  have hπ := Real.pi_pos
  have key : arg z = π ∧ (k = 0 ∨ k = -1) := by
    rcases abs_eq hπ.le |>.mp him with h1 | h1
    · have hk1 : (k : ℝ) < 1 := by nlinarith
      have hk0 : (0 : ℝ) ≤ k := by nlinarith
      have : k = 0 := by
        have a : k < 1 := by exact_mod_cast hk1
        have b : 0 ≤ k := by exact_mod_cast hk0
        omega
      subst this
      exact ⟨by simpa using h1, Or.inl rfl⟩
    · have hk1 : (k : ℝ) < 0 := by nlinarith
      have hk0 : (-1 : ℝ) ≤ k := by nlinarith
      have : k = -1 := by
        have a : k < 0 := by exact_mod_cast hk1
        have b : -1 ≤ k := by exact_mod_cast hk0
        omega
      subst this
      refine ⟨by push_cast at h1; linarith, Or.inr rfl⟩
  obtain ⟨hre', him'⟩ := arg_eq_pi_iff.mp key.1
  have hnorm : ‖z‖ = -z.re := by
    rw [← norm_mul_cos_arg z, key.1, Real.cos_pi]; ring
  exact ⟨him', hre', by linarith, key.2⟩

/-- On the slit plane every `log z + 2πik` lies in the image domain. -/
lemma log_add_mem_lambertOmegaDomain (k : ℤ) {z : ℂ} (hz : z ∈ slitPlane) :
    Complex.log z + 2 * π * I * k ∈ lambertOmegaDomain := by
  by_contra h
  obtain ⟨him, hre, -⟩ := of_log_add_not_mem_lambertOmegaDomain (slitPlane_ne_zero hz) h
  rcases mem_slitPlane_iff.mp hz with h' | h'
  · linarith
  · exact h' him

/-- On the slit plane the branch values are given by the inverse of `w + log w`. -/
lemma lambertBranchValue_of_mem_slitPlane (k : ℤ) {z : ℂ} (hz : z ∈ slitPlane) :
    lambertBranchValue k z = lambertLogMapInv (Complex.log z + 2 * π * I * k) := by
  rw [lambertBranchValue, ite_eq_right (slitPlane_ne_zero hz),
    ite_eq_left (log_add_mem_lambertOmegaDomain k hz)]

/-- All branches are totalized to `0` at the origin. -/
lemma lambertBranchValue_zero_right (k : ℤ) : lambertBranchValue k 0 = 0 := by
  simp [lambertBranchValue]

/-- `exp (log z + 2πik) = z`. -/
lemma exp_log_add_two_pi_mul_I_mul (k : ℤ) {z : ℂ} (hz : z ≠ 0) :
    Complex.exp (Complex.log z + 2 * π * I * k) = z := by
  rw [Complex.exp_add, Complex.exp_log hz,
    show 2 * (π : ℂ) * I * k = k * (2 * π * I) by ring, exp_int_mul_two_pi_mul_I, mul_one]

/-- The inverse equation `W e^W = z` for every branch (and every `z` on the principal branch). -/
lemma lambertBranchValue_mul_exp (k : ℤ) (z : ℂ) (hz : z ≠ 0 ∨ k = 0) :
    lambertBranchValue k z * Complex.exp (lambertBranchValue k z) = z := by
  by_cases h0 : z = 0
  · subst h0; simp [lambertBranchValue]
  by_cases hΩ : Complex.log z + 2 * π * I * k ∈ lambertOmegaDomain
  · rw [lambertBranchValue, ite_eq_right h0, ite_eq_left hΩ]
    obtain ⟨hS, hg⟩ := lambertLogMapInv_spec hΩ
    rw [← exp_lambertLogMap (slitPlane_ne_zero hS), hg, exp_log_add_two_pi_mul_I_mul k h0]
  · obtain ⟨him, hre, hle, hk⟩ := of_log_add_not_mem_lambertOmegaDomain h0 hΩ
    have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
    rw [lambertBranchValue, ite_eq_right h0, ite_eq_right hΩ]
    split_ifs with hk0
    · obtain ⟨-, he⟩ := lambertRealUpper_spec hle
      conv_rhs => rw [hz']
      rw [← ofReal_exp, ← ofReal_mul, he]
    · obtain ⟨-, he⟩ := lambertRealLower_spec hle hre
      conv_rhs => rw [hz']
      rw [← ofReal_exp, ← ofReal_mul, he]

/-! ### Bounds on the principal and the `-1` branch -/

/-- The principal values have real part at least `-1` and `|Im (w + log w)| ≤ π`. -/
lemma lambertBranchValue_zero_bounds (z : ℂ) :
    -1 ≤ (lambertBranchValue 0 z).re ∧
      (lambertBranchValue 0 z ∈ slitPlane →
        |(lambertLogMap (lambertBranchValue 0 z)).im| ≤ π) := by
  by_cases h0 : z = 0
  · subst h0; simp [lambertBranchValue, mem_slitPlane_iff]
  by_cases hΩ : Complex.log z + 2 * π * I * (0 : ℤ) ∈ lambertOmegaDomain
  · rw [lambertBranchValue, ite_eq_right h0, ite_eq_left hΩ]
    obtain ⟨hS, hg⟩ := lambertLogMapInv_spec hΩ
    have him : |(lambertLogMap (lambertLogMapInv (Complex.log z + 2 * π * I * (0 : ℤ)))).im|
        ≤ π := by
      rw [hg, im_log_add_two_pi_mul_I_mul]; simpa using abs_arg_le_pi z
    exact ⟨(neg_one_lt_re_of_abs_lambertLogMap_im_le hS him).le, fun _ => him⟩
  · obtain ⟨-, hre, hle, -⟩ := of_log_add_not_mem_lambertOmegaDomain h0 hΩ
    rw [lambertBranchValue, ite_eq_right h0, ite_eq_right hΩ, ite_eq_left rfl]
    refine ⟨by simpa using (lambertRealUpper_spec hle).1, fun _ => ?_⟩
    rw [lambertLogMap_im]; simpa using abs_arg_le_pi _

/-- The principal values satisfy `‖W₀(z)‖ ≤ e ‖z‖`. -/
lemma norm_lambertBranchValue_zero_le (z : ℂ) :
    ‖lambertBranchValue 0 z‖ ≤ Real.exp 1 * ‖z‖ := by
  have he := lambertBranchValue_mul_exp 0 z (Or.inr rfl)
  have hre := (lambertBranchValue_zero_bounds z).1
  set w := lambertBranchValue 0 z
  have hz : ‖z‖ = ‖w‖ * Real.exp w.re := by rw [← he, norm_mul, Complex.norm_exp]
  have h1 : Real.exp (-1) ≤ Real.exp w.re := Real.exp_le_exp.mpr hre
  have h2 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
  have h3 : 1 ≤ Real.exp 1 * Real.exp w.re := by
    calc (1 : ℝ) = Real.exp 1 * Real.exp (-1) := h2.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
  rw [hz]
  calc ‖w‖ = ‖w‖ * 1 := by ring
    _ ≤ ‖w‖ * (Real.exp 1 * Real.exp w.re) := by gcongr
    _ = _ := by ring

/-! ### Limits by compactness -/

/-- Limits of solutions of `w e^w = z` confined to a compact set with a unique solution over
the limit point. -/
lemma tendsto_of_unique_mul_exp_root {l : Filter ℂ} {f : ℂ → ℂ} {C : Set ℂ} (hC : IsClosed C)
    {R : ℝ} {x₀ w₀ : ℂ} (hl : l ≤ 𝓝 x₀)
    (hf : ∀ᶠ z in l, f z ∈ C ∧ ‖f z‖ ≤ R ∧ f z * Complex.exp (f z) = z)
    (huniq : ∀ w ∈ C, w * Complex.exp w = x₀ → w = w₀) : Tendsto f l (𝓝 w₀) := by
  refine ((isCompact_closedBall (0 : ℂ) R).inter_left hC).tendsto_nhds_of_unique_mapClusterPt
    ?_ fun w hw hcl => huniq w hw.1 ?_
  · filter_upwards [hf] with z hz
    exact ⟨hz.1, mem_closedBall_zero_iff.mpr hz.2.1⟩
  · have hh : Tendsto (fun z => f z * Complex.exp (f z)) l (𝓝 x₀) := by
      refine (tendsto_id.mono_left hl).congr' ?_
      filter_upwards [hf] with z hz
      exact hz.2.2.symm
    have hc : ContinuousAt (fun w : ℂ => w * Complex.exp w) w := by fun_prop
    have hcl2 := hcl.continuousAt_comp hc
    by_contra hne
    have hbot : 𝓝 (w * Complex.exp w) ⊓ map ((fun w : ℂ => w * Complex.exp w) ∘ f) l = ⊥ :=
      le_bot_iff.mp ((inf_le_inf_left _ hh).trans (disjoint_nhds_nhds.mpr hne).le_bot)
    exact hcl2.neBot.ne hbot

/-- Sets defined by a closed condition on `w + log w` over the slit plane are closed. -/
lemma isClosed_setOf_mem_slitPlane_imp {P : Set ℂ} (hP : IsClosed P) :
    IsClosed {w : ℂ | w ∈ slitPlane → lambertLogMap w ∈ P} := by
  have hcont : ContinuousOn lambertLogMap slitPlane :=
    continuousOn_id.add fun w hw => (continuousAt_clog hw).continuousWithinAt
  have hopen := hcont.isOpen_inter_preimage isOpen_slitPlane hP.isOpen_compl
  rw [← isOpen_compl_iff]
  convert hopen using 1
  ext w; simp

/-- A solution in the slit plane of `w e^w = x` with `x ∈ [-1/e, 0)`. -/
lemma lambertLogMap_of_mul_exp_eq {w : ℂ} (hw : w ∈ slitPlane) {x : ℝ}
    (hx : -Real.exp (-1) ≤ x) (hx0 : x < 0) (h : w * Complex.exp w = x) :
    (lambertLogMap w).re ≤ -1 ∧ ∃ n : ℤ, (lambertLogMap w).im = π + 2 * π * n := by
  have he : Complex.exp (lambertLogMap w) = Complex.exp (Complex.log x) := by
    rw [exp_lambertLogMap (slitPlane_ne_zero hw), h, Complex.exp_log (by exact_mod_cast hx0.ne)]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  constructor
  · have : (lambertLogMap w).re = Real.log ‖(x : ℂ)‖ := by rw [hn]; simp [Complex.log_re]
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hx0]
    rw [Real.log_le_iff_le_exp (by linarith)]; linarith
  · refine ⟨n, ?_⟩
    have : (lambertLogMap w).im = arg (x : ℂ) + 2 * π * n := by
      rw [hn]; simp [Complex.log_im]; ring
    rw [this, arg_ofReal_of_neg hx0]

/-- The principal cut values on `[-1/e, 0)`. -/
lemma lambertBranchValue_zero_ofReal {x : ℝ} (hx : -Real.exp (-1) ≤ x) (hx0 : x < 0) :
    lambertBranchValue 0 x = lambertRealUpper x ∧
      lambertBranchValue (-1) x = lambertRealLower x := by
  have hne : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne
  have hnot : ∀ k : ℤ, k = 0 ∨ k = -1 →
      Complex.log x + 2 * π * I * k ∉ lambertOmegaDomain := by
    intro k hk
    simp only [lambertOmegaDomain, mem_ofPred_eq, not_or, not_lt, not_not,
      re_log_add_two_pi_mul_I_mul,
      im_log_add_two_pi_mul_I_mul, arg_ofReal_of_neg hx0, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg hx0]
    refine ⟨by rw [Real.log_le_iff_le_exp (by linarith)]; linarith, ?_⟩
    rcases hk with rfl | rfl
    · simp [abs_of_pos Real.pi_pos]
    · push_cast; rw [abs_of_neg (by linarith [Real.pi_pos])]; ring
  constructor
  · rw [lambertBranchValue, ite_eq_right hne, ite_eq_right (hnot 0 (Or.inl rfl)), ite_eq_left rfl]
    simp
  · rw [lambertBranchValue, ite_eq_right hne, ite_eq_right (hnot (-1) (Or.inr rfl)),
      ite_eq_right (by decide)]
    simp

/-- Continuity of the principal branch on `[-1/e, 0]`, through the branch point. -/
lemma continuousAt_lambertBranchValue_zero_ofReal {x : ℝ} (hx : -Real.exp (-1) ≤ x)
    (hx0 : x ≤ 0) : ContinuousAt (lambertBranchValue 0) x := by
  set C : Set ℂ := {w | -1 ≤ w.re} ∩ {w | w ∈ slitPlane → lambertLogMap w ∈ {ζ | |ζ.im| ≤ π}}
  have hC : IsClosed C := (isClosed_le continuous_const Complex.continuous_re).inter
    (isClosed_setOf_mem_slitPlane_imp
      (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const))
  refine tendsto_of_unique_mul_exp_root hC (R := Real.exp 1 * (‖(x : ℂ)‖ + 1)) le_rfl ?_ ?_
  · filter_upwards [Metric.ball_mem_nhds (x : ℂ) one_pos] with z hz
    obtain ⟨h1, h2⟩ := lambertBranchValue_zero_bounds z
    refine ⟨⟨h1, h2⟩, ?_, lambertBranchValue_mul_exp 0 z (Or.inr rfl)⟩
    refine (norm_lambertBranchValue_zero_le z).trans ?_
    have : ‖z‖ ≤ ‖(x : ℂ)‖ + 1 := by
      have := norm_le_norm_add_norm_sub' z (x : ℂ)
      rw [Metric.mem_ball, dist_eq_norm] at hz; linarith
    gcongr
  · rintro w ⟨hw1, hw2⟩ hwx
    by_cases hS : w ∈ slitPlane
    · exfalso
      have hx0' : x < 0 := by
        rcases hx0.lt_or_eq with h | h
        · exact h
        · subst h
          have : w = 0 := by simpa using hwx
          exact absurd this (slitPlane_ne_zero hS)
      obtain ⟨hre, n, hn⟩ := lambertLogMap_of_mul_exp_eq hS hx hx0' hwx
      have hb := hw2 hS
      simp only [mem_ofPred_eq, hn, abs_le] at hb
      have hπ := Real.pi_pos
      have hn1 : (n : ℝ) ≤ 0 := by nlinarith
      have hn2 : (-1 : ℝ) ≤ n := by nlinarith
      have : |(lambertLogMap w).im| = π := by
        have a : n ≤ 0 := by exact_mod_cast hn1
        have b : -1 ≤ n := by exact_mod_cast hn2
        rcases (show n = 0 ∨ n = -1 by omega) with rfl | rfl
        · simp [hn, abs_of_pos hπ]
        · rw [hn]; push_cast; rw [abs_of_neg (by linarith)]; ring
      linarith [neg_one_lt_lambertLogMap_re hS this]
    · rw [mem_slitPlane_iff] at hS; simp only [not_or, not_lt, not_not] at hS
      have hw : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [hS.2])
      rw [hw, ← ofReal_exp, ← ofReal_mul] at hwx
      have hwx' : w.re * Real.exp w.re = x := by exact_mod_cast hwx
      rcases hx0.lt_or_eq with hx0' | hx0'
      · rw [(lambertBranchValue_zero_ofReal hx hx0').1, hw]
        obtain ⟨hu1, hu2⟩ := lambertRealUpper_spec hx
        congr 1
        exact strictMonoOn_mul_exp_Ici.injOn (mem_Ici.mpr hw1) (mem_Ici.mpr hu1)
          (hwx'.trans hu2.symm)
      · subst hx0'
        rw [hw]; simp [lambertBranchValue]
        rcases mul_eq_zero.mp hwx' with h | h
        · exact h
        · exact absurd h (Real.exp_pos _).ne'

/-- Every branch is holomorphic on the slit plane. -/
lemma differentiableAt_lambertBranchValue_of_mem_slitPlane (k : ℤ) {z : ℂ}
    (hz : z ∈ slitPlane) : DifferentiableAt ℂ (lambertBranchValue k) z := by
  have hev : lambertBranchValue k =ᶠ[𝓝 z]
      fun u => lambertLogMapInv (Complex.log u + 2 * π * I * k) := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with u hu
    exact lambertBranchValue_of_mem_slitPlane k hu
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  exact (differentiableAt_lambertLogMapInv (log_add_mem_lambertOmegaDomain k hz)).comp z
    ((differentiableAt_log hz).add_const _)

/-- The principal branch is holomorphic off `(-∞, -1/e]`. -/
lemma differentiableAt_lambertBranchValue_zero {z : ℂ}
    (hz : -Real.exp (-1) < z.re ∨ z.im ≠ 0) : DifferentiableAt ℂ (lambertBranchValue 0) z := by
  by_cases hS : z ∈ slitPlane
  · exact differentiableAt_lambertBranchValue_of_mem_slitPlane 0 hS
  rw [mem_slitPlane_iff] at hS; simp only [not_or, not_lt, not_not] at hS
  have hre : -Real.exp (-1) < z.re := hz.resolve_right (not_not.mpr hS.2)
  have hzx : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hS.2])
  have hc : ContinuousAt (lambertBranchValue 0) z := by
    rw [hzx]; exact continuousAt_lambertBranchValue_zero_ofReal hre.le hS.1
  set W := lambertBranchValue 0 z
  have hW : W ≠ -1 := by
    intro h
    have he := lambertBranchValue_mul_exp 0 z (Or.inr rfl)
    rw [show lambertBranchValue 0 z = W from rfl, h] at he
    have : (-1 * Complex.exp (-1)).re = z.re := congrArg Complex.re he
    rw [show (-1 : ℂ) * Complex.exp (-1) = ((-Real.exp (-1) : ℝ) : ℂ) by push_cast; ring,
      ofReal_re] at this
    linarith
  have hf : HasDerivAt (fun w : ℂ => w * Complex.exp w)
      (1 * Complex.exp W + W * Complex.exp W) W :=
    (hasDerivAt_id W).mul (Complex.hasDerivAt_exp W)
  have hf' : 1 * Complex.exp W + W * Complex.exp W ≠ 0 := by
    rw [← add_mul]
    exact mul_ne_zero (fun h => hW (by linear_combination h)) (Complex.exp_ne_zero _)
  exact (hf.of_local_left_inverse hc hf'
    (Eventually.of_forall fun y => lambertBranchValue_mul_exp 0 y (Or.inr rfl))).differentiableAt

end OSR.ThirdParty.LeanDLMF
