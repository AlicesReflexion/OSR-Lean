module

public import OSR.Toolkit.AbsoluteFactors

@[expose] public section

/-!
# Powers of powers, with absolute values

Near a point where a nested power such as (c (d w)^q)^p has a value, it is a number times |w|^(p q).
-/

namespace OSR.Toolkit

open Filter Topology

/-- Near `t`, `f` is a number times the positive function `M`. -/
def NearMultiple (f M : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ κ : ℝ, ∀ᶠ x in 𝓝 t, 0 < M x ∧ f x = κ * M x

theorem NearMultiple.abs {w : ℝ → ℝ} {t : ℝ} (hw : ContinuousAt w t) (h0 : w t ≠ 0) :
    NearMultiple w (fun x => |w x|) t := by
  rcases lt_or_gt_of_ne h0 with h | h
  · exact ⟨-1, (hw.eventually_lt_const h).mono fun x hx =>
      ⟨abs_pos.2 hx.ne, by show w x = -1 * |w x|; rw [abs_of_neg hx]; ring⟩⟩
  · exact ⟨1, (hw.eventually_const_lt h).mono fun x hx =>
      ⟨abs_pos.2 hx.ne', by show w x = 1 * |w x|; rw [abs_of_pos hx, one_mul]⟩⟩

theorem NearMultiple.const_mul {f M : ℝ → ℝ} {t : ℝ} (h : NearMultiple f M t) (c : ℝ) :
    NearMultiple (fun x => c * f x) M t := by
  obtain ⟨κ, h⟩ := h
  exact ⟨c * κ, h.mono fun x hx => ⟨hx.1, by show c * f x = _; rw [hx.2, mul_assoc]⟩⟩

theorem NearMultiple.mul {f g M N : ℝ → ℝ} {t : ℝ} (h : NearMultiple f M t) (h' : NearMultiple g N t) :
    NearMultiple (fun x => f x * g x) (fun x => M x * N x) t := by
  obtain ⟨κ, h⟩ := h
  obtain ⟨μ, h'⟩ := h'
  exact ⟨κ * μ, (h.and h').mono fun x hx =>
    ⟨mul_pos hx.1.1 hx.2.1, by
      show f x * g x = κ * μ * (M x * N x)
      rw [hx.1.2, hx.2.2]; ring⟩⟩

/-- A power, at a point where it has a value. -/
theorem NearMultiple.rpow {f M : ℝ → ℝ} {t p : ℝ} (h : NearMultiple f M t)
    (hp : 0 < f t ∨ f t ≠ 0 ∧ ∃ k : ℤ, p = k) :
    NearMultiple (fun x => f x ^ p) (fun x => M x ^ p) t := by
  obtain ⟨κ, h⟩ := h
  refine ⟨κ ^ p, h.mono fun x hx => ⟨Real.rpow_pos_of_pos hx.1 p, ?_⟩⟩
  have ht := h.self_of_nhds
  show f x ^ p = _
  rw [hx.2]
  rcases hp with hp | ⟨-, k, rfl⟩
  · rw [ht.2] at hp
    exact Real.mul_rpow (pos_of_mul_pos_left hp ht.1.le).le hx.1.le
  · simp only [Real.rpow_intCast, mul_zpow]

end OSR.Toolkit
