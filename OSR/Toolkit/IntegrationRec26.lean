module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.Interp
public import OSR.Rule
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- A continuous expression of `w` and `log w` that takes different values on
the two sides of the cut is discontinuous at `-1`. -/
theorem not_continuous_clog (Ψ : ℂ → ℂ → ℂ)
    (hΨ : ContinuousAt (fun p : ℂ × ℂ => Ψ p.1 p.2) (-1, -(Real.pi * Complex.I)))
    (hne : Ψ (-1) (Real.pi * Complex.I) ≠ Ψ (-1) (-(Real.pi * Complex.I))) :
    ¬ ContinuousAt (fun w => Ψ w (Complex.log w)) (-1) := by
  intro hc
  have : (𝓝[{z : ℂ | z.im < 0}] (-1 : ℂ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (by rw [Complex.closure_setOfPred_im_lt]; simp)
  have hlim : Tendsto Complex.log (𝓝[{z : ℂ | z.im < 0}] (-1)) (𝓝 (-(Real.pi * Complex.I))) := by
    have h := Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero (z := -1)
      (by norm_num) (by norm_num)
    simpa [sub_eq_add_neg] using h
  have hid : Tendsto (fun w : ℂ => w) (𝓝[{z : ℂ | z.im < 0}] (-1)) (𝓝 (-1)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h1 : Tendsto (fun w => Ψ w (Complex.log w)) (𝓝[{z : ℂ | z.im < 0}] (-1))
      (𝓝 (Ψ (-1) (-(Real.pi * Complex.I)))) := hΨ.tendsto.comp (hid.prodMk_nhds hlim)
  have h2 : Tendsto (fun w => Ψ w (Complex.log w)) (𝓝[{z : ℂ | z.im < 0}] (-1))
      (𝓝 (Ψ (-1) (Real.pi * Complex.I))) := by
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {z : ℂ | z.im < 0}))
    simpa [Complex.log_neg_one] using this
  exact hne (tendsto_nhds_unique h2 h1)

/-- A recursive rule is refuted by a point near which the integrand is defined
and a choice of antiderivatives for which the result is not continuous there. -/
theorem not_antiderivRecHolds_discont {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}
    {x : String} {cs : List Cond} {F G : Expr} {ints : List (String × Expr)}
    (env : String → 𝕜) (t : 𝕜) (hc : ∀ c ∈ cs, c.Holds I env)
    (hF : ∀ᶠ v in 𝓝 t, Defined I (Function.update env x v) F) (Φ : String → 𝕜 → 𝕜)
    (hΦ : ∀ i ∈ ints, HasDerivAt (Φ i.1) (eval I (Function.update env x t) i.2) t)
    (hnc : ¬ ContinuousAt (fun v => eval I (recEnv env (ints.map (·.1)) Φ x v) G) t) :
    ¬ AntiderivRecHolds I x cs F G ints :=
  fun h => hnc (((h env hc t hF).2 Φ hΦ).2.continuousAt)

end

end OSR.Toolkit
