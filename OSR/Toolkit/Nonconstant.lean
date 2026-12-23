module

public import OSR.Heads.Nonconstant
public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Toolkit.ReductionDerivative
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import OSR.Toolkit.MathlibImports

@[expose] public section

/-!
# Functions that are not constant near any point

What `osr1#nonconstant[u]` gives for the branch cuts of a rule with an arbitrary function `u`: over ℂ a
differentiable `u` that is not constant near `t` has a nonzero derivative at the other points near `t`
(`Varies`), so the points where `u` is on a cut contain no open region; over ℝ an interval remains on
which `u` is inside the domain of the inverse function.
-/

open Filter Topology
namespace OSR.Toolkit
open OSR.FractionalPower OSR.Calculus

/-- `I` reads `osr1#nonconstant[u]`: `u` is not constant near any point near which it is defined. -/
def ReadsNonconstant {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) : Prop :=
  ∀ u, I.ext.pred Heads.nonconstantSymbol [u] [] ↔
    ∀ t, (∀ᶠ v in 𝓝 t, u.dom v) → ¬∀ᶠ v in 𝓝 t, u.val v = u.val t

theorem readsNonconstant_real {E : Ext ℝ} {l : List HeadSem} (hl : Heads.nonconstant ∈ l)
    (hE : E.Admits HeadSem.real l) : ReadsNonconstant (Interp.real.withExt E) :=
  fun u => hE _ hl _ rfl [u] []

theorem readsNonconstant_complex {E : Ext ℂ} {l : List HeadSem} (hl : Heads.nonconstant ∈ l)
    (hE : E.Admits HeadSem.complex l) : ReadsNonconstant (Interp.complex.withExt E) :=
  fun u => hE _ hl _ rfl [u] []

/-! ### Over ℂ -/

/-- A function that is differentiable near `t` is constant near `t`, or varies there. -/
theorem Varies.of_nonconstant {u : ℂ → ℂ} {t : ℂ} (hd : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ u v)
    (hn : ¬∀ᶠ v in 𝓝 t, u v = u t) : Varies t u := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 hd
  have hD : DifferentiableOn ℂ u (Metric.ball t r) := fun v hv => (hb v hv).differentiableWithinAt
  have ht : t ∈ Metric.ball t r := Metric.mem_ball_self hr
  have ha : AnalyticAt ℂ (deriv u) t := (hD.analyticAt (Metric.isOpen_ball.mem_nhds ht)).deriv
  rcases ha.eventually_eq_zero_or_eventually_ne_zero with h | h
  · refine absurd ?_ hn
    obtain ⟨s, hs, hb'⟩ := Metric.eventually_nhds_iff_ball.1 (h.and hd)
    filter_upwards [Metric.ball_mem_nhds t hs] with v hv
    exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t s).isPreconnected
      (fun w hw => (hb' w hw).2.differentiableWithinAt) (fun w hw => (hb' w hw).1) hv
      (Metric.mem_ball_self hs)
  · exact ⟨deriv u, (Filter.Eventually.and (nhdsWithin_le_nhds hd) h).mono fun v hv => ⟨hv.1.hasDerivAt, hv.2⟩⟩

/-- Then `u v` is not `a` at the other points near `t`. -/
theorem eventually_ne_of_nonconstant {u : ℂ → ℂ} {t : ℂ}
    (hd : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ u v) (hn : ¬∀ᶠ v in 𝓝 t, u v = u t) (a : ℂ) :
    ∀ᶠ v in 𝓝[≠] t, u v ≠ a := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 hd
  have hD : DifferentiableOn ℂ u (Metric.ball t r) := fun v hv => (hb v hv).differentiableWithinAt
  have ha : AnalyticAt ℂ u t :=
    hD.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  refine (ha.eventually_eq_or_eventually_ne analyticAt_const).resolve_left fun h => hn ?_
  exact h.mono fun v hv => hv.trans h.self_of_nhds.symm

/-- `1 + u²` varies with a differentiable `u` that is not constant. -/
theorem Varies.one_add_sq {u : ℂ → ℂ} {t : ℂ} (hd : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ u v)
    (hn : ¬∀ᶠ v in 𝓝 t, u v = u t) : Varies t fun v => 1 + u v ^ 2 := by
  obtain ⟨u', h⟩ := Varies.of_nonconstant hd hn
  refine ⟨fun v => 2 * u v * u' v, ?_⟩
  filter_upwards [h, eventually_ne_of_nonconstant hd hn 0] with v hv h0
  refine ⟨((hv.1.fun_pow 2).const_add 1).congr_deriv (by norm_num),
    mul_ne_zero (mul_ne_zero two_ne_zero h0) hv.2⟩

/-- `1 + (1/u)²` varies with a differentiable `u` that is not constant and not zero. -/
theorem Varies.one_add_inv_sq {u : ℂ → ℂ} {t : ℂ} (hd : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ u v)
    (hn : ¬∀ᶠ v in 𝓝 t, u v = u t) (h0 : ∀ᶠ v in 𝓝 t, u v ≠ 0) :
    Varies t fun v => 1 + (u v)⁻¹ ^ 2 := by
  refine Varies.one_add_sq (hd.and h0 |>.mono fun v hv => hv.1.fun_inv hv.2) fun h => hn ?_
  exact h.mono fun v hv => inv_injective hv

/-- A nonconstant differentiable `u` whose values near `t`, except perhaps at `t`, are off the cut is off
the cut at `t` too. -/
theorem mem_slitPlane_of_punctured {u : ℂ → ℂ} {t : ℂ} (hd : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ u v)
    (h0 : u t ≠ 0) (h : ∀ᶠ v in 𝓝[≠] t, u v ∈ Complex.slitPlane) : u t ∈ Complex.slitPlane := by
  by_contra hs
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 hd
  have hD : DifferentiableOn ℂ u (Metric.ball t r) := fun v hv => (hb v hv).differentiableWithinAt
  have ha : AnalyticAt ℂ u t :=
    hD.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  rcases AnalyticAt.eventually_constant_or_nhds_le_map_nhds ha with hc | hc
  · obtain ⟨v, hv, hv'⟩ := ((hc.filter_mono nhdsWithin_le_nhds).and h).exists
    exact hs (hv ▸ hv')
  · have h1 : ∀ᶠ v in 𝓝 t, u v ∈ Complex.slitPlane ∨ u v = u t := by
      filter_upwards [eventually_nhdsWithin_iff.1 h] with v hv
      by_cases hvt : v = t
      · exact .inr (by rw [hvt])
      · exact .inl (hv hvt)
    have h2 : ∀ᶠ w in 𝓝 (u t), w ∈ Complex.slitPlane ∨ w = u t := hc h1
    have h3 : Tendsto (fun s : ℝ => (s : ℂ) * u t) (𝓝 1) (𝓝 (u t)) := by
      simpa using (Complex.continuous_ofReal.mul_const (u t)).tendsto 1
    obtain ⟨s, hs1, hs2⟩ := (((h3.eventually h2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Set.Ioi (1 : ℝ) ∈ 𝓝[>] 1)).exists
    have hs0 : (0 : ℝ) < s := zero_lt_one.trans hs2
    rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hs
    rcases hs1 with hs1 | hs1
    · rw [Complex.mem_slitPlane_iff, Complex.re_ofReal_mul, Complex.im_ofReal_mul, hs.2] at hs1
      rcases hs1 with hs1 | hs1
      · exact absurd hs1 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hs0.le hs.1))
      · exact hs1 (mul_zero _)
    · have h4 : (s : ℂ) = 1 := mul_right_cancel₀ h0 (hs1.trans (one_mul _).symm)
      exact absurd (Complex.ofReal_injective (h4.trans Complex.ofReal_one.symm)) hs2.ne'

/-! ### What holds in `offLog` -/

theorem ReadsDerivative.offLog {E : Ext ℂ} (h : ReadsDerivative (Interp.complex.withExt E)) :
    ReadsDerivative (offLog E) := ⟨h.val, h.dom⟩

theorem ReadsDifferentiable.offLog {E : Ext ℂ}
    (h : ReadsDifferentiable (Interp.complex.withExt E)) : ReadsDifferentiable (offLog E) := h

theorem Invertible.lnOffLog (E : Ext ℂ) : Invertible (offLog E).ln (offLog E).lnDefined :=
  ⟨Complex.exp, fun _ hz => ⟨Complex.exp_log (Complex.slitPlane_ne_zero hz),
    Complex.differentiableAt_exp⟩⟩

theorem Invertible.arctanOffLog (E : Ext ℂ) :
    Invertible (offLog E).arctan (offLog E).arctanDefined := by
  refine ⟨Complex.tan, fun z hz => ?_⟩
  have h0 : 1 + z ^ 2 ≠ 0 := Complex.slitPlane_ne_zero hz
  have h1 : Complex.tan (Complex.arctan z) = z :=
    Complex.tan_arctan (fun h => h0 (by rw [h, Complex.I_sq]; ring))
      (fun h => h0 (by rw [h, neg_sq, Complex.I_sq]; ring))
  refine ⟨h1, Complex.differentiableAt_tan.2 fun hc => ?_⟩
  change Complex.cos (Complex.arctan z) = 0 at hc
  have h2 : z = 0 := by rw [← h1, Complex.tan, hc, div_zero]
  rw [h2, show Complex.arctan 0 = 0 by simp [Complex.arctan], Complex.cos_zero] at hc
  exact one_ne_zero hc

/-! ### Changing the conditions of a rule -/

/-- For each `(u, d)` in `l`, the conditions named in `names` on `u + 0 d^(-1)`: that is `u`, with a value
only where `u` and `d` have one and `d ≠ 0`. -/
def onFunctions (names : List OMSymbol) (l : List (Expr × Expr)) : List Cond :=
  l.flatMap fun (u, d) => names.map fun n => .pred n "x" (.args [.app2 .add u
    (.app2 .mul (.int 0) (.pow d (.int (-1))))]) (.args [])

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {x : String} {cs cs' : List Cond} {F G : Expr} {ints : List (String × Expr)}

/-- A rule holds under conditions that imply its own wherever the integrand is defined. -/
theorem antiderivRecHoldsF_conditions (h : AntiderivRecHoldsF I P x cs F G ints)
    (hc : ∀ env : String → 𝕜, (∀ c ∈ cs', CondF I P env c) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env x v) F) → ∀ c ∈ cs, CondF I P env c) :
    AntiderivRecHoldsF I P x cs' F G ints :=
  fun env h' t ht => h env (hc env h' t ht) t ht

theorem antiderivSharedHoldsF_conditions (h : AntiderivSharedHoldsF I P x cs F G ints)
    (hc : ∀ env : String → 𝕜, (∀ c ∈ cs', CondF I P env c) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env x v) F) → ∀ c ∈ cs, CondF I P env c) :
    AntiderivSharedHoldsF I P x cs' F G ints :=
  fun env h' t ht => h env (hc env h' t ht) t ht
end

/-! ### Over ℝ -/

/-- A continuous `u` with values in `[a, b]` that is not constant near `t` has values in `(a, b)` on an
interval next to `t`. -/
theorem frequently_mem_Ioo {u : ℝ → ℝ} {t a b : ℝ} (hab : a < b)
    (hc : ∀ᶠ v in 𝓝 t, ContinuousAt u v) (hu : ∀ᶠ v in 𝓝 t, a ≤ u v ∧ u v ≤ b)
    (hn : ¬∀ᶠ v in 𝓝 t, u v = u t) : ∃ᶠ s in 𝓝 t, ∀ᶠ v in 𝓝 s, a < u v ∧ u v < b := by
  have key : ∃ᶠ s in 𝓝 t, a < u s ∧ u s < b := by
    have h0 := hu.self_of_nhds
    have hct := hc.self_of_nhds
    have hn' : ∃ᶠ s in 𝓝 t, u s ≠ u t := Filter.not_eventually.1 hn
    rcases h0.1.eq_or_lt with h | h
    · refine (hn'.and_eventually (hu.and (hct.eventually (gt_mem_nhds (h ▸ hab))))).mono
        fun s hs => ⟨lt_of_le_of_ne hs.2.1.1 fun e => hs.1 (e ▸ h ▸ rfl), hs.2.2⟩
    rcases h0.2.eq_or_lt with h' | h'
    · refine (hn'.and_eventually (hu.and (hct.eventually (lt_mem_nhds h)))).mono
        fun s hs => ⟨hs.2.2, lt_of_le_of_ne hs.2.1.2 fun e => hs.1 (e.trans h'.symm)⟩
    · exact (hct.eventually (Ioo_mem_nhds h h')).frequently
  exact (key.and_eventually hc).mono fun s hs => hs.2.eventually (Ioo_mem_nhds hs.1.1 hs.1.2)

/-- The same for values in `[a, ∞)`. -/
theorem frequently_lt {u : ℝ → ℝ} {t a : ℝ} (hc : ∀ᶠ v in 𝓝 t, ContinuousAt u v)
    (hu : ∀ᶠ v in 𝓝 t, a ≤ u v) (hn : ¬∀ᶠ v in 𝓝 t, u v = u t) :
    ∃ᶠ s in 𝓝 t, ∀ᶠ v in 𝓝 s, a < u v := by
  have hn' : ∃ᶠ s in 𝓝 t, u s ≠ u t := Filter.not_eventually.1 hn
  have key : ∃ᶠ s in 𝓝 t, a < u s := by
    rcases hu.self_of_nhds.eq_or_lt with h | h
    · exact (hn'.and_eventually hu).mono fun s hs =>
        lt_of_le_of_ne hs.2 fun e => hs.1 (e ▸ h)
    · exact (hc.self_of_nhds.eventually (lt_mem_nhds h)).frequently
  exact (key.and_eventually hc).mono fun s hs => hs.2.eventually (lt_mem_nhds hs.1)

end OSR.Toolkit
