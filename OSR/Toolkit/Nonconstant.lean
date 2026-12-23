module

public import OSR.Heads.Nonconstant
public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Toolkit.PolyLogArcs
public import OSR.Toolkit.ReductionDerivative
public import OSR.Toolkit.ReductionFormula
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

/-- A differentiable `u` with `(1 - u)² = (1 - 2/(1 + k v))²`, as in RUBI's rules for `arctanh(c x)`, is not
constant near any point. -/
theorem Varies.of_sq_eq {u : ℂ → ℂ} {t k : ℂ} (hk : k ≠ 0)
    (hd : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ u v) (h1 : ∀ᶠ v in 𝓝 t, 1 + k * v ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, (1 - u v) ^ 2 = (1 - 2 * (1 + k * v)⁻¹) ^ 2) : Varies t u := by
  refine .of_nonconstant hd fun hc => ?_
  have hf : ∀ v, 1 + k * v ≠ 0 →
      HasDerivAt (fun v => 1 - 2 * (1 + k * v)⁻¹) (2 * (k * ((1 + k * v)⁻¹) ^ 2)) v := fun v hv => by
    refine (((((hasDerivAt_id' v).const_mul k).const_add 1).fun_inv hv).const_mul 2
      |>.const_sub 1).congr_deriv ?_
    field_simp
  have h2 : ∀ᶠ v in 𝓝 t, (1 - 2 * (1 + k * v)⁻¹) ^ 2 = (1 - u t) ^ 2 := by
    filter_upwards [h, hc] with v hv hcv
    rw [← hv, hcv]
  have h3 : ∀ᶠ v in 𝓝 t, k * v = 1 := by
    filter_upwards [eventually_eventually_nhds.2 h2, h1] with v hv hv1
    have h4 := ((hf v hv1).fun_pow 2).unique ((hasDerivAt_const v _).congr_of_eventuallyEq hv)
    have h5 : 1 - 2 * (1 + k * v)⁻¹ = 0 := by
      have h6 : 2 * (k * ((1 + k * v)⁻¹) ^ 2) ≠ 0 :=
        mul_ne_zero two_ne_zero (mul_ne_zero hk (pow_ne_zero _ (inv_ne_zero hv1)))
      simpa [h6, hk, hv1] using h4
    field_simp at h5
    linear_combination h5
  have h7 := (((hasDerivAt_id' t).const_mul k).unique
    ((hasDerivAt_const t 1).congr_of_eventuallyEq h3))
  exact hk (by simpa using h7)

/-- For `a ≠ 0`, `a v` is not an integer at the other points near `t`. -/
theorem eventually_mul_ne_int {a : ℂ} (ha : a ≠ 0) (t : ℂ) :
    ∀ᶠ v in 𝓝[≠] t, ¬∃ k : ℤ, a * v = k := by
  have hd : ∀ v, HasDerivAt (fun v => Complex.exp (2 * Real.pi * Complex.I * (a * v)))
      (Complex.exp (2 * Real.pi * Complex.I * (a * v)) * (2 * Real.pi * Complex.I * (a * 1))) v :=
    fun v => (((hasDerivAt_id' v).const_mul a).const_mul _).cexp
  have h := eventually_ne_of_nonconstant (t := t) (.of_forall fun v => (hd v).differentiableAt)
    (fun hc => by
      have h1 := (hd t).unique ((hasDerivAt_const t _).congr_of_eventuallyEq hc)
      exact mul_ne_zero (Complex.exp_ne_zero _)
        (mul_ne_zero Complex.two_pi_I_ne_zero (mul_ne_zero ha one_ne_zero)) h1) 1
  refine h.mono fun v hv => fun ⟨k, hk⟩ => hv ?_
  rw [hk, mul_comm]
  exact Complex.exp_int_mul_two_pi_mul_I k

/-! ### What holds in `offLog` -/

theorem ReadsDerivative.offLog {E : Ext ℂ} (h : ReadsDerivative (Interp.complex.withExt E)) :
    ReadsDerivative (offLog E) := ⟨h.val, h.dom⟩

theorem ReadsDifferentiable.offLog {E : Ext ℂ}
    (h : ReadsDifferentiable (Interp.complex.withExt E)) : ReadsDifferentiable (offLog E) := h

theorem ReadsAgree.offLog {E : Ext ℂ} (h : ReadsAgree (Interp.complex.withExt E)) :
    ReadsAgree (offLog E) := h

theorem invCalc_offLog (E : Ext ℂ) : InvCalc (offLog E) :=
  let L := invCalc_complexWith E
  ⟨L.root_sq, L.root, L.root_nhds, L.arctanh_ne, L.arctanh, L.arctanh_nhds, L.arcsinh_root, L.arcsinh,
    L.arcsinh_nhds, L.arccos_iff, L.arcsin_root, L.arcsin, L.arccos, L.arcsin_nhds, L.arcsin_ne⟩

/-- What the rules for `PolyLog[2, 1 - u]` ask of `ln`. -/
theorem ln_offLog_polyLog {E : Ext ℂ} (z : ℂ) (h : (offLog E).lnDefined z) :
    z ≠ 0 ∧ 1 - z ∈ Heads.polyLogPlane ∧ HasDerivAt (offLog E).ln z⁻¹ z :=
  ⟨Complex.slitPlane_ne_zero h, one_sub_mem_polyLogPlane z h, (LogCalc.offLog E).ln z h⟩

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

/-- `arctan(z)` has a value where `1 + z² ≠ 0`. -/
theorem one_add_sq_ne {E : Ext ℂ} {z : ℂ} (h : (Interp.complex.withExt E).arctanDefined z) :
    1 + z ^ 2 ≠ 0 := fun h0 => by
  have h1 : (z - Complex.I) * (z + Complex.I) = 0 := by linear_combination h0 - Complex.I_sq
  rcases mul_eq_zero.1 h1 with h1 | h1
  · exact h.1 (sub_eq_zero.1 h1)
  · exact h.2 (eq_neg_of_add_eq_zero_left h1)

theorem arctanDefined_inv {E : Ext ℂ} {z : ℂ}
    (h : (Interp.complex.withExt E).arctanDefined ((PowerExt.complexWith E).pow z (-1))) :
    (Interp.complex.withExt E).arctanDefined z⁻¹ := by
  rw [← Complex.cpow_neg_one]; exact h

theorem arctanDefined_inv_offLog {E : Ext ℂ} {z : ℂ}
    (h : (offLog E).arctanDefined ((offLogPower E).pow z (-1))) : (offLog E).arctanDefined z⁻¹ := by
  rw [← Complex.cpow_neg_one]; exact h

theorem one_add_sq_ne_of_inv {z : ℂ} (h0 : z ≠ 0) (h : 1 + z⁻¹ ^ 2 ≠ 0) : 1 + z ^ 2 ≠ 0 :=
  fun h1 => h (by field_simp; linear_combination h1)

theorem differentiableAt_ln_offLog {E : Ext ℂ} {u : ℂ → ℂ} {v : ℂ} (h : (offLog E).lnDefined (u v))
    (hd : DifferentiableAt ℂ u v) : DifferentiableAt ℂ (fun w => (offLog E).ln (u w)) v :=
  (((LogCalc.offLog E).ln _ h).comp v hd.hasDerivAt).differentiableAt

theorem differentiableAt_arctan_offLog {E : Ext ℂ} {u : ℂ → ℂ} {v : ℂ}
    (h : (offLog E).arctanDefined (u v)) (hd : DifferentiableAt ℂ u v) :
    DifferentiableAt ℂ (fun w => (offLog E).arctan (u w)) v :=
  (((ArctanCalc.offLog E).arctan _ h).comp v hd.hasDerivAt).differentiableAt

/-! ### Changing the conditions of a rule -/

/-- For each `(u, g)` in `l`, the conditions named in `names` on `u + 0 g`: that is `u`, with a value only
where `g` has one too. -/
def onFunctions (names : List OMSymbol) (l : List (Expr × Expr)) : List Cond :=
  l.flatMap fun (u, g) => names.map fun n => .pred n "x" (.args [.app2 .add u
    (.app2 .mul (.int 0) g)]) (.args [])

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {x : String} {cs cs' : List Cond} {F G : Expr} {ints : List (String × Expr)}

/-- More conditions. -/
theorem antiderivHoldsUnderF_append (h : AntiderivHoldsUnderF I P x cs F G) :
    AntiderivHoldsUnderF I P x (cs ++ cs') F G :=
  fun env hc => h env fun c hm => hc c (List.mem_append_left _ hm)

theorem antiderivRecHoldsF_append (h : AntiderivRecHoldsF I P x cs F G ints) :
    AntiderivRecHoldsF I P x (cs ++ cs') F G ints :=
  fun env hc => h env fun c hm => hc c (List.mem_append_left _ hm)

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

/-! ### Rules whose residual integrals share a constant -/

/-- `antiderivRecHoldsF_offCut` for this shape. -/
theorem antiderivSharedHoldsF_offCut {E : Ext ℂ} {x : String} {cs : List Cond} {F G : Expr}
    {es : List Expr} {ints : List (String × Expr)} (hF : plainBodies F = true)
    (hG : plainBodies G = true) (hi : ∀ i ∈ ints, plainBodies i.2 = true) (hl : Listed es F = true)
    (hcs : ∀ c ∈ cs, plainCond c = true)
    (h : AntiderivSharedHoldsF (offLog E) (offLogPower E) x cs F G ints) :
    AntiderivSharedHoldsF (Interp.complex.withExt E) (PowerExt.complexWith E) x cs
      (cutAway F es) G ints := by
  intro env hc t ht Φ hΦ
  have ht' := ht.mono fun v hv => (definedF_cutAway_complex F es).1 hv
  obtain ⟨h1, h2, h3⟩ := h env (fun c hm => condF_offLog (hcs c hm) (hc c hm)) t
    (ht'.mono fun v hv => (definedF_offLog_and (fun e he => (hv.2 e he).2) F).1 hF hl hv.1) Φ
      fun i him => by rw [evalF_offLog i.2]; exact hΦ i him
  refine ⟨fun i him => (h1 i him).mono fun v => (definedF_of_offLog_and i.2).1 (hi i him),
    h2.mono fun v => (definedF_of_offLog_and G).1 hG, ?_⟩
  simp only [evalF_offLog] at h3
  simpa only [evalF_cutAway] using h3

/-- `holdsFX_offCut` for this shape. -/
theorem holdsFX_offCut_shared {hs : List HeadSem} {r : CRule}
    (hr : (decide (r.shape = .antiderivShared) && r.excluded.isEmpty && !r.offCutComplex.isEmpty &&
      plainBodies r.body && plainBodies r.result && r.integrals.all (plainBodies ·.2) &&
      Listed r.offCutComplex r.body && r.conditions.all plainCond) = true)
    (hsup : Supported HeadSem.complex hs)
    (hthin : ∀ E : Ext ℂ, E.Admits HeadSem.complex hs → CutThin (Interp.complex.withExt E)
      (PowerExt.complexWith E) r.x r.conditions r.body r.offCutComplex)
    (h : ∀ E : Ext ℂ, E.Admits HeadSem.complex hs → AntiderivSharedHoldsF (offLog E)
      (offLogPower E) r.x r.conditions r.body r.result r.integrals) : r.HoldsFX hs .complex := by
  refine ⟨hsup, fun E hE => ?_⟩
  have h1 := hthin E hE
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff,
    Bool.not_eq_true', List.all_eq_true] at hr
  obtain ⟨⟨⟨⟨⟨⟨⟨hs, hex⟩, hne⟩, hF⟩, hG⟩, hi⟩, hl⟩, hcs⟩ := hr
  rcases hes : r.offCutComplex with _ | ⟨e, es⟩
  · simp [hes] at hne
  · rw [hes] at h1 hl
    refine ⟨h1, ?_⟩
    simp only [CRule.HoldsShapeF, CRule.offCut, hex, CRule.HoldsShapeOfF, hs]
    exact antiderivSharedHoldsF_offCut hF hG hi hl hcs (h E hE)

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

/-- `Laws.reduction_near` off the branch cuts `es` over ℝ: the proof may use that every `e` in `es` is
positive around the point. -/
theorem Laws.reduction_near_cut {E : Ext ℝ}
    (L : Laws (Interp.real.withExt E) (PowerExt.realWith E)) {cs : List Cond} {F G : Expr}
    {es : List Expr} {ints : List (String × Expr)} (G' : Expr)
    (hG : derivE "x" (ints.map (·.1)) G = some G')
    (hx : "x" ∉ ints.map (·.1) ∧ constExps "x" G = true)
    (h : ∀ env : String → ℝ, Conds (Interp.real.withExt E) (PowerExt.realWith E) env cs → ∀ x : ℝ,
      Dom (Interp.real.withExt E) (PowerExt.realWith E) (Function.update env "x" x) F →
      (∀ᶠ v in 𝓝 x, Dom (Interp.real.withExt E) (PowerExt.realWith E) (Function.update env "x" v) F) →
      (∀ᶠ v in 𝓝 x, ∀ e ∈ es, DefinedF (Interp.real.withExt E) (PowerExt.realWith E)
        (Function.update env "x" v) e ∧
          0 < evalF (Interp.real.withExt E) (PowerExt.realWith E) (Function.update env "x" v) e) →
        Doms (Interp.real.withExt E) (PowerExt.realWith E) (Function.update env "x" x) ints ∧
          (Dom (Interp.real.withExt E) (PowerExt.realWith E)
              (withHoles (Interp.real.withExt E) (PowerExt.realWith E) (Function.update env "x" x)
                (Function.update env "x" x) ints) G ∧
            Smooth (Interp.real.withExt E) (PowerExt.realWith E) "x"
              (withHoles (Interp.real.withExt E) (PowerExt.realWith E) (Function.update env "x" x)
                (Function.update env "x" x) ints) G) ∧
            val (Interp.real.withExt E) (PowerExt.realWith E)
              (withHoles (Interp.real.withExt E) (PowerExt.realWith E) (Function.update env "x" x)
                (Function.update env "x" x) ints) G' =
              val (Interp.real.withExt E) (PowerExt.realWith E) (Function.update env "x" x) F) :
    AntiderivRecHoldsF (Interp.real.withExt E) (PowerExt.realWith E) "x" cs (cutAway F es) G ints := by
  have key : ∀ ρ, Dom (Interp.real.withExt E) (PowerExt.realWith E) ρ (cutAway F es) →
      Dom (Interp.real.withExt E) (PowerExt.realWith E) ρ F ∧ ∀ e ∈ es,
        DefinedF (Interp.real.withExt E) (PowerExt.realWith E) ρ e ∧
          0 < evalF (Interp.real.withExt E) (PowerExt.realWith E) ρ e := fun ρ hd =>
    ((definedF_cutAway_real F es).1 ((L.read ρ _).2.2 hd)).imp_left (L.read ρ _).2.1
  refine L.reduction_near G' hG hx fun env hc x hF hN => ?_
  have h1 := h env hc x (key _ hF).1 (hN.mono fun v hv => (key _ hv).1)
    (hN.mono fun v hv => (key _ hv).2)
  exact ⟨h1.1, h1.2.1, h1.2.2.trans (by rw [← (L.read _ F).1, ← (L.read _ (cutAway F es)).1, evalF_cutAway])⟩

end OSR.Toolkit
