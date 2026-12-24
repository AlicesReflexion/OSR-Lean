module

public import OSR.Heads.DomainConditions
public import OSR.Toolkit.ReadsDerivative
public import OSR.Toolkit.PiecewiseLinear
public import OSR.Toolkit.ReductionDerivative
public import OSR.Toolkit.SubstitutionRule

@[expose] public section

/-!
# Substitution rules whose substitution may have the derivative 0

`Laws.subst_near` proves a rule `∫ F dx = c · (∫ H dy)[y = g(x)]` from the chain rule at one point. The
statement asks that `H` is defined around `g(t)`. If `g'(t) ≠ 0` this follows
(`antiderivSubstHoldsF_of_local`); here it is a hypothesis, which the condition `osr1#defined_near[u, g]`
gives for an arbitrary function `H = u` (`ReadsDefinedNear`).
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem Laws.subst_near (L : Laws I P) {x n : String} {cs : List Cond} {F G H g : Expr}
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, Dom I P (Function.update env x v) F) → ∃ (y : 𝕜 → 𝕜) (y' c : 𝕜),
        HasDerivAt y y' t ∧
        (∀ᶠ v in 𝓝 t, Dom I P (Function.update env x v) g) ∧
        (∀ v, val I P (Function.update env x v) g = y v) ∧
        (∀ᶠ w in 𝓝 (y t), Dom I P (Function.update env x w) H) ∧
        val I P (Function.update env x t) F = c * (val I P (Function.update env x (y t)) H * y') ∧
        ∀ᶠ v in 𝓝 t, ∀ Φ : String → 𝕜 → 𝕜,
          Dom I P (Function.update (fun k => if k ∈ [n] then Φ k (y v) else env k) x v) G ∧
          val I P (Function.update (fun k => if k ∈ [n] then Φ k (y v) else env k) x v) G =
            c * Φ n (y v)) :
    AntiderivSubstHoldsF I P x cs F G [(n, H)] [(n, g)] := by
  intro env hc t hF
  obtain ⟨y, y', c, hy, hg, e, hH, hv, hG⟩ :=
    h env (L.conds hc) t (hF.mono fun v hv => (L.read _ _).2.1 hv)
  have hat : ∀ v, substAtF I P env [(n, g)] x n v = y v :=
    fun v => by simpa [substAtF] using (L.read _ g).1.trans (e v)
  have hen : ∀ (Φ : String → 𝕜 → 𝕜) v, substEnvF I P env [n] [(n, g)] Φ x v =
      Function.update (fun k => if k ∈ [n] then Φ k (y v) else env k) x v := by
    intro Φ v
    unfold substEnvF
    congr 1
    funext k
    by_cases hk : k ∈ [n]
    · obtain rfl := List.mem_singleton.1 hk
      simp [hat]
    · simp [hk]
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨hG.mono fun v hv => ?_, ?_⟩⟩
  · obtain rfl := List.mem_singleton.1 hi
    refine ⟨hg.mono fun v hv g₁ h₁ => ?_, ?_⟩
    · obtain rfl : g = g₁ := by simpa using h₁
      exact (L.read _ _).2.2 hv
    · simp only [hat]
      exact hH.mono fun w hw => (L.read _ _).2.2 hw
  · simp only [List.map_cons, List.map_nil, hen]
    exact (L.read _ _).2.2 (hv Φ).1
  · have hΦ := hΦ (n, H) (by simp)
    simp only [hat] at hΦ
    have h1 := (hΦ.comp t hy).const_mul c
    rw [(L.read _ H).1, ← hv, ← (L.read _ F).1] at h1
    refine h1.congr_of_eventuallyEq (hG.mono fun v hv => ?_)
    simp only [List.map_cons, List.map_nil, hen]
    exact (L.read _ _).1.trans (hv Φ).2

/-- A rule without an integral in its result, at one point. -/
theorem Laws.antideriv_at (L : Laws I P) {x : String} {env : String → 𝕜} {t A' : 𝕜} {F G : Expr}
    {A : 𝕜 → 𝕜} (hA : HasDerivAt A A' t) (e : val I P (Function.update env x t) F = A')
    (hG : ∀ᶠ v in 𝓝 t, Dom I P (Function.update env x v) G ∧ val I P (Function.update env x v) G = A v) :
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env x v) G) ∧
      HasDerivAt (fun v => evalF I P (Function.update env x v) G)
        (evalF I P (Function.update env x t) F) t := by
  refine ⟨hG.mono fun v hv => (L.read _ _).2.2 hv.1, ?_⟩
  rw [(L.read _ F).1, e]
  exact hA.congr_of_eventuallyEq (hG.mono fun v hv => (L.read _ _).1.trans hv.2)

/-- A rule without an integral in its result, from the derivative of the result at every point. -/
theorem Laws.antideriv_near (L : Laws I P) {x : String} {cs : List Cond} {F G : Expr}
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, Dom I P (Function.update env x v) F) → ∃ (A : 𝕜 → 𝕜) (A' : 𝕜),
        HasDerivAt A A' t ∧ val I P (Function.update env x t) F = A' ∧
        ∀ᶠ v in 𝓝 t, Dom I P (Function.update env x v) G ∧
          val I P (Function.update env x v) G = A v) :
    AntiderivHoldsUnderF I P x cs F G := by
  intro env hc t hF
  obtain ⟨A, A', hA, e, hG⟩ := h env (L.conds hc) t (hF.mono fun v hv => (L.read _ _).2.1 hv)
  exact L.antideriv_at hA e hG

/-- `I` reads `osr1#defined_near[u, g]`: near every point near which `u(g)` is defined, `u` is defined around
the value of `g`. -/
def ReadsDefinedNear (I : Interp 𝕜) : Prop :=
  ∀ u g, I.ext.pred ⟨"osr1", "defined_near"⟩ [u, g] [] →
    ∀ t, (∀ᶠ v in 𝓝 t, g.dom v ∧ u.dom (g.val v)) → ∀ᶠ y in 𝓝 (g.val t), u.dom y

theorem readsDefinedNear_real {E : Ext ℝ} {l : List HeadSem} (hl : Heads.definedNear ∈ l)
    (hE : E.Admits HeadSem.real l) : ReadsDefinedNear (Interp.real.withExt E) :=
  fun u g => (hE _ hl _ rfl [u, g] []).1

theorem readsDefinedNear_complex {E : Ext ℂ} {l : List HeadSem} (hl : Heads.definedNear ∈ l)
    (hE : E.Admits HeadSem.complex l) : ReadsDefinedNear (Interp.complex.withExt E) :=
  fun u g => (hE _ hl _ rfl [u, g] []).1


/-- `I` reads `osr1#open_domain[u]`: `u` is defined near every point where it is defined. -/
def ReadsOpenDomain (I : Interp 𝕜) : Prop :=
  ∀ u, I.ext.pred ⟨"osr1", "open_domain"⟩ [u] [] → ∀ t, u.dom t → ∀ᶠ y in 𝓝 t, u.dom y

theorem readsOpenDomain_real {E : Ext ℝ} {l : List HeadSem} (hl : Heads.openDomain ∈ l)
    (hE : E.Admits HeadSem.real l) : ReadsOpenDomain (Interp.real.withExt E) :=
  fun u => (hE _ hl _ rfl [u] []).1

theorem readsOpenDomain_complex {E : Ext ℂ} {l : List HeadSem} (hl : Heads.openDomain ∈ l)
    (hE : E.Admits HeadSem.complex l) : ReadsOpenDomain (Interp.complex.withExt E) :=
  fun u => (hE _ hl _ rfl [u] []).1

/-- `I` reads `osr1#apart[f, g]` as: `f ≠ g` wherever both are defined. -/
def ReadsApart (I : Interp 𝕜) : Prop :=
  ∀ f g, I.ext.pred ⟨"osr1", "apart"⟩ [f, g] [] → ∀ v, f.dom v → g.dom v → f.val v ≠ g.val v

theorem readsApart_real {E : Ext ℝ} {l : List HeadSem} (hl : Heads.apart ∈ l)
    (hE : E.Admits HeadSem.real l) : ReadsApart (Interp.real.withExt E) :=
  fun f g => (hE _ hl _ rfl [f, g] []).1

theorem readsApart_complex {E : Ext ℂ} {l : List HeadSem} (hl : Heads.apart ∈ l)
    (hE : E.Admits HeadSem.complex l) : ReadsApart (Interp.complex.withExt E) :=
  fun f g => (hE _ hl _ rfl [f, g] []).1

/-- A function that is differentiable near `t` and whose derivative at `t` is not 0 takes every value near
its value at `t`. -/
def OpenMaps (𝕜 : Type) [NontriviallyNormedField 𝕜] : Prop :=
  ∀ (y : 𝕜 → 𝕜) (y' t : 𝕜), (∀ᶠ v in 𝓝 t, DifferentiableAt 𝕜 y v) → HasDerivAt y y' t → y' ≠ 0 →
    𝓝 (y t) ≤ map y (𝓝 t)

theorem openMaps_complex : OpenMaps ℂ := fun y y' t hy hd h0 => by
  have h1 : AnalyticAt ℂ y t := Complex.analyticAt_iff_eventually_differentiableAt.2 hy
  have h2 := h1.hasStrictDerivAt
  rw [hd.deriv] at h2
  exact (h2.map_nhds_eq h0).ge

theorem openMaps_real : OpenMaps ℝ := by
  have key : ∀ (y : ℝ → ℝ) (y' t : ℝ), (∀ᶠ v in 𝓝 t, DifferentiableAt ℝ y v) → HasDerivAt y y' t →
      0 < y' → 𝓝 (y t) ≤ map y (𝓝 t) := by
    intro y y' t hy hd h0 s hs
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hy.and (mem_map.1 hs))
    have h1 : ∀ᶠ v in 𝓝[≠] t, 0 < slope y t v := (hasDerivAt_iff_tendsto_slope.1 hd).eventually (lt_mem_nhds h0)
    obtain ⟨q, hq, hc⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 h1)
    set d := min r q / 2 with hdd
    have d0 : 0 < d := by have := lt_min hr hq; positivity
    have dr : d < r := by have := min_le_left r q; have := lt_min hr hq; linarith
    have dq : d < q := by have := min_le_right r q; have := lt_min hr hq; linarith
    have up : y t < y (t + d) := by
      have h := hc (t + d) (by simp [abs_of_pos d0, dq]) (by simp [d0.ne'])
      rw [slope_def_field] at h
      have h2 : 0 < t + d - t := by linarith
      have := (div_pos_iff_of_pos_right h2).1 h
      linarith
    have down : y (t - d) < y t := by
      have h := hc (t - d) (by simp [abs_of_pos d0, dq]) (by simp [d0.ne'])
      rw [slope_def_field] at h
      have h2 : t - d - t < 0 := by linarith
      have := (div_pos_iff.1 h).resolve_left (fun h => by linarith [h.2])
      linarith [this.1]
    have sub : ∀ v ∈ Set.Icc (t - d) (t + d), v ∈ Metric.ball t r := fun v hv => by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hv.1, hv.2]
    have ct : ContinuousOn y (Set.Icc (t - d) (t + d)) := fun v hv =>
      (hb v (sub v hv)).1.continuousAt.continuousWithinAt
    filter_upwards [Icc_mem_nhds down up] with w hw
    obtain ⟨v, hv, rfl⟩ := intermediate_value_Icc (by linarith) ct hw
    exact (hb v (sub v hv)).2
  intro y y' t hy hd h0
  rcases lt_or_gt_of_ne h0 with h | h
  · have h1 := key (fun v => -y v) (-y') t (hy.mono fun v hv => hv.neg) hd.neg (by linarith)
    intro s hs
    have h2 : (fun w => -w) ⁻¹' s ∈ 𝓝 (-y t) := h1 (by
      rw [mem_map]
      convert mem_map.1 hs using 1
      ext v
      simp)
    have h4 : Tendsto (fun w : ℝ => -w) (𝓝 (y t)) (𝓝 (-y t)) := (continuous_neg (G := ℝ)).tendsto (y t)
    have h5 := mem_map.1 (h4 h2)
    rwa [show (fun w : ℝ => -w) ⁻¹' ((fun w => -w) ⁻¹' s) = s by ext v; simp] at h5
  · exact key y y' t hy hd h

/-- The simplification that reads a rule with functions of `x` in an interpretation. -/
macro "read_rule" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [condF_pred, Conds, CondVal, CondF, Doms, Dom, val, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, recEnv, List.mem_cons, List.not_mem_nil, or_false, or_true, true_or, beq_self_eq_true] $[$loc]?)

/-- The derivative of an unknown function near a point where the integrand has it. -/
theorem ReadsDerivative.near (rd : ReadsDerivative I) {f : String} {t : 𝕜}
    (h : ∀ᶠ v in 𝓝 t, I.ext.fnDefined f [v] ∧ I.ext.bindDefined ⟨"calculus1", "diff"⟩
      [⟨fun v => I.ext.fn f [v], fun v => I.ext.fnDefined f [v]⟩] [v]) :
    ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => I.ext.fn f [v])
      (I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn f [v]] [v]) v :=
  h.eventually_nhds.mono fun _ hv =>
    (rd.at (hv.mono fun _ h => h.1) ((rd.dom _ _).1 hv.self_of_nhds.2).2).2

/-- `u` is defined near `y(t)` if its domain is open, or if `y'(t) ≠ 0`. -/
theorem defined_near_value (ho : ReadsOpenDomain I) (ha : ReadsApart I) (hM : OpenMaps 𝕜) {u : PFun 𝕜}
    {d z : PFun 𝕜} {y : 𝕜 → 𝕜} {y' t : 𝕜}
    (h : I.ext.pred ⟨"osr1", "open_domain"⟩ [u] [] ∨ I.ext.pred ⟨"osr1", "apart"⟩ [d, z] [])
    (hu : ∀ᶠ v in 𝓝 t, u.dom (y v)) (hy : ∀ᶠ v in 𝓝 t, DifferentiableAt 𝕜 y v)
    (hd : HasDerivAt y y' t) (dd : d.dom t) (dz : z.dom t) (h0 : d.val t ≠ z.val t → y' ≠ 0) :
    ∀ᶠ w in 𝓝 (y t), u.dom w := by
  rcases h with h | h
  · exact ho _ h _ hu.self_of_nhds
  · exact hM y y' t hy hd (h0 (ha _ _ h t dd dz)) hu

/-! ### Rules for a product of unknown functions

RUBI's rules `∫ u(y) y'(x) dx`, where the integrand has a constant multiple of the derivative of `y`. -/

section
variable (L : Laws I P) (rd : ReadsDerivative I)
include L rd

/-- `y = g(x)` -/
theorem Laws.subst_function (hi : ReadsDefinedNear I) : AntiderivSubstHoldsF I P "x"
    [.pred ⟨"osr1", "defined_near"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.fn "g" (.args [(.var "x")]))]) (.args [])]
    (.app2 .mul (.fn "u" (.args [(.fn "g" (.args [(.var "x")]))])) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))
    (.var "I1")
    [("I1", (.fn "u" (.args [(.var "x")])))]
    [("I1", (.fn "g" (.args [(.var "x")])))] := by
  refine L.subst_near fun env hc t hF => ?_
  read_rule at hc hF ⊢
  have k2 := rd.near (f := "g") (hF.mono fun v hv => by tauto)
  have hU := hi _ _ (by tauto) t (hF.mono fun v hv => by tauto)
  refine ⟨fun v => I.ext.fn "g" [v], _, 1, k2.self_of_nhds, hF.mono fun v hv => by (try read_rule); tauto,
    fun v => by (try read_rule); try rfl, hU.mono fun w hw => by (try read_rule); tauto, by (try read_rule); ring, hF.mono fun v hv Φ => ?_⟩
  read_rule
  simp

/-- `y = f(x) g(x)` -/
theorem Laws.subst_product (hi : ReadsDefinedNear I) : AntiderivSubstHoldsF I P "x"
    [.pred ⟨"osr1", "defined_near"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .mul (.fn "f" (.args [(.var "x")])) (.fn "g" (.args [(.var "x")])))]) (.args [])]
    (.app2 .mul (.fn "u" (.args [(.app2 .mul (.fn "f" (.args [(.var "x")])) (.fn "g" (.args [(.var "x")])))])) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "a") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))))
    (.app2 .mul (.var "a") (.var "I1"))
    [("I1", (.fn "u" (.args [(.var "x")])))]
    [("I1", (.app2 .mul (.fn "f" (.args [(.var "x")])) (.fn "g" (.args [(.var "x")]))))] := by
  refine L.subst_near fun env hc t hF => ?_
  read_rule at hc hF ⊢
  have k1 := rd.near (f := "f") (hF.mono fun v hv => by tauto)
  have k2 := rd.near (f := "g") (hF.mono fun v hv => by tauto)
  have hU := hi _ _ (by tauto) t (hF.mono fun v hv => by tauto)
  refine ⟨fun v => I.ext.fn "f" [v] * I.ext.fn "g" [v], _, env "a", k1.self_of_nhds.fun_mul k2.self_of_nhds, hF.mono fun v hv => by (try read_rule); tauto,
    fun v => by (try read_rule); try rfl, hU.mono fun w hw => by (try read_rule); tauto, by (try read_rule); ring, hF.mono fun v hv Φ => ?_⟩
  read_rule

/-- `y = f(x)^(p + 1) g(x)` -/
theorem Laws.subst_power_product (ho : ReadsOpenDomain I) (ha : ReadsApart I) (hM : OpenMaps 𝕜) : AntiderivSubstHoldsF I P "x"
    [.eq (.var "a") (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))),
    .or (.pred ⟨"osr1", "open_domain"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [])) (.pred ⟨"osr1", "apart"⟩ "x" (.args [(.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "b") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))), (.int 0)]) (.args []))]
    (.app2 .mul (.app2 .mul (.fn "u" (.args [(.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.fn "g" (.args [(.var "x")])))])) (.pow (.fn "f" (.args [(.var "x")])) (.var "p"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "b") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))))
    (.app2 .mul (.var "b") (.var "I1"))
    [("I1", (.fn "u" (.args [(.var "x")])))]
    [("I1", (.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.fn "g" (.args [(.var "x")]))))] := by
  refine L.subst_near fun env hc t hF => ?_
  read_rule at hc hF ⊢
  have k1 := rd.near (f := "f") (hF.mono fun v hv => by tauto)
  have k2 := rd.near (f := "g") (hF.mono fun v hv => by tauto)
  have hs : ∀ {y p : 𝕜}, P.powDefined y (p + 1) → P.pow y (p + 1) = P.pow y p * y ∧ y ≠ 0 := fun {y p} h => by
    have h0 := L.pow.ne_zero _ _ h
    exact ⟨by simpa using L.pow.pow_add_int y p 1 h0, h0⟩
  have h0 := hF.self_of_nhds
  have p1 : P.powDefined (I.ext.fn "f" [t]) (env "p" + 1) := by tauto
  have hd := (L.deriv_pow k1.self_of_nhds (.inr p1)).fun_mul k2.self_of_nhds
  have hy : ∀ᶠ v in 𝓝 t, DifferentiableAt 𝕜 (fun v => P.pow (I.ext.fn "f" [v]) (env "p" + 1) * I.ext.fn "g" [v]) v := by
    filter_upwards [hF, k1, k2] with v hv d1 d2
    exact ((L.deriv_pow d1 (.inr (by tauto))).fun_mul d2).differentiableAt
  have hv : P.pow (I.ext.fn "f" [t]) (env "p") * (env "a" * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "f" [v]] [t] * I.ext.fn "g" [t] + env "b" * I.ext.fn "f" [t] * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "g" [v]] [t]) = env "b" * ((env "p" + 1) * P.pow (I.ext.fn "f" [t]) (env "p" + 1 + -1) * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "f" [v]] [t] * I.ext.fn "g" [t] + P.pow (I.ext.fn "f" [t]) (env "p" + 1) * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "g" [v]] [t]) := by
    have e1 : env "p" + 1 + -1 = env "p" := by ring
    have hb : env "a" = env "b" * (env "p" + 1) := by tauto
    rw [e1, (hs p1).1, hb]
    ring
  have hU := defined_near_value ho ha hM (y := fun v => P.pow (I.ext.fn "f" [v]) (env "p" + 1) * I.ext.fn "g" [v])
    (u := ⟨fun v => I.ext.fn "u" [v], fun v => I.ext.fnDefined "u" [v]⟩) (by tauto)
    (hF.mono fun v hv => by tauto) hy hd (by tauto) (by tauto) (fun hn h => hn (by
      rw [h, mul_zero] at hv
      simpa using (mul_eq_zero.1 hv).resolve_left (L.alg.ne_zero _ _ (by tauto))))
  refine ⟨fun v => P.pow (I.ext.fn "f" [v]) (env "p" + 1) * I.ext.fn "g" [v], _, env "b", hd, hF.mono fun v hv => by (try read_rule); tauto,
    fun v => by (try read_rule); try rfl, hU.mono fun w hw => by (try read_rule); tauto, by (try read_rule); linear_combination (I.ext.fn "u" [_]) * hv, hF.mono fun v hv Φ => ?_⟩
  read_rule

/-- `y = f(x) g(x)^(q + 1)` -/
theorem Laws.subst_product_power (ho : ReadsOpenDomain I) (ha : ReadsApart I) (hM : OpenMaps 𝕜) : AntiderivSubstHoldsF I P "x"
    [.eq (.app2 .mul (.var "a") (.app2 .add (.var "q") (.int 1))) (.var "b"),
    .or (.pred ⟨"osr1", "open_domain"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [])) (.pred ⟨"osr1", "apart"⟩ "x" (.args [(.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "b") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))), (.int 0)]) (.args []))]
    (.app2 .mul (.app2 .mul (.fn "u" (.args [(.app2 .mul (.fn "f" (.args [(.var "x")])) (.pow (.fn "g" (.args [(.var "x")])) (.app2 .add (.var "q") (.int 1))))])) (.pow (.fn "g" (.args [(.var "x")])) (.var "q"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "b") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))))
    (.app2 .mul (.var "a") (.var "I1"))
    [("I1", (.fn "u" (.args [(.var "x")])))]
    [("I1", (.app2 .mul (.fn "f" (.args [(.var "x")])) (.pow (.fn "g" (.args [(.var "x")])) (.app2 .add (.var "q") (.int 1)))))] := by
  refine L.subst_near fun env hc t hF => ?_
  read_rule at hc hF ⊢
  have k1 := rd.near (f := "f") (hF.mono fun v hv => by tauto)
  have k2 := rd.near (f := "g") (hF.mono fun v hv => by tauto)
  have hs : ∀ {y p : 𝕜}, P.powDefined y (p + 1) → P.pow y (p + 1) = P.pow y p * y ∧ y ≠ 0 := fun {y p} h => by
    have h0 := L.pow.ne_zero _ _ h
    exact ⟨by simpa using L.pow.pow_add_int y p 1 h0, h0⟩
  have h0 := hF.self_of_nhds
  have p2 : P.powDefined (I.ext.fn "g" [t]) (env "q" + 1) := by tauto
  have hd := k1.self_of_nhds.fun_mul (L.deriv_pow k2.self_of_nhds (.inr p2))
  have hy : ∀ᶠ v in 𝓝 t, DifferentiableAt 𝕜 (fun v => I.ext.fn "f" [v] * P.pow (I.ext.fn "g" [v]) (env "q" + 1)) v := by
    filter_upwards [hF, k1, k2] with v hv d1 d2
    exact (d1.fun_mul (L.deriv_pow d2 (.inr (by tauto)))).differentiableAt
  have hv : P.pow (I.ext.fn "g" [t]) (env "q") * (env "a" * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "f" [v]] [t] * I.ext.fn "g" [t] + env "b" * I.ext.fn "f" [t] * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "g" [v]] [t]) = env "a" * (I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "f" [v]] [t] * P.pow (I.ext.fn "g" [t]) (env "q" + 1) + I.ext.fn "f" [t] * ((env "q" + 1) * P.pow (I.ext.fn "g" [t]) (env "q" + 1 + -1) * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "g" [v]] [t])) := by
    have e2 : env "q" + 1 + -1 = env "q" := by ring
    have hb : env "a" * (env "q" + 1) = env "b" := by tauto
    rw [e2, (hs p2).1, ← hb]
    ring
  have hU := defined_near_value ho ha hM (y := fun v => I.ext.fn "f" [v] * P.pow (I.ext.fn "g" [v]) (env "q" + 1))
    (u := ⟨fun v => I.ext.fn "u" [v], fun v => I.ext.fnDefined "u" [v]⟩) (by tauto)
    (hF.mono fun v hv => by tauto) hy hd (by tauto) (by tauto) (fun hn h => hn (by
      rw [h, mul_zero] at hv
      simpa using (mul_eq_zero.1 hv).resolve_left (L.alg.ne_zero _ _ (by tauto))))
  refine ⟨fun v => I.ext.fn "f" [v] * P.pow (I.ext.fn "g" [v]) (env "q" + 1), _, env "a", hd, hF.mono fun v hv => by (try read_rule); tauto,
    fun v => by (try read_rule); try rfl, hU.mono fun w hw => by (try read_rule); tauto, by (try read_rule); linear_combination (I.ext.fn "u" [_]) * hv, hF.mono fun v hv Φ => ?_⟩
  read_rule

/-- `y = f(x)^(p + 1) g(x)^(q + 1)` -/
theorem Laws.subst_power_power (ho : ReadsOpenDomain I) (ha : ReadsApart I) (hM : OpenMaps 𝕜) : AntiderivSubstHoldsF I P "x"
    [.eq (.app2 .mul (.var "a") (.app2 .add (.var "q") (.int 1))) (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))),
    .ne (.var "p") (.int (-1)),
    .or (.pred ⟨"osr1", "open_domain"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [])) (.pred ⟨"osr1", "apart"⟩ "x" (.args [(.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "b") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))), (.int 0)]) (.args []))]
    (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.pow (.fn "g" (.args [(.var "x")])) (.app2 .add (.var "q") (.int 1))))])) (.pow (.fn "f" (.args [(.var "x")])) (.var "p"))) (.pow (.fn "g" (.args [(.var "x")])) (.var "q"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "b") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))))
    (.app2 .mul (.app2 .mul (.var "a") (.pow (.app2 .add (.var "p") (.int 1)) (.int (-1)))) (.var "I1"))
    [("I1", (.fn "u" (.args [(.var "x")])))]
    [("I1", (.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.pow (.fn "g" (.args [(.var "x")])) (.app2 .add (.var "q") (.int 1)))))] := by
  refine L.subst_near fun env hc t hF => ?_
  read_rule at hc hF ⊢
  have k1 := rd.near (f := "f") (hF.mono fun v hv => by tauto)
  have k2 := rd.near (f := "g") (hF.mono fun v hv => by tauto)
  have hs : ∀ {y p : 𝕜}, P.powDefined y (p + 1) → P.pow y (p + 1) = P.pow y p * y ∧ y ≠ 0 := fun {y p} h => by
    have h0 := L.pow.ne_zero _ _ h
    exact ⟨by simpa using L.pow.pow_add_int y p 1 h0, h0⟩
  have h0 := hF.self_of_nhds
  have p1 : P.powDefined (I.ext.fn "f" [t]) (env "p" + 1) := by tauto
  have p2 : P.powDefined (I.ext.fn "g" [t]) (env "q" + 1) := by tauto
  have hp : env "p" + 1 ≠ 0 := by
    have : ¬env "p" = -1 := by tauto
    exact fun h => this (by linear_combination h)
  have hd := (L.deriv_pow k1.self_of_nhds (.inr p1)).fun_mul (L.deriv_pow k2.self_of_nhds (.inr p2))
  have hy : ∀ᶠ v in 𝓝 t, DifferentiableAt 𝕜 (fun v => P.pow (I.ext.fn "f" [v]) (env "p" + 1) * P.pow (I.ext.fn "g" [v]) (env "q" + 1)) v := by
    filter_upwards [hF, k1, k2] with v hv d1 d2
    exact ((L.deriv_pow d1 (.inr (by tauto))).fun_mul (L.deriv_pow d2 (.inr (by tauto)))).differentiableAt
  have hv : (P.pow (I.ext.fn "f" [t]) (env "p") * P.pow (I.ext.fn "g" [t]) (env "q")) * (env "a" * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "f" [v]] [t] * I.ext.fn "g" [t] + env "b" * I.ext.fn "f" [t] * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "g" [v]] [t]) = env "a" * (env "p" + 1)⁻¹ * ((env "p" + 1) * P.pow (I.ext.fn "f" [t]) (env "p" + 1 + -1) * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "f" [v]] [t] * P.pow (I.ext.fn "g" [t]) (env "q" + 1) + P.pow (I.ext.fn "f" [t]) (env "p" + 1) * ((env "q" + 1) * P.pow (I.ext.fn "g" [t]) (env "q" + 1 + -1) * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "g" [v]] [t])) := by
    have e1 : env "p" + 1 + -1 = env "p" := by ring
    have e2 : env "q" + 1 + -1 = env "q" := by ring
    have hb : env "a" * (env "q" + 1) = env "b" * (env "p" + 1) := by tauto
    have hb : env "b" = env "a" * (env "p" + 1)⁻¹ * (env "q" + 1) := by
      field_simp
      linear_combination -hb
    rw [e1, e2, (hs p1).1, (hs p2).1, hb]
    field_simp
  have hU := defined_near_value ho ha hM (y := fun v => P.pow (I.ext.fn "f" [v]) (env "p" + 1) * P.pow (I.ext.fn "g" [v]) (env "q" + 1))
    (u := ⟨fun v => I.ext.fn "u" [v], fun v => I.ext.fnDefined "u" [v]⟩) (by tauto)
    (hF.mono fun v hv => by tauto) hy hd (by tauto) (by tauto) (fun hn h => hn (by
      rw [h, mul_zero] at hv
      simpa using (mul_eq_zero.1 hv).resolve_left (mul_ne_zero (L.alg.ne_zero _ _ (by tauto)) (L.alg.ne_zero _ _ (by tauto)))))
  refine ⟨fun v => P.pow (I.ext.fn "f" [v]) (env "p" + 1) * P.pow (I.ext.fn "g" [v]) (env "q" + 1), _, env "a" * (env "p" + 1)⁻¹, hd, hF.mono fun v hv => by (try read_rule); tauto,
    fun v => by (try read_rule); try rfl, hU.mono fun w hw => by (try read_rule); tauto, by (try read_rule); linear_combination (I.ext.fn "u" [_]) * hv, hF.mono fun v hv Φ => ?_⟩
  read_rule
  exact hp

end

end OSR.Toolkit
