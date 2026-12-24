module

public import OSR.Toolkit.LocallyConstantOffCut
public import OSR.Toolkit.LocallyConstantSlope
public import OSR.Toolkit.BranchCuts
public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.HalfAngles

@[expose] public section

/-!
# Locally constant factors with several new bases

`Bases` says that the bases of the new integral have their powers where the integrand has a value.
Over ℂ that holds off their branch cuts (`bases_complex`); over ℝ it is shown for each rule.
`holdsFX_bases` proves a rule over ℂ with the branch cuts of these bases left out.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Where `F'` has a value near `x`, `F` has it, and each `(v, q)` in `zs` has the power `v ^ q`
(`v ≠ 0` for `q = 0`). -/
def Bases {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) (P : PowerExt I) (cs : List Cond)
    (F F' : Expr) (zs : List (Expr × Expr)) : Prop :=
  ∀ env : String → 𝕜, Conds I P env cs → ∀ x : 𝕜,
    (∀ᶠ v in 𝓝 x, Dom I P (Function.update env "x" v) F') →
      (∀ᶠ v in 𝓝 x, Dom I P (Function.update env "x" v) F) ∧
      val I P (Function.update env "x" x) F' = val I P (Function.update env "x" x) F ∧
      ∀ z ∈ zs, P.powDefined (val I P (Function.update env "x" x) z.1)
        (val I P (Function.update env "x" x) z.2)

/-- `Laws.slope_rule` for an integrand `F'` with the value of `F`. -/
theorem Laws.slope_bases {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {cs : List Cond} {F F' C H : Expr} {n : String} {zs : List (Expr × Expr)}
    (hB : Bases I P cs F F' zs) (l : Expr) (hl : slopeE C = some l)
    (hn : (decide (n ≠ "x") && holeFree [n] C) = true)
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∀ x : 𝕜,
      (∀ᶠ v in 𝓝 x, Dom I P (Function.update env "x" v) F) →
      (∀ z ∈ zs, P.powDefined (val I P (Function.update env "x" x) z.1)
        (val I P (Function.update env "x" x) z.2)) →
        Dom I P (Function.update env "x" x) H ∧ SlopeOk I P (Function.update env "x" x) C ∧
          val I P (Function.update env "x" x) l = 0 ∧
          val I P (Function.update env "x" x) C * val I P (Function.update env "x" x) H =
            val I P (Function.update env "x" x) F) :
    AntiderivRecHoldsF I P "x" cs F' (.app2 .mul C (.var n)) [(n, H)] :=
  L.slope_rule l hl hn fun env hc x hF => by
    obtain ⟨h1, h2, h3⟩ := hB env hc x hF
    rw [h2]
    exact h env hc x h1 h3

/-- Over ℂ, off the branch cuts `es` and away from the zeros of `ps`. -/
theorem bases_complex (E : Ext ℂ) (cs : List Cond) (F : Expr) (es ps : List Expr)
    (zs : List (Expr × Expr)) (h : ∀ z ∈ zs, z.1 ∈ es ∨ z.1 ∈ ps ∧ z.2 = .int 0) :
    Bases (Interp.complex.withExt E) (PowerExt.complexWith E) cs F (away (cutAway F es) ps) zs := by
  intro env _ x hF
  have L := Laws.complexWith E
  have h1 := fun v => (definedF_away (Interp.complex.withExt E) (PowerExt.complexWith E)
    (Function.update env "x" v) (cutAway F es) ps)
  refine ⟨hF.mono fun v hv => ?_, ?_, fun z hz => ?_⟩
  · exact (L.read _ _).2.1 ((definedF_cutAway_complex F es).1
      ((h1 v).1 ((L.read _ _).2.2 hv)).1).1
  · rw [← (L.read _ _).1, ← (L.read _ _).1, evalF_away, evalF_cutAway]
  · obtain ⟨h2, h3⟩ := (h1 x).1 ((L.read _ _).2.2 hF.self_of_nhds)
    rcases h z hz with h4 | ⟨h4, h5⟩
    · have := (((definedF_cutAway_complex F es).1 h2).2 _ h4).2
      rw [(L.read _ _).1] at this
      exact .inl this
    · have := (h3 _ h4).2
      rw [(L.read _ _).1] at this
      exact .inr ⟨this, 0, by simp [h5, val]⟩

/-- Over ℝ, away from the zeros of `ps`. -/
theorem bases_real (E : Ext ℝ) (cs : List Cond) (F : Expr) (ps : List Expr)
    (zs : List (Expr × Expr))
    (h : ∀ env : String → ℝ, Conds (Interp.real.withExt E) (PowerExt.realWith E) env cs → ∀ x : ℝ,
      (∀ᶠ v in 𝓝 x, Dom (Interp.real.withExt E) (PowerExt.realWith E)
        (Function.update env "x" v) F) →
      (∀ p ∈ ps, val (Interp.real.withExt E) (PowerExt.realWith E) (Function.update env "x" x) p ≠
        0) →
      ∀ z ∈ zs, (PowerExt.realWith E).powDefined
        (val (Interp.real.withExt E) (PowerExt.realWith E) (Function.update env "x" x) z.1)
        (val (Interp.real.withExt E) (PowerExt.realWith E) (Function.update env "x" x) z.2)) :
    Bases (Interp.real.withExt E) (PowerExt.realWith E) cs F (away F ps) zs := by
  intro env hc x hF
  have L := Laws.realWith E
  have h1 := fun v => (definedF_away (Interp.real.withExt E) (PowerExt.realWith E)
    (Function.update env "x" v) F ps)
  have h2 := hF.mono fun v hv => (L.read _ _).2.1 ((h1 v).1 ((L.read _ _).2.2 hv)).1
  refine ⟨h2, ?_, h env hc x h2 fun p hp => ?_⟩
  · rw [← (L.read _ _).1, ← (L.read _ _).1, evalF_away]
  · have := (((h1 x).1 ((L.read _ _).2.2 hF.self_of_nhds)).2 p hp).2
    rwa [(L.read _ _).1] at this

/-- **A rule with the branch cuts `es` of its new bases left out.** -/
theorem holdsFX_bases {hs : List HeadSem} {r : CRule} {e : Expr} {es ps : List Expr}
    (hr : r.shape = .antiderivRec ∧ r.x = "x" ∧ r.offCutComplex = e :: es ∧ r.excluded = ps)
    (hsup : Supported HeadSem.complex hs)
    (hthin : ∀ E : Ext ℂ, CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
      r.conditions r.body (e :: es))
    (hex : ps = [] ∨ ps = [.var "x"])
    (h : ∀ E : Ext ℂ, AntiderivRecHoldsF (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
      r.conditions (away (cutAway r.body (e :: es)) ps) r.result r.integrals) :
    CRule.HoldsFX hs r .complex := by
  obtain ⟨h1, h2, h3, h4⟩ := hr
  refine ⟨hsup, fun E _ => ?_⟩
  rw [h3]
  refine ⟨by rw [h2]; exact hthin E, ?_⟩
  have := h E
  rcases hex with rfl | rfl
  · simp only [CRule.HoldsShapeF, CRule.HoldsShapeOfF, CRule.offCut, h1, h2, h4]
    exact this
  · simp only [CRule.HoldsShapeF, CRule.HoldsShapeOfF, CRule.offCut, h1, h2, h4]
    exact ⟨excludedIsolated_var, this⟩

/-- Branch cuts of bases that vary, for a rule whose body has a value only where they have. -/
theorem cutThin_bases {E : Ext ℂ} {cs : List Cond} {F : Expr} {es : List Expr}
    (h : ∀ env : String → ℂ, Conds (Interp.complex.withExt E) (PowerExt.complexWith E) env cs →
      ∀ t : ℂ, t ≠ 0 → (∀ᶠ v in 𝓝 t, Dom (Interp.complex.withExt E) (PowerExt.complexWith E)
        (Function.update env "x" v) F) → ∀ e ∈ es,
        (∀ᶠ v in 𝓝 t, Dom (Interp.complex.withExt E) (PowerExt.complexWith E)
          (Function.update env "x" v) e) ∧
        Varies t fun v => val (Interp.complex.withExt E) (PowerExt.complexWith E)
          (Function.update env "x" v) e) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" cs F es := by
  have L := Laws.complexWith E
  refine cutThin_complex fun env hc t ht e he => ?_
  have key : ∀ᶠ t in 𝓝[≠] t, ∃ᶠ s in 𝓝 t, (∀ᶠ v in 𝓝 s, DefinedF (Interp.complex.withExt E)
      (PowerExt.complexWith E) (Function.update env "x" v) e) ∧
      (∀ᶠ v in 𝓝 s, ContinuousAt (fun v => evalF (Interp.complex.withExt E)
        (PowerExt.complexWith E) (Function.update env "x" v) e) v) ∧
      ∃ f' ≠ 0, HasDerivAt (fun v => evalF (Interp.complex.withExt E)
        (PowerExt.complexWith E) (Function.update env "x" v) e) f' s := by
    have h0 : ∀ᶠ s in 𝓝[≠] t, s ≠ 0 := by
      rcases eq_or_ne t 0 with rfl | h
      · exact self_mem_nhdsWithin
      · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds h)
    filter_upwards [h0, nhdsWithin_le_nhds (eventually_eventually_nhds.2 ht)] with t h0 ht
    obtain ⟨hd, f', hf⟩ := h env (L.conds_of hc) t h0
      (ht.mono fun v hv => (L.read _ _).2.1 hv) e he
    simp only [← (L.read _ _).1] at hf
    have h1 : ∀ᶠ s in 𝓝[≠] t, (∀ᶠ v in 𝓝 s, DefinedF (Interp.complex.withExt E)
        (PowerExt.complexWith E) (Function.update env "x" v) e) ∧ ∀ᶠ v in 𝓝 s,
        HasDerivAt (fun v => evalF (Interp.complex.withExt E)
          (PowerExt.complexWith E) (Function.update env "x" v) e) (f' v) v ∧ f' v ≠ 0 := by
      filter_upwards [nhdsWithin_le_nhds (eventually_eventually_nhds.2 hd),
        eventually_eventually_nhdsWithin.2 hf, self_mem_nhdsWithin] with s hds hs hst
      rw [isOpen_compl_singleton.nhdsWithin_eq hst] at hs
      exact ⟨hds.mono fun v hv => (L.read _ _).2.2 hv, hs⟩
    exact (h1.frequently.filter_mono nhdsWithin_le_nhds).mono fun s hs =>
      ⟨hs.1, hs.2.mono fun _ h => h.1.continuousAt, f' s, hs.2.self_of_nhds.2,
        hs.2.self_of_nhds.1⟩
  exact frequently_frequently_nhds.1 (key.frequently.filter_mono nhdsWithin_le_nhds)

/-- `c + b y + a y ^ 2` varies with `y`. -/
theorem varies_quadratic {t : ℂ} {y : ℂ → ℂ} (h : Varies t y)
    (hd : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ y v) {a b : ℂ} (c : ℂ) (ha : a ≠ 0) :
    Varies t fun v => c + b * y v + a * y v ^ 2 := by
  obtain ⟨y', hy⟩ := h
  have hy2 : ∀ᶠ v in 𝓝[≠] t, HasDerivAt (fun v => c + b * y v + a * y v ^ 2)
      ((b + 2 * a * y v) * y' v) v := hy.mono fun v hv =>
    (((hv.1.const_mul b).const_add c).fun_add ((hv.1.fun_pow 2).const_mul a)).congr_deriv (by
      simp; ring)
  have ha' : AnalyticAt ℂ (fun v => b + 2 * a * y v) t :=
    analyticAt_const.fun_add (analyticAt_const.fun_mul
      (Complex.analyticAt_iff_eventually_differentiableAt.2 hd))
  rcases ha'.eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · exfalso
    obtain ⟨s, hs, hs'⟩ := (hy.and (nhdsWithin_le_nhds (eventually_eventually_nhds.2 h0))).exists
    have h1 : HasDerivAt (fun v => b + 2 * a * y v) (2 * a * y' s) s :=
      (hs.1.const_mul (2 * a)).const_add b
    have h2 := h1.unique ((hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq hs')
    exact mul_ne_zero (mul_ne_zero two_ne_zero ha) hs.2 h2
  · exact ⟨_, by filter_upwards [hy, hy2, h0] with v h1 h2 h3 using ⟨h2, mul_ne_zero h3 h1.2⟩⟩

theorem Laws.condF_of {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {env : String → 𝕜} : ∀ {cs : List Cond}, Conds I P env cs → ∀ c ∈ cs, CondF I P env c
  | [], _, _, h => by simp at h
  | d :: _, hc, c, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact (L.cond env c).2 hc.1
    · exact L.condF_of hc.2 c h

/-- A base that moves by its shape (`Moves`). -/
theorem varies_moves {E : Ext ℂ} {cs : List Cond} {env : String → ℂ} {t : ℂ} (z : Expr)
    (hc : Conds (Interp.complex.withExt E) (PowerExt.complexWith E) env cs)
    (hm : Moves cs "x" z = true)
    (hd : ∀ᶠ v in 𝓝 t, Dom (Interp.complex.withExt E) (PowerExt.complexWith E)
      (Function.update env "x" v) z) :
    (∀ᶠ v in 𝓝 t, Dom (Interp.complex.withExt E) (PowerExt.complexWith E)
      (Function.update env "x" v) z) ∧
    Varies t fun v => val (Interp.complex.withExt E) (PowerExt.complexWith E)
      (Function.update env "x" v) z := by
  have L := Laws.complexWith E
  refine ⟨hd, ?_⟩
  have := (moves_sound (L.condF_of hc) z hm (hd.mono fun v hv => (L.read _ _).2.2 hv)).2
  simpa only [(L.read _ _).1] using this

/-- `c + b / x ^ 2 + a / x ^ 4` varies. -/
theorem varies_inv_quadratic {t a b : ℂ} (c : ℂ) (h0 : t ≠ 0) (ha : a ≠ 0) :
    Varies t fun v => c + b * (v ^ 2)⁻¹ + a * (v ^ 4)⁻¹ := by
  have hy : ∀ v : ℂ, v ≠ 0 → HasDerivAt (fun v => (v ^ 2)⁻¹) (-(2 * v) / (v ^ 2) ^ 2) v :=
    fun v hv => by simpa using (hasDerivAt_pow 2 v).fun_inv (pow_ne_zero 2 hv)
  have hn := eventually_ne_nhds h0
  refine (varies_quadratic (y := fun v => (v ^ 2)⁻¹) (b := b) ⟨_, nhdsWithin_le_nhds (hn.mono fun v hv =>
    ⟨hy v hv, div_ne_zero (neg_ne_zero.2 (mul_ne_zero two_ne_zero hv))
      (pow_ne_zero _ (pow_ne_zero _ hv))⟩)⟩ (hn.mono fun v hv => (hy v hv).differentiableAt) c
    ha).congr fun v => ?_
  rw [inv_pow, ← pow_mul]

/-- `c + k exp (a + b x)` varies. -/
theorem varies_exp (t c a : ℂ) {k b : ℂ} (hk : k ≠ 0) (hb : b ≠ 0) :
    Varies t fun v => c + k * Complex.exp (a + b * v) :=
  ⟨fun v => k * (Complex.exp (a + b * v) * b), .of_forall fun v =>
    ⟨((((hasDerivAt_id' v).const_mul b).const_add a).cexp.const_mul k).const_add c |>.congr_deriv
      (by simp), mul_ne_zero hk (mul_ne_zero (Complex.exp_ne_zero _) hb)⟩⟩

/-- `cosh (a + b x)` varies. -/
theorem varies_cosh (t a : ℂ) {b : ℂ} (hb : b ≠ 0) :
    Varies t fun v => Complex.cosh (a + b * v) := by
  have h1 : ∀ v : ℂ, HasDerivAt (fun v => a + b * v) b v := fun v =>
    (((hasDerivAt_id' v).const_mul b).const_add a).congr_deriv (by simp)
  have ha : AnalyticAt ℂ (fun v => Complex.sinh (a + b * v)) t :=
    Complex.analyticAt_iff_eventually_differentiableAt.2
      (.of_forall fun v => (h1 v).csinh.differentiableAt)
  rcases ha.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    have h2 := (h1 t).csinh.unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq h)
    have h3 := Complex.cosh_sq_sub_sinh_sq (a + b * t)
    rw [h.self_of_nhds, (mul_eq_zero.1 h2).resolve_right hb] at h3
    norm_num at h3
  · exact ⟨_, h.mono fun v hv => ⟨(h1 v).ccosh, mul_ne_zero hv hb⟩⟩

/-- The cuts are thin if they are where `c` holds, and if nothing lies on them where it doesn't. -/
theorem cutThin_of_condition {E : Ext ℂ} {cs : List Cond} {F : Expr} {es : List Expr} (c : Cond)
    (h : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" (c :: cs) F es)
    (h0 : ∀ env : String → ℂ, Conds (Interp.complex.withExt E) (PowerExt.complexWith E) env cs →
      ¬CondVal (Interp.complex.withExt E) (PowerExt.complexWith E) env c → ∀ t : ℂ,
      (∀ᶠ v in 𝓝 t, Dom (Interp.complex.withExt E) (PowerExt.complexWith E)
        (Function.update env "x" v) F) → ∀ v : ℂ, ∀ e ∈ es,
        Dom (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" v) e ∧
        val (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" v) e ∈
          Complex.slitPlane) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" cs F es := by
  have L := Laws.complexWith E
  intro env hcs t hF
  by_cases hc : CondF (Interp.complex.withExt E) (PowerExt.complexWith E) env c
  · exact h env (List.forall_mem_cons.2 ⟨hc, hcs⟩) t hF
  · have h1 := h0 env (L.conds_of hcs) (fun h => hc ((L.cond env c).2 h)) t
      (hF.mono fun v hv => (L.read _ _).2.1 hv)
    exact (hF.eventually_nhds.mono fun s hs => hs.mono fun v hv =>
      (definedF_cutAway_complex F es).2 ⟨hv, fun e he => ⟨(L.read _ _).2.2 (h1 v e he).1, by
        rw [(L.read _ _).1]; exact (h1 v e he).2⟩⟩).frequently

/-- Over ℝ a power of `z` has a value where the same power of a positive multiple has one. -/
theorem defined_of_eq_mul {E : Ext ℝ} {u z k p : ℝ} (h : (PowerExt.realWith E).powDefined u p)
    (hk : 0 < k) (e : u = k * z) : (PowerExt.realWith E).powDefined z p := by
  rcases h with h | ⟨h0, h⟩
  · exact .inl (pos_of_mul_pos_right (e ▸ h) hk.le)
  · exact .inr ⟨fun hz => h0 (by rw [e, hz, mul_zero]), h⟩

/-- The same for `u = k / z`. -/
theorem defined_of_mul_eq {E : Ext ℝ} {u z k p : ℝ} (h : (PowerExt.realWith E).powDefined u p)
    (hk : 0 < k) (e : u * z = k) : (PowerExt.realWith E).powDefined z p := by
  rcases h with h | ⟨h0, h⟩
  · exact .inl (pos_of_mul_pos_right (e ▸ hk) h.le)
  · exact .inr ⟨fun hz => hk.ne (by rw [← e, hz, mul_zero]), h⟩

/-- Over ℝ a power of `u v` has a value where the powers of `u` and `v` have one. -/
theorem defined_of_eq_product {E : Ext ℝ} {u v z p : ℝ}
    (h1 : (PowerExt.realWith E).powDefined u p) (h2 : (PowerExt.realWith E).powDefined v p)
    (e : z = u * v) : (PowerExt.realWith E).powDefined z p := by
  subst e
  rcases h1 with h1 | ⟨h1, h⟩ <;> rcases h2 with h2 | ⟨h2, h'⟩
  · exact .inl (mul_pos h1 h2)
  · exact .inr ⟨mul_ne_zero h1.ne' h2, h'⟩
  · exact .inr ⟨mul_ne_zero h1 h2.ne', h⟩
  · exact .inr ⟨mul_ne_zero h1 h2, h⟩

end OSR.Toolkit
