module

public import OSR.Toolkit.BranchCutResult
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.ConstantFactor
public import OSR.Toolkit.CosecantReduction
public import OSR.Toolkit.FactorReduction
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! A rule for `0 D + F` gives one for `F`: the term `D` carries what a cut leaves out. -/

namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- What `AntiderivRecHoldsF` says at one point. -/
theorem AntiderivRecHoldsF.of_added {E : Ext ℂ} {x : String} {cs : List Cond} {F G D : Expr}
    {ints : List (String × Expr)}
    (h : AntiderivRecHoldsF (offLog E) (offLogPower E) x cs
      (.app2 .add (.app2 .mul (.int 0) D) F) G ints)
    {env : String → ℂ} (hc : ∀ c ∈ cs, CondF (offLog E) (offLogPower E) env c) {t : ℂ}
    (hF : ∀ᶠ v in 𝓝 t, DefinedF (offLog E) (offLogPower E) (Function.update env x v) F)
    (hD : ∀ᶠ v in 𝓝 t, DefinedF (offLog E) (offLogPower E) (Function.update env x v) D) :
    (∀ i ∈ ints, ∀ᶠ v in 𝓝 t,
        DefinedF (offLog E) (offLogPower E) (Function.update env x v) i.2) ∧
      ∀ Φ : String → ℂ → ℂ,
        (∀ i ∈ ints, HasDerivAt (Φ i.1)
          (evalF (offLog E) (offLogPower E) (Function.update env x t) i.2) t) →
          (∀ᶠ v in 𝓝 t, DefinedF (offLog E) (offLogPower E)
            (recEnv env (ints.map (·.1)) Φ x v) G) ∧
            HasDerivAt (fun v => evalF (offLog E) (offLogPower E)
              (recEnv env (ints.map (·.1)) Φ x v) G)
              (evalF (offLog E) (offLogPower E) (Function.update env x t) F) t := by
  have h1 := h env hc t ((hF.and hD).mono fun v hv => ⟨⟨trivial, hv.2⟩, hv.1⟩)
  have h2 : evalF (offLog E) (offLogPower E) (Function.update env x t)
      (.app2 .add (.app2 .mul (.int 0) D) F) =
      evalF (offLog E) (offLogPower E) (Function.update env x t) F := by
    rw [eval_add, eval_mul, eval_int, Int.cast_zero, zero_mul, zero_add]
  rwa [h2] at h1

theorem varies_of_hasDerivAt {f f' : ℂ → ℂ} {t : ℂ} (h : ∀ v, HasDerivAt f (f' v) v)
    (h0 : ∀ᶠ v in 𝓝[≠] t, f' v ≠ 0) : Varies t f :=
  ⟨f', h0.mono fun v hv => ⟨h v, hv⟩⟩

theorem varies_one_add_mul_sq_mul_inv {a b t : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Varies t fun v => 1 + b * v ^ 2 * a⁻¹ := by
  refine varies_of_hasDerivAt (f' := fun v => b * (2 * v) * a⁻¹) (fun v => ?_) ?_
  · refine (((hasDerivAt_pow 2 v).const_mul b).mul_const a⁻¹ |>.const_add 1).congr_deriv ?_
    push_cast
    ring
  · refine (eventually_ne_zero_linear 0 (b := (1 : ℂ)) one_ne_zero t).mono fun v hv => ?_
    simp only [zero_add, one_mul] at hv
    exact mul_ne_zero (mul_ne_zero hb (mul_ne_zero two_ne_zero hv)) (inv_ne_zero ha)

theorem varies_mul_cos {a e f t : ℂ} (ha : a ≠ 0) (hf : f ≠ 0) :
    Varies t fun v => a * Complex.cos (e + f * v) := by
  refine varies_of_hasDerivAt (f' := fun v => a * (-Complex.sin (e + f * v) * f)) (fun v => ?_)
    ((FunCalc.complex.sin_isolated e hf t).mono fun v hv =>
      mul_ne_zero ha (mul_ne_zero (neg_ne_zero.2 hv) hf))
  exact ((Complex.hasDerivAt_cos _).comp v (hasDerivAt_phase e f v)).const_mul a

theorem varies_mul_sin {a e f t : ℂ} (ha : a ≠ 0) (hf : f ≠ 0) :
    Varies t fun v => a * Complex.sin (e + f * v) := by
  refine varies_of_hasDerivAt (f' := fun v => a * (Complex.cos (e + f * v) * f)) (fun v => ?_)
    ((FunCalc.complex.cos_isolated e hf t).mono fun v hv =>
      mul_ne_zero ha (mul_ne_zero hv hf))
  exact ((Complex.hasDerivAt_sin _).comp v (hasDerivAt_phase e f v)).const_mul a

theorem varies_sin_quadratic {a b c t : ℂ} (hc : c ≠ 0) :
    Varies t fun v => Complex.sin (a + b * v + c * v ^ 2) := by
  have d : ∀ v, HasDerivAt (fun v => a + b * v + c * v ^ 2) (b + 2 * c * v) v := fun v => by
    refine ((hasDerivAt_phase a b v).add ((hasDerivAt_pow 2 v).const_mul c)).congr_deriv ?_
    push_cast
    ring
  have h1 : ∀ᶠ v in 𝓝[≠] t, a + b * v + c * v ^ 2 ≠ a + b * t + c * t ^ 2 := by
    filter_upwards [eventually_ne_zero_linear (b + c * t) hc t, self_mem_nhdsWithin] with v hv h2 h
    exact mul_ne_zero (sub_ne_zero.2 h2) hv (by linear_combination h)
  have h2 : ∀ᶠ w in 𝓝[≠] (a + b * t + c * t ^ 2), Complex.cos w ≠ 0 := by
    have h := FunCalc.complex.cos_isolated 0 (f := 1) one_ne_zero (a + b * t + c * t ^ 2)
    simp only [zero_add, one_mul] at h
    exact h
  have h3 : Tendsto (fun v => a + b * v + c * v ^ 2) (𝓝[≠] t) (𝓝[≠] (a + b * t + c * t ^ 2)) :=
    tendsto_nhdsWithin_iff.2 ⟨(d t).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, h1⟩
  refine varies_of_hasDerivAt (f' := fun v => Complex.cos (a + b * v + c * v ^ 2) * (b + 2 * c * v))
    (fun v => (Complex.hasDerivAt_sin _).comp v (d v)) ?_
  filter_upwards [h3.eventually h2, eventually_ne_zero_linear b (mul_ne_zero two_ne_zero hc) t]
    with v h4 h5 using mul_ne_zero h4 h5

/-- A rule for `0 D + F` is one for `F`, if `D` is defined wherever `F` is defined around the point. -/
theorem AntiderivRecHoldsF.of_added_near {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : Interp 𝕜} {P : PowerExt I} {x : String} {cs : List Cond} {F G D : Expr}
    {ints : List (String × Expr)}
    (h : AntiderivRecHoldsF I P x cs (.app2 .add (.app2 .mul (.int 0) D) F) G ints)
    (hD : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env x v) F) →
        DefinedF I P (Function.update env x t) D) :
    AntiderivRecHoldsF I P x cs F G ints := by
  intro env hc t hF
  have h1 := h env hc t (hF.eventually_nhds.mono fun v hv =>
    ⟨⟨trivial, hD env hc v hv⟩, hv.self_of_nhds⟩)
  have h2 : evalF I P (Function.update env x t) (.app2 .add (.app2 .mul (.int 0) D) F) =
      evalF I P (Function.update env x t) F := by
    rw [eval_add, eval_mul, eval_int, Int.cast_zero, zero_mul, zero_add]
  rwa [h2] at h1

/-- `c + d tan(e + f x)` is not zero where its square root is defined around the point. -/
theorem tangent_sum_ne_zero {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    [CompleteSpace 𝕜] {I : Interp 𝕜} (E : RootEdge I) (F : FunCalc I)
    (S : ∀ u, HasStrictDerivAt I.sin (I.cos u) u) (C : ∀ u, HasStrictDerivAt I.cos (-I.sin u) u)
    {c d e f t : 𝕜} (hf : f ≠ 0) (hcd : c ^ 2 + d ^ 2 ≠ 0) (hc : I.cos (e + f * t) ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, I.rootDefined (c + d * I.tan (e + f * v)) 2) :
    c + d * I.tan (e + f * t) ≠ 0 := by
  have hp : HasStrictDerivAt (fun v => e + f * v) f t := by
    simpa using ((hasStrictDerivAt_id t).const_mul f).const_add e
  have hd := ((((S _).comp t hp).mul ((hasStrictDerivAt_inv hc).comp t ((C _).comp t hp))).const_mul d).const_add c
  simp only [F.tan_eq] at h ⊢
  by_cases d0 : d = 0
  · rw [d0, zero_mul, add_zero]
    rintro rfl
    exact hcd (by rw [d0]; ring)
  have h1 := F.sq (e + f * t)
  have hd' : HasStrictDerivAt (fun v => c + d * (I.sin (e + f * v) * (I.cos (e + f * v))⁻¹))
      (d * f * ((I.cos (e + f * t))⁻¹) ^ 2) t := by
    refine hd.congr_deriv ?_
    simp only [Function.comp_apply]
    field_simp
    linear_combination h1
  exact E.ne_zero (g := fun v => c + d * (I.sin (e + f * v) * (I.cos (e + f * v))⁻¹)) hd' (fun _ => mul_ne_zero (mul_ne_zero d0 hf)
    (pow_ne_zero _ (inv_ne_zero hc))) h

end OSR.Toolkit
