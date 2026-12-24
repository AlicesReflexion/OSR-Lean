module

public import OSR.Toolkit.ExponentialInverseHyperbolic
public import OSR.Toolkit.InverseSecantFunctions

@[expose] public section
noncomputable section

/-! # The inverse hyperbolic secant and cosecant of a function

`arccosh (1/u)` and `arcsinh (1/u)` for a differentiable `u`. Over ℝ the points with `u = 1` are left out for the first one:
there it need not have a derivative. Over ℂ the points with `-u²` on the negative real axis are left out for the second one,
where `√(-u²)` in RUBI's results has no value. Neither set contains an open set where `u` is constant on no interval. -/

open Filter Topology
namespace OSR.Toolkit
open OSR.FractionalPower OSR.Calculus

/-- `1 - u²`. -/
abbrev oneSubSquare : Expr := .app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow innerU (.int 2)))

/-- `-u²`. -/
abbrev negSquareU : Expr := .app2 .mul (.int (-1)) (.pow innerU (.int 2))

/-- `u` is differentiable where `g` has a value. -/
abbrev diffConds (g : Expr) : List Cond := onFunctions [⟨"osr1", "differentiable"⟩] [(innerU, g)]

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem inverseHU_defined (L : Laws I P) {f : Op1} (ho : f = .arccosh ∨ f = .arcsinh) {env : String → 𝕜} {v : 𝕜}
    (h : DefinedF I P (Function.update env "x" v) (inverseU f)) :
    I.ext.fnDefined "u" [v] ∧ I.ext.fn "u" [v] ≠ 0 ∧ I.fnDefined f (I.ext.fn "u" [v])⁻¹ := by
  have h2 := L.pow.ne_zero (I.ext.fn "u" [v]) (-1)
  rcases ho with rfl | rfl <;>
  · simp [DefinedF, DefinedArgsF, evalF, evalArgsF, L.pow.pow_neg_one] at h
    tauto

theorem inverseHU_read (L : Laws I P) {f : Op1} {F : Expr} (ho : f = .arccosh ∨ f = .arcsinh) (hF : Within (inverseU f) F = true)
    (env : String → 𝕜) (v : 𝕜) (h : DefinedF I P (Function.update env "x" v) F) :
    Defined I (Function.update env "x" v) (inverseU f) := by
  have := inverseHU_defined L ho ((definedF_within F hF).1 h)
  have h3 : I.toInt? (-1) = some (-1) := by
    simp [I.toInt?_eq]
  rcases ho with rfl | rfl <;>
    simp [Defined, DefinedArgs, eval, evalArgs, h3, this]

theorem inverseHUV_read (L : Laws I P) {f : Op1} {F : Expr} (ho : f = .arccosh ∨ f = .arcsinh) (hF : Within (inverseU f) F = true)
    (hv : Within (.fn "v" (.args [.var "x"])) F = true)
    (env : String → 𝕜) (v : 𝕜) (h : DefinedF I P (Function.update env "x" v) F) :
    Defined I (Function.update env "x" v) (inverseUV f) := by
  have h1 := inverseHU_read L ho hF env v h
  have h2 := (definedF_within F hv).1 h
  simp [DefinedF, DefinedArgsF, evalArgsF, evalF] at h2
  simp only [Defined, DefinedArgs, evalArgs, eval]
  simp
  exact ⟨h2, h1⟩

/-- What the condition says near a point where `u` and `g` have values. -/
theorem diffConds_facts (dd : ReadsDifferentiable I) {g : Expr}
    {env : String → 𝕜} (hc : ∀ c ∈ diffConds g, CondF I P env c) {t : 𝕜}
    (h1 : ∀ᶠ v in 𝓝 t, I.ext.fnDefined "u" [v])
    (h2 : ∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) g) :
    ∀ᶠ v in 𝓝 t, DifferentiableAt 𝕜 (fun w => I.ext.fn "u" [w]) v := by
  simp [diffConds, onFunctions, CondF, evalArgsF, evalFns, eval, evalArgs,
    Defined, DefinedArgs, DefinedSomewhere, dd _] at hc
  obtain ⟨-, -, d⟩ := hc
  filter_upwards [eventually_eventually_nhds.2 h1, eventually_eventually_nhds.2 h2] with v h1 h2
  exact d v h1 h2

/-- The derivative of `arccosh (1/u)`. -/
theorem _root_.OSR.FractionalPower.CoshCalc.arcsech_at (hc : CoshCalc I) (R : ReciprocalRoots I) (S : RootConjugate I)
    {u : 𝕜 → 𝕜} {u' t : 𝕜} (hu : HasDerivAt u u' t) (u0 : u t ≠ 0) (hf : I.fnDefined .arccosh (u t)⁻¹) (z0 : -1 + (u t)⁻¹ ≠ 0) :
    SechAt I (u t) ∧ HasDerivAt (fun v => I.fn .arccosh (u v)⁻¹)
      (-(u' * (u t * (I.root (1 + -u t) 2 * I.root (1 + u t) 2))⁻¹)) t := by
  have h := hc.sechAt R S u0 hf z0
  refine ⟨h, ((hc.arccosh _ hf z0).comp t (hu.fun_inv u0)).congr_deriv ?_⟩
  have p0 := h.prod_ne
  rw [h.prod] at p0 ⊢
  have s0 := left_ne_zero_of_mul (right_ne_zero_of_mul p0)
  have r0 := right_ne_zero_of_mul (right_ne_zero_of_mul p0)
  generalize I.root (-1 + (u t)⁻¹) 2 = s at *
  generalize I.root (1 + (u t)⁻¹) 2 = r at *
  field_simp

/-- `u / √(-u²)` is locally constant. -/
theorem Laws.ratio_root_neg_sq [CharZero 𝕜] (L : Laws I P) {u : 𝕜 → 𝕜} {u' t : 𝕜} (hu : HasDerivAt u u' t)
    (h : RootOK I (-1 * u t ^ 2)) : HasDerivAt (fun v => u v * (I.root (-1 * u v ^ 2) 2)⁻¹) 0 t := by
  have h0 : u t ≠ 0 := fun e => h.2 (by rw [e]; ring)
  have s1 : SlopeAt u (u' * (u t)⁻¹) t := ⟨h0, hu.congr_deriv (by field_simp)⟩
  have s2 : SlopeAt (fun v => -1 * u v ^ 2) (2 * (u' * (u t)⁻¹)) t :=
    ⟨h.2, ((hu.fun_pow 2).const_mul (-1)).congr_deriv (by simp; field_simp)⟩
  exact (s1.mul (s2.root L h.1).inv).deriv_zero (by field_simp; ring)
end

theorem neg_one_add_ne_complex (E : Ext ℂ) (u : ℂ) (h : (Interp.complex.withExt E).fnDefined .arccosh u) : -1 + u ≠ 0 := by
  have h' : u - 1 ∈ Complex.slitPlane := h
  rw [neg_add_eq_sub]
  exact Complex.slitPlane_ne_zero h'

/-- Over ℝ the points with `u = 1` contain no interval. -/
theorem cutThin_arcsech_real {E : Ext ℝ} {F g : Expr} {cs : List Cond} (hF : Within (inverseU .arccosh) F = true)
    (dd : ReadsDifferentiable (Interp.real.withExt E)) (dn : ReadsNonconstant (Interp.real.withExt E))
    (hg : ∀ env v, DefinedF (Interp.real.withExt E) (PowerExt.realWith E) (Function.update env "x" v) F →
      Defined (Interp.real.withExt E) (Function.update env "x" v) g)
    (hs : ∀ c ∈ innerConds g, c ∈ cs) :
    CutThin (Interp.real.withExt E) (PowerExt.realWith E) "x" cs F [oneSubSquare] := by
  intro env hc t ht
  have L := Laws.realWith E
  have h1 := ht.mono fun v hv => inverseHU_defined L (.inl rfl) ((definedF_within F hF).1 hv)
  obtain ⟨D, N⟩ := innerConds_facts dd dn (fun c h => hc c (hs c h)) (h1.mono fun _ h => h.1)
    (ht.mono fun v hv => hg env v hv)
  have h2 : ∀ᶠ v in 𝓝 t, 0 ≤ (Interp.real.withExt E).ext.fn "u" [v] ∧ (Interp.real.withExt E).ext.fn "u" [v] ≤ 1 := by
    refine h1.mono fun v hv => ?_
    have h3 : 1 ≤ ((Interp.real.withExt E).ext.fn "u" [v])⁻¹ := hv.2.2
    have h4 := inv_pos.1 (one_pos.trans_le h3)
    exact ⟨h4.le, (one_le_inv₀ h4).1 h3⟩
  refine ((frequently_mem_Ioo (a := 0) (b := 1) one_pos (D.mono fun v hv => hv.continuousAt) h2 N).and_eventually
    (eventually_eventually_nhds.2 (ht.and h1))).mono fun s hs => (hs.1.and hs.2).mono fun v hv =>
      (definedF_cutAway_real _ _).2 ⟨hv.2.1, fun e he => ?_⟩
  obtain rfl := List.mem_singleton.1 he
  obtain ⟨⟨h4, h5⟩, -, h6, -⟩ := hv
  refine ⟨by simpa [DefinedF, DefinedArgsF, evalF, evalArgsF] using h6, ?_⟩
  have h8 : 0 < 1 + -(Interp.real.withExt E).ext.fn "u" [v] ^ 2 := by nlinarith
  refine h8.trans_eq ?_
  simp [evalF, evalArgsF, L.pow.pow_two]

/-- What the cut gives over ℝ. -/
theorem arcsech_offCut_real {E : Ext ℝ} {env : String → ℝ} {F : Expr}
    (h : DefinedF (Interp.real.withExt E) (PowerExt.realWith E) env (cutAway F [oneSubSquare])) :
    DefinedF (Interp.real.withExt E) (PowerExt.realWith E) env F ∧ -1 + (E.fn "u" [env "x"])⁻¹ ≠ 0 := by
  refine ((definedF_cutAway_real _ _).1 h).imp id fun h h2 => ?_
  have h1 := (h _ (List.mem_singleton_self _)).2
  simp only [evalF, evalArgsF, (Laws.realWith E).pow.pow_two] at h1
  change 0 < ((1 : ℤ) : ℝ) + ((-1 : ℤ) : ℝ) * E.fn "u" [env "x"] ^ 2 at h1
  rw [inv_eq_one.1 (by linear_combination h2 : (E.fn "u" [env "x"])⁻¹ = 1)] at h1
  norm_num at h1

/-- Over ℂ the points with `-u²` on the negative real axis contain no open set. -/
theorem cutThin_arccsch_complex {E : Ext ℂ} {F g : Expr} {cs : List Cond} (hF : Within (inverseU .arcsinh) F = true)
    (dd : ReadsDifferentiable (Interp.complex.withExt E)) (dn : ReadsNonconstant (Interp.complex.withExt E))
    (hg : ∀ env v, DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" v) F →
      Defined (Interp.complex.withExt E) (Function.update env "x" v) g)
    (hs : ∀ c ∈ innerConds g, c ∈ cs) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" cs F [negSquareU] := by
  refine cutThin_of_varies fun env hc t ht e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have L := Laws.complexWith E
  have h1 := ht.mono fun v hv => inverseHU_defined L (.inr rfl) ((definedF_within F hF).1 hv)
  obtain ⟨D, N⟩ := innerConds_facts dd dn (fun c h => hc c (hs c h)) (h1.mono fun _ h => h.1)
    (ht.mono fun v hv => hg env v hv)
  refine ⟨h1.mono fun v hv => by simpa [DefinedF, DefinedArgsF, evalF, evalArgsF] using hv.1, ?_⟩
  obtain ⟨u', h⟩ := Varies.of_nonconstant D N
  refine ⟨fun v => -1 * (2 * (Interp.complex.withExt E).ext.fn "u" [v] * u' v), ?_⟩
  filter_upwards [h, h1.filter_mono nhdsWithin_le_nhds] with v hv h0
  refine ⟨(((hv.1.fun_pow 2).const_mul (-1)).congr_deriv (by norm_num)).congr_of_eventuallyEq (.of_forall fun w => ?_),
    mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero two_ne_zero h0.2.1) hv.2)⟩
  simp [evalF, evalArgsF, L.pow.pow_two]

/-- What the cut gives over ℂ. -/
theorem arccsch_offCut_complex {E : Ext ℂ} {env : String → ℂ} {F : Expr}
    (h : DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E) env (cutAway F [negSquareU])) :
    DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E) env F ∧
      RootOK (Interp.complex.withExt E) (-1 * E.fn "u" [env "x"] ^ 2) := by
  refine ((definedF_cutAway_complex _ _).1 h).imp id fun h2 => rootOK_complex.2 ?_
  change -1 * (Interp.complex.withExt E).ext.fn "u" [env "x"] ^ 2 ∈ Complex.slitPlane
  simpa [evalF, evalArgsF, (Laws.complexWith E).pow.pow_two] using (h2 _ (List.mem_singleton_self _)).2

end OSR.Toolkit
