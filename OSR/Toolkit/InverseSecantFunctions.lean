module

public import OSR.HeadSemantics
public import OSR.Toolkit.BranchCuts
public import OSR.Toolkit.InverseSecantSubstitution
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.OffCutThin
public import OSR.Toolkit.ReciprocalQuadratic
public import OSR.Toolkit.ReciprocalRoots
public import OSR.Toolkit.ReductionDerivative

@[expose] public section
noncomputable section

/-! # The inverse secant and cosecant of a function

`arccos (1/u)` and `arcsin (1/u)` for a differentiable `u` that is not constant on an interval.  Over ℝ
the points with `u² = 1` are left out: there the function need not have a derivative.  Over ℂ the points
with `u²` on the negative real axis are left out, where `√(u²)` has no value.  Neither set contains an
open set. -/

open Filter Topology
namespace OSR.Toolkit
open OSR.FractionalPower OSR.Calculus

/-- The inner function `u(x)`. -/
abbrev innerU : Expr := .fn "u" (.args [.var "x"])

/-- `f (1 / u(x))`. -/
abbrev inverseU (f : Op1) : Expr := .app1 f (.pow innerU (.int (-1)))

/-- `v(x) f (1 / u(x))`. -/
abbrev inverseUV (f : Op1) : Expr := .app2 .mul (.fn "v" (.args [.var "x"])) (inverseU f)

/-- `u` is differentiable and nowhere locally constant where `g` has a value. -/
abbrev innerConds (g : Expr) : List Cond :=
  onFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol] [(innerU, g)]

/-- `u² - 1`. -/
abbrev squareSubOne : Expr := .app2 .add (.pow innerU (.int 2)) (.int (-1))

/-- `u²`. -/
abbrev squareU : Expr := .pow innerU (.int 2)

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The conditions of a statement from their simplified form. -/
theorem Laws.of_conds (L : Laws I P) {env : String → 𝕜} :
    ∀ {cs : List Cond}, Conds I P env cs → ∀ c ∈ cs, CondF I P env c
  | c :: _, h, d, hd => (List.mem_cons.1 hd).elim (fun e => e ▸ (L.cond env c).2 h.1) (L.of_conds h.2 d)

theorem inverseU_defined (L : Laws I P) {f : Op1} (ho : f = .arccos ∨ f = .arcsin) {env : String → 𝕜} {v : 𝕜}
    (h : DefinedF I P (Function.update env "x" v) (inverseU f)) :
    I.ext.fnDefined "u" [v] ∧ I.ext.fn "u" [v] ≠ 0 ∧ I.fnDefined f (I.ext.fn "u" [v])⁻¹ := by
  have h2 := L.pow.ne_zero (I.ext.fn "u" [v]) (-1)
  rcases ho with rfl | rfl <;>
  · simp [DefinedF, DefinedArgsF, evalF, evalArgsF, L.pow.pow_neg_one] at h
    tauto

/-- `g` has a value where `F` has one, for the two forms of `g` in `innerConds`. -/
theorem inverseU_read (L : Laws I P) {f : Op1} {F : Expr} (ho : f = .arccos ∨ f = .arcsin) (hF : Within (inverseU f) F = true)
    (env : String → 𝕜) (v : 𝕜) (h : DefinedF I P (Function.update env "x" v) F) :
    Defined I (Function.update env "x" v) (inverseU f) := by
  have := inverseU_defined L ho ((definedF_within F hF).1 h)
  have h3 : I.toInt? (-1) = some (-1) := by
    simp [I.toInt?_eq]
  rcases ho with rfl | rfl <;>
    simp [Defined, DefinedArgs, eval, evalArgs, h3, this]

theorem inverseUV_read (L : Laws I P) {f : Op1} {F : Expr} (ho : f = .arccos ∨ f = .arcsin) (hF : Within (inverseU f) F = true)
    (hv : Within (.fn "v" (.args [.var "x"])) F = true)
    (env : String → 𝕜) (v : 𝕜) (h : DefinedF I P (Function.update env "x" v) F) :
    Defined I (Function.update env "x" v) (inverseUV f) := by
  have h1 := inverseU_read L ho hF env v h
  have h2 := (definedF_within F hv).1 h
  simp [DefinedF, DefinedArgsF, evalArgsF, evalF] at h2
  simp only [Defined, DefinedArgs, evalArgs, eval]
  simp
  exact ⟨h2, h1⟩

/-- What the conditions say near a point where `u` and `g` have values. -/
theorem innerConds_facts (dd : ReadsDifferentiable I) (dn : ReadsNonconstant I) {g : Expr}
    {env : String → 𝕜} (hc : ∀ c ∈ innerConds g, CondF I P env c) {t : 𝕜}
    (h1 : ∀ᶠ v in 𝓝 t, I.ext.fnDefined "u" [v])
    (h2 : ∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) g) :
    (∀ᶠ v in 𝓝 t, DifferentiableAt 𝕜 (fun w => I.ext.fn "u" [w]) v) ∧
      ¬∀ᶠ v in 𝓝 t, I.ext.fn "u" [v] = I.ext.fn "u" [t] := by
  simp [innerConds, onFunctions, CondF, evalArgsF, evalFns, eval, evalArgs,
    Defined, DefinedArgs, DefinedSomewhere, dd _, dn _] at hc
  obtain ⟨⟨-, -, d⟩, -, -, n⟩ := hc
  constructor
  · filter_upwards [eventually_eventually_nhds.2 h1, eventually_eventually_nhds.2 h2] with v h1 h2
    exact d v h1 h2
  · exact Filter.not_eventually.2 (n t h1 h2)

theorem _root_.OSR.FractionalPower.InvCalc.arccos_inverse_at (ic : InvCalc I) {u : 𝕜 → 𝕜} {u' t : 𝕜}
    (hu : HasDerivAt u u' t) (h0 : u t ≠ 0) (hf : I.fnDefined .arccos (u t)⁻¹) (z0 : 1 - (u t)⁻¹ ^ 2 ≠ 0) :
    ArcInv I .arccos 1 u u' (I.root (1 - (u t)⁻¹ ^ 2) 2) t := by
  have h1 := (ic.arccos_iff _).1 hf
  refine ⟨ic.root_ne (ic.arcsin_root _ h1) z0, ((ic.arccos _ h1 z0).comp t (hu.fun_inv h0)).congr_deriv ?_⟩
  rw [mul_inv]
  field_simp

theorem _root_.OSR.FractionalPower.InvCalc.arcsin_inverse_at (ic : InvCalc I) {u : 𝕜 → 𝕜} {u' t : 𝕜}
    (hu : HasDerivAt u u' t) (h0 : u t ≠ 0) (hf : I.fnDefined .arcsin (u t)⁻¹) (z0 : 1 - (u t)⁻¹ ^ 2 ≠ 0) :
    ArcInv I .arcsin (-1) u u' (I.root (1 - (u t)⁻¹ ^ 2) 2) t := by
  refine ⟨ic.root_ne (ic.arcsin_root _ hf) z0, ((ic.arcsin _ hf z0).comp t (hu.fun_inv h0)).congr_deriv ?_⟩
  rw [mul_inv]
  field_simp

/-- `u / √(u²)` is locally constant. -/
theorem Laws.ratio_root_sq [CharZero 𝕜] (L : Laws I P) {u : 𝕜 → 𝕜} {u' t : 𝕜} (hu : HasDerivAt u u' t)
    (h : RootOK I (u t ^ 2)) : HasDerivAt (fun v => u v * (I.root (u v ^ 2) 2)⁻¹) 0 t := by
  have h0 : u t ≠ 0 := fun e => h.2 (by rw [e]; ring)
  have s1 : SlopeAt u (u' * (u t)⁻¹) t := ⟨h0, hu.congr_deriv (by field_simp)⟩
  have s2 : SlopeAt (fun v => u v ^ 2) (2 * (u' * (u t)⁻¹)) t :=
    ⟨h.2, (hu.fun_pow 2).congr_deriv (by simp; field_simp)⟩
  exact (s1.mul (s2.root L h.1).inv).deriv_zero (by field_simp; ring)
end

/-- Over ℝ, for `f = arccos` or `arcsin`, the points with `u² = 1` contain no interval. -/
theorem cutThin_inverseU_real {E : Ext ℝ} {f : Op1} {F g : Expr} {cs : List Cond} (ho : f = .arccos ∨ f = .arcsin) (hF : Within (inverseU f) F = true)
    (dd : ReadsDifferentiable (Interp.real.withExt E)) (dn : ReadsNonconstant (Interp.real.withExt E))
    (hf : ∀ y, (Interp.real.withExt E).fnDefined f y → -1 ≤ y ∧ y ≤ 1)
    (hg : ∀ env v, DefinedF (Interp.real.withExt E) (PowerExt.realWith E) (Function.update env "x" v) F →
      Defined (Interp.real.withExt E) (Function.update env "x" v) g)
    (hs : ∀ c ∈ innerConds g, c ∈ cs) :
    CutThin (Interp.real.withExt E) (PowerExt.realWith E) "x" cs F [squareSubOne] := by
  intro env hc t ht
  have L := Laws.realWith E
  have h1 := ht.mono fun v hv => inverseU_defined L ho ((definedF_within F hF).1 hv)
  obtain ⟨D, N⟩ := innerConds_facts dd dn (fun c h => hc c (hs c h)) (h1.mono fun _ h => h.1)
    (ht.mono fun v hv => hg env v hv)
  have D' : ∀ᶠ v in 𝓝 t, ContinuousAt (fun w => ((Interp.real.withExt E).ext.fn "u" [w])⁻¹) v :=
    (D.and h1).mono fun v hv => (hv.1.continuousAt).inv₀ hv.2.2.1
  have N' : ¬∀ᶠ v in 𝓝 t, ((Interp.real.withExt E).ext.fn "u" [v])⁻¹ = ((Interp.real.withExt E).ext.fn "u" [t])⁻¹ :=
    fun h => N (h.mono fun v hv => inv_injective hv)
  refine ((frequently_mem_Ioo (a := -1) (b := 1) (by norm_num) D' (h1.mono fun v hv => hf _ hv.2.2) N').and_eventually
    (eventually_eventually_nhds.2 (ht.and h1))).mono fun s hs => (hs.1.and hs.2).mono fun v hv =>
      (definedF_cutAway_real _ _).2 ⟨hv.2.1, fun e he => ?_⟩
  obtain rfl := List.mem_singleton.1 he
  obtain ⟨⟨h4, h5⟩, -, h6, h7, -⟩ := hv
  refine ⟨by simpa [DefinedF, DefinedArgsF, evalF, evalArgsF] using h6, ?_⟩
  have h8 : 0 < (Interp.real.withExt E).ext.fn "u" [v] ^ 2 - 1 := by
    generalize (Interp.real.withExt E).ext.fn "u" [v] = y at *
    have h9 : 0 < 1 - y⁻¹ ^ 2 := by nlinarith
    have h10 : 0 < y ^ 2 := by positivity
    have h11 : y ^ 2 - 1 = (1 - y⁻¹ ^ 2) * y ^ 2 := by field_simp
    rw [h11]
    exact mul_pos h9 h10
  refine h8.trans_eq ?_
  simp [evalF, evalArgsF, L.pow.pow_two, sub_eq_add_neg]

/-- Over ℂ the points with `u²` on the negative real axis contain no open set. -/
theorem cutThin_inverseU_complex {E : Ext ℂ} {f : Op1} {F g : Expr} {cs : List Cond}
    (ho : f = .arccos ∨ f = .arcsin) (hF : Within (inverseU f) F = true)
    (dd : ReadsDifferentiable (Interp.complex.withExt E)) (dn : ReadsNonconstant (Interp.complex.withExt E))
    (hg : ∀ env v, DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" v) F →
      Defined (Interp.complex.withExt E) (Function.update env "x" v) g)
    (hs : ∀ c ∈ innerConds g, c ∈ cs) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" cs F [squareU] := by
  refine cutThin_of_varies fun env hc t ht e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have L := Laws.complexWith E
  have h1 := ht.mono fun v hv => inverseU_defined L ho ((definedF_within F hF).1 hv)
  obtain ⟨D, N⟩ := innerConds_facts dd dn (fun c h => hc c (hs c h)) (h1.mono fun _ h => h.1)
    (ht.mono fun v hv => hg env v hv)
  refine ⟨h1.mono fun v hv => by simpa [DefinedF, DefinedArgsF, evalF, evalArgsF] using hv.1, ?_⟩
  obtain ⟨u', h⟩ := Varies.of_nonconstant D N
  refine ⟨fun v => 2 * (Interp.complex.withExt E).ext.fn "u" [v] * u' v, ?_⟩
  filter_upwards [h, h1.filter_mono nhdsWithin_le_nhds] with v hv h0
  refine ⟨((hv.1.fun_pow 2).congr_deriv (by norm_num)).congr_of_eventuallyEq (.of_forall fun w => ?_),
    mul_ne_zero (mul_ne_zero two_ne_zero h0.2.1) hv.2⟩
  simp [evalF, evalArgsF, L.pow.pow_two]

/-- What the cut gives over ℝ. -/
theorem inverseU_offCut_real {E : Ext ℝ} {env : String → ℝ} {F : Expr}
    (h : DefinedF (Interp.real.withExt E) (PowerExt.realWith E) env (cutAway F [squareSubOne])) :
    DefinedF (Interp.real.withExt E) (PowerExt.realWith E) env F ∧
      (E.fn "u" [env "x"] ≠ 0 → RootOK (Interp.real.withExt E) (E.fn "u" [env "x"] ^ 2) ∧
        1 - (E.fn "u" [env "x"])⁻¹ ^ 2 ≠ 0) := by
  refine ((definedF_cutAway_real _ _).1 h).imp id fun h h0 => ⟨rootOK_real.2 (by positivity), ?_⟩
  have h1 := (h _ (List.mem_singleton_self _)).2
  simp [evalF, evalArgsF, (Laws.realWith E).pow.pow_two] at h1
  change 1 < |E.fn "u" [env "x"]| at h1
  generalize E.fn "u" [env "x"] = y at *
  intro h2
  have h3 : y ^ 2 = 1 := by field_simp at h2; linear_combination h2
  linarith [(one_lt_sq_iff_one_lt_abs y).2 h1]

/-- What the cut gives over ℂ. -/
theorem inverseU_offCut_complex {E : Ext ℂ} {f : Op1} {env : String → ℂ} {F : Expr}
    (ho : f = .arccos ∨ f = .arcsin) (hF : Within (inverseU f) F = true)
    (hf : ∀ y, (Interp.complex.withExt E).fnDefined f y → 1 - y ^ 2 ∈ Complex.slitPlane)
    (h : DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E) env (cutAway F [squareU])) :
    DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E) env F ∧
      (E.fn "u" [env "x"] ≠ 0 → RootOK (Interp.complex.withExt E) (E.fn "u" [env "x"] ^ 2) ∧
        1 - (E.fn "u" [env "x"])⁻¹ ^ 2 ≠ 0) := by
  obtain ⟨h1, h2⟩ := (definedF_cutAway_complex _ _).1 h
  refine ⟨h1, fun _ => ⟨rootOK_complex.2 ?_, ?_⟩⟩
  · change (Interp.complex.withExt E).ext.fn "u" [env "x"] ^ 2 ∈ Complex.slitPlane
    simpa [evalF, evalArgsF, (Laws.complexWith E).pow.pow_two] using (h2 _ (List.mem_singleton_self _)).2
  · have h3 := (definedF_within F hF).1 h1
    rw [← Function.update_eq_self "x" env] at h3
    exact Complex.slitPlane_ne_zero (hf _ (inverseU_defined (Laws.complexWith E) ho h3).2.2)

end OSR.Toolkit
