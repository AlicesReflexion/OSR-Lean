module

public import OSR.HeadSemantics
public import OSR.Toolkit.InverseSecantFunctions
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # The inverse sine and cosine of a function over ℝ

`arcsin u` and `arccos u` for a differentiable `u` that is constant on no interval: the points with
`u² = 1`, where they need not have a derivative, contain no interval. -/

open Filter Topology
namespace OSR.Toolkit
open OSR.FractionalPower OSR.Calculus

/-- `v(x) f (u(x))`. -/
abbrev productUV (f : Op1) : Expr := .app2 .mul (.fn "v" (.args [.var "x"])) (.app1 f innerU)

/-- `1 - u²`. -/
abbrev oneSubSquare : Expr := .app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow innerU (.int 2)))

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem innerU_defined {f : Op1} (ho : f = .arcsin ∨ f = .arccos) {env : String → 𝕜} {v : 𝕜}
    (h : DefinedF I P (Function.update env "x" v) (.app1 f innerU)) :
    I.ext.fnDefined "u" [v] ∧ I.fnDefined f (I.ext.fn "u" [v]) := by
  rcases ho with rfl | rfl <;> simpa [DefinedF, DefinedArgsF, evalF, evalArgsF] using h

theorem productUV_read {f : Op1} {F : Expr} (ho : f = .arcsin ∨ f = .arccos) (hF : Within (.app1 f innerU) F = true)
    (hv : Within (.fn "v" (.args [.var "x"])) F = true)
    (env : String → 𝕜) (v : 𝕜) (h : DefinedF I P (Function.update env "x" v) F) :
    Defined I (Function.update env "x" v) (productUV f) := by
  have h1 := innerU_defined ho ((definedF_within F hF).1 h)
  have h2 := (definedF_within F hv).1 h
  simp [DefinedF, DefinedArgsF, evalArgsF, evalF] at h2
  rcases ho with rfl | rfl <;>
  · simp [Defined, DefinedArgs, evalArgs, eval]
    exact ⟨h2, h1⟩
end

theorem cutThin_innerU_real {E : Ext ℝ} {f : Op1} {F g : Expr} {cs : List Cond}
    (ho : f = .arcsin ∨ f = .arccos) (hF : Within (.app1 f innerU) F = true)
    (dd : ReadsDifferentiable (Interp.real.withExt E)) (dn : ReadsNonconstant (Interp.real.withExt E))
    (hf : ∀ y, (Interp.real.withExt E).fnDefined f y → -1 ≤ y ∧ y ≤ 1)
    (hg : ∀ env v, DefinedF (Interp.real.withExt E) (PowerExt.realWith E) (Function.update env "x" v) F →
      Defined (Interp.real.withExt E) (Function.update env "x" v) g)
    (hs : ∀ c ∈ innerConds g, c ∈ cs) :
    CutThin (Interp.real.withExt E) (PowerExt.realWith E) "x" cs F [oneSubSquare] := by
  intro env hc t ht
  have L := Laws.realWith E
  have h1 := ht.mono fun v hv => innerU_defined ho ((definedF_within F hF).1 hv)
  obtain ⟨D, N⟩ := innerConds_facts dd dn (fun c h => hc c (hs c h)) (h1.mono fun _ h => h.1)
    (ht.mono fun v hv => hg env v hv)
  refine ((frequently_mem_Ioo (a := -1) (b := 1) (by norm_num) (D.mono fun _ h => h.continuousAt)
    (h1.mono fun v hv => hf _ hv.2) N).and_eventually
    (eventually_eventually_nhds.2 (ht.and h1))).mono fun s hs => (hs.1.and hs.2).mono fun v hv =>
      (definedF_cutAway_real _ _).2 ⟨hv.2.1, fun e he => ?_⟩
  obtain rfl := List.mem_singleton.1 he
  obtain ⟨⟨h4, h5⟩, -, h6, -⟩ := hv
  refine ⟨by simpa [DefinedF, DefinedArgsF, evalF, evalArgsF] using h6, ?_⟩
  have h8 : 0 < 1 - (Interp.real.withExt E).ext.fn "u" [v] ^ 2 := by nlinarith
  refine h8.trans_eq ?_
  simp [evalF, evalArgsF, L.pow.pow_two, sub_eq_add_neg]

theorem arcsinU_offCut_real {E : Ext ℝ} {env : String → ℝ} {F : Expr}
    (h : DefinedF (Interp.real.withExt E) (PowerExt.realWith E) env (cutAway F [oneSubSquare])) :
    DefinedF (Interp.real.withExt E) (PowerExt.realWith E) env F ∧ 1 - E.fn "u" [env "x"] ^ 2 ≠ 0 := by
  refine ((definedF_cutAway_real _ _).1 h).imp id fun h => ?_
  have h1 := (h _ (List.mem_singleton_self _)).2
  simp [evalF, evalArgsF, (Laws.realWith E).pow.pow_two] at h1
  intro h2
  change |E.fn "u" [env "x"]| < 1 at h1
  have h3 := (sq_lt_one_iff_abs_lt_one (E.fn "u" [env "x"])).2 h1
  linarith

end OSR.Toolkit
