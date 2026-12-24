module

public import OSR.Toolkit.BranchCutConstants
public import OSR.Toolkit.FactorSlope
public import OSR.Toolkit.SubstitutionDomain
public import OSR.Toolkit.SubstitutionPowers

@[expose] public section

/-! # Substitution by `arccos(1/u(x))` and `arcsin(1/u(x))`

For `y = arccos(1/u)`: `sec y = u`, `tan y = u √(1 - 1/u²)`, and `y' = u' / (u² √(1 - 1/u²))`, so
`sec y tan y y' = u'`, for both signs of `u`. In the same way `csc y cot y y' = -u'` for `y = arcsin(1/u)`. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem _root_.OSR.FractionalPower.InvValues.complexWith (E : Ext ℂ) : InvValues (Interp.complex.withExt E) :=
  let V := InvValues.complex
  ⟨V.sin_arcsin, V.cos_arcsin, V.cos_arccos, V.sin_arccos, V.sinh_arcsinh, V.cosh_arcsinh, V.arctanh_ln⟩

/-- A rule `∫ F dx = φ(x) (∫ H dy)[y = g(x)]` with `y' ≠ 0` and `φ' = 0`. The proof may use that the integrand is
defined around the point. -/
theorem Laws.subst_openMap_near (L : Laws I P) (hM : OpenMaps 𝕜) {n : String} {cs : List Cond} {F G H g : Expr}
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∃ (y y' φ : 𝕜 → 𝕜),
      (∀ v, val I P (Function.update env "x" v) g = y v) ∧
      (∀ v z, val I P (Function.update (fun k => if k = n then z else env k) "x" v) G = φ v * z) ∧
      ∀ v, Dom I P (Function.update env "x" v) F → (∀ᶠ w in 𝓝 v, Dom I P (Function.update env "x" w) F) →
        HasDerivAt y (y' v) v ∧ y' v ≠ 0 ∧ HasDerivAt φ 0 v ∧ Dom I P (Function.update env "x" v) g ∧
        Dom I P (Function.update env "x" (y v)) H ∧
        val I P (Function.update env "x" v) F = φ v * (val I P (Function.update env "x" (y v)) H * y' v) ∧
        ∀ z, Dom I P (Function.update (fun k => if k = n then z else env k) "x" v) G) :
    AntiderivSubstHoldsF I P "x" cs F G [(n, H)] [(n, g)] := by
  intro env hc t hF'
  have hF : ∀ᶠ v in 𝓝 t, Dom I P (Function.update env "x" v) F := hF'.mono fun v hv => (L.read _ _).2.1 hv
  obtain ⟨y, y', φ, e, eG, h⟩ := h env (L.conds hc)
  have h1 := (hF.and hF.eventually_nhds).mono fun v hv => h v hv.1 hv.2
  have h0 := h1.self_of_nhds
  have hat : ∀ v, substAtF I P env [(n, g)] "x" n v = y v :=
    fun v => by simpa [substAtF] using (L.read _ g).1.trans (e v)
  have hen : ∀ (Φ : String → 𝕜 → 𝕜) v, substEnvF I P env [n] [(n, g)] Φ "x" v =
      Function.update (fun k => if k = n then Φ n (y v) else env k) "x" v := by
    intro Φ v
    unfold substEnvF
    congr 1
    funext k
    by_cases hk : k = n
    · subst hk
      simp [hat]
    · simp [hk]
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨h1.mono fun v hv => ?_, ?_⟩⟩
  · obtain rfl := List.mem_singleton.1 hi
    refine ⟨h1.mono fun v hv g₁ h₁ => ?_, ?_⟩
    · obtain rfl : g = g₁ := by simpa using h₁
      exact (L.read _ _).2.2 hv.2.2.2.1
    · simp only [hat]
      have hH : ∀ᶠ w in 𝓝 (y t), Dom I P (Function.update env "x" w) H :=
        hM y _ t (h1.mono fun v hv => hv.1.differentiableAt) h0.1 h0.2.1
          (mem_map.2 (h1.mono fun v hv => hv.2.2.2.2.1))
      exact hH.mono fun w hw => (L.read _ _).2.2 hw
  · simp only [List.map_cons, List.map_nil, hen]
    exact (L.read _ _).2.2 (hv.2.2.2.2.2.2 _)
  · have k1 := hΦ (n, H) (by simp)
    simp only [hat] at k1
    rw [(L.read _ H).1] at k1
    rw [(L.read _ F).1, h0.2.2.2.2.2.1]
    refine ((h0.2.2.1.fun_mul (k1.comp t h0.1)).congr_deriv (by ring)).congr_of_eventuallyEq (.of_forall fun v => ?_)
    simp only [List.map_cons, List.map_nil, hen]
    exact (L.read _ _).1.trans (eG v _)

/-- What a point gives for `y = arccos(1/u)` and `y = arcsin(1/u)`, with `s = √(1 - 1/u²)`. -/
structure ArcInv (I : Interp 𝕜) (f : Op1) (σ : 𝕜) (u : 𝕜 → 𝕜) (u' s t : 𝕜) : Prop where
  s_ne : s ≠ 0
  deriv : HasDerivAt (fun v => I.fn f (u v)⁻¹) (σ * (u' * (s * u t ^ 2)⁻¹)) t

theorem _root_.OSR.FractionalPower.InvCalc.arccos_inverse (ic : InvCalc I) {u : 𝕜 → 𝕜} {u' t : 𝕜} (hu : HasDerivAt u u' t) (h' : u' ≠ 0)
    (h0 : u t ≠ 0) (hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccos (u v)⁻¹) :
    ArcInv I .arccos 1 u u' (I.root (1 - (u t)⁻¹ ^ 2) 2) t := by
  have hd := hu.fun_inv h0
  replace hN := hN.mono fun v hv => (ic.arccos_iff _).1 hv
  have z0 := ic.arcsin_ne _ _ t hN hd (div_ne_zero (neg_ne_zero.2 h') (pow_ne_zero 2 h0))
  refine ⟨ic.root_ne (ic.arcsin_root _ hN.self_of_nhds) z0, ((ic.arccos _ hN.self_of_nhds z0).comp t hd).congr_deriv ?_⟩
  rw [mul_inv]
  field_simp

theorem _root_.OSR.FractionalPower.InvCalc.arcsin_inverse (ic : InvCalc I) {u : 𝕜 → 𝕜} {u' t : 𝕜} (hu : HasDerivAt u u' t) (h' : u' ≠ 0)
    (h0 : u t ≠ 0) (hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arcsin (u v)⁻¹) :
    ArcInv I .arcsin (-1) u u' (I.root (1 - (u t)⁻¹ ^ 2) 2) t := by
  have hd := hu.fun_inv h0
  have z0 := ic.arcsin_ne _ _ t hN hd (div_ne_zero (neg_ne_zero.2 h') (pow_ne_zero 2 h0))
  refine ⟨ic.root_ne (ic.arcsin_root _ hN.self_of_nhds) z0, ((ic.arcsin _ hN.self_of_nhds z0).comp t hd).congr_deriv ?_⟩
  rw [mul_inv]
  field_simp

/-- The functions at `y = arccos(1/u)`. -/
theorem _root_.OSR.FractionalPower.InvValues.sec_arccos (V : InvValues I) (F : FunCalc I) {u : 𝕜} (h0 : u ≠ 0)
    (h : I.fnDefined .arccos u⁻¹) :
    I.fnDefined .sec (I.fn .arccos u⁻¹) ∧ I.tanDefined (I.fn .arccos u⁻¹) ∧ I.fn .sec (I.fn .arccos u⁻¹) = u ∧
      I.tan (I.fn .arccos u⁻¹) = I.root (1 - u⁻¹ ^ 2) 2 * u := by
  have c0 : I.cos (I.fn .arccos u⁻¹) ≠ 0 := by rw [V.cos_arccos _ h]; exact inv_ne_zero h0
  exact ⟨F.sec_of _ c0, F.tan_of _ c0, by rw [F.sec_eq, V.cos_arccos _ h, inv_inv],
    by rw [F.tan_eq, V.cos_arccos _ h, V.sin_arccos _ h, inv_inv]⟩

theorem _root_.OSR.FractionalPower.InvValues.csc_arcsin (V : InvValues I) (F : FunCalc I) {u : 𝕜} (h0 : u ≠ 0)
    (h : I.fnDefined .arcsin u⁻¹) :
    I.fnDefined .csc (I.fn .arcsin u⁻¹) ∧ I.fnDefined .cot (I.fn .arcsin u⁻¹) ∧ I.fn .csc (I.fn .arcsin u⁻¹) = u ∧
      I.fn .cot (I.fn .arcsin u⁻¹) = I.root (1 - u⁻¹ ^ 2) 2 * u := by
  have c0 : I.sin (I.fn .arcsin u⁻¹) ≠ 0 := by rw [V.sin_arcsin _ h]; exact inv_ne_zero h0
  exact ⟨F.csc_of _ c0, F.cot_of _ c0, by rw [F.csc_eq, V.sin_arcsin _ h, inv_inv],
    by rw [F.cot_eq, V.sin_arcsin _ h, V.cos_arcsin _ h, inv_inv]⟩

/-- A power of `d u` for a positive number `d`, or for an integer exponent. -/
theorem Laws.pow_scale (L : Laws I P) (hs : ∀ d u p, I.lt 0 d → P.powDefined u p → P.powDefined (d * u) p)
    {d u p : 𝕜} (d0 : d ≠ 0) (h : (∃ k : ℤ, p = k) ∨ I.lt 0 d) (hu : P.powDefined u p) :
    P.powDefined d p ∧ P.powDefined (d * u) p ∧ P.pow (d * u) p = P.pow d p * P.pow u p := by
  have h1 : P.powDefined (d * u) p := h.elim
    (fun ⟨k, hk⟩ => hk ▸ L.pow.int_defined _ _ (mul_ne_zero d0 (L.pow.ne_zero _ _ hu))) fun h => hs _ _ _ h hu
  have h2 := L.alg.mul_base d u p h h1 hu
  exact ⟨h2.1, h1, h2.2⟩

theorem powDefined_scale_real {E : Ext ℝ} (d u p : ℝ) (hd : (Interp.real.withExt E).lt 0 d)
    (h : (PowerExt.realWith E).powDefined u p) : (PowerExt.realWith E).powDefined (d * u) p := by
  have hd : 0 < d := hd
  exact h.imp (fun h => mul_pos hd h) fun h => ⟨mul_ne_zero hd.ne' h.1, h.2⟩

theorem powDefined_scale_complex {E : Ext ℂ} (d u p : ℂ) (hd : (Interp.complex.withExt E).lt 0 d)
    (h : (PowerExt.complexWith E).powDefined u p) : (PowerExt.complexWith E).powDefined (d * u) p := by
  have h1 : 0 < d.re := hd.2.2
  have h2 : d = (d.re : ℂ) := Complex.ext rfl (by have h : d.im = 0 := hd.2.1; simpa using h)
  rw [h2]
  refine h.imp (fun h => ?_) fun h => ⟨mul_ne_zero (by exact_mod_cast h1.ne') h.1, h.2⟩
  rcases h with h | h
  · exact .inl (by simpa using mul_pos h1 h)
  · exact .inr (by simpa using ⟨h1.ne', h⟩)

end OSR.Toolkit
