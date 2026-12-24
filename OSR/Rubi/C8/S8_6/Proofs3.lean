module

public import OSR.Rubi.C8.S8_6.Stated3
public import OSR.FractionalPower.WithExt
public import OSR.Toolkit.IncompleteGammaSeries
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.EllipticPiComplex
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 8.6: proofs (core v2 layout, docs/core-v2.md)

Each `…_holdsF` proves a rule in any interpretation with the power laws (`PowerCalc`),
`HypergeometricPFQ` (`PFQCalc`) and the series of the incomplete gamma function (`GammaSeries`). -/

namespace OSR.Rubi.S8_6

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {F : Multiset 𝕜 → Multiset 𝕜 → 𝕜 → 𝕜} {Γ : 𝕜 → 𝕜 → 𝕜} {g : 𝕜 → 𝕜} {γ : 𝕜} {D : Set 𝕜}

/-- The rule where `x` is off the cut of `ln`, for every `b ≠ 0`. -/
theorem rule2_near (K : PowerCalc I P) (hc : PFQCalc I F) (gs : GammaSeries I P F Γ g γ D)
    (hγ : I.ext.head ⟨"nums1", "gamma"⟩ [] = γ) (hγ' : I.ext.headDefined ⟨"nums1", "gamma"⟩ [])
    (h : ∀ a z, I.ext.head ⟨"rubi1", "Gamma"⟩ [a, z] = Γ a z)
    (h' : ∀ a z : 𝕜, (∀ n : ℕ, a ≠ n + 1) → (I.ext.headDefined ⟨"rubi1", "Gamma"⟩ [a, z] ↔ z ∈ D))
    (env : String → 𝕜) (t : 𝕜) (hcs : ∀ c ∈ rule2.conditions, CondF I P env c)
    (hF : ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule2.body) (hD : ∀ᶠ v in 𝓝 t, v ∈ D) :
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule2.result) ∧
      HasDerivAt (fun v => evalF I P (Function.update env "x" v) rule2.result)
        (evalF I P (Function.update env "x" t) rule2.body) t := by
  simp [rule2, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, h, hγ, hγ', hc.head3, hc.dom3,
    K.pow_neg_one, K.pow_two, two_ne] at hcs hF ⊢
  generalize env "b" = b at *
  simp only [h' 0 _ fun n h => n.cast_add_one_ne_zero h.symm] at hF
  refine ⟨⟨hD.mono gs.dom, hF.1.mono fun v hv => gs.dom _ hv⟩, ?_⟩
  have hbt := hF.1.self_of_nhds
  have h := hc.gamma_over_x b γ (gs.ne_zero _ hD.self_of_nhds) hcs
    (gs.ln _ hD.self_of_nhds) (gs.ln _ hbt)
  rw [← gs.zero _ hbt] at h
  exact h

theorem rule2_nondegenerate_holdsF (K : PowerCalc I P) (hc : PFQCalc I F) (gs : GammaSeries I P F Γ g γ D)
    (hγ : I.ext.head ⟨"nums1", "gamma"⟩ [] = γ) (hγ' : I.ext.headDefined ⟨"nums1", "gamma"⟩ [])
    (h : ∀ a z, I.ext.head ⟨"rubi1", "Gamma"⟩ [a, z] = Γ a z)
    (h' : ∀ a z : 𝕜, (∀ n : ℕ, a ≠ n + 1) → (I.ext.headDefined ⟨"rubi1", "Gamma"⟩ [a, z] ↔ z ∈ D)) :
    AntiderivHoldsUnderF I P "x" rule2_nondegenerate.conditions rule2_nondegenerate.body rule2_nondegenerate.result := by
  intro env hcs t hF
  have hpos : I.lt 0 (env "b") := by
    simpa [CondF, DefinedF, evalF] using hcs (.gt (.var "b") (.int 0)) (by simp [rule2_nondegenerate])
  refine rule2_near K hc gs hγ hγ' h h' env t
    (fun c hc => hcs c (by
      simp only [rule2, rule2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢; tauto)) hF ?_
  simp [rule2_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF] at hcs hF
  generalize env "b" = b at *
  simp only [h' 0 _ fun n h => n.cast_add_one_ne_zero h.symm] at hF
  exact hF.1.mono fun v hv => (gs.pos _ v hpos hv).2

/-- The rule where `x` is off the cut of `ln`, for every `b ≠ 0`. -/
theorem rule6_near (K : PowerCalc I P) (hc : PFQCalc I F) (gs : GammaSeries I P F Γ g γ D)
    (hg : ∀ a, I.ext.head ⟨"hypergeo0", "gamma"⟩ [a] = g a)
    (hg' : ∀ a, I.ext.headDefined ⟨"hypergeo0", "gamma"⟩ [a] ↔ ∀ m : ℕ, a ≠ -m)
    (h : ∀ a z, I.ext.head ⟨"rubi1", "Gamma"⟩ [a, z] = Γ a z)
    (h' : ∀ a z : 𝕜, (∀ n : ℕ, a ≠ n + 1) → (I.ext.headDefined ⟨"rubi1", "Gamma"⟩ [a, z] ↔ z ∈ D))
    (env : String → 𝕜) (t : 𝕜) (hcs : ∀ c ∈ rule6.conditions, CondF I P env c)
    (hF : ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule6.body) (hD : ∀ᶠ v in 𝓝 t, v ∈ D) :
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule6.result) ∧
      HasDerivAt (fun v => evalF I P (Function.update env "x" v) rule6.result)
        (evalF I P (Function.update env "x" t) rule6.body) t := by
  simp [rule6, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, h, hg, hg', hc.head2, hc.dom2,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "b" = b, env "n" = n at *
  obtain ⟨hn, hb⟩ := hcs
  have hn := ne_intCast_of_nint hn
  have hn1 : ∀ m : ℕ, n ≠ m + 1 := fun m => by exact_mod_cast hn (m + 1)
  have hn2 : ∀ m : ℕ, n ≠ -m := fun m => by exact_mod_cast hn (-m)
  have hn0 : n ≠ 0 := by simpa using hn2 0
  simp only [h' n _ hn1] at hF
  refine ⟨⟨⟨hn2, hD.mono gs.dom⟩, ⟨hF.1.mono fun v hv => gs.pow _ _ hv, .inl hn0⟩, fun m => ?_⟩, ?_⟩
  · rw [add_comm]; exact ne_neg_natCast_add_one hn2 m
  have hbt := hF.1.self_of_nhds
  have ht := gs.ne_zero _ hD.self_of_nhds
  have H := ((gs.ln _ hD.self_of_nhds).const_mul (g n)).fun_sub
    ((pow_mul_pfq K hc.toPFQLaws (b := b) hn2 (gs.pow n _ hbt)).const_mul (n ^ 2)⁻¹)
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    simp only [Multiset.insert_eq_cons, add_comm (1 : 𝕜) n]; ring)
  rw [gs.eq n hn2 _ hbt]
  generalize F {n} {n + 1} (-(b * t)) = M
  field_simp

theorem rule6_nondegenerate_holdsF (K : PowerCalc I P) (hc : PFQCalc I F) (gs : GammaSeries I P F Γ g γ D)
    (hg : ∀ a, I.ext.head ⟨"hypergeo0", "gamma"⟩ [a] = g a)
    (hg' : ∀ a, I.ext.headDefined ⟨"hypergeo0", "gamma"⟩ [a] ↔ ∀ m : ℕ, a ≠ -m)
    (h : ∀ a z, I.ext.head ⟨"rubi1", "Gamma"⟩ [a, z] = Γ a z)
    (h' : ∀ a z : 𝕜, (∀ n : ℕ, a ≠ n + 1) → (I.ext.headDefined ⟨"rubi1", "Gamma"⟩ [a, z] ↔ z ∈ D)) :
    AntiderivHoldsUnderF I P "x" rule6_nondegenerate.conditions rule6_nondegenerate.body rule6_nondegenerate.result := by
  intro env hcs t hF
  have hpos : I.lt 0 (env "b") := by
    simpa [CondF, DefinedF, evalF] using hcs (.gt (.var "b") (.int 0)) (by simp [rule6_nondegenerate])
  refine rule6_near K hc gs hg hg' h h' env t
    (fun c hc => hcs c (by
      simp only [rule6, rule6_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢; tauto)) hF ?_
  simp [rule6_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF] at hcs hF
  generalize env "b" = b, env "n" = n at *
  obtain ⟨hn, hb, -⟩ := hcs
  have hn := ne_intCast_of_nint hn
  have hn1 : ∀ m : ℕ, n ≠ m + 1 := fun m => by exact_mod_cast hn (m + 1)
  have hn2 : ∀ m : ℕ, n ≠ -m := fun m => by exact_mod_cast hn (-m)
  have hn0 : n ≠ 0 := by simpa using hn2 0
  simp only [h' n _ hn1] at hF
  exact hF.1.mono fun v hv => (gs.pos _ v hpos hv).2

theorem supported_real : Supported HeadSem.real rule2.heads ∧
    Supported HeadSem.real rule6.heads := by
  simp [Supported, rule2.heads, rule6.heads, Heads.incompleteGamma, Heads.gamma,
    Heads.hypergeometricPFQ, Heads.eulerGamma]

theorem supported_complex : Supported HeadSem.complex rule2.heads ∧
    Supported HeadSem.complex rule6.heads := by
  simp [Supported, rule2.heads, rule6.heads, Heads.incompleteGamma, Heads.gamma,
    Heads.hypergeometricPFQ, Heads.eulerGamma]

theorem rule2_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule2_nondegenerate.heads rule2_nondegenerate .real := by
  refine ⟨supported_real.1, fun E hE => ?_⟩
  have h := hE Heads.incompleteGamma (.head _) _ rfl
  have hg := hE Heads.eulerGamma (.tail _ (.tail _ (.head _))) _ rfl
  simp only [Ext.Gives, Heads.incompleteGamma, Heads.eulerGamma] at h hg
  exact rule2_nondegenerate_holdsF (PowerCalc.realWith E) (.real (.tail _ (.head _)) hE) (.real E) (hg []).1
    ((hg []).2.2 rfl) (fun a z => (h [a, z]).1) fun a z ha => (h [a, z]).2.trans (realGammaDomain_iff ha)

theorem rule6_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule6_nondegenerate.heads rule6_nondegenerate .real := by
  refine ⟨supported_real.2, fun E hE => ?_⟩
  have h := hE Heads.incompleteGamma (.tail _ (.head _)) _ rfl
  have hg := hE Heads.gamma (.head _) _ rfl
  simp only [Ext.Gives, Heads.incompleteGamma, Heads.gamma] at h hg
  exact rule6_nondegenerate_holdsF (PowerCalc.realWith E) (.real (.tail _ (.tail _ (.head _))) hE) (.real E)
    (fun a => (hg [a]).1) (fun a => (hg [a]).2) (fun a z => (h [a, z]).1)
    fun a z ha => (h [a, z]).2.trans (realGammaDomain_iff ha)

theorem rule2_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule2_nondegenerate.heads rule2_nondegenerate .complex := by
  refine ⟨supported_complex.1, fun E hE => ?_⟩
  have h := hE Heads.incompleteGamma (.head _) _ rfl
  have hg := hE Heads.eulerGamma (.tail _ (.tail _ (.head _))) _ rfl
  simp only [Ext.Gives, Heads.incompleteGamma, Heads.eulerGamma] at h hg
  exact rule2_nondegenerate_holdsF (PowerCalc.complexWith E) (.complex (.tail _ (.head _)) hE) (.complex E) (hg []).1
    ((hg []).2.2 rfl) (fun a z => (h [a, z]).1) fun a z ha => (h [a, z]).2.trans (gammaDomain_iff ha)

/-- Over ℂ, off the cut of `ln x` in the result. -/
theorem rule2_v2fractional_complex : CRule.HoldsFX rule2.heads rule2 .complex := by
  refine holdsFX_offCut_plain rfl rfl (by simp [rule2]) supported_complex.1
    (fun E _ => cutThin_of_moves (by decide)) fun E hE env hcs t hF hC => ?_
  have h := hE Heads.incompleteGamma (.head _) _ rfl
  have hg := hE Heads.eulerGamma (.tail _ (.tail _ (.head _))) _ rfl
  simp only [Ext.Gives, Heads.incompleteGamma, Heads.eulerGamma] at h hg
  refine rule2_near (PowerCalc.complexWith E) (.complex (.tail _ (.head _)) hE) (.complex E) (hg []).1
    ((hg []).2.2 rfl) (fun a z => (h [a, z]).1) (fun a z ha => (h [a, z]).2.trans (gammaDomain_iff ha)) env t hcs hF (hC.mono fun v hv => ?_)
  simpa [evalF, rule2] using hv (.var "x") (by simp [rule2])

theorem rule6_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule6_nondegenerate.heads rule6_nondegenerate .complex := by
  refine ⟨supported_complex.2, fun E hE => ?_⟩
  have h := hE Heads.incompleteGamma (.tail _ (.head _)) _ rfl
  have hg := hE Heads.gamma (.head _) _ rfl
  simp only [Ext.Gives, Heads.incompleteGamma, Heads.gamma] at h hg
  exact rule6_nondegenerate_holdsF (PowerCalc.complexWith E) (.complex (.tail _ (.tail _ (.head _))) hE) (.complex E)
    (fun a => (hg [a]).1) (fun a => (hg [a]).2) (fun a z => (h [a, z]).1)
    fun a z ha => (h [a, z]).2.trans (gammaDomain_iff ha)

/-- Over ℂ, off the cut of `ln x` in the result. -/
theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex := by
  refine holdsFX_offCut_plain rfl rfl (by simp [rule6]) supported_complex.2
    (fun E _ => cutThin_of_moves (by decide)) fun E hE env hcs t hF hC => ?_
  have h := hE Heads.incompleteGamma (.tail _ (.head _)) _ rfl
  have hg := hE Heads.gamma (.head _) _ rfl
  simp only [Ext.Gives, Heads.incompleteGamma, Heads.gamma] at h hg
  refine rule6_near (PowerCalc.complexWith E) (.complex (.tail _ (.tail _ (.head _))) hE) (.complex E)
    (fun a => (hg [a]).1) (fun a => (hg [a]).2) (fun a z => (h [a, z]).1)
    (fun a z ha => (h [a, z]).2.trans (gammaDomain_iff ha)) env t hcs hF (hC.mono fun v hv => ?_)
  simpa [evalF, rule6] using hv (.var "x") (by simp [rule6])

end

end OSR.Rubi.S8_6
