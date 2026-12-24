module

public import OSR.Rubi.C8.S8_3.Stated2
public import OSR.FractionalPower.WithExt
public import OSR.Toolkit.IncompleteGammaSeries
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.EllipticPiComplex
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 8.3: proofs (core v2 layout, docs/core-v2.md)

Each `…_holdsF` proves a rule in any interpretation with the power laws (`PowerCalc`),
`HypergeometricPFQ` (`PFQCalc`) and the series of the incomplete gamma function (`GammaSeries`). -/

namespace OSR.Rubi.S8_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {F : Multiset 𝕜 → Multiset 𝕜 → 𝕜 → 𝕜} {Γ : 𝕜 → 𝕜 → 𝕜} {g : 𝕜 → 𝕜} {γ : 𝕜} {D : Set 𝕜}

/-- The rule where `x` is off the cut of `ln`, for every `b ≠ 0`. -/
theorem rule3_near (K : PowerCalc I P) (hc : PFQCalc I F) (gs : GammaSeries I P F Γ g γ D)
    (hγ : I.ext.head ⟨"nums1", "gamma"⟩ [] = γ) (hγ' : I.ext.headDefined ⟨"nums1", "gamma"⟩ [])
    (h : ∀ n z, I.ext.head ⟨"rubi1", "ExpIntegralE"⟩ [n, z] = P.pow z (n - 1) * Γ (1 - n) z)
    (h' : ∀ n z : 𝕜, (∀ m : ℕ, n ≠ -m) → (I.ext.headDefined ⟨"rubi1", "ExpIntegralE"⟩ [n, z] ↔ z ∈ D))
    (env : String → 𝕜) (t : 𝕜) (hcs : ∀ c ∈ rule3.conditions, CondF I P env c)
    (hF : ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule3.body) (hD : ∀ᶠ v in 𝓝 t, v ∈ D) :
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule3.result) ∧
      HasDerivAt (fun v => evalF I P (Function.update env "x" v) rule3.result)
        (evalF I P (Function.update env "x" t) rule3.body) t := by
  simp [rule3, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, h, hγ, hγ', hc.head3, hc.dom3,
    K.pow_neg_one, K.pow_two, two_ne] at hcs hF ⊢
  generalize env "b" = b at *
  simp only [h' 1 _ one_ne] at hF
  refine ⟨⟨hD.mono gs.dom, hF.1.mono fun v hv => gs.dom _ hv⟩, ?_⟩
  have hbt := hF.1.self_of_nhds
  have h := hc.gamma_over_x b γ (gs.ne_zero _ hD.self_of_nhds) hcs
    (gs.ln _ hD.self_of_nhds) (gs.ln _ hbt)
  have h0 : P.pow (b * t) 0 = 1 := by simpa using K.pow_int (b * t) 0
  rw [← gs.zero _ hbt] at h
  rw [h0, one_mul]
  exact h

theorem rule3_nondegenerate_holdsF (K : PowerCalc I P) (hc : PFQCalc I F) (gs : GammaSeries I P F Γ g γ D)
    (hγ : I.ext.head ⟨"nums1", "gamma"⟩ [] = γ) (hγ' : I.ext.headDefined ⟨"nums1", "gamma"⟩ [])
    (h : ∀ n z, I.ext.head ⟨"rubi1", "ExpIntegralE"⟩ [n, z] = P.pow z (n - 1) * Γ (1 - n) z)
    (h' : ∀ n z : 𝕜, (∀ m : ℕ, n ≠ -m) → (I.ext.headDefined ⟨"rubi1", "ExpIntegralE"⟩ [n, z] ↔ z ∈ D)) :
    AntiderivHoldsUnderF I P "x" rule3_nondegenerate.conditions rule3_nondegenerate.body rule3_nondegenerate.result := by
  intro env hcs t hF
  have hpos : I.lt 0 (env "b") := by
    simpa [CondF, DefinedF, evalF] using hcs (.gt (.var "b") (.int 0)) (by simp [rule3_nondegenerate])
  refine rule3_near K hc gs hγ hγ' h h' env t
    (fun c hc => hcs c (by
      simp only [rule3, rule3_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢; tauto)) hF ?_
  simp [rule3_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF] at hcs hF
  generalize env "b" = b at *
  simp only [h' 1 _ one_ne] at hF
  exact hF.1.mono fun v hv => (gs.pos _ v hpos hv).2

/-- The rule where `x` is off the cut of `ln`, for every `b ≠ 0`. -/
theorem rule5_near (K : PowerCalc I P) (hc : PFQCalc I F) (gs : GammaSeries I P F Γ g γ D)
    (hg : ∀ a, I.ext.head ⟨"hypergeo0", "gamma"⟩ [a] = g a)
    (hg' : ∀ a, I.ext.headDefined ⟨"hypergeo0", "gamma"⟩ [a] ↔ ∀ m : ℕ, a ≠ -m)
    (h : ∀ n z, I.ext.head ⟨"rubi1", "ExpIntegralE"⟩ [n, z] = P.pow z (n - 1) * Γ (1 - n) z)
    (h' : ∀ n z : 𝕜, (∀ m : ℕ, n ≠ -m) → (I.ext.headDefined ⟨"rubi1", "ExpIntegralE"⟩ [n, z] ↔ z ∈ D))
    (env : String → 𝕜) (t : 𝕜) (hcs : ∀ c ∈ rule5.conditions, CondF I P env c)
    (hF : ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule5.body) (hD : ∀ᶠ v in 𝓝 t, v ∈ D) :
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule5.result) ∧
      HasDerivAt (fun v => evalF I P (Function.update env "x" v) rule5.result)
        (evalF I P (Function.update env "x" t) rule5.body) t := by
  simp [rule5, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, h, hg, hg', hc.head2, hc.dom2,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "b" = b, env "n" = n, env "m" = m, env "d" = d at *
  obtain ⟨hmn, hm, hd, hb⟩ := hcs
  obtain rfl : n = -m := (neg_eq_of_add_eq_zero_right hmn).symm
  have hm := ne_intCast_of_nint hm
  have hm1 : ∀ k : ℕ, -m ≠ -k := fun k h => hm k (by simpa using h)
  have hm2 : ∀ k : ℕ, m + 1 ≠ -k := fun k h => hm (-k - 1) (by
    push_cast; linear_combination h)
  have hm3 : m + 1 ≠ 0 := by simpa using hm2 0
  have e2 : m + 1 + 1 = m + 2 := by ring
  have hm4 := ne_neg_natCast_add_one hm2
  rw [e2] at hm4
  simp only [h' (-m) _ hm1] at hF
  have hp : ∀ᶠ v in 𝓝 t, P.powDefined (d * v) (m + 1) := hF.1.mono fun v hv => by
    simpa using K.shift_defined _ m 1 hv
  refine ⟨⟨⟨⟨⟨hF.1, hm2⟩, hD.mono gs.dom⟩, hF.2.mono fun v hv => gs.pow _ _ hv,
    hF.2.mono fun v hv => .inl ⟨hb, (gs.pow_neg m _ hv).1⟩⟩, ⟨hp, hm4⟩, .inl ⟨hd, hm3⟩⟩, ?_⟩
  have hbt := hF.2.self_of_nhds
  have ht := gs.ne_zero _ hD.self_of_nhds
  have hb0 := gs.ne_zero _ hbt
  have hdt := K.ne_zero _ _ hF.1.self_of_nhds
  have H1 := ((K.hasDerivAt_comp' hF.1.self_of_nhds ((hasDerivAt_id' t).const_mul d)).fun_mul
    (gs.ln _ hD.self_of_nhds)).fun_mul ((K.hasDerivAt_comp' (gs.pow m _ hbt)
      ((hasDerivAt_id' t).const_mul b)).fun_inv (gs.pow_neg m _ hbt).1)
  have H := (H1.const_mul (g (m + 1) * b⁻¹)).fun_sub
    ((pow_mul_pfq K hc.toPFQLaws (b := b) hm2 hp.self_of_nhds).const_mul
      (((m + 1) ^ 2)⁻¹ * d⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    simp only [Multiset.insert_eq_cons, e2]; ring)
  have p1 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) := by
    simpa using K.pow_add_int (d * t) m 1 hdt
  have p2 : P.pow (b * t) (m + 1) = P.pow (b * t) m * (b * t) := by
    simpa using K.pow_add_int (b * t) m 1 hb0
  have p3 : P.pow (b * t) (-m - 1) = (P.pow (b * t) m)⁻¹ * (b * t)⁻¹ := by
    have := K.pow_add_int (b * t) (-m) (-1) hb0
    rw [(gs.pow_neg m _ hbt).2] at this
    simpa [sub_eq_add_neg] using this
  rw [show 1 - -m = m + 1 by ring, gs.eq _ hm2 _ hbt, p1, p2, p3]
  have hq := (gs.pow_neg m _ hbt).1
  generalize F {m + 1} {m + 1 + 1} (-(b * t)) = M
  generalize P.pow (b * t) m = q at *
  generalize P.pow (d * t) m = r at *
  generalize I.ln t = l
  field_simp
  ring

theorem rule5_nondegenerate_holdsF (K : PowerCalc I P) (hc : PFQCalc I F) (gs : GammaSeries I P F Γ g γ D)
    (hg : ∀ a, I.ext.head ⟨"hypergeo0", "gamma"⟩ [a] = g a)
    (hg' : ∀ a, I.ext.headDefined ⟨"hypergeo0", "gamma"⟩ [a] ↔ ∀ m : ℕ, a ≠ -m)
    (h : ∀ n z, I.ext.head ⟨"rubi1", "ExpIntegralE"⟩ [n, z] = P.pow z (n - 1) * Γ (1 - n) z)
    (h' : ∀ n z : 𝕜, (∀ m : ℕ, n ≠ -m) → (I.ext.headDefined ⟨"rubi1", "ExpIntegralE"⟩ [n, z] ↔ z ∈ D)) :
    AntiderivHoldsUnderF I P "x" rule5_nondegenerate.conditions rule5_nondegenerate.body rule5_nondegenerate.result := by
  intro env hcs t hF
  have hpos : I.lt 0 (env "b") := by
    simpa [CondF, DefinedF, evalF] using hcs (.gt (.var "b") (.int 0)) (by simp [rule5_nondegenerate])
  refine rule5_near K hc gs hg hg' h h' env t
    (fun c hc => hcs c (by
      simp only [rule5, rule5_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢; tauto)) hF ?_
  simp [rule5_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF] at hcs hF
  generalize env "b" = b, env "n" = n, env "m" = m, env "d" = d at *
  obtain ⟨hmn, hm, hd, hb, -⟩ := hcs
  obtain rfl : n = -m := (neg_eq_of_add_eq_zero_right hmn).symm
  have hm := ne_intCast_of_nint hm
  have hm1 : ∀ k : ℕ, -m ≠ -k := fun k h => hm k (by simpa using h)
  have hm2 : ∀ k : ℕ, m + 1 ≠ -k := fun k h => hm (-k - 1) (by
    push_cast; linear_combination h)
  have hm3 : m + 1 ≠ 0 := by simpa using hm2 0
  have e2 : m + 1 + 1 = m + 2 := by ring
  have hm4 := ne_neg_natCast_add_one hm2
  rw [e2] at hm4
  simp only [h' (-m) _ hm1] at hF
  exact hF.2.mono fun v hv => (gs.pos _ v hpos hv).2

theorem supported_real : Supported HeadSem.real rule3.heads ∧
    Supported HeadSem.real rule5.heads := by
  simp [Supported, rule3.heads, rule5.heads, Heads.expIntegralE, Heads.gamma,
    Heads.hypergeometricPFQ, Heads.eulerGamma]

theorem supported_complex : Supported HeadSem.complex rule3.heads ∧
    Supported HeadSem.complex rule5.heads := by
  simp [Supported, rule3.heads, rule5.heads, Heads.expIntegralE, Heads.gamma,
    Heads.hypergeometricPFQ, Heads.eulerGamma]

theorem expIntegralEDomain_iff_real {n z : ℝ} (hn : ∀ m : ℕ, n ≠ -m) :
    z ∈ Heads.RealExpIntegralEDomain n ↔ z ∈ Set.Ioi 0 :=
  or_iff_left fun ⟨_, m, hm⟩ => hn m hm

theorem rule3_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule3_nondegenerate.heads rule3_nondegenerate .real := by
  refine ⟨supported_real.1, fun E hE => ?_⟩
  have h := hE Heads.expIntegralE (.head _) _ rfl
  have hg := hE Heads.eulerGamma (.tail _ (.tail _ (.head _))) _ rfl
  simp only [Ext.Gives, Heads.expIntegralE, Heads.eulerGamma] at h hg
  exact rule3_nondegenerate_holdsF (PowerCalc.realWith E) (.real (.tail _ (.head _)) hE) (.real E) (hg []).1
    ((hg []).2.2 rfl) (fun n z => (h [n, z]).1)
    fun n z hn => (h [n, z]).2.trans (expIntegralEDomain_iff_real hn)

theorem rule5_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule5_nondegenerate.heads rule5_nondegenerate .real := by
  refine ⟨supported_real.2, fun E hE => ?_⟩
  have h := hE Heads.expIntegralE (.tail _ (.head _)) _ rfl
  have hg := hE Heads.gamma (.head _) _ rfl
  simp only [Ext.Gives, Heads.expIntegralE, Heads.gamma] at h hg
  exact rule5_nondegenerate_holdsF (PowerCalc.realWith E) (.real (.tail _ (.tail _ (.head _))) hE) (.real E)
    (fun a => (hg [a]).1) (fun a => (hg [a]).2) (fun n z => (h [n, z]).1)
    fun n z hn => (h [n, z]).2.trans (expIntegralEDomain_iff_real hn)

theorem expIntegralEDomain_iff_complex {n z : ℂ} (hn : ∀ m : ℕ, n ≠ -m) :
    z ∈ Heads.ExpIntegralEDomain n ↔ z ∈ Complex.slitPlane :=
  or_iff_left fun ⟨_, m, hm⟩ => hn m hm

theorem rule3_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule3_nondegenerate.heads rule3_nondegenerate .complex := by
  refine ⟨supported_complex.1, fun E hE => ?_⟩
  have h := hE Heads.expIntegralE (.head _) _ rfl
  have hg := hE Heads.eulerGamma (.tail _ (.tail _ (.head _))) _ rfl
  simp only [Ext.Gives, Heads.expIntegralE, Heads.eulerGamma] at h hg
  exact rule3_nondegenerate_holdsF (PowerCalc.complexWith E) (.complex (.tail _ (.head _)) hE) (.complex E) (hg []).1
    ((hg []).2.2 rfl) (fun n z => (h [n, z]).1)
    fun n z hn => (h [n, z]).2.trans (expIntegralEDomain_iff_complex hn)

/-- Over ℂ, off the cut of `ln x` in the result. -/
theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex := by
  refine holdsFX_offCut_plain rfl rfl (by simp [rule3]) supported_complex.1
    (fun E _ => cutThin_of_moves (by decide)) fun E hE env hcs t hF hC => ?_
  have h := hE Heads.expIntegralE (.head _) _ rfl
  have hg := hE Heads.eulerGamma (.tail _ (.tail _ (.head _))) _ rfl
  simp only [Ext.Gives, Heads.expIntegralE, Heads.eulerGamma] at h hg
  refine rule3_near (PowerCalc.complexWith E) (.complex (.tail _ (.head _)) hE) (.complex E) (hg []).1
    ((hg []).2.2 rfl) (fun n z => (h [n, z]).1)
    (fun n z hn => (h [n, z]).2.trans (expIntegralEDomain_iff_complex hn)) env t hcs hF (hC.mono fun v hv => ?_)
  simpa [evalF, rule3] using hv (.var "x") (by simp [rule3])

theorem rule5_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule5_nondegenerate.heads rule5_nondegenerate .complex := by
  refine ⟨supported_complex.2, fun E hE => ?_⟩
  have h := hE Heads.expIntegralE (.tail _ (.head _)) _ rfl
  have hg := hE Heads.gamma (.head _) _ rfl
  simp only [Ext.Gives, Heads.expIntegralE, Heads.gamma] at h hg
  exact rule5_nondegenerate_holdsF (PowerCalc.complexWith E) (.complex (.tail _ (.tail _ (.head _))) hE) (.complex E)
    (fun a => (hg [a]).1) (fun a => (hg [a]).2) (fun n z => (h [n, z]).1)
    fun n z hn => (h [n, z]).2.trans (expIntegralEDomain_iff_complex hn)

/-- Over ℂ, off the cut of `ln x` in the result. -/
theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex := by
  refine holdsFX_offCut_plain rfl rfl (by simp [rule5]) supported_complex.2
    (fun E _ => cutThin_of_moves (by decide)) fun E hE env hcs t hF hC => ?_
  have h := hE Heads.expIntegralE (.tail _ (.head _)) _ rfl
  have hg := hE Heads.gamma (.head _) _ rfl
  simp only [Ext.Gives, Heads.expIntegralE, Heads.gamma] at h hg
  refine rule5_near (PowerCalc.complexWith E) (.complex (.tail _ (.tail _ (.head _))) hE) (.complex E)
    (fun a => (hg [a]).1) (fun a => (hg [a]).2) (fun n z => (h [n, z]).1)
    (fun n z hn => (h [n, z]).2.trans (expIntegralEDomain_iff_complex hn)) env t hcs hF (hC.mono fun v hv => ?_)
  simpa [evalF, rule5] using hv (.var "x") (by simp [rule5])

end

end OSR.Rubi.S8_3
