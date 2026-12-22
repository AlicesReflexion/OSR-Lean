module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C8.S8_7.Stated
public import OSR.FractionalPower.WithExt
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 8.7: proofs (core v2 layout, docs/core-v2.md)

Each `…_holdsF` proves a rule in any interpretation with the power laws (`PowerCalc`) and the
Hurwitz zeta function (`ZetaCalc`); the statements over ℝ and over ℂ are its instances. -/

namespace OSR.Rubi.S8_7

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {Z : 𝕜 → 𝕜 → 𝕜} {D : Set 𝕜}

/-- `I` reads `Zeta[s, z]` as `Z s z`, defined for `s ≠ 1` and `z ∈ D`. -/
structure ZetaCalc (I : Interp 𝕜) (Z : 𝕜 → 𝕜 → 𝕜) (D : Set 𝕜) : Prop where
  head : ∀ s z, I.ext.head ⟨"rubi1", "Zeta"⟩ [s, z] = Z s z
  dom : ∀ s z, I.ext.headDefined ⟨"rubi1", "Zeta"⟩ [s, z] ↔ s ≠ 1 ∧ z ∈ D
  deriv : ∀ s, s ≠ 0 → s ≠ 1 → ∀ z ∈ D, HasDerivAt (Z s) (-s * Z (s + 1) z) z

/-- `I` reads `PolyGamma[1, z]` as `Z 2 z` for `z ∈ D`. -/
structure TrigammaCalc (I : Interp 𝕜) (Z : 𝕜 → 𝕜 → 𝕜) (D : Set 𝕜) : Prop where
  head : ∀ z ∈ D, I.ext.head ⟨"rubi1", "PolyGamma"⟩ [1, z] = Z 2 z
  dom : ∀ z ∈ D, I.ext.headDefined ⟨"rubi1", "PolyGamma"⟩ [1, z]

theorem supported_real : Supported HeadSem.real [Heads.zeta] := by simp [Supported, Heads.zeta]

theorem supported_complex : Supported HeadSem.complex [Heads.zeta] := by simp [Supported, Heads.zeta]

theorem supported_real' : Supported HeadSem.real [Heads.polyGamma, Heads.zeta] := by
  simp [Supported, Heads.zeta, Heads.polyGamma]

theorem supported_complex' : Supported HeadSem.complex [Heads.polyGamma, Heads.zeta] := by
  simp [Supported, Heads.zeta, Heads.polyGamma]

theorem ZetaCalc.real {E : Ext ℝ} {hs : List HeadSem} (hE : E.Admits HeadSem.real hs)
    (hz : Heads.zeta ∈ hs) : ZetaCalc (Interp.real.withExt E) realHurwitz (Set.Ioi 0) := by
  have h := hE Heads.zeta hz _ rfl
  simp only [Ext.Gives, Heads.zeta] at h
  exact ⟨fun s z => (h [s, z]).1, fun s z => (h [s, z]).2,
    fun s h0 h1 z hz => hasDerivAt_realHurwitz h0 h1 hz⟩

theorem ZetaCalc.complex {E : Ext ℂ} {hs : List HeadSem} (hE : E.Admits HeadSem.complex hs)
    (hz : Heads.zeta ∈ hs) : ZetaCalc (Interp.complex.withExt E) hurwitz {z | 0 < z.re} := by
  have h := hE Heads.zeta hz _ rfl
  simp only [Ext.Gives, Heads.zeta] at h
  exact ⟨fun s z => (h [s, z]).1, fun s z => (h [s, z]).2,
    fun s h0 h1 z hz => hasDerivAt_hurwitz h0 h1 hz⟩

theorem TrigammaCalc.real {E : Ext ℝ} (hE : E.Admits HeadSem.real [Heads.polyGamma, Heads.zeta]) :
    TrigammaCalc (Interp.real.withExt E) realHurwitz (Set.Ioi 0) := by
  have h := hE Heads.polyGamma (by simp) _ rfl
  simp only [Ext.Gives, Heads.polyGamma] at h
  refine ⟨fun z hz => (h [1, z]).1.trans (realHurwitz_two hz).symm, fun z hz => (h [1, z]).2.2 ?_⟩
  refine .inl ⟨⟨1, by simp⟩, fun m hm => ?_⟩
  have hz' : 0 < z := hz
  linarith [m.cast_nonneg (α := ℝ)]

theorem TrigammaCalc.complex {E : Ext ℂ}
    (hE : E.Admits HeadSem.complex [Heads.polyGamma, Heads.zeta]) :
    TrigammaCalc (Interp.complex.withExt E) hurwitz {z | 0 < z.re} := by
  have h := hE Heads.polyGamma (by simp) _ rfl
  simp only [Ext.Gives, Heads.polyGamma] at h
  exact ⟨fun z hz => (h [1, z]).1.trans (hurwitz_two hz).symm, fun z hz => (h [1, z]).2.2
    (.inl ⟨⟨1, by simp⟩, slitPlane_subset_gammaRegular (.inl hz)⟩)⟩

/-- The derivative of `Zeta[s, a + b x]`. -/
theorem ZetaCalc.comp (zc : ZetaCalc I Z D) {s a b t : 𝕜} (h0 : s ≠ 0) (h1 : s ≠ 1)
    (ht : a + b * t ∈ D) :
    HasDerivAt (fun v => Z s (a + b * v)) (-s * Z (s + 1) (a + b * t) * b) t := by
  have hf : HasDerivAt (fun v => a + b * v) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add a
  exact (zc.deriv s h0 h1 _ ht).comp t hf

/-- The derivative of `(c + d x)^m`. -/
theorem pow_comp (K : PowerCalc I P) {c d m t : 𝕜} (h : P.powDefined (c + d * t) m) :
    HasDerivAt (fun v => P.pow (c + d * v) m) (m * P.pow (c + d * t) (m - 1) * d) t := by
  have hf : HasDerivAt (fun v => c + d * v) d t := by
    simpa using ((hasDerivAt_id t).const_mul d).const_add c
  exact (K.deriv _ m h).comp t hf

theorem rule1_holdsF (zc : ZetaCalc I Z D) (tc : TrigammaCalc I Z D) :
    AntiderivRecHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals := by
  intro env hcs t hF
  simp [rule1, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, zc.head, zc.dom] at hcs hF ⊢
  have hD := hF.2.self_of_nhds
  rw [tc.head _ hD]
  exact ⟨hF.2.mono fun v hv => tc.dom _ hv, fun Φ hΦ => hΦ⟩

theorem rule1_v2fractional_real : CRule.HoldsFX rule1.heads rule1 .real :=
  ⟨supported_real', fun _ hE => rule1_holdsF (ZetaCalc.real hE (.tail _ (.head _))) (TrigammaCalc.real hE)⟩

theorem rule1_v2fractional_complex : CRule.HoldsFX rule1.heads rule1 .complex :=
  ⟨supported_complex', fun _ hE =>
    rule1_holdsF (ZetaCalc.complex hE (.tail _ (.head _))) (TrigammaCalc.complex hE)⟩

theorem rule2_holdsF (K : PowerCalc I P) (zc : ZetaCalc I Z D) :
    AntiderivHoldsUnderF I P "x" rule2.conditions rule2.body rule2.result := by
  intro env hcs t hF
  simp [rule2, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, zc.head, zc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "s" = s at *
  obtain ⟨hs1, hs2, hb⟩ := hcs
  have h0 : s + -1 ≠ 0 := fun h => hs1 (by linear_combination h)
  have h1 : s + -1 ≠ 1 := fun h => hs2 (by linear_combination h)
  refine ⟨by tauto, ?_⟩
  have H := ((zc.comp h0 h1 hF.2.self_of_nhds).fun_neg).mul_const (b * (s + -1))⁻¹
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; field_simp)
  rw [neg_add_cancel_right]
  field_simp

theorem rule2_v2fractional_real : CRule.HoldsFX rule2.heads rule2 .real :=
  ⟨supported_real, fun E hE => rule2_holdsF (PowerCalc.realWith E) (ZetaCalc.real hE (.head _))⟩

theorem rule2_v2fractional_complex : CRule.HoldsFX rule2.heads rule2 .complex :=
  ⟨supported_complex, fun E hE =>
    rule2_holdsF (PowerCalc.complexWith E) (ZetaCalc.complex hE (.head _))⟩

theorem rule3_holdsF (zc : ZetaCalc I Z D) (tc : TrigammaCalc I Z D) :
    AntiderivRecHoldsF I P "x" rule3.conditions rule3.body rule3.result rule3.integrals := by
  intro env hcs t hF
  simp [rule3, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, zc.head, zc.dom] at hcs hF ⊢
  have hD := hF.2.2.self_of_nhds
  rw [tc.head _ hD]
  exact ⟨⟨hF.1, hF.2.2.mono fun v hv => tc.dom _ hv⟩, fun Φ hΦ => hΦ⟩

theorem rule3_v2fractional_real : CRule.HoldsFX rule3.heads rule3 .real :=
  ⟨supported_real', fun _ hE => rule3_holdsF (ZetaCalc.real hE (.tail _ (.head _))) (TrigammaCalc.real hE)⟩

theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  ⟨supported_complex', fun _ hE =>
    rule3_holdsF (ZetaCalc.complex hE (.tail _ (.head _))) (TrigammaCalc.complex hE)⟩

theorem rule4_holdsF (K : PowerCalc I P) (zc : ZetaCalc I Z D) :
    AntiderivRecHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals := by
  intro env hcs t hF
  simp [rule4, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, zc.head, zc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "s" = s at *
  have h0 : s + -1 ≠ 0 := fun h => hcs.1 (by linear_combination h)
  have h1 : s + -1 ≠ 1 := fun h => hcs.2.1 (by linear_combination h)
  have hb : b ≠ 0 := by tauto
  have hp : ∀ᶠ v in 𝓝 t, P.powDefined (c + d * v) (m + -1) := hF.1.mono fun v hv => by
    simpa using K.shift_defined _ m (-1) hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := (((pow_comp K hF.1.self_of_nhds).fun_mul
    (zc.comp h0 h1 hF.2.2.self_of_nhds)).mul_const (-(b * (s + -1))⁻¹)).fun_add
      (hΦ.const_mul (d * m * (b * (s + -1))⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; field_simp)
  rw [neg_add_cancel_right, sub_eq_add_neg m]
  field_simp
  ring

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨supported_real, fun E hE => rule4_holdsF (PowerCalc.realWith E) (ZetaCalc.real hE (.head _))⟩

theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨supported_complex, fun E hE =>
    rule4_holdsF (PowerCalc.complexWith E) (ZetaCalc.complex hE (.head _))⟩

theorem rule5_nondegenerate_holdsF (K : PowerCalc I P) (zc : ZetaCalc I Z D)
    (L : ∀ m : 𝕜, I.lt m (-1) → m + 1 ≠ 0) :
    AntiderivRecHoldsF I P "x" rule5_nondegenerate.conditions rule5_nondegenerate.body
      rule5_nondegenerate.result rule5_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule5_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, zc.head,
    zc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "s" = s at *
  have hm : m + 1 ≠ 0 := L m (by tauto)
  have hd : d ≠ 0 := by tauto
  have hs : s ≠ 0 := by tauto
  have hp : ∀ᶠ v in 𝓝 t, P.powDefined (c + d * v) (m + 1) := hF.1.mono fun v hv => by
    simpa using K.shift_defined _ m 1 hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have H := (((pow_comp K hp.self_of_nhds).fun_mul
    (zc.comp hs hcs.1 hF.2.2.self_of_nhds)).mul_const (d * (m + 1))⁻¹).fun_add
      (hΦ.const_mul (b * s * (d * (m + 1))⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; field_simp)
  rw [add_sub_cancel_right]
  field_simp
  ring

theorem rule5_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule5_nondegenerate.heads rule5_nondegenerate .real :=
  ⟨supported_real, fun E hE => rule5_nondegenerate_holdsF (PowerCalc.realWith E)
    (ZetaCalc.real hE (.head _)) fun m (h : m < -1) h' => by linarith⟩

theorem rule5_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule5_nondegenerate.heads rule5_nondegenerate .complex :=
  ⟨supported_complex, fun E hE => rule5_nondegenerate_holdsF (PowerCalc.complexWith E)
    (ZetaCalc.complex hE (.head _)) fun m h h' => by
      have h2 : m.re < (-1 : ℂ).re := h.2.2
      have h3 := congrArg Complex.re h'
      simp at h2 h3
      linarith⟩

/-- The point of the counterexample to 8.7 #5: `s = 0`, `m = -2`, `a = b = c = d = 1`. -/
def rule5Env : String → 𝕜 := fun v => if v = "s" then 0 else if v = "m" then -2 else 1

theorem rule5_fails (K : PowerCalc I P) (zc : ZetaCalc I Z D) (hD : D ∈ 𝓝 1)
    (hc : I.lt (-2) (-1)) (h2 : (2 : 𝕜) ≠ 0) :
    ¬ AntiderivRecHoldsF I P "x" rule5.conditions rule5.body rule5.result rule5.integrals := by
  intro h
  have hcont : Tendsto (fun v : 𝕜 => 1 + v) (𝓝 0) (𝓝 1) := by
    have hc : Continuous fun v : 𝕜 => 1 + v := by fun_prop
    simpa using hc.tendsto 0
  have := h rule5Env
    (by simpa [rule5, rule5Env, CondF, DefinedF, evalF, h2.symm] using hc) 0 (by
      filter_upwards [hcont hD, hcont (isOpen_ne.mem_nhds one_ne_zero)] with v hv hv0
      have hp := K.int_defined (1 + v) (-2) hv0
      push_cast at hp
      simpa [rule5, rule5Env, DefinedF, DefinedArgsF, evalF, evalArgsF, zc.dom, hp] using hv)
  have h1 := (this.1 _ (List.mem_singleton.2 rfl)).self_of_nhds
  simp [rule5Env, DefinedF, DefinedArgsF, evalF, evalArgsF, zc.dom] at h1

/-- 8.7 #5 fails over `ℝ` at `s = 0`, `m = -2`, `a = b = c = d = 1`, at `x = 0`: the integrand
`(1 + x)^(-2) Zeta[0, 1 + x]` is defined there, and the remaining integral has `Zeta[1, 1 + x]`, which
has no value.  Mathematica leaves `Zeta[0, 1 + x]` as it is, so RUBI's pattern matches it. -/
theorem rule5_v2fractional_counterexample_real : ¬ CRule.HoldsFX rule5.heads rule5 .real := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := admits_nonempty HeadSem.real rule5.heads hsup
  exact rule5_fails (PowerCalc.realWith E) (ZetaCalc.real hE (.head _))
    (Ioi_mem_nhds one_pos) (show (-2 : ℝ) < -1 by norm_num) two_ne_zero (h E hE)

/-- 8.7 #5 fails over `ℂ` at the same point. -/
theorem rule5_v2fractional_counterexample_complex : ¬ CRule.HoldsFX rule5.heads rule5 .complex := by
  rintro ⟨hsup, h⟩
  obtain ⟨E, hE⟩ := admits_nonempty HeadSem.complex rule5.heads hsup
  exact rule5_fails (PowerCalc.complexWith E) (ZetaCalc.complex hE (.head _))
    ((isOpen_re_pos 0).mem_nhds (by simp)) ⟨by simp, by simp, by norm_num⟩ two_ne_zero (h E hE)

end

end OSR.Rubi.S8_7
