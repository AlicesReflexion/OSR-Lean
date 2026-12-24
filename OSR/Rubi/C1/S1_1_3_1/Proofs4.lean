module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_3_1.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RootSubstitution
public import OSR.Toolkit.DenominatorOf
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_1

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule37_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule37.x rule37.conditions rule37.body rule37.result
      rule37.integrals rule37.substs :=
  antiderivSubstHoldsF_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .root_one K r (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.root_pow
    K r))) (.var rfl) (by decide))

theorem rule37_v2fractional_real : CRule.HoldsFX rule37.heads rule37 .real :=
  ⟨by simp [Supported, rule37.heads, Heads.denominator], fun E hE => rule37_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule37.heads]) _ rfl)⟩

theorem rule37_v2fractional_complex : CRule.HoldsFX rule37.heads rule37 .complex :=
  ⟨by simp [Supported, rule37.heads, Heads.denominator], fun E hE => rule37_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule37.heads]) _ rfl)⟩

theorem rule57_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule57.x rule57.conditions rule57.body rule57.result
      rule57.integrals rule57.substs :=
  antiderivSubstHoldsF_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .root_one K r (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow
    (.app2 _ (.var rfl) (.root_pow' K r)) (.var rfl) (by decide)))) (.var rfl) (by decide))

theorem rule57_v2fractional_real : CRule.HoldsFX rule57.heads rule57 .real :=
  ⟨by simp [Supported, rule57.heads, Heads.denominator], fun E hE => rule57_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule57.heads]) _ rfl)⟩

theorem rule57_v2fractional_complex : CRule.HoldsFX rule57.heads rule57 .complex :=
  ⟨by simp [Supported, rule57.heads, Heads.denominator], fun E hE => rule57_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule57.heads]) _ rfl)⟩

theorem listRule66_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P listRule66.x listRule66.conditions listRule66.body listRule66.result
      listRule66.integrals listRule66.substs :=
  antiderivSubstHoldsF_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .root_one K r (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow
    (.app2 _ (.var rfl) (.root_pow' K r)) (.var rfl) (by decide)))) (.var rfl) (by decide))

theorem listRule66_v2fractional_real : CRule.HoldsFX listRule66.heads listRule66 .real :=
  ⟨by simp [Supported, listRule66.heads, Heads.denominator], fun E hE => listRule66_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [listRule66.heads]) _ rfl)⟩

theorem listRule66_v2fractional_complex : CRule.HoldsFX listRule66.heads listRule66 .complex :=
  ⟨by simp [Supported, listRule66.heads, Heads.denominator], fun E hE => listRule66_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [listRule66.heads]) _ rfl)⟩

end

/-! The root of `x` whose index is the denominator of `2 n` -/

section

open OSR OSR.Calculus OSR.FractionalPower

/-- The root of `x` whose index is the denominator of `2 n`. -/
theorem rule51_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule51.x rule51.conditions rule51.body rule51.result
      rule51.integrals rule51.substs := by
  refine antiderivSubstHoldsF_twice K A L D (by decide)
    (fun _ hc => (hc _ (List.mem_of_getElem? (i := 1) rfl)).2) fun env v y k j hk hy hd hp hn => ?_
  have hc : ∀ s, s ≠ "x" → Agree I P (Function.update env "x" v) (Function.update env "x" y)
      (.var s) (.var s) := fun s hs =>
    .var ((Function.update_of_ne hs _ _).trans (Function.update_of_ne hs _ _).symm)
  refine .mul_right ?_ (.pow (.app2 .add (hc "a2" (by decide)) (.app2 .mul (hc "b2" (by decide)) hn))
    (hc "p" (by decide)) (by decide))
  intro h
  obtain ⟨d, e⟩ := Agree.pow (.app2 .add (hc "a1" (by decide)) (.app2 .mul (hc "b1" (by decide)) hn))
    (hc "p" (by decide)) (by decide) h
  obtain ⟨d₁, e₁⟩ := hd _ rfl
  have h₀ := K.int_defined y 0 hy
  have h₀' := K.pow_int y 0
  rw [Int.cast_zero] at h₀ h₀'
  obtain ⟨d₂, e₂⟩ := shifted_pow (k := j) (e := .app2 .add (den twice) (.app2 .mul (.int (-1)) (.int 1)))
    K (Function.update_self "x" y env) hy ⟨d₁, trivial, trivial⟩ (by
      simp only [eval_add, eval_mul, eval_int, e₁, hk]
      push_cast
      ring) h₀
  refine ⟨⟨d₂, d⟩, ?_⟩
  rw [eval_mul, e, e₂, h₀', zpow_zero]
  field_simp

theorem rule51_v2fractional_real : CRule.HoldsFX rule51.heads rule51 .real :=
  ⟨by simp [Supported, rule51.heads, Heads.denominator], fun E hE => rule51_substF
    (PowerCalc.realWith E) (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule51.heads]) _ rfl)⟩

theorem rule51_v2fractional_complex : CRule.HoldsFX rule51.heads rule51 .complex :=
  ⟨by simp [Supported, rule51.heads, Heads.denominator], fun E hE => rule51_substF
    (PowerCalc.complexWith E) (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule51.heads]) _ rfl)⟩

end

end OSR.Rubi.S1_1_3_1
