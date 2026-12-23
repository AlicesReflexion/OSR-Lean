module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_3_4.Stated3
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.AffineSubstitution
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_3_4

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule2_holdsF (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" rule2.conditions rule2.body rule2.result rule2.integrals rule2.substs := by
  refine antiderivSubstHoldsF_of_local fun env hcs t hF => ⟨(env "u1")⁻¹, env "u1", ?_⟩
  have h1 : env "u1" ≠ 0 := by
    simpa [CondF, DefinedF, evalF] using hcs (.ne (.var "u1") (.int 0)) (by simp [rule2])
  have h2 : ∀ v, env "u1" * v * (env "u1")⁻¹ = v := fun v => by field_simp
  simp [rule2, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF, substAtF, K.pow_neg_one, h1, h2]
    at hF ⊢
  refine ⟨by simpa using hasStrictDerivAt_affine 0 (env "u1") t, by tauto, ?_⟩
  field_simp

theorem rule2_v2fractional_real : CRule.HoldsFX rule2.heads rule2 .real :=
  ⟨by simp [Supported, rule2.heads, Heads.polyQ], fun E _ => rule2_holdsF (PowerCalc.realWith E)⟩

theorem rule2_v2fractional_complex : CRule.HoldsFX rule2.heads rule2 .complex :=
  ⟨by simp [Supported, rule2.heads, Heads.polyQ], fun E _ => rule2_holdsF (PowerCalc.complexWith E)⟩

theorem rule4_holdsF (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals rule4.substs := by
  refine antiderivSubstHoldsF_of_local fun env hcs t hF => ⟨(env "u1")⁻¹, env "u1", ?_⟩
  have h1 : env "u1" ≠ 0 := by
    simpa [CondF, DefinedF, evalF] using hcs (.ne (.var "u1") (.int 0)) (by simp [rule4])
  have h2 : ∀ v, env "u1" * v * (env "u1")⁻¹ = v := fun v => by field_simp
  simp [rule4, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF, substAtF, K.pow_neg_one, h1, h2]
    at hF ⊢
  refine ⟨by simpa using hasStrictDerivAt_affine 0 (env "u1") t, by tauto, ?_⟩
  field_simp

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨by simp [Supported, rule4.heads, Heads.polyQ, Heads.exponent], fun E _ => rule4_holdsF (PowerCalc.realWith E)⟩

theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨by simp [Supported, rule4.heads, Heads.polyQ, Heads.exponent], fun E _ => rule4_holdsF (PowerCalc.complexWith E)⟩

theorem rule6_holdsF (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" rule6.conditions rule6.body rule6.result rule6.integrals rule6.substs := by
  refine antiderivSubstHoldsF_of_local fun env hcs t hF => ⟨(env "u1")⁻¹, env "u1", ?_⟩
  have h1 : env "u1" ≠ 0 := by
    simpa [CondF, DefinedF, evalF] using hcs (.ne (.var "u1") (.int 0)) (by simp [rule6])
  have h2 : ∀ v, env "u1" * v * (env "u1")⁻¹ = v := fun v => by field_simp
  simp [rule6, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF, substAtF, K.pow_neg_one, h1, h2]
    at hF ⊢
  refine ⟨by simpa using hasStrictDerivAt_affine 0 (env "u1") t, by tauto, ?_⟩
  field_simp

theorem rule6_v2fractional_real : CRule.HoldsFX rule6.heads rule6 .real :=
  ⟨by simp [Supported, rule6.heads, Heads.polyQ, Heads.exponent], fun E _ => rule6_holdsF (PowerCalc.realWith E)⟩

theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex :=
  ⟨by simp [Supported, rule6.heads, Heads.polyQ, Heads.exponent], fun E _ => rule6_holdsF (PowerCalc.complexWith E)⟩

theorem rule10_holdsF (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" rule10.conditions rule10.body rule10.result rule10.integrals rule10.substs := by
  refine antiderivSubstHoldsF_of_local fun env hcs t hF => ⟨(env "u1")⁻¹, env "u1", ?_⟩
  have h1 : env "u1" ≠ 0 := by
    simpa [CondF, DefinedF, evalF] using hcs (.ne (.var "u1") (.int 0)) (by simp [rule10])
  have h2 : ∀ v, env "u1" * v * (env "u1")⁻¹ = v := fun v => by field_simp
  simp [rule10, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF, substAtF, K.pow_neg_one, h1, h2]
    at hF ⊢
  refine ⟨by simpa using hasStrictDerivAt_affine 0 (env "u1") t, by tauto, ?_⟩
  field_simp

theorem rule10_v2fractional_real : CRule.HoldsFX rule10.heads rule10 .real :=
  ⟨by simp [Supported, rule10.heads, Heads.polyQ], fun E _ => rule10_holdsF (PowerCalc.realWith E)⟩

theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex :=
  ⟨by simp [Supported, rule10.heads, Heads.polyQ], fun E _ => rule10_holdsF (PowerCalc.complexWith E)⟩

end

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule1_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule1.x rule1.conditions rule1.body rule1.result
      rule1.integrals rule1.substs :=
  antiderivSubstHoldsF_affine K "g" "h" (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i
  := 2) rfl)))
    fun env hc hb v => .app2 _ (.pow .linear_self (.var rfl) (by decide)) (.pow (.fn _ (.cons
    (.unshift K hb) .nil)) (.var rfl) (by decide))

theorem rule1_v2fractional_real : CRule.HoldsFX rule1.heads rule1 .real :=
  ⟨by simp [Supported, rule1.heads, Heads.polyQ], fun E _ =>
    rule1_substF (PowerCalc.realWith E) (Toolkit.PowerAlg.realWith E)⟩

theorem rule1_v2fractional_complex : CRule.HoldsFX rule1.heads rule1 .complex :=
  ⟨by simp [Supported, rule1.heads, Heads.polyQ], fun E _ =>
    rule1_substF (PowerCalc.complexWith E) (Toolkit.PowerAlg.complexWith E)⟩

theorem rule3_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule3.x rule3.conditions rule3.body rule3.result
      rule3.integrals rule3.substs :=
  antiderivSubstHoldsF_affine K "g" "h" (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i
  := 4) rfl)))
    fun env hc hb v => .app2 _ (.app2 _ (.pow .linear_self (.var rfl) (by decide)) (.pow (.fn _
    (.cons (.unshift K hb) .nil)) (.var rfl) (by decide))) (.pow (.fn _ (.cons (.unshift K hb)
    .nil)) (.var rfl) (by decide))

theorem rule3_v2fractional_real : CRule.HoldsFX rule3.heads rule3 .real :=
  ⟨by simp [Supported, rule3.heads, Heads.polyQ, Heads.exponent], fun E _ =>
    rule3_substF (PowerCalc.realWith E) (Toolkit.PowerAlg.realWith E)⟩

theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  ⟨by simp [Supported, rule3.heads, Heads.polyQ, Heads.exponent], fun E _ =>
    rule3_substF (PowerCalc.complexWith E) (Toolkit.PowerAlg.complexWith E)⟩

theorem rule5_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule5.x rule5.conditions rule5.body rule5.result
      rule5.integrals rule5.substs :=
  antiderivSubstHoldsF_affine K "g" "h" (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i
  := 6) rfl)))
    fun env hc hb v => .app2 _ (.app2 _ (.app2 _ (.pow .linear_self (.var rfl) (by decide)) (.pow
    (.fn _ (.cons (.unshift K hb) .nil)) (.var rfl) (by decide))) (.pow (.fn _ (.cons (.unshift K
    hb) .nil)) (.var rfl) (by decide))) (.pow (.fn _ (.cons (.unshift K hb) .nil)) (.var rfl) (by
    decide))

theorem rule5_v2fractional_real : CRule.HoldsFX rule5.heads rule5 .real :=
  ⟨by simp [Supported, rule5.heads, Heads.polyQ, Heads.exponent], fun E _ =>
    rule5_substF (PowerCalc.realWith E) (Toolkit.PowerAlg.realWith E)⟩

theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  ⟨by simp [Supported, rule5.heads, Heads.polyQ, Heads.exponent], fun E _ =>
    rule5_substF (PowerCalc.complexWith E) (Toolkit.PowerAlg.complexWith E)⟩

theorem rule9_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule9.x rule9.conditions rule9.body rule9.result
      rule9.integrals rule9.substs :=
  antiderivSubstHoldsF_affine K "g" "h" (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i
  := 2) rfl)))
    fun env hc hb v => .app2 _ (.pow .linear_self (.var rfl) (by decide)) (.pow (.fn _ (.cons
    (.unshift K hb) .nil)) (.var rfl) (by decide))

theorem rule9_v2fractional_real : CRule.HoldsFX rule9.heads rule9 .real :=
  ⟨by simp [Supported, rule9.heads, Heads.polyQ], fun E _ =>
    rule9_substF (PowerCalc.realWith E) (Toolkit.PowerAlg.realWith E)⟩

theorem rule9_v2fractional_complex : CRule.HoldsFX rule9.heads rule9 .complex :=
  ⟨by simp [Supported, rule9.heads, Heads.polyQ], fun E _ =>
    rule9_substF (PowerCalc.complexWith E) (Toolkit.PowerAlg.complexWith E)⟩

end

end OSR.Rubi.S1_3_4
