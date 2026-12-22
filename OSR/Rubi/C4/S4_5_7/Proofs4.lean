module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_5_7.Stated3
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_5_7

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- RUBI 4.5.7 #21, strengthened: `f ≠ 0` is appended. -/
def rule10_nondegenerate : CRule where
  id := "integration.rubi_4_5_7_r21_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:21"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 4)))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .add (.var "a") (.var "b")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 4))) (.pow (.var "x") (.int 4)))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["a", "b", "e", "f", "p"]
  conditions := [.int (.app2 .mul (.int 2) (.var "p")),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 205351
  description := "RUBI 4.5.7 #21"
  provenance := migratedList "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:21" "4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p.m#21"

/-- The heads `rule10_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule10_nondegenerate.heads : List OSR.HeadSem := rule10.heads

theorem rule10_nondegenerate_holdsF (K : PowerCalc I P) (A : FunCalc I) (T : TrigStrict I) :
    AntiderivSubstHoldsF I P "x" rule10_nondegenerate.conditions rule10_nondegenerate.body
      rule10_nondegenerate.result rule10_nondegenerate.integrals rule10_nondegenerate.substs := by
  refine antiderivSubstHoldsF_of_local fun env hcs t hF =>
    ⟨I.ext.fn "ff" [env "e", env "f"] * (env "f")⁻¹,
      env "f" * (1 + I.tan (env "e" + env "f" * t) ^ 2) * (I.ext.fn "ff" [env "e", env "f"])⁻¹, ?_⟩
  simp [rule10_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF,
    substAtF, K.pow_neg_one, K.pow_ofNat] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f,
    env "p" = p at *
  generalize I.ext.fn "ff" [e, f] = c at *
  obtain ⟨-, ⟨hd, hc⟩, hf⟩ := hcs
  obtain ⟨hs, hp⟩ := hF
  have ht : ∀ᶠ v in 𝓝 t, I.tanDefined (e + f * v) := hs.mono fun v => A.sec_defined_iff_tan.1
  have h1 : ∀ v, 1 + c ^ 2 * (I.tan (e + f * v) * c⁻¹) ^ 2 = 1 + I.tan (e + f * v) ^ 2 :=
    fun v => by field_simp
  have h2 : ∀ v, I.tanDefined (e + f * v) →
      a + b + 2 * b * c ^ 2 * (I.tan (e + f * v) * c⁻¹) ^ 2 +
        b * c ^ 4 * (I.tan (e + f * v) * c⁻¹) ^ 4 = a + b * I.fn .sec (e + f * v) ^ 4 := by
    intro v hv
    rw [show I.fn .sec (e + f * v) ^ 4 = (I.fn .sec (e + f * v) ^ 2) ^ 2 by ring,
      ← A.one_add_tan_sq hv]
    field_simp
    ring
  have h3 := A.one_add_tan_sq_ne ht.self_of_nhds
  refine ⟨⟨ht, hd, .inl hc⟩, (T.tan A ht.self_of_nhds).mul_const _, ⟨⟨hf, h3⟩, hc⟩,
    ⟨⟨hd, ?_⟩, hd, ?_⟩, ?_, hd, .inl hf⟩
  · filter_upwards [ht, hp] with v h4 h5
    rwa [h2 v h4]
  · filter_upwards [ht] with v h4
    rw [h1]
    exact .inl (A.one_add_tan_sq_ne h4)
  · rw [h1, h2 t ht.self_of_nhds]
    field_simp

theorem rule10_nondegenerate_v2fractional_real : CRule.HoldsFX rule10_nondegenerate.heads rule10_nondegenerate .real :=
  ⟨by simp [Supported, rule10_nondegenerate.heads, rule10.heads], fun E _ => rule10_nondegenerate_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (TrigStrict.realWith E)⟩

theorem rule10_nondegenerate_v2fractional_complex : CRule.HoldsFX rule10_nondegenerate.heads rule10_nondegenerate .complex :=
  ⟨by simp [Supported, rule10_nondegenerate.heads, rule10.heads], fun E _ => rule10_nondegenerate_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (TrigStrict.complexWith E)⟩

end

end OSR.Rubi.S4_5_7
