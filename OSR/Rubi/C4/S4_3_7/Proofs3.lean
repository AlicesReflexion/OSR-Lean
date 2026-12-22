module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_3_7.Stated3
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_3_7

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- RUBI 4.3.7 #16, strengthened: `c ≠ 0` and `f ≠ 0` are appended. -/
def rule5_nondegenerate : CRule where
  id := "integration.rubi_4_3_7_r16_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:16"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.fn "ff" (.args [(.var "e"), (.var "f")]))) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "x")) (.var "n")))) (.var "p")) (.pow (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))))]
  independent := ["a", "b", "c", "e", "f", "n", "p"]
  conditions := [.or (.or (.or (.int (.var "n")) (.int (.var "p"))) (.eq (.pow (.var "n") (.int 2)) (.int 4))) (.eq (.pow (.var "n") (.int 2)) (.int 16)),
    .or (.or (.or (.int (.var "n")) (.gt (.var "p") (.int 0))) (.eq (.pow (.var "n") (.int 2)) (.int 4))) (.eq (.pow (.var "n") (.int 2)) (.int 16)),
    .or (.or (.or (.int (.var "p")) (.int (.var "p"))) (.eq (.pow (.var "n") (.int 2)) (.int 4))) (.eq (.pow (.var "n") (.int 2)) (.int 16)),
    .or (.or (.or (.int (.var "p")) (.gt (.var "p") (.int 0))) (.eq (.pow (.var "n") (.int 2)) (.int 4))) (.eq (.pow (.var "n") (.int 2)) (.int 16)),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 204877
  description := "RUBI 4.3.7 #16"
  provenance := migratedList "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:16" "4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p.m#16"

/-- The heads `rule5_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule5_nondegenerate.heads : List OSR.HeadSem := rule5.heads

theorem rule5_nondegenerate_holdsF (K : PowerCalc I P) (A : FunCalc I) (T : TrigStrict I) :
    AntiderivSubstHoldsF I P "x" rule5_nondegenerate.conditions rule5_nondegenerate.body
      rule5_nondegenerate.result rule5_nondegenerate.integrals rule5_nondegenerate.substs := by
  refine antiderivSubstHoldsF_of_local fun env hcs t hF =>
    ⟨env "c" * I.ext.fn "ff" [env "e", env "f"] * (env "f")⁻¹,
      env "c" * (env "f" * (1 + I.tan (env "e" + env "f" * t) ^ 2)) * (I.ext.fn "ff" [env "e", env "f"])⁻¹, ?_⟩
  obtain ⟨hd, hc, h, hf⟩ : (I.ext.fnDefined "ff" [env "e", env "f"] ∧ I.ext.fn "ff" [env "e", env "f"] ≠ 0 ∧ env "c" ≠ 0 ∧
      env "f" ≠ 0) := by
    have h1 := hcs (.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0)) (by simp [rule5_nondegenerate])
    have h2 := hcs (.ne (.var "c") (.int 0)) (by simp [rule5_nondegenerate])
    have h3 := hcs (.ne (.var "f") (.int 0)) (by simp [rule5_nondegenerate])
    simp [CondF, DefinedF, DefinedArgsF, evalF, evalArgsF] at h1 h2 h3
    exact ⟨h1.1, h1.2, h2, h3⟩
  clear hcs
  simp [rule5_nondegenerate, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF,
    substAtF, K.pow_neg_one, K.pow_ofNat] at hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f,
    env "p" = p, env "c" = c, env "n" = n at *
  generalize I.ext.fn "ff" [e, f] = d at *
  obtain ⟨⟨ht, hn⟩, hp⟩ := hF
  have h1 : ∀ v, d * (c * I.tan (e + f * v) * d⁻¹) = c * I.tan (e + f * v) :=
    fun v => by field_simp
  have h2 : ∀ v, c ^ 2 + d ^ 2 * (c * I.tan (e + f * v) * d⁻¹) ^ 2 =
      c ^ 2 * (1 + I.tan (e + f * v) ^ 2) := fun v => by field_simp
  have h3 := A.one_add_tan_sq_ne ht.self_of_nhds
  simp only [h1, h2]
  refine ⟨⟨ht, hd, .inl hc⟩, ((T.tan A ht.self_of_nhds).const_mul c).mul_const _,
    ⟨⟨h, hf, h3⟩, hc⟩, ⟨⟨⟨hd, hn⟩, hp⟩, hd, ?_⟩, ?_, hd, .inl hf⟩
  · filter_upwards [ht] with v h4
    exact .inl (mul_ne_zero (pow_ne_zero 2 h) (A.one_add_tan_sq_ne h4))
  · field_simp

theorem rule5_nondegenerate_v2fractional_real : CRule.HoldsFX rule5_nondegenerate.heads rule5_nondegenerate .real :=
  ⟨by simp [Supported, rule5_nondegenerate.heads, rule5.heads], fun E _ => rule5_nondegenerate_holdsF (PowerCalc.realWith E) (FunCalc.realWith E) (TrigStrict.realWith E)⟩

theorem rule5_nondegenerate_v2fractional_complex : CRule.HoldsFX rule5_nondegenerate.heads rule5_nondegenerate .complex :=
  ⟨by simp [Supported, rule5_nondegenerate.heads, rule5.heads], fun E _ => rule5_nondegenerate_holdsF (PowerCalc.complexWith E) (FunCalc.complexWith E) (TrigStrict.complexWith E)⟩

end

end OSR.Rubi.S4_3_7
