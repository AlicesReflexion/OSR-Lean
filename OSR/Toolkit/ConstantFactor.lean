module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Interp
public import OSR.Rewrite
public import OSR.Rubi.C1.S1_2_1_2.Stated
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Statements.ConstantFactor
public import OSR.Toolkit.Statements.LinearParts
public import OSR.Toolkit.Statements.MixedTransfer

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem extract (C : Calc I) (cs : List Cond) (H T K : Expr)
    (hk : "x" ∉ K.varList ∧ ∀ h ∈ ["I1"], h ∉ K.varList)
    (ok : ∀ env, Defined I env H → Ok C "x" env H)
    (constant : ∀ env : String → 𝕜, (∀ c ∈ cs, c.Holds I env) → ∀ t,
      (Defined I (Function.update env "x" t) T → Defined I env K) ∧
      eval I (Function.update env "x" t) T = eval I env K) :
    AntiderivRecHolds I "x" cs (.app2 .mul H T) (.app2 .mul K (.var "I1")) [("I1", H)] := by
  refine antiderivRec_lin1 C _ H K hk ?_
  intro env hcs t hF
  have h := hF.self_of_nhds
  rw [Defined] at h
  obtain ⟨hd, he⟩ := constant env hcs t
  exact ⟨hd h.2, ok _ h.1, h.1, by rw [eval, he, mul_comm]⟩

theorem constantQuadratic (env : String → 𝕜)
    (hc : ∀ c ∈ Rubi.S1_2_1_2.rule1_constant.conditions, c.Holds I env) (t : 𝕜) :
    (Defined I (Function.update env "x" t) Statements.quadratic → Defined I env Statements.constantFactor_scalar) ∧
    eval I (Function.update env "x" t) Statements.quadratic = eval I env Statements.constantFactor_scalar := by
  have h := hc Rubi.S1_2_1_2.rule1_constant.conditions[0]! (by simp [Rubi.S1_2_1_2.rule1_constant])
  have hz := hc (.eq (.var "c") (.int 0)) (by simp [Rubi.S1_2_1_2.rule1_constant])
  have two : I.toInt? (2 : 𝕜) = some 2 := (I.toInt?_eq _ _).mpr (by simp)
  norm_num [Cond.Holds, Defined, eval] at hz
  norm_num [Rubi.S1_2_1_2.rule1_constant, Cond.Holds, Defined, eval, two, hz] at h
  norm_num [Statements.quadratic, Statements.constantFactor_scalar, Statements.linearParts_affine, Defined, eval, two, hz, h]

end

end OSR.Toolkit
