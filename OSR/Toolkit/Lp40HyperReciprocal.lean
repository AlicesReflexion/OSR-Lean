module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Interp
public import OSR.Toolkit.Lp40HyperBase
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Statements.Lp40HyperRules

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K:Type} [NontriviallyNormedField K] (I:Interp K) (E:String → K)

abbrev leftArg := Statements.lp40HyperRules_pow (Statements.lp40HyperRules_mul (.var "c") (Statements.lp40HyperRules_pow (.var "x") (.var "n"))) (.int (-1))

abbrev rightArg := Statements.lp40HyperRules_mul (Statements.lp40HyperRules_pow (.var "x") (Statements.lp40HyperRules_mul (.int (-1)) (.var "n"))) (Statements.lp40HyperRules_pow (.var "c") (.int (-1)))

theorem inverseRel : Rel I E leftArg rightArg := by
  intro source
  have hm : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  rcases hv : I.toInt? (E "n") with _ | k
  · simp [Defined,eval,hv] at source
  have neg : I.toInt? (-(E "n"))=some (-k) := (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hv]; push_cast; rfl)
  simp [Defined,eval,hv,hm] at source
  have nz : 0 < k → E "x"≠0 := by
    intro pos eq; have h := source.2.2
    rw [eq,zero_zpow k pos.ne'] at h
    exact h rfl
  simp [Defined,eval,hv,hm,neg,source.2.1]
  exact nz

theorem atanRel : Rel I E (Statements.lp40HyperRules_atan leftArg) (Statements.lp40HyperRules_atan rightArg) := by
  rintro ⟨hl,hd⟩
  obtain ⟨hr,eq⟩ := inverseRel I E hl
  exact ⟨⟨hr,eq ▸ hd⟩,congrArg I.arctan eq⟩

end

end OSR.Toolkit
