module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Interp
public import OSR.Rule
public import OSR.Toolkit.Lp40Algebra
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem lp40AlgebraFolds_residual (I : Interp K) (cs : List Cond) (F H : Expr)
    (obl : ∀ env : String → K, (∀ g∈cs, g.Holds I env) → ∀ t,
      (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) F) →
      (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) H) ∧
        eval I (Function.update env "x" t) F = eval I (Function.update env "x" t) H) :
    AntiderivRecHolds I "x" cs F (.var "I1") [("I1",H)] := by
  intro env guards t source
  obtain ⟨defined,eq⟩ := obl env guards t source
  refine ⟨?_,?_⟩
  · intro i hi
    simp only [List.mem_singleton] at hi
    subst i
    exact defined
  · intro Φ deriv
    refine ⟨Eventually.of_forall (fun _ => trivial),?_⟩
    rw [eq]
    simpa [eval,recEnv] using deriv ("I1",H) (by simp)

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem r1213c29_proof (I : Interp K) : AntiderivRecHolds I "x"
    r1213c29.conditions r1213c29.body r1213c29.result r1213c29.integrals := by
  apply lp40AlgebraFolds_residual
  intro env guards t source
  have E0 : ((env "b"*env "d")+(env "a"*env "e"))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.var "a") (.var "e"))) (.int (0))) (by simp [r1213c29])).2.2
    simpa [eval] using H
  have E1 : ((env "c"*env "d")+(env "b"*env "e"))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.var "b") (.var "e"))) (.int (0))) (by simp [r1213c29])).2.2
    simpa [eval] using H
  have E2 : env "m"=env "p" := by
    have H := (guards (.eq (.var "m") (.var "p")) (by simp [r1213c29])).2.2
    simpa [eval] using H
  rcases hn : I.toInt? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [r1213c29,Defined,eval,E2,hn] at H
  have vn := (I.toInt?_eq _ _).1 hn
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [r1213c29,Defined,eval,E2,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some 3 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have factor (z:K) : ((env "a"*env "d")+(env "c"*env "e"*(z^3)))=(env "d"+(env "e"*z))*(env "a"+(env "b"*z)+(env "c"*(z^2))) := by
    linear_combination -z*E0-z^2*E1
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    normalise [r1213c29,Defined,eval,E2,hn,hp,i2,i3,i4] at hz
    normalise [r1213c29,Defined,eval,E2,hn,hp,i2,i3,i4,factor,mul_eq_zero] 
    all_goals aesop
  · normalise [r1213c29,Defined,eval,E2,hn,hp,i2,i3,i4,factor,mul_zpow]
    ring

end

end OSR.Toolkit
