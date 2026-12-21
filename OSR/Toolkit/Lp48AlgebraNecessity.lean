module

public import OSR.Calculus
public import OSR.Interp
public import OSR.Rubi.C1.S1_2_1_1.Stated
public import OSR.Rubi.C1.S1_2_2_1.Stated
public import OSR.Rubi.C1.S1_4_1.Stated
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus
variable {K : Type} [NontriviallyNormedField K]

theorem neg (I : Interp K) : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)

theorem r141c52_necessary (I : Interp K) (env : String → K) (hd : Defined I env Rubi.S1_4_1.rule52.integrals[0].2) :
    env "b" ≠ 0 := by
  intro zero
  simp [Rubi.S1_4_1.rule52,Defined,eval,neg,zero] at hd

theorem r141c53_necessary (I : Interp K) (env : String → K) (hd : Defined I env Rubi.S1_4_1.rule53.integrals[0].2) :
    env "b" ≠ 0 := by
  intro zero
  simp [Rubi.S1_4_1.rule53,Defined,eval,neg,zero] at hd

theorem pole (I : Interp K) (env : String → K)
    (hd : Defined I env Rubi.S1_2_1_1.rule1.result) : env "c" ≠ 0 ∨ env "p" = 0 := by
  by_cases hc : env "c"=0
  · right
    cases hp : I.toInt? (env "p") with
    | none => simp [Rubi.S1_2_1_1.rule1,Defined,eval,neg,hp] at hd
    | some j =>
      have v := (I.toInt?_eq _ _).1 hp
      by_cases hj : j=0
      · simpa [hj] using v
      · simp [Rubi.S1_2_1_1.rule1,Defined,eval,neg,hp,hc,zero_zpow _ hj] at hd
  · exact Or.inl hc

theorem r1211c1_necessary (I : Interp K) (env : String → K) :
    Defined I env Rubi.S1_2_1_1.rule1.result → env "c" ≠ 0 ∨ env "p" = 0 := pole I env

theorem r1221c3_necessary (I : Interp K) (env : String → K) :
    Defined I env Rubi.S1_2_2_1.rule3.result → env "c" ≠ 0 ∨ env "p" = 0 := pole I env

end

end OSR.Toolkit
