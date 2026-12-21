module

public import OSR.Calculus
public import OSR.Interp
public import OSR.Rubi.C1.S1_1_2_5.Stated
public import OSR.Rubi.C1.S1_1_3_4.Stated
public import OSR.Rubi.C1.S1_2_1_2.Stated
public import OSR.Rubi.C1.S1_2_2_4.Stated
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem lp44AlgebraCounterexamples_castN1 (I : Interp K) : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)

theorem lp44AlgebraCounterexamples_cast0 (I : Interp K) : I.toInt? (0:K)=some (0:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)

theorem lp44AlgebraCounterexamples_cast1 (I : Interp K) : I.toInt? (1:K)=some (1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)

theorem lp44AlgebraCounterexamples_cast2 (I : Interp K) : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)

theorem lp44AlgebraCounterexamples_cast4 (I : Interp K) : I.toInt? (4:K)=some (4:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)

theorem lp44AlgebraCounterexamples_realInt (v:ℤ) : intValue? (v:ℝ)=some v := (intValue?_eq _ _).2 rfl

theorem lp44AlgebraCounterexamples_realNeg : intValue? (-1:ℝ)=some (-1) := by simpa using lp44AlgebraCounterexamples_realInt (-1)

theorem lp44AlgebraCounterexamples_realZero : intValue? (0:ℝ)=some 0 := by simpa using lp44AlgebraCounterexamples_realInt 0

theorem lp44AlgebraCounterexamples_realOne : intValue? (1:ℝ)=some 1 := by simpa using lp44AlgebraCounterexamples_realInt 1

theorem lp44AlgebraCounterexamples_realTwo : intValue? (2:ℝ)=some 2 := by norm_cast;exact lp44AlgebraCounterexamples_realInt 2

theorem lp44AlgebraCounterexamples_realFour : intValue? (4:ℝ)=some 4 := by norm_cast;exact lp44AlgebraCounterexamples_realInt 4

/-- Definedness of the original displayed coefficients already implies the appended guard. -/
theorem r1125c10_necessary (I : Interp K) (env : String → K) (ok : Defined I env Rubi.S1_1_2_5.rule10.result) :
    env "d" ≠ 0 := by
  intro zero
  norm_num [Rubi.S1_1_2_5.rule10,Defined,eval,lp44AlgebraCounterexamples_castN1,lp44AlgebraCounterexamples_cast2,zero] at ok

/-- Definedness of the original displayed coefficients already implies the appended guard. -/
theorem r1125c3_necessary (I : Interp K) (env : String → K) (ok : Defined I env Rubi.S1_1_2_5.rule3.result) :
    env "b" ≠ 0 := by
  intro zero
  norm_num [Rubi.S1_1_2_5.rule3,Defined,eval,lp44AlgebraCounterexamples_castN1,lp44AlgebraCounterexamples_cast2,zero] at ok

/-- Definedness of the original displayed coefficients already implies the appended guard. -/
theorem r1224c90_necessary (I : Interp K) (env : String → K) (ok : Defined I env Rubi.S1_2_2_4.rule90.result) :
    env "e" ≠ 0 := by
  intro zero
  norm_num [Rubi.S1_2_2_4.rule90,Defined,eval,lp44AlgebraCounterexamples_castN1,lp44AlgebraCounterexamples_cast2,zero] at ok

/-- Definedness of the original displayed coefficients already implies the appended guard. -/
theorem r1224c89_necessary (I : Interp K) (env : String → K) (ok : Defined I env Rubi.S1_2_2_4.rule89.result) :
    env "e" ≠ 0 := by
  intro zero
  norm_num [Rubi.S1_2_2_4.rule89,Defined,eval,lp44AlgebraCounterexamples_castN1,lp44AlgebraCounterexamples_cast2,zero] at ok

/-- Definedness of the original displayed coefficients already implies the appended guard. -/
theorem r1224c96_necessary (I : Interp K) (env : String → K) (ok : Defined I env Rubi.S1_2_2_4.rule96.result) :
    env "e" ≠ 0 := by
  intro zero
  norm_num [Rubi.S1_2_2_4.rule96,Defined,eval,lp44AlgebraCounterexamples_castN1,lp44AlgebraCounterexamples_cast2,zero] at ok

/-- Definedness of the original displayed coefficients already implies the appended guard. -/
theorem r1212c46_necessary (I : Interp K) (env : String → K) (ok : Defined I env Rubi.S1_2_1_2.rule46.result) :
    env "c" ≠ 0 := by
  intro zero
  norm_num [Rubi.S1_2_1_2.rule46,Defined,eval,lp44AlgebraCounterexamples_castN1,lp44AlgebraCounterexamples_cast2,zero] at ok

/-- Definedness of the original displayed coefficients already implies the appended guard. -/
theorem r1134c55_necessary (I : Interp K) (env : String → K) (ok : Defined I env Rubi.S1_1_3_4.rule55.result) :
    env "b" ≠ 0 := by
  intro zero
  norm_num [Rubi.S1_1_3_4.rule55,Defined,eval,lp44AlgebraCounterexamples_castN1,lp44AlgebraCounterexamples_cast2,zero] at ok

end

end OSR.Toolkit
