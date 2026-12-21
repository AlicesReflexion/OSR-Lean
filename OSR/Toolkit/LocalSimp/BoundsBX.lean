module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem int_neg2 {K : Type} [Field K] [CharZero K] :
    intValue? (-2 : K) = some (-2 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem int_neg1 {K : Type} [Field K] [CharZero K] :
    intValue? (-1 : K) = some (-1 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem int_0 {K : Type} [Field K] [CharZero K] :
    intValue? (0 : K) = some (0 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem int_1 {K : Type} [Field K] [CharZero K] :
    intValue? (1 : K) = some (1 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem int_2 {K : Type} [Field K] [CharZero K] :
    intValue? (2 : K) = some (2 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem int_3 {K : Type} [Field K] [CharZero K] :
    intValue? (3 : K) = some (3 : ℤ) := (intValue?_eq _ _).2 (by norm_num)

end

end OSR.Toolkit
