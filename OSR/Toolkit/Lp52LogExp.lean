module

public import OSR.Calculus
public import OSR.Handoff.Lp52LogKernel
public import OSR.Toolkit.Lp40HyperIdentities
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus

theorem scaleC (a b d y : ℂ) (k : ℤ) (e : b*d=(k:ℂ)) (nz : y≠0) :
    Complex.exp (d*(a+b*Complex.log y))=Complex.exp (a*d)*y^k := by
  calc
    _ = Complex.exp (a*d+(k:ℂ)*Complex.log y) := by rw [←e];congr 1;ring
    _ = _ := by rw [Complex.exp_add,Complex.exp_int_mul,Complex.exp_log nz]

theorem scaleR (a b d y : ℝ) (k : ℤ) (e : b*d=(k:ℝ)) (nz : 0<y) :
    Real.exp (d*(a+b*Real.log y))=Real.exp (a*d)*y^k := by
  calc
    _ = Real.exp (a*d+ (k:ℝ)*Real.log y) := by rw [←e];congr 1;ring
    _ = _ := by rw [Real.exp_add,expIntMul,Real.exp_log nz]

end

end OSR.Toolkit
