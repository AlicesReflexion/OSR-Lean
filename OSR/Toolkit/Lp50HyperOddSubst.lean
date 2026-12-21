module

public import OSR.Calculus
public import OSR.SymDeriv
public import OSR.Toolkit.LocalSimp.Lp50HyperOddSubst
public import OSR.Toolkit.Lp40HyperIdentities
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp50HyperOddSubst_iN2 _root_.OSR.Toolkit.lp50HyperOddSubst_iN1 _root_.OSR.Toolkit.lp50HyperOddSubst_i2 _root_.OSR.Toolkit.lp50HyperOddSubst_i1 _root_.OSR.Toolkit.lp50HyperOddSubst_i0
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem oddExpValue {y n:ℝ} {j:ℤ} (hn:n=2*(j:ℝ)+1) (lo:-1<y) (hi:y<1) :
    Real.exp (n*Real.artanh y)=(1+y)^(j+1)/((1-y)^j*Real.sqrt (1-y^2)) := by
  have P : 0<1+y := by linarith
  have M : 0<1-y := by linarith
  have S : 0<Real.sqrt (1-y^2) := Real.sqrt_pos.mpr (by nlinarith [mul_pos M P])
  have e := evenExpArtanh (n:=2*(j:ℝ)) (k:=j) (by ring) lo hi
  have lin : Real.exp (Real.artanh y) = (1+y)/Real.sqrt (1-y^2) := by
    rw [←Real.cosh_add_sinh,Real.cosh_artanh ⟨lo,hi⟩,Real.sinh_artanh ⟨lo,hi⟩]
    ring
  rw [hn,add_mul,one_mul,Real.exp_add,e,lin,zpow_add_one₀ P.ne']
  field_simp [zpow_ne_zero j M.ne',S.ne']

end

end OSR.Toolkit
