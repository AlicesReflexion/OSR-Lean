module

public import OSR.Calculus
public import OSR.Interp
public import OSR.SymDeriv
public import OSR.Toolkit.LocalSimp.Lp50HyperRefutations
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.notNegHalf _root_.OSR.Toolkit.notNegHalfDiv _root_.OSR.Toolkit.notHalf _root_.OSR.Toolkit.notHalfDiv _root_.OSR.Toolkit.lp50HyperRefutations_iN2 _root_.OSR.Toolkit.lp50HyperRefutations_iN1 _root_.OSR.Toolkit.lp50HyperRefutations_i2 _root_.OSR.Toolkit.lp50HyperRefutations_i1 _root_.OSR.Toolkit.lp50HyperRefutations_i0
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

def lp50HyperRefutations_zeroScale (k:String) : ℝ := if k="c" ∨ k="e" ∨ k="b" then 0 else if k="q" then -2 else 1

theorem oddHalfIncompatible (n:ℝ) {j k:ℤ} (hj:intValue? ((n-1)*2⁻¹)=some j)
    (hk:intValue? (n*2⁻¹)=some k) : False := by
  have a := (intValue?_eq _ _).1 hj
  have b := (intValue?_eq _ _).1 hk
  have hi : (2:ℤ)*(k-j)=1 := by exact_mod_cast (show (2:ℝ)*((k:ℝ)-(j:ℝ))=1 by linarith)
  omega

end

end OSR.Toolkit
