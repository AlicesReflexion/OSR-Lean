module

public import OSR.Calculus
public import OSR.Export
public import OSR.Interp
public import OSR.Rule
public import OSR.Toolkit.LocalSimp.Lp50ElementaryExp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp50ElementaryExp_intZ _root_.OSR.Toolkit.lp50ElementaryExp_intTh _root_.OSR.Toolkit.lp50ElementaryExp_intT _root_.OSR.Toolkit.lp50ElementaryExp_intS _root_.OSR.Toolkit.lp50ElementaryExp_intO _root_.OSR.Toolkit.lp50ElementaryExp_intM6 _root_.OSR.Toolkit.lp50ElementaryExp_intM4 _root_.OSR.Toolkit.lp50ElementaryExp_intM3 _root_.OSR.Toolkit.lp50ElementaryExp_intM2 _root_.OSR.Toolkit.lp50ElementaryExp_intM1 _root_.OSR.Toolkit.lp50ElementaryExp_intF _root_.OSR.Toolkit.lp50ElementaryExp_cintZ _root_.OSR.Toolkit.lp50ElementaryExp_cintTh _root_.OSR.Toolkit.lp50ElementaryExp_cintT _root_.OSR.Toolkit.lp50ElementaryExp_cintS _root_.OSR.Toolkit.lp50ElementaryExp_cintO _root_.OSR.Toolkit.lp50ElementaryExp_cintM6 _root_.OSR.Toolkit.lp50ElementaryExp_cintM4 _root_.OSR.Toolkit.lp50ElementaryExp_cintM3 _root_.OSR.Toolkit.lp50ElementaryExp_cintM2 _root_.OSR.Toolkit.lp50ElementaryExp_cintM1 _root_.OSR.Toolkit.lp50ElementaryExp_cintF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem expReduction (a b v : ℂ) (hs : a^2+b^2=0) (hb : b≠0) :
    a*Complex.cos v+b*Complex.sin v = a*Complex.exp (-(a*b⁻¹)*v) := by
  have prod : (a-b*Complex.I)*(a+b*Complex.I)=0 := by
    linear_combination hs - b^2 * Complex.I_sq
  rcases mul_eq_zero.mp prod with ha | ha
  · have eq : a=b*Complex.I := sub_eq_zero.mp ha
    subst a
    have e : -(b*Complex.I*b⁻¹)*v = (-v)*Complex.I := by field_simp
    rw [e,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
    linear_combination b*Complex.sin v*Complex.I_sq
  · have eq : a=-(b*Complex.I) := eq_neg_of_add_eq_zero_left ha
    subst a
    have e : -(-(b*Complex.I)*b⁻¹)*v = v*Complex.I := by field_simp
    rw [e,Complex.exp_mul_I]
    linear_combination b*Complex.sin v*Complex.I_sq

def ExpAdmitsNonzero {K : Type} [NontriviallyNormedField K] (I : Interp K) (r : CRule) (env : String → K) (t : K) : Prop :=
  (∀ c ∈ r.conditions,c.Holds I env) ∧ (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) r.body) ∧
  eval I (Function.update env "x" t) r.body ≠ 0

end

end OSR.Toolkit
