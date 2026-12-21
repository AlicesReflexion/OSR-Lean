module

public import OSR.Handoff.Lp47AlgebraWeighted
public import OSR.Interp
public import OSR.Toolkit.Lp50HyperProducts
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem exp_base (sh ch exp : K → K) (plus : ∀ t, ch t+sh t=exp t)
    (minus : ∀ t, ch t-sh t=exp (-t)) (a b t : K) (sq : a^2=b^2) (hb : b≠0) :
    a*ch t+b*sh t=a*exp (a*b⁻¹*t) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h|h <;> subst a
  · rw [mul_inv_cancel₀ hb,one_mul,←plus];ring
  · rw [show -b*b⁻¹=(-1:K) by rw [neg_mul,mul_inv_cancel₀ hb],neg_one_mul,←minus];ring

theorem lp50HyperExp_necessary (I : Interp K) (env : String → K) (x : K)
    (h : Defined I (Function.update env "x" x) lp50HyperProducts_residual) : env "b"≠0 := by
  obtain ⟨_,_,j,hj,hneg⟩ := h.2.1.2.1.2
  have ie : I.toInt? (-1:K)=some (-1) := by simpa using I.toInt?_cast (-1)
  simp [eval,ie] at hj
  subst j
  simpa [eval] using hneg (by decide)

end

end OSR.Toolkit
