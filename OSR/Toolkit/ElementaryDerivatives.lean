module

public import OSR.Toolkit.MathlibImports
public import OSR.FractionalPower.Functions

@[expose] public section
noncomputable section

/-! Derivatives of `a + b x`, `a + b x²`, and of `exp`, `sin`, `cos`, and `ln` of a function, for both domains; where a power is defined near a point; the tactic `deriv_sum` for a sum of products. -/

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem linear_deriv {b t : 𝕜} : HasDerivAt (fun v => b * v) b t := by
  simpa using (hasDerivAt_id' t).const_mul b

theorem affine_deriv' {a b t : 𝕜} : HasDerivAt (fun v => a + b * v) b t :=
  linear_deriv.const_add a

theorem square_deriv' {a b t : 𝕜} : HasDerivAt (fun v => a + b * v ^ 2) (b * (2 * t)) t := by
  simpa using ((hasDerivAt_pow 2 t).const_mul b).const_add a

theorem exp_comp (C : FunCalc I) {u : 𝕜 → 𝕜} {u' t : 𝕜} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun v => I.exp (u v)) (I.exp (u t) * u') t := (C.exp (u t)).comp t hu

theorem exp_inv_comp (C : FunCalc I) {u : 𝕜 → 𝕜} {u' t : 𝕜} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun v => (I.exp (u v))⁻¹) (-((I.exp (u t))⁻¹ * u')) t :=
  ((exp_comp C hu).fun_inv (C.exp_ne _)).congr_deriv (by
    have := C.exp_ne (u t)
    field_simp)

theorem sin_comp (C : FunCalc I) {u : 𝕜 → 𝕜} {u' t : 𝕜} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun v => I.sin (u v)) (I.cos (u t) * u') t := (C.sin (u t)).comp t hu

theorem cos_comp (C : FunCalc I) {u : 𝕜 → 𝕜} {u' t : 𝕜} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun v => I.cos (u v)) (-I.sin (u t) * u') t := (C.cos (u t)).comp t hu

theorem exp_of_sub (C : FunCalc I) {u v w : 𝕜} (h : w = u - v) :
    I.exp w = I.exp u * (I.exp v)⁻¹ := by rw [h, sub_eq_add_neg, C.exp_add, C.exp_neg]

theorem exp_of_add (C : FunCalc I) {u v w : 𝕜} (h : w = u + v) :
    I.exp w = I.exp u * I.exp v := by rw [h, C.exp_add]

/-- `(ln (c xⁿ))' = n/x`. -/
theorem ln_pow_deriv (K : PowerCalc I P) (L : LogCalc I) {c n t : 𝕜} (hp : P.powDefined t n)
    (hl : I.lnDefined (c * P.pow t n)) :
    HasDerivAt (fun v => I.ln (c * P.pow v n)) (n * t⁻¹) t := by
  have h0 := L.ln_ne _ hl
  refine ((L.ln _ hl).comp t ((K.hasDerivAt_var hp).const_mul c)).congr_deriv ?_
  have h1 := left_ne_zero_of_mul h0
  have h2 := right_ne_zero_of_mul h0
  have h3 := K.ne_zero _ _ hp
  field_simp

/-- The derivative of a sum of products of functions whose derivatives are hypotheses; the value is
left to prove. -/
macro "deriv_sum" : tactic => `(tactic| (
  apply HasDerivAt.congr_deriv
  on_goal 1 =>
    repeat' first
      | assumption
      | exact hasDerivAt_const _ _
      | apply HasDerivAt.fun_add
      | apply HasDerivAt.fun_neg
      | apply HasDerivAt.fun_mul
      | apply HasDerivAt.fun_pow))

/-- Conjunctions and disjunctions of hypotheses. -/
macro "from_hyps" : tactic => `(tactic|
  repeat' first | assumption | apply And.intro | apply Or.inl)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
macro "deriv_sum" : tactic => `(tactic| (
  apply HasDerivAt.congr_deriv
  on_goal 1 =>
    repeat' first
      | assumption
      | exact hasDerivAt_const _ _
      | apply HasDerivAt.fun_add
      | apply HasDerivAt.fun_neg
      | apply HasDerivAt.fun_mul
      | apply HasDerivAt.fun_pow))
macro "from_hyps" : tactic => `(tactic|
  repeat' first | assumption | apply And.intro | apply Or.inl)

/-- `m` is defined at `t ≠ 0`, so are the integer shifts of `m`. -/
theorem defined_near (K : PowerCalc I P) {u : 𝕜 → 𝕜} {m p t : 𝕜} (k : ℤ)
    (h : ∀ᶠ v in 𝓝 t, P.powDefined (u v) m) (e : p = m + k) :
    ∀ᶠ v in 𝓝 t, P.powDefined (u v) p := h.mono fun _ h => K.defined_of_eq k h e

theorem defined_nhds (K : PowerCalc I P) {u p : 𝕜} (h : P.powDefined u p) :
    ∀ᶠ w in 𝓝 u, P.powDefined w p := by
  simpa using K.defined_affine_nhds (a := 0) (b := 1) (u := u) (p := p) (by simpa using h)

end

end OSR.Toolkit
