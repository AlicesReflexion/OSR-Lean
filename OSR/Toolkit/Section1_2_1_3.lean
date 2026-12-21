module

public import Mathlib.Basic.Real.Sign
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.Lp41ShiftedPower
public import OSR.Handoff.Lp49AlgebraKernels
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
theorem quadratic_deriv (a b c t : 𝕜) :
    HasDerivAt (fun v => a + b * v + c * v ^ 2) (b + 2 * c * t) t := by
  convert (((hasDerivAt_id' t).const_mul b).const_add a).add
    ((hasDerivAt_pow 2 t).const_mul c) using 1; ring

/-- Off the cut, opposite imaginary signs prevent a wrap in the sum of arguments. -/
theorem opposite_args (x y : ℂ) (hx : x ∈ Complex.slitPlane) (hy : y ∈ Complex.slitPlane)
    (him : x.im * y.im ≤ 0) : x.arg + y.arg ∈ Set.Ioo (-Real.pi) Real.pi := by
  have xpos := Complex.neg_pi_lt_arg x
  have ypos := Complex.neg_pi_lt_arg y
  have xlt := lt_of_le_of_ne (Complex.arg_le_pi x) (Complex.slitPlane_arg_ne_pi hx)
  have ylt := lt_of_le_of_ne (Complex.arg_le_pi y) (Complex.slitPlane_arg_ne_pi hy)
  have sign (w : ℂ) (hw : w ∈ Complex.slitPlane) (hi : w.im ≤ 0) : w.arg ≤ 0 := by
    rcases hi.lt_or_eq with h | h
    · exact (Complex.arg_neg_iff.mpr h).le
    · have hr : 0 < w.re := (Complex.mem_slitPlane_iff.mp hw).resolve_right (not_not_intro h)
      exact (Complex.arg_eq_zero_iff.mpr ⟨hr.le, h⟩).le
  rcases le_total 0 x.im with h | h
  · rcases h.eq_or_lt with h | h
    · have hz := sign x hx h.ge
      exact ⟨by linarith [Complex.arg_nonneg_iff.mpr h.le], by linarith⟩
    · have hy' := sign y hy (nonpos_of_mul_nonpos_right him h)
      exact ⟨by linarith [Complex.arg_nonneg_iff.mpr h.le], by linarith⟩
  · rcases h.lt_or_eq with h | h
    · have hy' := Complex.arg_nonneg_iff.mpr (nonneg_of_mul_nonpos_right him h)
      exact ⟨by linarith, by linarith [sign x hx h.le]⟩
    · have hz := sign x hx h.le
      exact ⟨by linarith [Complex.arg_nonneg_iff.mpr h.ge], by linarith⟩

/-- Set the two affine factors and the quadratic to one, with zero slopes. -/
def constantTrinomial (m p : 𝕜) (s : String) : 𝕜 :=
  if s = "m" then m else if s = "p" then p else if s = "a" ∨ s = "d" ∨ s = "f" then 1 else 0

omit [CharZero 𝕜] in
theorem undefinedConstantRec (I : Interp 𝕜) (F G : Expr) (H : Expr)
    (cs : List Cond) (env : String → 𝕜) (hc : ∀ c ∈ cs, c.Holds I env)
    (src : ∀ z, Defined I (Function.update env "x" z) F)
    (bad : ∀ Φ, ¬ Defined I (recEnv env ["I1"] Φ "x" 0) G) :
    ¬ AntiderivRecHolds I "x" cs F G [("I1", H)] := by
  let k := eval I (Function.update env "x" 0) H
  apply not_antiderivRecHolds_result (ints := [("I1", H)]) env 0 hc
    (Eventually.of_forall src) (fun _ z => k * z) _ (bad _)
  intro i hi
  simp only [List.mem_singleton] at hi
  subst i
  simpa [k] using (hasDerivAt_id' (0:𝕜)).const_mul k

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]
open OSR.Lp47AlgebraWeighted (WeightedStep weightedEnv single scaled)
open OSR.Lp49AlgebraKernels (split_quadratic sumlaw)
open OSR.Lp48AlgebraKernels (proportional)

theorem cancel_positive_zpow (W Q L R : ℂ) (p : ℤ) (hp : 0 < p) (den : L ≠ 0)
    (fac : Q = L * R) : W * Q^p * L⁻¹ = W * R * Q^(p-1) := by
  obtain ⟨_, v⟩ := sumlaw Q (p-1) 1 (by omega) (by omega)
  rw [sub_add_cancel, zpow_one] at v
  calc W * Q^p * L⁻¹ = W * (Q^(p-1) * (L * R)) * L⁻¹ := by rw [← fac]; nth_rw 1 [v]
    _ = W * R * Q^(p-1) := by field_simp

end

end OSR.Toolkit
