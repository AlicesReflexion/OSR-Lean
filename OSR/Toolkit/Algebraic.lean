module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Basic.Real.Sign
public import Mathlib.Tactic
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.FractionalPower.RealCounterexample
public import OSR.IntegrationNum1.Provenance
public import OSR.RecLin
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! Lemmas shared by the proofs of the algebraic sections. -/

namespace OSR.WeightedTrinomial

section
variable {K : Type*} [NontriviallyNormedField K]

theorem shift (z : K) (k : ℤ) (hz : z ≠ 0 ∨ 0 ≤ k) : z^(k+1) = z^k*z := by
  rcases hz with h | h
  · exact zpow_add_one₀ h k
  · lift k to ℕ using h
    rw [show (k:ℤ)+1 = ((k+1:ℕ):ℤ) by simp, zpow_natCast, zpow_natCast, pow_succ]

theorem derivative (t a b c h k A : K) (m n p : ℤ) (target : K)
    (hh : h ≠ 0) (hA : A ≠ 0) (ht : t ≠ 0 ∨ 0 ≤ n)
    (hx : h*t ≠ 0 ∨ 0 ≤ m) (hq : a+b*t^n+c*(t^n)^2 ≠ 0 ∨ 0 ≤ p)
    (hc : let y := t^n
      k*(((m:K)+1)*(a+b*y+c*y^2)+((p:K)+1)*(b+2*c*y)*(n:K)*y) = A*target) :
    HasDerivAt (fun w : K => k*(h*w)^(m+1)*(a+b*w^n+c*(w^n)^2)^(p+1)*(A*h)⁻¹)
      ((h*t)^m * target * (a+b*t^n+c*(t^n)^2)^p) t := by
  let y := t^n
  let v := (n:K)*t^(n-1)
  let Q := a+b*y+c*y^2
  have hy : HasDerivAt (fun w : K => w^n) v t := hasDerivAt_zpow n t ht
  have hdQ : HasDerivAt (fun w : K => a+b*w^n+c*(w^n)^2)
      (b*v+c*(2*y*v)) t := by
    apply (((hy.const_mul b).const_add a).fun_add ((hy.pow 2).const_mul c)).congr_deriv
    simp [y]
  have dp := (hasDerivAt_zpow (p+1) Q (hq.imp_right (by omega))).comp t hdQ
  have dm := (hasDerivAt_zpow (m+1) (h*t) (hx.imp_right (by omega))).comp t
    ((hasDerivAt_id t).const_mul h)
  apply (((dm.const_mul k).mul dp).mul_const (A*h)⁻¹).congr_deriv
  have tv : t*v = (n:K)*y := by
    by_cases hz : t = 0
    · subst t
      by_cases hn : n = 0 <;> simp [v,y,hn,zero_zpow_eq]
    · have he : t^(n-1)*t=t^n := by simpa using (zpow_add_one₀ hz (n-1)).symm
      dsimp [v,y]
      linear_combination (n:K)*he
  change (k*((((m+1:ℤ):K)*(h*t)^((m+1)-1))*(h*1))*Q^(p+1) +
    k*(h*t)^(m+1)*(((((p+1:ℤ):K)*Q^((p+1)-1))*(b*v+c*(2*y*v)))))*(A*h)⁻¹ =
    (h*t)^m * target * Q^p
  rw [shift Q p hq, shift (h*t) m hx]
  simp only [add_sub_cancel_right, Int.cast_add, Int.cast_one, mul_one]
  field_simp [hA, hh]
  dsimp only [Q] at *
  linear_combination (h*t)^m*(a+b*y+c*y^2)^p*hc +
    k*(h*t)^m*(a+b*y+c*y^2)^p*((p:K)+1)*(b+2*c*y)*tv

end

end OSR.WeightedTrinomial

namespace OSR.Lp42OddWeight

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

def lowerHalf := Expr.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))

theorem lower (I : Interp K) (env : String → K) (h : Cond.Holds I env (.int lowerHalf)) :
    ∃ j:ℤ, env "m" = (2*j+1:ℤ) ∧ I.toInt? ((env "m" + -1)*(2:K)⁻¹) = some j := by
  obtain ⟨j,hj⟩ := h.2
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have half : I.toInt? ((env "m" + -1)*(2:K)⁻¹)=some j := by simpa [lowerHalf,eval,im] using hj
  have v := (I.toInt?_eq _ _).1 half
  refine ⟨j,?_,half⟩
  push_cast
  field_simp at v
  linear_combination v

omit [CharZero K] in
theorem stable_domain {a : K → K} {t : K} {test : Prop} (hu : ContinuousAt a t)
    (ok : test → a t ≠ 0) : ∀ᶠ u in 𝓝 t, test → a u ≠ 0 := by
  by_cases holds : test
  · filter_upwards [hu.tendsto.eventually (eventually_ne_nhds (ok holds))] with u good
    exact fun _ => good
  · exact Eventually.of_forall (fun _ bad => (holds bad).elim)

end

end OSR.Lp42OddWeight

namespace OSR.Lp42SquareSubstitution

section
open OSR OSR.Calculus Filter Topology

abbrev square := Expr.pow (.var "x") (.int 2)

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

omit [CharZero K] in
theorem square_subst (I : Interp K) (cs : List Cond) (F H C : Expr)
    (constant : ∀ env Φ z,
      let e := substEnv I env ["I1"] [("I1",square)] Φ "x" z
      (Defined I e C ↔ Defined I env C) ∧ eval I e C = eval I env C)
    (work : ∀ env, (∀ g ∈ cs, g.Holds I env) → ∀ t,
      (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) F) →
      (∀ᶠ u in 𝓝 (t^2), Defined I (Function.update env "x" u) H) ∧ Defined I env C ∧
      eval I env C * (eval I (Function.update env "x" (t^2)) H * (2*t)) =
        eval I (Function.update env "x" t) F) :
    AntiderivSubstHolds I "x" cs F (.app2 .mul C (.var "I1")) [("I1",H)] [("I1",square)] := by
  intro env guards t source
  obtain ⟨near,coeff,identity⟩ := work env guards t source
  have it : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have sub (z:K) : substAt I env [("I1",square)] "x" "I1" z = z^2 := by simp [substAt,eval,it]
  constructor
  · intro i mem
    simp only [List.mem_singleton] at mem
    subst i
    refine ⟨?_,?_⟩
    · filter_upwards with z
      intro g eq
      simp only [List.lookup_cons_self,Option.some.injEq] at eq
      subst g
      simp [Defined,eval,it]
    · simpa only [sub] using near
  · intro Φ slope
    have d := slope ("I1",H) (by simp)
    change HasDerivAt (Φ "I1") (eval I (Function.update env "x" (substAt I env [("I1",square)] "x" "I1" t)) H) (substAt I env [("I1",square)] "x" "I1" t) at d
    rw [sub] at d
    refine ⟨?_,?_⟩
    · filter_upwards with z
      exact ⟨(constant env Φ z).1.mpr coeff,trivial⟩
    · have h := (d.comp t (hasDerivAt_pow 2 t)).const_mul (eval I env C)
      convert h using 1
      · funext z
        change eval I (substEnv I env ["I1"] [("I1",square)] Φ "x" z) C * _ = _
        rw [(constant env Φ z).2]
        simp [eval,substEnv,sub]
        exact Or.inl rfl
      · simpa using identity.symm

omit [CharZero K] in
/-- The guard on (m±1)/2 fixes the monomial weight to an odd integer. -/
theorem weight (j : ℤ) (t:K) (dom : 2*j+1<0 → t≠0) : (t^2)^j * t = t^(2*j+1) := by
  have sq : (t^2)^j=t^(2*j) := by rw [zpow_mul];norm_num
  rw [sq]
  by_cases hn : t=0
  · have hj : 0≤j := by by_contra! h; exact dom (by omega) hn
    lift j to ℕ using hj with k
    change t^((2*k:ℕ):ℤ)*t=t^((2*k+1:ℕ):ℤ)
    rw [zpow_natCast,zpow_natCast,pow_succ]
  · rw [zpow_add₀ hn];simp

end

end OSR.Lp42SquareSubstitution

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem holds_of_residual_obligations (I : Interp K) (cs : List Cond) (F H : Expr)
    (obl : ∀ env : String → K, (∀ g∈cs, g.Holds I env) → ∀ t,
      (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) F) →
      (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) H) ∧
        eval I (Function.update env "x" t) F = eval I (Function.update env "x" t) H) :
    AntiderivRecHolds I "x" cs F (.var "I1") [("I1",H)] := by
  intro env guards t source
  obtain ⟨defined,eq⟩ := obl env guards t source
  refine ⟨?_,?_⟩
  · intro i hi
    simp only [List.mem_singleton] at hi
    subst i
    exact defined
  · intro Φ deriv
    refine ⟨Eventually.of_forall (fun _ => trivial),?_⟩
    rw [eq]
    simpa [eval,recEnv] using deriv ("I1",H) (by simp)

end

section
open OSR OSR.Calculus Filter Topology

abbrev inverseVar := Expr.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))

abbrev negativeHole := Expr.app2 .mul (.int (-1)) (.var "I1")

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic

theorem splitInt (k : ℤ) : intValue? ((k:ℝ)+1/2)=none := by
  cases h : intValue? ((k:ℝ)+1/2) with
  | none => rfl
  | some v =>
    have hv := (intValue?_eq _ _).1 h
    have low : k<v := by exact_mod_cast (show (k:ℝ)<v by linarith)
    have high : v<k+1 := by exact_mod_cast (show (v:ℝ)<k+1 by linarith)
    omega

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic

theorem openNonzero {f : ℝ → ℝ} {t : ℝ}
    (h : ContinuousAt f t) (p : f t ≠ 0) : ∀ᶠ u in 𝓝 t, f u ≠ 0 :=
  h.eventually_ne p

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem hasDerivAt_pow_even_quadratic {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    {a c t p : 𝕜} (h : P.powDefined (a + c * t ^ 2) p) :
    HasDerivAt (fun v => P.pow (a + c * v ^ 2) p)
      (p * P.pow (a + c * t ^ 2) p * (c * (2 * t)) / (a + c * t ^ 2)) t := by
  refine K.hasDerivAt_comp' (f := fun v => a + c * v ^ 2) h ?_
  simpa using ((hasDerivAt_pow 2 t).const_mul c).const_add a

end

end OSR.Toolkit

namespace OSR.Lp48AlgebraKernels

section
open OSR OSR.Calculus
variable {K : Type*} [Field K]

theorem twice (x : K) (j : ℤ) : x^(2*j)=(x^j)^2 := by
  rw [mul_comm (2:ℤ),zpow_mul]
  norm_num

/-- Collapse conjugate linear factors with vanishing middle coefficient. -/
theorem conjugates (a b c d X : K) (relation : c*b+a*d=0) :
    (a+b*X)*(c+d*X)=a*c+b*d*X^2 := by linear_combination X*relation

/-- Proportional affine factors; no assumption on d is required. -/
theorem proportional (a b c d X : K) (hb : b≠0) (rel : b*c+ -(a*d)=0) :
    c+d*X=d*b⁻¹*(a+b*X) := by
  field_simp [hb]
  linear_combination rel

end

end OSR.Lp48AlgebraKernels

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem real_rpow_four (x : ℝ) : x ^ (4 : ℝ) = x ^ 4 := by
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem real_pow_add_mul_intCast (u m n : ℝ) (k : ℤ) (hm : OSR.FractionalPower.PowerExt.real.powDefined u m)
    (hn : OSR.FractionalPower.PowerExt.real.powDefined u n) : OSR.FractionalPower.PowerExt.real.powDefined u (m + n * k) ∧
    OSR.FractionalPower.PowerExt.real.pow u (m + n * k) = OSR.FractionalPower.PowerExt.real.pow u m * OSR.FractionalPower.PowerExt.real.pow u n ^ k := by
  by_cases hu : 0 < u
  · exact ⟨Or.inl hu, (Real.rpow_add hu _ _).trans (by rw [Real.rpow_mul_intCast hu.le]; rfl)⟩
  obtain ⟨h0, i, rfl⟩ := hm.resolve_left hu
  obtain ⟨-, j, rfl⟩ := hn.resolve_left hu
  refine ⟨Or.inr ⟨h0, i + j * k, by push_cast; rfl⟩, ?_⟩
  rw [← Int.cast_mul, ← Int.cast_add]
  simp only [OSR.FractionalPower.PowerCalc.real.pow_int]
  rw [zpow_add₀ h0, zpow_mul]

theorem complex_pow_add_mul_intCast (u m n : ℂ) (k : ℤ) (hm : OSR.FractionalPower.PowerExt.complex.powDefined u m)
    (hn : OSR.FractionalPower.PowerExt.complex.powDefined u n) : OSR.FractionalPower.PowerExt.complex.powDefined u (m + n * k) ∧
    OSR.FractionalPower.PowerExt.complex.pow u (m + n * k) =
      OSR.FractionalPower.PowerExt.complex.pow u m * OSR.FractionalPower.PowerExt.complex.pow u n ^ k := by
  refine ⟨?_, (Complex.cpow_add _ _ (OSR.FractionalPower.PowerCalc.complex.ne_zero _ _ hm)).trans
    (by rw [mul_comm n, Complex.cpow_int_mul]; rfl)⟩
  by_cases hu : u ∈ Complex.slitPlane
  · exact Or.inl hu
  obtain ⟨h0, i, rfl⟩ := hm.resolve_left hu
  obtain ⟨-, j, rfl⟩ := hn.resolve_left hu
  exact Or.inr ⟨h0, i + j * k, by push_cast; rfl⟩

end

end OSR.Toolkit

namespace OSR.Lp49AlgebraKernels

section
open OSR OSR.Calculus Filter Topology
variable {K : Type*} [Field K]

theorem sumlaw (X : K) (m n : ℤ) (dm : m<0 → X≠0) (dn : n<0 → X≠0) :
    (m+n<0 → X≠0) ∧ X^(m+n)=X^m*X^n := by
  by_cases zero : X=0
  · have hm : 0 ≤ m := by by_contra! h; exact dm h zero
    have hn : 0 ≤ n := by by_contra! h; exact dn h zero
    lift m to ℕ using hm
    lift n to ℕ using hn
    exact ⟨fun h=>by omega,by rw [←Int.natCast_add,zpow_natCast,zpow_natCast,zpow_natCast,pow_add]⟩
  · exact ⟨fun _=>zero,zpow_add₀ zero ..⟩

theorem transfer (a X : K) (m n : ℤ) (guard : a≠0 ∨ m=0)
    (dm : m<0 → X≠0) (dn : n<0 → a*X≠0) :
    (m<0 → a≠0) ∧ a^m≠0 ∧ (m+n<0 → a*X≠0) ∧ X^m*(a*X)^n=(a^m)⁻¹*(a*X)^(m+n) := by
  rcases guard with ha|rfl
  · obtain ⟨hs,he⟩ := sumlaw (a*X) m n (fun h => mul_ne_zero ha (dm h)) dn
    refine ⟨fun _=>ha,zpow_ne_zero _ ha,hs,?_⟩
    rw [he,mul_zpow a X m]
    field_simp [zpow_ne_zero m ha]
  · simpa using dn

theorem split_quadratic (a b c d e X : K) (hd : d≠0) (he : e≠0)
    (rel : c*d^2+ -(b*d*e) + a*e^2=0) :
    a+b*X+c*X^2=(d+e*X)*(a*d⁻¹+c*e⁻¹*X) := by
  field_simp [hd,he]
  linear_combination -X*rel

theorem conjugate_factor (a b c d Y : K) (hb : b≠0)
    (rel : b^2*c + a^2*d=0) :
    c+d*Y^2 = (-(b^2)*d⁻¹)⁻¹*((a+b*Y)*(a+ -(b*Y))) := by
  field_simp [hb]
  linear_combination rel

theorem conjugate_power (A B Q L : K) (m : ℤ) (hQ : Q=L⁻¹*(A*B))
    (dA : m<0 → A≠0) (dQ : -m<0 → Q≠0) :
    (-m<0 → B≠0) ∧ A^m*Q^(-m)=L^m*B^(-m) := by
  by_cases hm : m=0
  · simp [hm]
  have ha : A≠0 := by
    rcases lt_or_gt_of_ne hm with h|h
    · exact dA h
    · intro az
      have := dQ (by omega)
      simp [hQ,az] at this
  refine ⟨?_,?_⟩
  · intro neg bz
    have := dQ neg
    simp [hQ,bz] at this
  · rw [hQ,mul_zpow,mul_zpow,inv_zpow,zpow_neg,zpow_neg]
    simp only [inv_inv,zpow_neg]
    have cancel := mul_inv_cancel₀ (zpow_ne_zero m ha)
    linear_combination L^m*(B^m)⁻¹*cancel

end

end OSR.Lp49AlgebraKernels

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem real_pow_product (e1 e2 f1 f2 y r : ℝ)
    (h1 : (∃ k, OSR.Interp.real.toInt? r = some k) ∨ OSR.Interp.real.lt 0 e1)
    (h2 : (∃ k, OSR.Interp.real.toInt? r = some k) ∨ OSR.Interp.real.lt 0 e2) (_ : e2 * f1 + e1 * f2 = 0)
    (d1 : OSR.FractionalPower.PowerExt.real.powDefined (e1 + f1 * y) r) (d2 : OSR.FractionalPower.PowerExt.real.powDefined (e2 + f2 * y) r)
      :
    OSR.FractionalPower.PowerExt.real.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
      OSR.FractionalPower.PowerExt.real.pow ((e1 + f1 * y) * (e2 + f2 * y)) r =
        OSR.FractionalPower.PowerExt.real.pow (e1 + f1 * y) r * OSR.FractionalPower.PowerExt.real.pow (e2 + f2 * y) r := by
  have n1 := OSR.FractionalPower.PowerCalc.real.ne_zero _ _ d1
  have n2 := OSR.FractionalPower.PowerCalc.real.ne_zero _ _ d2
  by_cases hr : ∃ k : ℤ, r = k
  · obtain ⟨k, rfl⟩ := hr
    simp only [OSR.FractionalPower.PowerCalc.real.pow_int, mul_zpow, and_true]
    exact OSR.FractionalPower.PowerCalc.real.int_defined _ k (mul_ne_zero n1 n2)
  · have p1 := d1.resolve_right fun h => hr h.2
    have p2 := d2.resolve_right fun h => hr h.2
    exact ⟨Or.inl (mul_pos p1 p2), Real.mul_rpow p1.le p2.le⟩

theorem complex_pow_product (e1 e2 f1 f2 y r : ℂ)
    (h1 : (∃ k, OSR.Interp.complex.toInt? r = some k) ∨ OSR.Interp.complex.lt 0 e1)
    (h2 : (∃ k, OSR.Interp.complex.toInt? r = some k) ∨ OSR.Interp.complex.lt 0 e2)
    (h : e2 * f1 + e1 * f2 = 0)
    (d1 : OSR.FractionalPower.PowerExt.complex.powDefined (e1 + f1 * y) r)
    (d2 : OSR.FractionalPower.PowerExt.complex.powDefined (e2 + f2 * y) r) :
    OSR.FractionalPower.PowerExt.complex.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
      OSR.FractionalPower.PowerExt.complex.pow ((e1 + f1 * y) * (e2 + f2 * y)) r =
        OSR.FractionalPower.PowerExt.complex.pow (e1 + f1 * y) r * OSR.FractionalPower.PowerExt.complex.pow (e2 + f2 * y) r := by
  have n1 := OSR.FractionalPower.PowerCalc.complex.ne_zero _ _ d1
  have n2 := OSR.FractionalPower.PowerCalc.complex.ne_zero _ _ d2
  by_cases hr : ∃ k : ℤ, r = k
  · obtain ⟨k, rfl⟩ := hr
    simp only [OSR.FractionalPower.PowerCalc.complex.pow_int, mul_zpow, and_true]
    exact OSR.FractionalPower.PowerCalc.complex.int_defined _ k (mul_ne_zero n1 n2)
  have nr : ¬∃ k, OSR.Interp.complex.toInt? r = some k := fun ⟨k, hk⟩ =>
    hr ⟨k, (OSR.Interp.complex.toInt?_eq _ _).1 hk⟩
  have p1 := d1.resolve_right fun h => hr h.2
  have p2 := d2.resolve_right fun h => hr h.2
  obtain ⟨-, i1, q1⟩ := h1.resolve_left nr
  obtain ⟨-, i2, q2⟩ := h2.resolve_left nr
  simp only [Complex.zero_re] at q1 q2
  generalize hz : e1 + f1 * y = z at *
  generalize hw : e2 + f2 * y = w at *
  -- A positive combination of the two factors is a positive real, so their arguments have
  -- opposite signs and add up without wrapping around.
  have hs : e2 * z + e1 * w = 2 * e1 * e2 := by rw [← hz, ← hw]; linear_combination y * h
  have him : e2.re * z.im + e1.re * w.im = 0 := by
    simpa [i1, i2] using congrArg Complex.im hs
  have a1 := Complex.mem_slitPlane_iff_arg.1 p1
  have a2 := Complex.mem_slitPlane_iff_arg.1 p2
  have hsum : z.arg + w.arg ∈ Set.Ioo (-Real.pi) Real.pi := by
    have b1 := Complex.neg_pi_lt_arg z
    have b2 := Complex.neg_pi_lt_arg w
    have c1 := lt_of_le_of_ne (Complex.arg_le_pi z) a1.1
    have c2 := lt_of_le_of_ne (Complex.arg_le_pi w) a2.1
    rcases le_or_gt 0 z.im with hzi | hzi
    · have hwi : w.im ≤ 0 := by nlinarith [mul_nonneg q2.le hzi]
      have := Complex.arg_nonneg_iff.2 hzi
      rcases hwi.lt_or_eq with hwi | hwi
      · have := Complex.arg_neg_iff.2 hwi
        constructor <;> linarith
      · have hw0 : w.arg = 0 := by
          rw [Complex.arg_eq_zero_iff]
          exact ⟨((Complex.mem_slitPlane_iff.1 p2).resolve_right (by simp [hwi])).le, hwi⟩
        constructor <;> linarith
    · have hwi : 0 ≤ w.im := by nlinarith [mul_neg_of_pos_of_neg q2 hzi]
      have := Complex.arg_neg_iff.2 hzi
      have := Complex.arg_nonneg_iff.2 hwi
      constructor <;> linarith
  have hmem : z.arg + w.arg ∈ Set.Ioc (-Real.pi) Real.pi := ⟨hsum.1, hsum.2.le⟩
  refine ⟨Or.inl (Complex.mem_slitPlane_iff_arg.2 ⟨?_, mul_ne_zero n1 n2⟩), ?_⟩
  · rw [Complex.arg_mul n1 n2 hmem]
    exact hsum.2.ne
  · simp only [OSR.FractionalPower.PowerExt.complex]
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero n1 n2), Complex.cpow_def_of_ne_zero n1,
      Complex.cpow_def_of_ne_zero n2, Complex.log_mul n1 n2 hmem, ← Complex.exp_add]
    ring_nf

end

section
open OSR OSR.Calculus OSR.Lp48AlgebraKernels
open Lean.Parser.Tactic
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

def _root_.OSR.Handoff.Lp48AlgebraProofs.Helpers.coefficient : Expr :=
  .app2 .mul (.int 1) (.pow (.pow (.var "c") (.var "p")) (.int (-1)))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The positive constants of #18. -/
theorem real_sign_products (a d s : ℝ) (ha : Interp.real.lt 0 a) (hd : Interp.real.lt d 0)
    (hs : Interp.real.lt 0 s) : Interp.real.lt 0 (a ^ 2) ∧ Interp.real.lt 0 (-(d * s⁻¹)) ∧
      a ≠ 0 ∧ d ≠ 0 ∧ s ≠ 0 := by
  simp only [Interp.real] at *
  exact ⟨by positivity, neg_pos.2 (mul_neg_of_neg_of_pos hd (inv_pos.2 hs)), ha.ne', hd.ne, hs.ne'⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- The square of `x^n`. -/
theorem pow_two_mul_eq_sq {I : Interp 𝕜} {P : PowerExt I}
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    {x n : 𝕜} (h : P.powDefined x n) :
    P.powDefined x (2 * n) ∧ P.pow x (2 * n) = P.pow x n ^ 2 := by
  have := combine x n n 1 h h
  rwa [zpow_one, ← sq, show n + n * ((1 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at this

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- If a rule holds, its new integrands are defined at `1` when its integrand is defined near
`1`. -/
theorem residual_integral_defined {I : OSR.Interp ℝ} {P : OSR.FractionalPower.PowerExt I} (r : OSR.Calculus.CRule)
    (h : OSR.FractionalPower.AntiderivRecHoldsF I P r.x r.conditions r.body r.result r.integrals) (env : String → ℝ)
    (hcs : ∀ c ∈ r.conditions, OSR.FractionalPower.CondF I P env c)
    (hF : ∀ v, 1 / 2 < v → v < 2 →
      OSR.FractionalPower.DefinedF I P (Function.update env r.x v) r.body) :
    ∀ i ∈ r.integrals, OSR.FractionalPower.DefinedF I P (Function.update env r.x 1) i.2 :=
  fun i hi => ((h env hcs 1 (OSR.FractionalPower.RealCounterexample.near_one hF)).1 i hi).self_of_nhds

/-- `rec_integral_defined` for a rule with substitutions. -/
theorem substitution_integral_defined {I : OSR.Interp ℝ} {P : OSR.FractionalPower.PowerExt I} (r : OSR.Calculus.CRule)
    (h : OSR.FractionalPower.AntiderivSubstHoldsF I P r.x r.conditions r.body r.result r.integrals r.substs)
    (env : String → ℝ) (hcs : ∀ c ∈ r.conditions, OSR.FractionalPower.CondF I P env c)
    (hF : ∀ v, 1 / 2 < v → v < 2 →
      OSR.FractionalPower.DefinedF I P (Function.update env r.x v) r.body) :
    ∀ i ∈ r.integrals,
      OSR.FractionalPower.DefinedF I P (Function.update env r.x (OSR.FractionalPower.substAtF I P env r.substs r.x i.1 1)) i.2 :=
  fun i hi => ((h env hcs 1 (OSR.FractionalPower.RealCounterexample.near_one hF)).1 i hi).2.self_of_nhds

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem not_intCast_of_not_dvd {x : 𝕜} (q d : ℤ) (hx : (d : 𝕜) * x = q) (hd : ¬d ∣ q) :
    ¬∃ k : ℤ, x = k := by
  rintro ⟨k, rfl⟩
  exact hd ⟨k, by exact_mod_cast hx.symm⟩

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem cast5n (I : Interp K) : I.toInt? (-5:K)=some (-5:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)

theorem cast5p (I : Interp K) : I.toInt? (5:K)=some (5:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)

theorem cast6p (I : Interp K) : I.toInt? (6:K)=some (6:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)

theorem cast7p (I : Interp K) : I.toInt? (7:K)=some (7:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
variable [CharZero K]

def Failure (I : Interp K) (r : CRule) : Prop := ∃ (env : String → K) (t:K),
    (∀ g∈r.conditions, g.Holds I env) ∧
    (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) r.body) ∧
    eval I (Function.update env "x" t) r.body≠0 ∧
    ¬Defined I (Function.update env "x" t) r.result

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
theorem not_holds_of_undefined_constant_result (I : Interp 𝕜) (F G : Expr) (H : Expr)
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

end OSR.Toolkit
