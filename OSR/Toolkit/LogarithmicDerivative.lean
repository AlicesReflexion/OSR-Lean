module

public import OSR.Toolkit.ConstantFactor
public import OSR.Toolkit.LinearCombinationPowerFactor
public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.PowerWeight

@[expose] public section

/-!
# Locally constant products of powers

Some of Rubi's results are `C(x) ∫ H(x) dx`, where `C` is a quotient of powers, for instance
`C = (a x ^ r + b x ^ s) ^ p / (x ^ (r p) (a + b x ^ (s - r)) ^ p)`.  The logarithmic derivative of
such a product is a sum, so it is easy to see that it is `0`.  Then `C` is locally constant.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `f` is not zero at `t`, and its derivative there is `l f`. -/
structure HasLogDerivAt (f : 𝕜 → 𝕜) (l t : 𝕜) : Prop where
  ne_zero : f t ≠ 0
  deriv : HasDerivAt f (l * f t) t

namespace HasLogDerivAt

variable {f g : 𝕜 → 𝕜} {l m t : 𝕜}

theorem of_hasDerivAt {f' : 𝕜} (h0 : f t ≠ 0) (h : HasDerivAt f f' t) :
    HasLogDerivAt f (f' * (f t)⁻¹) t := ⟨h0, h.congr_deriv (by field_simp)⟩

theorem congr (h : HasLogDerivAt f l t) (hg : ∀ᶠ v in 𝓝 t, g v = f v) : HasLogDerivAt g l t :=
  have e := hg.self_of_nhds
  ⟨by rw [e]; exact h.ne_zero, by rw [e]; exact h.deriv.congr_of_eventuallyEq hg⟩

theorem mul (h : HasLogDerivAt f l t) (hg : HasLogDerivAt g m t) :
    HasLogDerivAt (fun v => f v * g v) (l + m) t :=
  ⟨mul_ne_zero h.ne_zero hg.ne_zero, (h.deriv.mul hg.deriv).congr_deriv (by ring)⟩

theorem inv (h : HasLogDerivAt f l t) : HasLogDerivAt (fun v => (f v)⁻¹) (-l) t :=
  have h0 := h.ne_zero
  ⟨inv_ne_zero h0, (h.deriv.inv h0).congr_deriv (by field_simp)⟩

theorem pow (K : PowerCalc I P) (h : HasLogDerivAt f l t) {p : 𝕜} (hp : P.powDefined (f t) p)
    (h0 : P.pow (f t) p ≠ 0) : HasLogDerivAt (fun v => P.pow (f v) p) (p * l) t := by
  refine ⟨h0, ((K.deriv (f t) p hp).comp t h.deriv).congr_deriv ?_⟩
  have h1 := K.pow_add_int (f t) p (-1) h.ne_zero
  rw [Int.cast_neg, Int.cast_one, ← sub_eq_add_neg, zpow_neg_one] at h1
  have h2 := h.ne_zero
  rw [h1]
  field_simp

theorem id (h : t ≠ 0) : HasLogDerivAt (fun v : 𝕜 => v) t⁻¹ t :=
  ⟨h, (hasDerivAt_id t).congr_deriv (by field_simp)⟩

theorem root (L : Laws I P) (h : HasLogDerivAt f l t) (hr : I.rootDefined (f t) 2) :
    HasLogDerivAt (fun v => I.root (f v) 2) (2⁻¹ * l) t := by
  have h0 : I.root (f t) 2 ≠ 0 := fun h0 => h.ne_zero (by rw [← L.root_sq _ hr, h0]; simp)
  refine (h.pow L.pow (L.root_pow _ _ hr h.ne_zero) (by rwa [L.pow_half _ h.ne_zero])).congr ?_
  exact (h.deriv.continuousAt.eventually_ne h.ne_zero).mono fun v hv => (L.pow_half _ hv).symm

end HasLogDerivAt

/-- **A factor with derivative zero.**  Near every point around which the integrand is defined, the
factor `C` is defined and has the derivative `0`, and `C H` is the integrand. -/
theorem Laws.reduction_deriv {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {cs : List Cond} {F C H : Expr} {n : String} (hn : n ≠ "x" ∧ holeFree [n] C = true)
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∀ x : 𝕜,
      (∀ᶠ v in 𝓝 x, Dom I P (Function.update env "x" v) F) →
        Doms I P (Function.update env "x" x) [(n, H)] ∧ Dom I P (Function.update env "x" x) C ∧
          HasDerivAt (fun v => val I P (Function.update env "x" v) C) 0 x ∧
          val I P (Function.update env "x" x) C * val I P (Function.update env "x" x) H =
            val I P (Function.update env "x" x) F) :
    AntiderivRecHoldsF I P "x" cs F (.app2 .mul C (.var n)) [(n, H)] := by
  intro env hc t hF
  have hc' : ∀ cs : List Cond, (∀ c ∈ cs, CondF I P env c) → Conds I P env cs := by
    intro cs
    induction cs with
    | nil => exact fun _ => trivial
    | cons c cs ih =>
      exact fun h => ⟨(L.cond env c).1 (h c (by simp)), ih fun d hd => h d (by simp [hd])⟩
  have hF' : ∀ᶠ v in 𝓝 t, Dom I P (Function.update env "x" v) F :=
    hF.mono fun v hv => (L.read _ _).2.1 hv
  replace h := hF'.eventually_nhds.mono fun v hv => h env (hc' cs hc) v hv
  refine ⟨fun i hi => ?_, fun Φ hΦ => ?_⟩
  · obtain rfl := List.mem_singleton.1 hi
    exact h.mono fun v hv => (L.read _ _).2.2 hv.1.1
  refine ⟨h.mono fun v hv => (L.read_mul_hole hn env Φ v).2 hv.2.1, ?_⟩
  have hd := (hΦ (n, H) (by simp)).const_mul (val I P (Function.update env "x" t) C)
  have hf : (fun v => evalF I P (recEnv env [n] Φ "x" v) (.app2 .mul C (.var n))) =ᶠ[𝓝 t]
      fun v => val I P (Function.update env "x" t) C * Φ n v :=
    (eventually_const_of_deriv (h.mono fun v hv => hv.2.2.1)).mono fun v hv => by
      show evalF I P (recEnv env [n] Φ "x" v) (.app2 .mul C (.var n)) = _
      rw [(L.read_mul_hole hn env Φ v).1, hv]
  refine (hd.congr_of_eventuallyEq hf).congr_deriv ?_
  rw [(L.read _ _).1, (L.read _ _).1]
  exact h.self_of_nhds.2.2.2

/-- `(a x ^ r + b x ^ s) ^ p / (x ^ (r p) (a + b x ^ (s - r)) ^ p)` with `p = m - K` for an integer
`K`: it is defined, its derivative is `0`, and times `x ^ (m r) (a + b x ^ (s - r)) ^ m` it is
`(a x ^ r + b x ^ s) ^ m`. -/
theorem PolyLaws.sum_power [CharZero 𝕜] (L : PolyLaws I P) {a b r s m x K : 𝕜} {k : ℤ}
    (hr : P.powDefined x r) (hs : P.powDefined x s) (h1 : P.powDefined x (m * r))
    (hw : P.powDefined (a + b * P.pow x (s + -1 * r)) m)
    (hv : P.powDefined (a * P.pow x r + b * P.pow x s) m) (hk : K = k) :
    P.powDefined (a * P.pow x r + b * P.pow x s) (m + -1 * K) ∧
      P.powDefined x (r * (m + -1 * K)) ∧
      P.powDefined (a + b * P.pow x (s + -1 * r)) (m + -1 * K) ∧
      ¬P.pow x (r * (m + -1 * K)) * P.pow (a + b * P.pow x (s + -1 * r)) (m + -1 * K) = 0 ∧
      HasDerivAt (fun v => P.pow (a * P.pow v r + b * P.pow v s) (m + -1 * K) *
        (P.pow v (r * (m + -1 * K)) * P.pow (a + b * P.pow v (s + -1 * r)) (m + -1 * K))⁻¹) 0 x ∧
      P.pow (a * P.pow x r + b * P.pow x s) (m + -1 * K) *
          (P.pow x (r * (m + -1 * K)) * P.pow (a + b * P.pow x (s + -1 * r)) (m + -1 * K))⁻¹ *
          (P.pow x (m * r) * P.pow (a + b * P.pow x (s + -1 * r)) m) =
        P.pow (a * P.pow x r + b * P.pow x s) m := by
  obtain ⟨d1, e1⟩ := L.pow_split hr hs
  have e2 : a * P.pow x r + b * P.pow x s = P.pow x r * (a + b * P.pow x (s + -1 * r)) := by
    rw [e1]; ring
  have hx := L.pow.ne_zero _ _ hr
  have h2 : m + -1 * K = m + (-k : ℤ) := by rw [hk]; push_cast; ring
  have h3 : r * (m + -1 * K) = m * r + r * (-k : ℤ) := by rw [hk]; push_cast; ring
  rw [h3, h2]
  obtain ⟨g1, g2⟩ := L.alg.mul_int _ _ (-k) hr
  obtain ⟨g3, g4⟩ := L.alg.add _ _ _ h1 g1
  have v0 := L.pow.ne_zero _ _ hv
  have w0 := L.pow.ne_zero _ _ hw
  have v1 := L.pow.shift_defined _ _ (-k) hv
  have w1 := L.pow.shift_defined _ _ (-k) hw
  have p1 := L.alg.ne_zero _ _ g3
  have p2 := L.alg.ne_zero _ _ w1
  refine ⟨v1, g3, w1, mul_ne_zero p1 p2, ?_, ?_⟩
  · have X := HasLogDerivAt.id hx
    have W := HasLogDerivAt.of_hasDerivAt (f := fun v => a + b * P.pow v (s + -1 * r)) w0
      (((L.pow.deriv _ _ d1).const_mul b).const_add a)
    have V := ((X.pow L.pow hr (L.alg.ne_zero _ _ hr)).mul W).congr
      (g := fun v => a * P.pow v r + b * P.pow v s)
      (((L.pow.defined_nhds _ _ hr).and (L.pow.defined_nhds _ _ hs)).mono fun v hv => by
        rw [(L.pow_split hv.1 hv.2).2]; ring)
    refine ((V.pow L.pow v1 (L.alg.ne_zero _ _ v1)).mul
      ((X.pow L.pow g3 p1).mul (W.pow L.pow w1 p2)).inv).deriv.congr_deriv ?_
    ring
  · rw [L.pow.pow_add_int _ m (-k) w0] at p2
    rw [g4, g2] at p1
    rw [L.pow.pow_add_int _ m (-k) v0, L.pow.pow_add_int _ m (-k) w0, g4, g2, ← mul_assoc]
    have x0 := L.alg.ne_zero _ _ hr
    have m0 := L.alg.ne_zero _ _ hw
    have y0 := L.alg.ne_zero _ _ h1
    rw [show (a * P.pow x r + b * P.pow x s) ^ (-k) =
      P.pow x r ^ (-k) * (a + b * P.pow x (s + -1 * r)) ^ (-k) by rw [e2, mul_zpow]]
    generalize P.pow (a * P.pow x r + b * P.pow x s) m = V
    generalize P.pow (a + b * P.pow x (s + -1 * r)) m = W at *
    have z1 := zpow_ne_zero (-k) x0
    have z2 := zpow_ne_zero (-k) w0
    generalize P.pow x r ^ (-k) = Z at *
    generalize (a + b * P.pow x (s + -1 * r)) ^ (-k) = Y at *
    field_simp

end OSR.Toolkit
