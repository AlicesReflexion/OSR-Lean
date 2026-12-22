module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.TrinomialToolkit
public import OSR.Rubi.C1.S1_2_1_1.Stated
public import OSR.Rubi.C1.S1_2_1_2.Stated
public import OSR.Rubi.C1.S1_2_1_3.Stated
public import OSR.Rubi.C1.S1_2_2_1.Stated
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! Lemmas shared by the proofs of the trinomial products sections. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Lp42OddWeight

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

def upperHalf := Expr.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))

theorem upper (I : Interp K) (env : String → K) (h : Cond.Holds I env (.int upperHalf)) :
    ∃ j:ℤ, env "m" = (2*j+1:ℤ) ∧ I.toInt? ((env "m" + -1)*(2:K)⁻¹) = some j := by
  obtain ⟨j,hj⟩ := h.2
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have half : I.toInt? ((env "m" + 1)*(2:K)⁻¹)=some j := by simpa [upperHalf,eval,im] using hj
  have v := (I.toInt?_eq _ _).1 half
  field_simp at v
  refine ⟨j-1,?_,(I.toInt?_eq _ _).2 ?_⟩
  · push_cast;linear_combination v
  · push_cast;field_simp;linear_combination v

end

end OSR.Lp42OddWeight

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `x^(2 n p) (c + b x^(-n) + a x^(-2n))^p = (a + b xⁿ + c x²ⁿ)^p` for `x ≠ 0`. -/
theorem trinom_core (w a b c : 𝕜) (n p : ℤ) (hw : w ≠ 0) :
    w ^ (2 * n * p) * (c + b * w ^ (-n) + a * w ^ (-(2 * n))) ^ p =
      (a + b * w ^ n + c * w ^ (2 * n)) ^ p := by
  have hn : w ^ n ≠ 0 := zpow_ne_zero n hw
  have h2 : w ^ (2 * n) = w ^ n * w ^ n := by rw [two_mul, zpow_add₀ hw]
  have h1 : c + b * w ^ (-n) + a * w ^ (-(2 * n)) =
      (a + b * w ^ n + c * w ^ (2 * n)) * (w ^ (2 * n))⁻¹ := by
    rw [zpow_neg, zpow_neg, h2]; field_simp; ring
  have hz : w ^ (2 * n * p) ≠ 0 := zpow_ne_zero _ hw
  rw [h1, mul_zpow, inv_zpow, ← zpow_mul]
  field_simp

end

section
open OSR OSR.Calculus Filter Topology

def lp53RepeatedQuadratic_quadratic : CRule where
  id := "integration.release4173_1_2_1_2_r2"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:2"
  x := "x"
  shape := .antideriv
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.var "e") (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int (1))) (.pow (.int (2)) (.int (-1))))))) (.pow (.app2 .mul (.pow (.var "c") (.app2 .mul (.app2 .add (.var "m") (.int (1))) (.pow (.int (2)) (.int (-1))))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (1)))) (.int (-1))))
  integrals := []
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (0)), .eq (.app2 .add (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int (0)), .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))) (.pow (.int (2)) (.int (-1))))]
  independent := ["m", "a", "b", "c", "d", "e", "p"]
  priority := 1136
  description := "Integrate a power of a repeated quadratic with an odd affine weight."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#2", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def lp53RepeatedQuadratic_sample {K : Type} [Zero K] [One K] (s : String) : K :=
  if s = "a" ∨ s = "d" ∨ s = "m" then 1 else 0

theorem failsWith {K : Type} [NontriviallyNormedField K] [CharZero K] (I : Interp K) (extra : List Cond)
    (ok : ∀ g∈extra, g.Holds I lp53RepeatedQuadratic_sample) :
    ¬ AntiderivHoldsUnder I "x" (lp53RepeatedQuadratic_quadratic.conditions ++ extra) lp53RepeatedQuadratic_quadratic.body lp53RepeatedQuadratic_quadratic.result := by
  have h0 : I.toInt? (0 : K) = some 0 := by simpa using I.toInt?_cast 0
  have h1 : I.toInt? (1 : K) = some 1 := by simpa using I.toInt?_cast 1
  have h2 : I.toInt? (2 : K) = some 2 := by simpa using I.toInt?_cast 2
  have hm : I.toInt? (-1 : K) = some (-1) := by simpa using I.toInt?_cast (-1)
  apply not_antiderivHoldsUnder (lp53RepeatedQuadratic_sample (K := K)) (0 : K)
  · intro g mem
    rcases List.mem_append.mp mem with mem|mem
    · have gs : ∀ q ∈ lp53RepeatedQuadratic_quadratic.conditions, q.Holds I lp53RepeatedQuadratic_sample := by
        norm_num [lp53RepeatedQuadratic_quadratic, Cond.Holds, Defined, eval, lp53RepeatedQuadratic_sample, h0, h1, h2, hm]
      exact gs g mem
    · exact ok g mem
  · filter_upwards with v
    norm_num [lp53RepeatedQuadratic_quadratic, Defined, eval, lp53RepeatedQuadratic_sample, h0, h1, h2, hm]
  · norm_num [lp53RepeatedQuadratic_quadratic, Defined, eval, lp53RepeatedQuadratic_sample, h0, h1, h2, hm]

end

end OSR.Toolkit

namespace OSR.Lp46AlgebraKernels

section
open Filter Topology

/-- A nonzero root of a locally nonnegative even quartic forces a repeated
root of the quadratic in x². Its discriminant then vanishes. -/
theorem quartic_positive {a b c t : ℝ} (ha : a ≠ 0) (disc : b^2 + -4*a*c ≠ 0)
    (source : ∀ᶠ z in 𝓝 t, 0 ≤ a+b*z^2+c*z^4) : 0 < a+b*t^2+c*t^4 := by
  by_contra! neg
  have ht := le_antisymm neg source.self_of_nhds
  have localMin : IsLocalMin (fun z : ℝ=>a+b*z^2+c*z^4) t := by
    filter_upwards [source] with z h
    rwa [ht]
  have dh : HasDerivAt (fun z : ℝ=>a+b*z^2+c*z^4) (t*(2*b+4*c*t^2)) t := by
    convert (((hasDerivAt_id' t).pow 2).const_mul b |>.const_add a).add
      (((hasDerivAt_id' t).pow 4).const_mul c) using 1 ; ring
  rcases mul_eq_zero.mp (localMin.hasDerivAt_eq_zero dh) with h|h
  · subst t
    apply ha
    simpa using ht
  · apply disc
    linear_combination (b/2+c*t^2)*h - 4*c*ht

theorem quartic62_domain {a b c d e t:ℝ} (rel:c*d^2 + -(a*e^2)=0)
    (delta:c*d^2 + -(b*d*e) + a*e^2 ≠ 0) (disc:b^2 + -4*a*c ≠ 0)
    (guard:a≠0 ∨ b<0) (source:∀ᶠ z in 𝓝 t, 0 ≤ a+b*z^2+c*z^4) :
    e ≠ 0 ∧ 0 < a+b*t^2+c*t^4 := by
  have he : e ≠ 0 := by intro h; subst e; simp_all
  refine ⟨he,?_⟩
  by_cases ha : a=0
  · subst a
    have hb : b < 0 := guard.resolve_left (by simp)
    have hcd : c*d^2=0 := by simpa using rel
    have hd : d≠0 := by intro h; subst d; simp_all
    have hc : c=0 := (mul_eq_zero.mp hcd).resolve_right (pow_ne_zero _ hd)
    subst c
    have any : ∃ z:ℝ, z≠0 ∧ 0 ≤ b*z^2 := by
      have hset := source.filter_mono (nhdsWithin_le_nhds : 𝓝[≠] t ≤ 𝓝 t)
      by_cases h : t=0
      · subst t
        apply Filter.Eventually.exists (f:=𝓝[≠] (0:ℝ))
        filter_upwards [self_mem_nhdsWithin,hset] with z hz hpos
        exact ⟨hz,by simpa using hpos⟩
      · exact ⟨t,h,by simpa using source.self_of_nhds⟩
    obtain ⟨z,hz,hpos⟩ := any
    exact False.elim ((not_lt.mpr hpos) (mul_neg_of_neg_of_pos hb (sq_pos_of_ne_zero hz)))
  · exact quartic_positive ha disc source

theorem quartic63_domain {a c d e t:ℝ} (rel:c*d^2 + -(a*e^2)=0)
    (nz:c*d^2+a*e^2≠0) (h:0≤a+c*t^4) : e≠0 ∧ 0<a+c*t^4 := by
  have non : a*e^2≠0 := by intro z; apply nz; linarith
  have ncd : c*d^2≠0 := by intro z; apply nz; linarith
  have ha := left_ne_zero_of_mul non
  have he : e≠0 := by intro z; simp [z] at non
  have hd : d≠0 := by intro z; simp [z] at ncd
  refine ⟨he,lt_of_le_of_ne h ?_⟩
  intro zero
  have val : a*(d^2+e^2*t^4)=0 := by
    linear_combination -(d^2)*zero - t^4*rel
  have hp : 0 < d^2+e^2*t^4 := by positivity
  exact (mul_ne_zero ha hp.ne') val

end

end OSR.Lp46AlgebraKernels

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

def lp52AlgebraBounds_Active (I : Interp K) (r : CRule) : Prop := ∃ env : String → K,
    (∀ g∈r.conditions, g.Holds I env) ∧ (∀ᶠ z in 𝓝 (1:K), Defined I (Function.update env "x" z) r.body) ∧
    eval I (Function.update env "x" (1:K)) r.body≠0

end

section
open OSR OSR.Calculus Filter Topology

def lp53RefS1_r51 : CRule where
  id := "integration.release4173_1_2_1_1_r15"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p.m:15"
  x := "x"
  shape := .antiderivRec
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "x"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.app2 .add (.app2 .mul (.int (2)) (.var "p")) (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "p") (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c")))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.app2 .add (.app2 .mul (.int (2)) (.var "p")) (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1))))))]
  conditions := [.gt (.var "p") (.int (0)), .or (.int (.app2 .mul (.int (4)) (.var "p"))) (.int (.app2 .mul (.int (3)) (.var "p")))]
  independent := ["a", "b", "c", "p"]
  priority := 1124
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p.m#15", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r55 : CRule where
  id := "integration.release4173_1_2_1_2_r35"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:35"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.var "p"))) (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "p") (.app2 .add (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.pow (.app2 .mul (.pow (.var "e") (.int (2))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))))]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (0)), .gt (.var "p") (.int (0)), .or (.ge (.var "m") (.int (-2))) (.eq (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int (1))) (.int (0))), .or (.ge (.int (0)) (.var "m")) (.eq (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int (1))) (.int (0))), .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (1))) (.int (0)), .int (.app2 .mul (.int (2)) (.var "p"))]
  independent := ["a", "b", "c", "d", "e", "m", "p"]
  priority := 1168
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#35", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r58 : CRule where
  id := "integration.release4173_1_2_1_2_r38"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:38"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.var "p")) (.app2 .add (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.var "p"))))]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (0)), .gt (.var "m") (.int (1)), .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (1))) (.int (0)), .int (.app2 .mul (.int (2)) (.var "p"))]
  independent := ["a", "b", "c", "d", "e", "m", "p"]
  priority := 1171
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#38", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r60 : CRule where
  id := "integration.release4173_1_2_1_2_r64"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:64"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "x")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.app2 .add (.var "p") (.int (1))) (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "m") (.app2 .add (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.pow (.app2 .mul (.app2 .add (.var "p") (.int (1))) (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1))))))]
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (3))) (.int (0)), .gt (.int (-1)) (.var "p")]
  independent := ["a", "b", "c", "d", "e", "m", "p"]
  priority := 1193
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#64", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r62 : CRule where
  id := "integration.release4173_1_2_1_3_r42"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:42"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.var "g")) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1))))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.int (0)), .gt (.int (-1)) (.var "p"), .gt (.var "m") (.int (0))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "p"]
  priority := 1259
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#42", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r64 : CRule where
  id := "integration.release4173_1_2_1_3_r73"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:73"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.var "g")) (.var "n")) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1))))))]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (0)), .eq (.app2 .add (.var "m") (.var "p")) (.int (0)), .gt (.int (-1)) (.var "p"), .gt (.var "n") (.int (0))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n", "p"]
  priority := 1288
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#73", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r85 : CRule where
  id := "integration.release4173_1_2_2_4_r27"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:27"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2)))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.var "p"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.int (2))) (.var "p")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (4)) (.var "p"))) (.int (3))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.app2 .mul (.int (4)) (.var "p")) (.var "m")) (.int (1)))) (.pow (.var "x") (.int (2)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.app2 .add (.app2 .mul (.int (4)) (.var "p")) (.var "m")) (.int (1)))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (4)) (.var "p"))) (.int (3)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "p")) (.pow (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.app2 .mul (.int (4)) (.var "p")) (.var "m")) (.int (1)))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (4)) (.var "p"))) (.int (3)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (4)) (.var "p"))) (.int (3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "e")) (.app2 .add (.var "m") (.int (1))))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.var "c")) (.var "e")) (.app2 .add (.app2 .add (.app2 .mul (.int (4)) (.var "p")) (.var "m")) (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (4)) (.var "p"))) (.int (3))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))) (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (1))))) (.pow (.var "x") (.int (2)))))))]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (0)), .gt (.var "p") (.int (0)), .ne (.app2 .add (.app2 .add (.app2 .mul (.int (4)) (.var "p")) (.var "m")) (.int (1))) (.int (0)), .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (4)) (.var "p"))) (.int (3))) (.int (0)), .int (.app2 .mul (.int (2)) (.var "p")), .or (.int (.var "p")) (.int (.var "m"))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  priority := 1633
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#27", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r91 : CRule where
  id := "integration.release4173_1_2_2_4_r34"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:34"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.var "f")) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (4)) (.var "p"))) (.int (3)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.pow (.var "f") (.int (2))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (4)) (.var "p"))) (.int (3)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.var "p"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (4)) (.var "p"))) (.int (3)))) (.pow (.var "x") (.int (2)))))))]
  conditions := [.gt (.var "m") (.int (1)), .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (4)) (.var "p"))) (.int (3))) (.int (0)), .int (.app2 .mul (.int (2)) (.var "p")), .or (.int (.var "p")) (.int (.var "m"))]
  independent := ["a", "c", "d", "e", "f", "m", "p"]
  priority := 1640
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#34", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r93 : CRule where
  id := "integration.release4173_1_2_2_4_r84"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:84"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "f") (.int (2))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.pow (.var "f") (.int (2)))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2))))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "x") (.int (2)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.var "p")))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.int (-1)))))]
  conditions := [.gt (.int (-1)) (.var "p"), .gt (.var "m") (.int (0))]
  independent := ["a", "c", "d", "e", "f", "m", "p"]
  priority := 1690
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#84", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r99 : CRule where
  id := "integration.release4173_1_2_3_4_r36"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:36"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int (1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int (2)) (.var "n"))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int (2)) (.var "p")) (.int (1))))) (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.pow (.var "f") (.var "n")) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int (2)) (.var "p")) (.int (1))))) (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int (2)) (.var "n"))))) (.var "p"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int (2)) (.var "p")) (.int (1))))) (.int (1)))) (.pow (.var "x") (.var "n"))))))]
  conditions := [.eq (.var "n2") (.app2 .mul (.int (2)) (.var "n")), .int (.var "n"), .gt (.var "n") (.int (0)), .gt (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))), .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int (2)) (.var "p")) (.int (1))))) (.int (1))) (.int (0)), .int (.var "p")]
  independent := ["a", "c", "d", "e", "f", "m", "n", "n2", "p"]
  priority := 1864
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#36", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r101 : CRule where
  id := "integration.release4173_1_2_3_4_r72"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:72"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "f") (.var "n")) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.pow (.var "f") (.var "n"))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int (2)) (.var "n"))))) (.var "p")))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int (2)) (.var "n"))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  conditions := [.eq (.var "n2") (.app2 .mul (.int (2)) (.var "n")), .int (.var "n"), .gt (.var "n") (.int (0)), .gt (.int (-1)) (.var "p"), .gt (.var "m") (.int (0))]
  independent := ["a", "c", "d", "e", "f", "m", "n", "n2", "p"]
  priority := 1900
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#72", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

end OSR.Toolkit

namespace OSR.FinalAlg

section
open OSR OSR.Calculus Filter Topology

theorem near_nonzero {K : Type*} [NontriviallyNormedField K] {P : Prop} {f : K → K} {t : K}
    (hf : ContinuousAt f t) (h : P → f t ≠ 0) : ∀ᶠ v in 𝓝 t, P → f v ≠ 0 := by
  by_cases hp : P
  · filter_upwards [hf.eventually_ne (h hp)] with v hv
    exact fun _ => hv
  · exact .of_forall fun _ impossible => (hp impossible).elim

theorem affine_strict (d e t : ℝ) (he : e ≠ 0)
    (h : ∀ᶠ x in 𝓝 t, 0 ≤ d+e*x) : 0 < d+e*t := by
  refine lt_of_le_of_ne h.self_of_nhds ?_
  intro hz
  have hmin : IsLocalMin (fun x => d+e*x) t := by
    change ∀ᶠ x in 𝓝 t, d+e*t ≤ d+e*x
    rwa [← hz]
  have hder : HasDerivAt (fun x : ℝ => d+e*x) e t := by
    simpa using ((hasDerivAt_id t).const_mul e).const_add d
  exact he (hmin.hasDerivAt_eq_zero hder)

end

end OSR.FinalAlg

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

/-- RUBI 3.5 #2 -/
def rubi35r2 : CRule where
  id := "integration.rubi_3_5_r2"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:2"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app1 .ln (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app1 .ln (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "p"))))))) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "p")) (.app1 .ln (.var "x"))))
  independent := ["a", "b", "c", "d", "n", "p"]
  priority := 11957
  description := "RUBI 3.5 #2"
  provenance := Statements.Helpers.integrationRec166_migrated "rubi:3 Logarithms/3.5 Miscellaneous logarithms:2" "3 Logarithms/3.5 Miscellaneous logarithms.m#2"

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- For an integer `k`, `l m = n q` moves the factor `l^k m^k` over to `q`. -/
theorem transfer {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P) {l m n q p : 𝕜}
    {k : ℤ} (h : l * m = n * q) (hl : P.powDefined l k) (hm : P.powDefined m k)
    (hq : P.powDefined q p) : P.powDefined n k ∧ P.powDefined q (k + p) ∧
      P.pow n k * P.pow q (k + p) = P.pow l k * P.pow m k * P.pow q p := by
  have hq0 := K.ne_zero _ _ hq
  have hn0 : n ≠ 0 := left_ne_zero_of_mul (h ▸ mul_ne_zero (K.ne_zero _ _ hl) (K.ne_zero _ _ hm))
  refine ⟨K.int_defined n k hn0, K.defined_of_eq k hq (add_comm _ _), ?_⟩
  rw [K.pow_eq k hq0 (add_comm _ _), K.pow_int, K.pow_int, K.pow_int, ← mul_zpow, h, mul_zpow]
  ring

theorem cubic {a b c d e f g h : 𝕜} (ha : a ≠ 0) (hc : c ≠ 0)
    (h1 : c * g ^ 2 + -(b * g * h) + a * h ^ 2 = 0)
    (h2 : c ^ 2 * d * g ^ 2 + -(a * c * e * g * h) + a ^ 2 * f * h ^ 2 = 0) {x : 𝕜}
    (h0 : g + h * x ≠ 0) : (g + h * x) * (d + e * x + f * x ^ 2) =
      (d * g * a⁻¹ + f * h * x * c⁻¹) * (a + b * x + c * x ^ 2) := by
  have hg : g ≠ 0 := by
    rintro rfl
    simp [ha] at h1
    simp [h1] at h0
  have hh : h ≠ 0 := by
    rintro rfl
    simp [hc] at h1
    exact hg h1
  have key : a * c * ((g + h * x) * (d + e * x + f * x ^ 2)) =
      (d * g * c + f * h * x * a) * (a + b * x + c * x ^ 2) := by
    apply mul_left_cancel₀ (mul_ne_zero hg hh)
    linear_combination (x * d * c * g + x ^ 2 * a * f * h) * h1 - (x * g + x ^ 2 * h) * h2
  field_simp
  linear_combination key

theorem hasDerivAt_pow_quadratic {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    {a b c t p : 𝕜} (h : P.powDefined (a + b * t + c * t ^ 2) p) :
    HasDerivAt (fun v => P.pow (a + b * v + c * v ^ 2) p)
      (p * P.pow (a + b * t + c * t ^ 2) p * (b + c * (2 * t)) / (a + b * t + c * t ^ 2)) t := by
  refine K.hasDerivAt_comp' (f := fun v => a + b * v + c * v ^ 2) h ?_
  exact ((((hasDerivAt_id' t).const_mul b).const_add a).add
    ((hasDerivAt_pow 2 t).const_mul c)).congr_deriv (by simp)

end

end OSR.Toolkit

namespace OSR.Lp48AlgebraKernels

section
open OSR OSR.Calculus
variable {K : Type*} [Field K]

/-- A zero discriminant is exactly the square-completion identity. The
subsequent change of exponent remains defined at a zero base. -/
theorem square_completion [CharZero K] (a b c X : K) (rel : b^2 + -4*a*c=0) :
    c*(a+b*X+c*X^2) = (b*(2:K)⁻¹+c*X)^2 := by
  linear_combination (-1/4:K)*rel

theorem square_power [CharZero K] (a b c X : K) (j : ℤ) (rel : b^2+ -4*a*c=0)
    (guard : c≠0 ∨ j=0) (domain : j<0 → a+b*X+c*X^2≠0) :
    (j<0 → c≠0) ∧ c^j≠0 ∧ (2*j<0 → b*(2:K)⁻¹+c*X≠0) ∧
      (a+b*X+c*X^2)^j = (c^j)⁻¹ * (b*(2:K)⁻¹+c*X)^(2*j) := by
  rcases guard with hc|rfl
  · have hs := square_completion a b c X rel
    have hcj := zpow_ne_zero j hc
    refine ⟨fun _ => hc, hcj, ?_, ?_⟩
    · intro neg zero
      have hh := mul_ne_zero hc (domain (by omega))
      rw [hs,zero] at hh
      norm_num at hh
    · have h := congrArg (fun y : K => y^j) hs
      simp only [mul_zpow] at h
      rw [show (b*2⁻¹+c*X)^(2*j)=((b*2⁻¹+c*X)^2)^j by rw [←zpow_natCast,←zpow_mul]; norm_num]
      rw [←h]
      field_simp [hcj]
  · simp

end

end OSR.Lp48AlgebraKernels

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 1.2.1.1 #17 -/
def r1211c17 : CRule where
  id := "integration.release4173_1_2_1_1_r17"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p.m:17"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.pow (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))))]
  independent := ["a", "b", "c", "p"]
  conditions := [.gt (.int (-1)) (.var "p"),
    .or (.int (.app2 .mul (.int 4) (.var "p"))) (.int (.app2 .mul (.int 3) (.var "p")))]
  priority := 201482
  description := "Rubi 4.17.3.0 1.2.1.1 #17"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p.m#17"

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- Under the extension a power with exponent `3 / 2` is defined only where the principal square
root is differentiable, and the two are related as expected. -/
def RootPower (I : Interp 𝕜) (P : PowerExt I) : Prop :=
  ∀ u : 𝕜, (∃ n, I.toInt? (3 * 2⁻¹ : 𝕜) = some n ∧ (n < 0 → ¬ u = 0)) ∨ P.powDefined u (3 * 2⁻¹) →
    P.powDefined u 2⁻¹ ∧ I.rootDefined u 2 ∧ P.pow u 2⁻¹ ≠ 0 ∧ ∀ v, I.root v 2 = P.pow v 2⁻¹

theorem three_halves_not_int (n : ℤ) : (3 * 2⁻¹ : 𝕜) ≠ n := by
  intro h
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have h' : (3 : 𝕜) = 2 * n := by field_simp at h; exact h
  have : (3 : ℤ) = 2 * n := by exact_mod_cast h'
  omega

/-- The derivative of a linear function over `sqrt f`. -/
theorem hasDerivAt_over_root {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (R : RootPower I P) {f : 𝕜 → 𝕜} {q' r s k t : 𝕜}
    (hu : (∃ n, I.toInt? (3 * 2⁻¹ : 𝕜) = some n ∧ (n < 0 → ¬ f t = 0)) ∨
      P.powDefined (f t) (3 * 2⁻¹)) (hf : HasDerivAt f q' t) :
    HasDerivAt (fun v => (r + s * v) * (k * I.root (f v) 2)⁻¹)
      ((s * f t - (r + s * t) * (q' / 2)) * k⁻¹ * (P.pow (f t) (3 * 2⁻¹))⁻¹) t := by
  obtain ⟨h1, -, h3, h4⟩ := R _ hu
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hn := K.ne_zero _ _ h1
  simp only [h4]
  have h := ((hasDerivAt_line r s t).mul ((K.hasDerivAt_comp' h1 hf).inv h3)).const_mul k⁻¹
  convert h using 1
  · funext v
    simp only [Pi.mul_apply, Pi.inv_apply, mul_inv]
    ring
  rw [K.pow_eq 1 hn (show (3 * 2⁻¹ : 𝕜) = 2⁻¹ + ((1 : ℤ) : 𝕜) by push_cast; field_simp; norm_num),
    zpow_one]
  simp only [Pi.inv_apply]
  field_simp
  ring

omit [CharZero 𝕜] in
/-- A repeated quadratic is a multiple of the square of the linear factor with the same root. -/
theorem square_relation {a b c d e : 𝕜} (h2 : (4 : 𝕜) ≠ 0) (hc : c ≠ 0)
    (h0 : b ^ 2 + -(4 * a * c) = 0) (h1 : 2 * c * d + -(b * e) = 0) (x : 𝕜) :
    c * (d + e * x) ^ 2 = e ^ 2 * (a + b * x + c * x ^ 2) := by
  apply mul_left_cancel₀ (mul_ne_zero h2 hc)
  linear_combination (2 * c * d + b * e + 4 * c * e * x) * h1 + e ^ 2 * h0

/-- A base at which a non-integer exponent is admitted admits every exponent. -/
def FreeExponent (I : Interp 𝕜) (P : PowerExt I) : Prop :=
  ∀ u m q : 𝕜, (∀ n, ¬ I.toInt? m = some n) → P.powDefined u m →
    P.powDefined u q ∧ P.pow u q ≠ 0 ∧ P.pow u (m + q) = P.pow u m * P.pow u q

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.2.1.2 #39 -/
def rubi1212r39 : CRule where
  id := "integration.rubi_1_2_1_2_r39"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.pow (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["d", "e", "m", "a", "b", "c", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 0),
    .gt (.int 1) (.var "m"),
    .int (.app2 .mul (.int 2) (.var "p"))]
  priority := 201620
  description := "RUBI 1.2.1.2 #39"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:39" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#39"

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- `rubi1212r39` with the condition `e ≠ 0`. -/
def rubi1212r39Nondeg : CRule :=
  { rubi1212r39 with
    id := rubi1212r39.id ++ "_nondegenerate"
    conditions := rubi1212r39.conditions ++ [.ne (.var "e") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 1.2.1.2 #14 -/
def r1212c14 : CRule where
  id := "integration.release4173_1_2_1_2_r14"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["d", "e", "m", "a", "b", "c", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 1),
    .int (.app2 .mul (.int 2) (.var "p"))]
  priority := 201517
  description := "Rubi 4.17.3.0 1.2.1.2 #14"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#14"

/-- Rubi 4.17.3.0 1.2.1.2 #36 -/
def r1212c36 : CRule where
  id := "integration.release4173_1_2_1_2_r36"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.pow (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["d", "e", "m", "a", "b", "c", "p"]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 0),
    .gt (.int 1) (.var "m"),
    .int (.app2 .mul (.int 2) (.var "p"))]
  priority := 201539
  description := "Rubi 4.17.3.0 1.2.1.2 #36"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#36"

/-- Rubi 4.17.3.0 1.2.1.2 #37 -/
def r1212c37 : CRule where
  id := "integration.release4173_1_2_1_2_r37"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:37"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.var "p"))) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["d", "e", "m", "a", "b", "c", "p"]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 1),
    .int (.app2 .mul (.int 2) (.var "p"))]
  priority := 201540
  description := "Rubi 4.17.3.0 1.2.1.2 #37"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#37"

/-- Rubi 4.17.3.0 1.2.1.2 #65 -/
def r1212c65 : CRule where
  id := "integration.release4173_1_2_1_2_r65"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:65"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.pow (.app2 .mul (.int 2) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["d", "e", "m", "a", "b", "c", "p"]
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)]
  priority := 201564
  description := "Rubi 4.17.3.0 1.2.1.2 #65"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#65"

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem hasDerivAt_sq (t : 𝕜) : HasDerivAt (fun v => v ^ 2) (2 * t) t := by
  simpa using hasDerivAt_pow 2 t

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- A local minimum with value `0` has derivative `0`. -/
theorem deriv_of_min {q : ℝ → ℝ} {q' t : ℝ} (h : ∀ᶠ x in 𝓝 t, 0 ≤ q x)
    (h0 : q t = 0) (hq : HasDerivAt q q' t) : q' = 0 :=
  IsLocalMin.hasDerivAt_eq_zero (h.mono fun x hx => by rw [h0]; exact hx) hq

theorem quad_deriv (a b c t : ℝ) :
    HasDerivAt (fun v => a + b * v + c * v ^ 2) (b + 2 * c * t) t := by
  refine ((((hasDerivAt_id t).const_mul b).const_add a).fun_add
    ((hasDerivAt_pow 2 t).const_mul c)).congr_deriv ?_
  norm_num
  ring

theorem pow_succ_r {u : ℝ} (m : ℝ) (hu : u ≠ 0) :
    PowerExt.real.pow u (m + 1) = PowerExt.real.pow u m * u := by
  change u ^ (m + 1) = u ^ m * u
  exact Real.rpow_add_one hu m

/-- Two factors with a positive product and a positive sum are positive. -/
theorem both_pos_of_mul_pos_of_add_pos {p n : ℝ} (h : 0 < p * n) (hs : 0 < p + n) : 0 < p ∧ 0 < n := by
  rcases mul_pos_iff.1 h with h | h
  · exact h
  · linarith [h.1, h.2]

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 1.2.2.2 #1 -/
def r1222c1 : CRule where
  id := "integration.release4173_1_2_2_2_r1"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "d") (.app2 .mul (.int 2) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p")))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["d", "m", "b", "c", "p"]
  conditions := [.int (.var "p")]
  priority := 202219
  description := "Rubi 4.17.3.0 1.2.2.2 #1"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m#1"

/-- Rubi 4.17.3.0 1.2.2.2 #18 -/
def r1222c18 : CRule where
  id := "integration.release4173_1_2_2_2_r18"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "p")) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 1))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "p")) (.pow (.var "d") (.int 2))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 1))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.app2 .mul (.int (-1)) (.int 1)))))) (.pow (.var "x") (.int 2))))))]
  independent := ["d", "m", "a", "b", "c", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.var "p") (.int 0),
    .gt (.var "m") (.int 1),
    .int (.app2 .mul (.int 2) (.var "p")),
    .or (.int (.var "p")) (.int (.var "m"))]
  priority := 202236
  description := "Rubi 4.17.3.0 1.2.2.2 #18"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m#18"

/-- Rubi 4.17.3.0 1.2.2.2 #21 -/
def r1222c21 : CRule where
  id := "integration.release4173_1_2_2_2_r21"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app2 .add (.app2 .mul (.var "b") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 5))) (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["d", "m", "a", "b", "c", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 1),
    .ge (.int 3) (.var "m"),
    .int (.app2 .mul (.int 2) (.var "p")),
    .or (.int (.var "p")) (.int (.var "m"))]
  priority := 202239
  description := "Rubi 4.17.3.0 1.2.2.2 #21"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m#21"

/-- Rubi 4.17.3.0 1.2.2.2 #23 -/
def r1222c23 : CRule where
  id := "integration.release4173_1_2_2_2_r23"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app2 .add (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 5)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 7))) (.pow (.var "x") (.int 2))))))]
  independent := ["d", "m", "a", "b", "c", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .int (.app2 .mul (.int 2) (.var "p")),
    .or (.int (.var "p")) (.int (.var "m"))]
  priority := 202241
  description := "Rubi 4.17.3.0 1.2.2.2 #23"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m#23"

/-- Rubi 4.17.3.0 1.2.2.3 #94 -/
def r1223c94 : CRule where
  id := "integration.release4173_1_2_2_3_r94"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m:94"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.app2 .add (.var "q") (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "e")) (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.app2 .add (.var "q") (.int 2))))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int 2))) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 5))) (.pow (.var "x") (.int 4))))))]
  independent := ["d", "e", "q", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "q"),
    .gt (.int (-1)) (.var "q")]
  priority := 202370
  description := "Rubi 4.17.3.0 1.2.2.3 #94"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m#94"

/-- Rubi 4.17.3.0 1.2.2.3 #95 -/
def r1223c95 : CRule where
  id := "integration.release4173_1_2_2_3_r95"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m:95"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "q") (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "e")) (.var "c")) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int 2))) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 5))) (.pow (.var "x") (.int 4))))))]
  independent := ["d", "e", "q", "a", "c"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "q"),
    .gt (.int (-1)) (.var "q")]
  priority := 202371
  description := "Rubi 4.17.3.0 1.2.2.3 #95"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m#95"

/-- Rubi 4.17.3.0 1.2.2.3 #97 -/
def r1223c97 : CRule where
  id := "integration.release4173_1_2_2_3_r97"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m:97"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.app2 .add (.var "q") (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 5))) (.pow (.var "x") (.int 4))))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))))]
  independent := ["d", "e", "q", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "q"),
    .gt (.int (-1)) (.var "q")]
  priority := 202373
  description := "Rubi 4.17.3.0 1.2.2.3 #97"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m#97"

/-- Rubi 4.17.3.0 1.2.2.3 #98 -/
def r1223c98 : CRule where
  id := "integration.release4173_1_2_2_3_r98"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m:98"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 5))) (.pow (.var "x") (.int 4))))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))))]
  independent := ["d", "e", "q", "a", "c"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "q"),
    .gt (.int (-1)) (.var "q")]
  priority := 202374
  description := "Rubi 4.17.3.0 1.2.2.3 #98"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m#98"

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem pow_four {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P) (u : 𝕜) :
    P.pow u 4 = u ^ 4 := by
  exact_mod_cast K.pow_int u 4

theorem hasDerivAt_quartic (a b c t : 𝕜) :
    HasDerivAt (fun v => a + b * v ^ 2 + c * v ^ 4) (2 * b * t + 4 * c * t ^ 3) t := by
  convert (((hasDerivAt_pow 2 t).const_mul b).const_add a).add
    ((hasDerivAt_pow 4 t).const_mul c) using 1
  simp; ring

theorem hasDerivAt_biquadratic (a c t : 𝕜) :
    HasDerivAt (fun v => a + c * v ^ 4) (4 * c * t ^ 3) t := by
  simpa using hasDerivAt_quartic a 0 c t

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 1.2.2.4 #83 -/
def r1224c83 : CRule where
  id := "integration.release4173_1_2_2_4_r83"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:83"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.pow (.var "f") (.int 2))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["f", "m", "a", "b", "c", "p", "d", "e"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 0)]
  priority := 202491
  description := "Rubi 4.17.3.0 1.2.2.4 #83"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#83"

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem pos_of_sqrt_ne_zero {u : ℝ} (h : √u ≠ 0) : 0 < u :=
  Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg u) h.symm)

theorem quartic_factor_signs {a b c x : ℝ} (hc : c < 0) (hd : 0 < b ^ 2 + -(4 * a * c))
    (h : 0 < a + b * x ^ 2 + c * x ^ 4) :
    0 < b + √(b ^ 2 + -(4 * a * c)) + 2 * c * x ^ 2 ∧
    0 < -b + √(b ^ 2 + -(4 * a * c)) + -(2 * c * x ^ 2) ∧
    √(b + √(b ^ 2 + -(4 * a * c)) + 2 * c * x ^ 2) *
      √(-b + √(b ^ 2 + -(4 * a * c)) + -(2 * c * x ^ 2)) =
      2 * √(-c) * √(a + b * x ^ 2 + c * x ^ 4) := by
  have hq := Real.sqrt_pos.2 hd
  have hq2 := Real.sq_sqrt hd.le
  generalize √(b ^ 2 + -(4 * a * c)) = q at *
  have e : (b + q + 2 * c * x ^ 2) * (-b + q + -(2 * c * x ^ 2)) =
      2 ^ 2 * (-c) * (a + b * x ^ 2 + c * x ^ 4) := by
    linear_combination hq2
  have hc' : 0 < -c := by linarith
  obtain ⟨h1, h2⟩ := both_pos_of_mul_pos_of_add_pos (by rw [e]; positivity) (by linarith :
    0 < (b + q + 2 * c * x ^ 2) + (-b + q + -(2 * c * x ^ 2)))
  refine ⟨h1, h2, ?_⟩
  rw [← Real.sqrt_mul h1.le, e, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num)]

end

section
open OSR OSR.Calculus Filter Topology

def P (b c x : ℝ) := b*x^2+c*x^4

noncomputable def S (b c x : ℝ) := Real.sqrt (P b c x)

noncomputable def T (b c x : ℝ) := x*(S b c x)⁻¹

theorem source (env : String → ℝ) (x : ℝ) :
    Defined Interp.real (Function.update env "x" x) Rubi.S1_2_2_1.rule24.body ↔ 0<P (env "b") (env "c") x := by
  simp [Rubi.S1_2_2_1.rule24,Defined,eval,Interp.real,intValue_real_two,intValue_real_four,intValue_real_neg_one,P,Real.sqrt_eq_zero']
  exact le_of_lt

theorem identity (b c x:ℝ) (pos:0<P b c x) :
    (1-b*T b c x^2)*(S b c x)^2=c*x^4 := by
  have sq : S b c x ^ 2 = P b c x := Real.sq_sqrt pos.le
  have s0 : S b c x≠0 := (Real.sqrt_pos.mpr pos).ne'
  dsimp only [T]
  field_simp
  unfold P at sq
  linarith

def lp39QuarticSubst_sample (c : ℝ) : String → ℝ := fun s => if s="c" then c else 1

end

section
open OSR OSR.Calculus
variable {K : Type} [NontriviallyNormedField K]

theorem pole (I : Interp K) (env : String → K)
    (hd : Defined I env Rubi.S1_2_1_1.rule1.result) : env "c" ≠ 0 ∨ env "p" = 0 := by
  by_cases hc : env "c"=0
  · right
    cases hp : I.toInt? (env "p") with
    | none => simp [Rubi.S1_2_1_1.rule1,Defined,eval,toInt_neg_one,hp] at hd
    | some j =>
      have v := (I.toInt?_eq _ _).1 hp
      by_cases hj : j=0
      · simpa [hj] using v
      · simp [Rubi.S1_2_1_1.rule1,Defined,eval,toInt_neg_one,hp,hc,zero_zpow _ hj] at hd
  · exact Or.inl hc

theorem r1211c1_necessary (I : Interp K) (env : String → K) :
    Defined I env Rubi.S1_2_1_1.rule1.result → env "c" ≠ 0 ∨ env "p" = 0 := pole I env

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- A trinomial base `a + b v^n + c v^(2 n)`. -/
theorem hasDerivAt_pow_trinomial {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    {a b c n t p : 𝕜} (hn : P.powDefined t n) (h2 : P.powDefined t (2 * n))
    (h : P.powDefined (a + b * P.pow t n + c * P.pow t (2 * n)) p) :
    HasDerivAt (fun v => P.pow (a + b * P.pow v n + c * P.pow v (2 * n)) p)
      (p * P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p *
        (b * (n * P.pow t n / t) + c * (2 * n * P.pow t (2 * n) / t)) /
          (a + b * P.pow t n + c * P.pow t (2 * n))) t :=
  K.hasDerivAt_comp' (f := fun v => a + b * P.pow v n + c * P.pow v (2 * n)) h
    ((((K.hasDerivAt_var hn).const_mul b).const_add a).add ((K.hasDerivAt_var h2).const_mul c))

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 1.2.2.1 #2 -/
def r1221c2 : CRule where
  id := "integration.release4173_1_2_2_1_r2"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m:2"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "c") (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 2) (.var "p"))))]
  independent := ["a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "p"),
    .ne (.var "p") (.int 1)]
  priority := 202174
  description := "Rubi 4.17.3.0 1.2.2.1 #2"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m#2"

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- The cube of `x^n`. -/
theorem triple {I : Interp 𝕜} {P : PowerExt I}
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    {x n : 𝕜} (h : P.powDefined x n) : P.pow x (3 * n) = P.pow x n ^ 3 := by
  have := (combine x n n 2 h h).2
  rw [show n + n * ((2 : ℤ) : 𝕜) = 3 * n by push_cast; ring] at this
  rw [this]
  norm_cast
  ring

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem constantQuadratic (env : String → 𝕜)
    (hc : ∀ c ∈ Rubi.S1_2_1_2.rule1_constant.conditions, c.Holds I env) (t : 𝕜) :
    (Defined I (Function.update env "x" t) Statements.quadratic → Defined I env Statements.constantFactor_scalar) ∧
    eval I (Function.update env "x" t) Statements.quadratic = eval I env Statements.constantFactor_scalar := by
  have h := hc Rubi.S1_2_1_2.rule1_constant.conditions[0]! (by simp [Rubi.S1_2_1_2.rule1_constant])
  have hz := hc (.eq (.var "c") (.int 0)) (by simp [Rubi.S1_2_1_2.rule1_constant])
  have two : I.toInt? (2 : 𝕜) = some 2 := (I.toInt?_eq _ _).mpr (by simp)
  norm_num [Cond.Holds, Defined, eval] at hz
  norm_num [Rubi.S1_2_1_2.rule1_constant, Cond.Holds, Defined, eval, two, hz] at h
  norm_num [Statements.quadratic, Statements.constantFactor_scalar, Statements.linearParts_affine, Defined, eval, two, hz, h]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
variable [CharZero K]

theorem r1213c28_failure (I : Interp K) : ∃ (env : String → K) (t:K),
    (∀ g∈Rubi.S1_2_1_3.rule28.conditions, g.Holds I env) ∧
    (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) Rubi.S1_2_1_3.rule28.body) ∧
    eval I (Function.update env "x" t) Rubi.S1_2_1_3.rule28.body≠0 ∧
    ¬Defined I (Function.update env "x" t) Rubi.S1_2_1_3.rule28.result := by
  let env (s:String) : K := if s="e" ∨ s="g" ∨ s="p" then (0:K) else 1
  refine ⟨env,1,?_,?_,?_,?_⟩
  · norm_num [Rubi.S1_2_1_3.rule28,env,Cond.Holds,Defined,eval,cast5n,toInt_neg_four,toInt_neg_three,toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,cast5p,cast6p,cast7p]
  ·
    filter_upwards [eventually_ne_nhds (show (1:K)≠0 by norm_num)] with z nz
    norm_num [Rubi.S1_2_1_3.rule28,env,Defined,eval,cast5n,toInt_neg_four,toInt_neg_three,toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,cast5p,cast6p,cast7p,nz]
  · norm_num [Rubi.S1_2_1_3.rule28,env,eval,cast5n,toInt_neg_four,toInt_neg_three,toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,cast5p,cast6p,cast7p]
  · norm_num [Rubi.S1_2_1_3.rule28,env,Defined,eval,cast5n,toInt_neg_four,toInt_neg_three,toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,cast5p,cast6p,cast7p]

end

section
open OSR OSR.Calculus OSR.Lp48AlgebraKernels OSR.Lp49AlgebraKernels
open Lean.Parser.Tactic
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

def _root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff5 : Expr := .pow (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int (2)))) (.pow (.var "c") (.int (-1)))) (.var "q")

end

section
open OSR OSR.Calculus OSR.Lp48AlgebraKernels OSR.Lp49AlgebraKernels
open Lean.Parser.Tactic
variable {K : Type} [NontriviallyNormedField K]

def _root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.coefficient : Expr :=
  .app2 .mul (.int 1) (.pow (.pow (.var "c") (.var "p")) (.int (-1)))

def _root_.OSR.Handoff.Lp50AlgebraProofs.Helpers.slopeRatio : Expr :=
  .pow (.app2 .mul (.var "e") (.pow (.var "g") (.int (-1)))) (.var "m")

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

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

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]
open OSR.Lp49AlgebraKernels (split_quadratic sumlaw)
open OSR.Lp48AlgebraKernels (proportional)

theorem cancel_positive_zpow (W Q L R : ℂ) (p : ℤ) (hp : 0 < p) (den : L ≠ 0)
    (fac : Q = L * R) : W * Q^p * L⁻¹ = W * R * Q^(p-1) := by
  obtain ⟨_, v⟩ := sumlaw Q (p-1) 1 (by omega) (by omega)
  rw [sub_add_cancel, zpow_one] at v
  calc W * Q^p * L⁻¹ = W * (Q^(p-1) * (L * R)) * L⁻¹ := by rw [← fac]; nth_rw 1 [v]
    _ = W * R * Q^(p-1) := by field_simp

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem section1_2_3_4_hasDerivAt_trinomial (a b c : 𝕜) (N : ℤ) {t : 𝕜} (ht : t ≠ 0) :
    HasDerivAt (fun v => a + b * v ^ N + c * v ^ (2 * N))
      (b * (N * t ^ N / t) + c * (2 * N * (t ^ N) ^ 2 / t)) t := by
  convert (((hasDerivAt_zpow N t (Or.inl ht)).const_mul b).const_add a).add
    ((hasDerivAt_zpow (2 * N) t (Or.inl ht)).const_mul c) using 1
  rw [zpow_sub_one₀ ht, zpow_sub_one₀ ht, mul_comm 2 N, zpow_mul]
  push_cast
  simp only [zpow_ofNat, div_eq_mul_inv]
  ring

theorem hasDerivAt_affineZpow (a b : 𝕜) (N : ℤ) {t : 𝕜} (ht : t ≠ 0) :
    HasDerivAt (fun v => a + b * v ^ N) (b * (N * t ^ N / t)) t := by
  simpa using section1_2_3_4_hasDerivAt_trinomial a b 0 N ht

theorem hasDerivAt_evenPower (a c : 𝕜) (N : ℤ) {t : 𝕜} (ht : t ≠ 0) :
    HasDerivAt (fun v => a + c * v ^ (2 * N)) (c * (2 * N * (t ^ N) ^ 2 / t)) t := by
  simpa using section1_2_3_4_hasDerivAt_trinomial a 0 c N ht

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology

theorem affine_radicand_pos {f g d e t : ℝ}
    (hne : e*f + -d*g ≠ 0) (hh : ∀ᶠ x in 𝓝 t, 0 ≤ f+g*x) : 0 < f+g*t := by
  by_contra! hn
  have hz := le_antisymm hn hh.self_of_nhds
  have hmin : IsLocalMin (fun x : ℝ => f+g*x) t := by
    change ∀ᶠ x in 𝓝 t, f+g*t ≤ f+g*x
    simpa [hz] using hh
  have hder : HasDerivAt (fun x : ℝ => f+g*x) g t := by
    simpa using ((hasDerivAt_id t).const_mul g).const_add f
  have hg := hmin.hasDerivAt_eq_zero hder
  simp [hg] at hz
  simp [hg, hz] at hne

theorem quadratic_radicand_pos {a b c t : ℝ}
    (hne : b^2 + -(4*a)*c ≠ 0) (hh : ∀ᶠ x in 𝓝 t, 0 ≤ a+b*x+c*x^2) :
    0 < a+b*t+c*t^2 := by
  by_contra! hn
  have hz := le_antisymm hn hh.self_of_nhds
  have hmin : IsLocalMin (fun x : ℝ => a+b*x+c*x^2) t := by
    change ∀ᶠ x in 𝓝 t, a+b*t+c*t^2 ≤ a+b*x+c*x^2
    simpa [hz] using hh
  have hd := hmin.hasDerivAt_eq_zero
    ((((hasDerivAt_id t).const_mul b).const_add a).add (((hasDerivAt_id t).pow 2).const_mul c))
  apply hne
  simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at hd
  linear_combination (b + 2*c*t) * hd - 4*c*hz

end

end OSR.Toolkit
