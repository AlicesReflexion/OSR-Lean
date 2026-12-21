module

public import OSR.Handoff.Lp53RefR8

@[expose] public section

/-! # RUBI 2.2 (c+d x)^m (F^(g (e+f x)))^n (a+b (F^(g (e+f x)))^n)^p

The complex counterexamples of release 2.2 #1 and #2 as transcribed. -/

namespace OSR.Rubi.Section2_2

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-! ## Counterexamples over ℂ

At the listed values the integrand is defined near the point, but a denominator of the result is
zero, exactly as in the real counterexamples. -/

/-- With one residual, a result undefined where the integrand is defined refutes the rule. -/
private theorem undefinedResult (I : Interp 𝕜) (F G H : Expr) (cs : List Cond)
    (env : String → 𝕜) (t : 𝕜) (hcs : ∀ c ∈ cs, c.Holds I env)
    (hF : ∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) F)
    (hG : ∀ Φ, ¬ Defined I (recEnv env ["I1"] Φ "x" t) G) :
    ¬ AntiderivRecHolds I "x" cs F G [("I1", H)] := by
  let k := eval I (Function.update env "x" t) H
  apply not_antiderivRecHolds_result (ints := [("I1", H)]) env t hcs hF (fun _ z => k * z) _ (hG _)
  intro i hi
  simp only [List.mem_singleton] at hi
  subst i
  simpa [k] using (hasDerivAt_id' t).const_mul k

private theorem complex_lt (a b : ℂ) :
    Interp.complex.lt a b ↔ a.im = 0 ∧ b.im = 0 ∧ a.re < b.re := Iff.rfl

/-- Release 2.2 #1 at `a = -2`, `d = 1`, `m = 2` (other metavariables 0): `(b f g n ln F)⁻¹` is
undefined. -/
theorem r22c1_counterexample_complex : ¬ Lp53RefR8.r9.Holds .complex := by
  have i0 : Interp.complex.toInt? 0 = some 0 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.complex.toInt? 1 = some 1 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i2 : Interp.complex.toInt? 2 = some 2 := (Interp.complex.toInt?_eq _ _).2 (by norm_num)
  have im : Interp.complex.toInt? (-1) = some (-1) := (Interp.complex.toInt?_eq _ _).2 (by simp)
  apply undefinedResult Interp.complex _ _ _ _
    (fun s => if s = "a" then -2 else if s = "d" then 1 else if s = "m" then 2 else 0) 1
  · norm_num [Lp53RefR8.r9, Cond.Holds, Defined, eval, i0, i1, i2, im, complex_lt]
  · filter_upwards with v
    norm_num [Lp53RefR8.r9, Defined, eval, i0, i1, i2, im]
  · intro Φ
    norm_num [Lp53RefR8.r9, Defined, eval, recEnv, i0, i1, i2, im]

/-- Release 2.2 #2 at `d = 3`, `e = 3`, `p = 3` (other metavariables 0):
`(b f g n (p + 1) ln F)⁻¹` is undefined. -/
theorem r22c2_counterexample_complex : ¬ Lp53RefR8.r10.Holds .complex := by
  have i0 : Interp.complex.toInt? 0 = some 0 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i1 : Interp.complex.toInt? 1 = some 1 := (Interp.complex.toInt?_eq _ _).2 (by simp)
  have i3 : Interp.complex.toInt? 3 = some 3 := (Interp.complex.toInt?_eq _ _).2 (by norm_num)
  have i4 : Interp.complex.toInt? 4 = some 4 := (Interp.complex.toInt?_eq _ _).2 (by norm_num)
  have im : Interp.complex.toInt? (-1) = some (-1) := (Interp.complex.toInt?_eq _ _).2 (by simp)
  apply undefinedResult Interp.complex _ _ _ _
    (fun s => if s = "d" then 3 else if s = "e" then 3 else if s = "p" then 3 else 0) 1
  · norm_num [Lp53RefR8.r10, Cond.Holds, Defined, eval, i0, i1, i3, im]
  · filter_upwards with v
    norm_num [Lp53RefR8.r10, Defined, eval, i0, i1, i3, im]
  · intro Φ
    norm_num [Lp53RefR8.r10, Defined, eval, recEnv, i0, i1, i3, i4, im]

end OSR.Rubi.Section2_2
