module

public import OSR.Heads.Polynomial
public import OSR.Heads.Identity
public import OSR.Heads.ImaginaryUnit

meta import OSR.Rewrite

@[expose] public section

/-!
# Core v2: worked rules and must-fail tests

Each rule is a real RUBI rule in the core v2 form, stated with
`CRule.HoldsX` over ℝ.

1. RUBI 9.1 #12, `Int[a u, x] → a Int[u, x]`: `u` is a **function
   metavariable** (`fn "u" [x]`), so the rule is proved for every function.
2. Must fail: the false variant `Int[a u] → a² Int[u]` is refuted, so a
   function metavariable does not make a statement vacuous.
3. RUBI 1.1.1.5 #3, `Int[Px (a+b x)^m (c+d x)^n] → Int[PolynomialQuotient[Px,
   a+b x, x] (a+b x)^(m+1) (c+d x)^n]` when `PolyQ[Px, x]` and the remainder
   is zero: one theorem for a polynomial of any degree.
4. Must fail: the same rule without the remainder condition is refuted.
5. Must fail: a head without a real meaning (the imaginary unit) makes the
   real statement false, not vacuous.
6. Must fail: a head list naming a symbol twice is not supported.
7. Substitution under a binder head renames the bound variable, and supported
   heads are admitted by some open part (`admits_nonempty`).
-/

namespace OSRTest.CoreV2

open OSR OSR.Calculus OSR.Heads Filter Topology

/-! ## Helpers -/

abbrev x : Expr := .var "x"
abbrev v (n : String) : Expr := .var n
abbrev add (a b : Expr) : Expr := .app2 .add a b
abbrev mul (a b : Expr) : Expr := .app2 .mul a b

/-- A test rule with residual integrals. -/
def recRule (id : String) (body result : Expr) (ints : List (String × Expr))
    (cs : List Cond := []) : CRule where
  id := id
  shape := .antiderivRec
  x := "x"
  body := body
  result := result
  conditions := cs
  integrals := ints
  priority := 0
  description := "core v2 test"
  provenance := Helpers.migrated "core-v2-test"

theorem holdsShape_rec {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) (id : String)
    (body result : Expr) (ints : List (String × Expr)) (cs : List Cond) :
    (recRule id body result ints cs).HoldsShape I ↔
      AntiderivRecHolds I "x" cs body result ints := by
  simp [CRule.HoldsShape, CRule.HoldsShapeOf, recRule]

/-! ## 1. Function metavariables: RUBI 9.1 #12 -/

/-- `Int[a u, x] → a Int[u, x]`, `u` any function of `x`. -/
def r91n12 : CRule :=
  recRule "r91n12" (mul (v "a") (.fn "u" (.args [x]))) (mul (v "a") (v "I1"))
    [("I1", .fn "u" (.args [x]))]

theorem r91n12_holds : r91n12.HoldsX [] .real := by
  refine ⟨by simp [Supported], fun E _ => ?_⟩
  rw [r91n12, holdsShape_rec]
  intro env _ t hF
  refine ⟨?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [List.mem_singleton, forall_eq]
    filter_upwards [hF] with w hw
    simpa [Defined, DefinedArgs, evalArgs] using hw
  · simp [Defined]
  · have h := (hΦ ("I1", .fn "u" (.args [x])) (by simp)).const_mul (env "a")
    simp only [eval, evalArgs, recEnv, List.map_cons, List.map_nil] at h ⊢
    convert h using 1
    · funext w; simp
    · simp

/-! ## 2. Must fail: a false rule with a function metavariable -/

/-- `Int[a u, x] → a² Int[u, x]`: false (take `a = 2`, `u = 1`). -/
def r91n12Wrong : CRule :=
  recRule "r91n12Wrong" (mul (v "a") (.fn "u" (.args [x])))
    (mul (mul (v "a") (v "a")) (v "I1")) [("I1", .fn "u" (.args [x]))]

/-- The open part with `u = 1` everywhere. -/
noncomputable def oneExt : Ext ℝ :=
  { Ext.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }

theorem r91n12Wrong_refuted : ¬ r91n12Wrong.HoldsX [] .real := by
  rintro ⟨-, h⟩
  have h0 := h oneExt (by simp [Ext.Admits])
  rw [r91n12Wrong, holdsShape_rec] at h0
  have h' := h0 (fun n => if n = "a" then 2 else 0) (by simp) 0
    (Eventually.of_forall fun _ => by
      simp [Defined, DefinedArgs, oneExt, Interp.withExt])
  have hd := (h'.2 (fun _ w => w) (by
    intro i hi
    simp only [List.mem_singleton] at hi
    subst hi
    simpa [eval, evalArgs, oneExt, Interp.withExt] using hasDerivAt_id' (0 : ℝ))).2
  simp only [eval, evalArgs, recEnv, List.map_cons, List.map_nil] at hd
  have h4 : HasDerivAt (fun w : ℝ => (2 : ℝ) * 2 * w) ((2 : ℝ) * 2) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul ((2 : ℝ) * 2)
  have := hd.unique (by convert h4 using 1; funext w; simp)
  simp [oneExt, Interp.withExt] at this

/-! ## 3. Polynomial schema: RUBI 1.1.1.5 #3 -/

/-- `Px`, a function metavariable read as a polynomial by `PolyQ`. -/
abbrev px : Expr := .fn "Px" (.args [x])
/-- `a + b x`. -/
abbrev lin : Expr := add (v "a") (mul (v "b") x)
/-- `PolynomialQuotient[Px, a + b x, x]`. -/
abbrev quo : Expr := .bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [px, lin]) (.args [x])
/-- `PolynomialRemainder[Px, a + b x, x]`. -/
abbrev rem : Expr := .bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [px, lin]) (.args [x])

/-- The integrand. -/
abbrev body11153 : Expr :=
  mul (mul px (.pow lin (v "m"))) (.pow (add (v "c") (mul (v "d") x)) (v "n"))
/-- The residual integrand. -/
abbrev residual11153 : Expr :=
  mul (mul quo (.pow lin (add (v "m") (.int 1)))) (.pow (add (v "c") (mul (v "d") x)) (v "n"))

/-- The rule as RUBI states it. -/
def r11153 : CRule :=
  recRule "r11153" body11153 (v "I1") [("I1", residual11153)]
    [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [px]) .nil,
      .pred ⟨"osr1", "identity"⟩ "x" (.args [rem, .int 0]) .nil]

/-- The heads the rule uses, with their registered meanings. -/
noncomputable def r11153Heads : List HeadSem :=
  [polyQ, identity, polynomialQuotient, polynomialRemainder]

theorem r11153Heads_supported : Supported HeadSem.real r11153Heads := by
  simp [Supported, r11153Heads, polyQ, identity, polynomialQuotient, polynomialRemainder]

/-- `u^(k+1) = u^k u` where the power is defined. -/
theorem zpow_succ_of (u : ℝ) (k : ℤ) (h : k < 0 → u ≠ 0) : u ^ (k + 1) = u ^ k * u := by
  by_cases hu : u = 0
  · have hk : 0 ≤ k := not_lt.1 fun hk => h hk hu
    subst hu
    rw [zero_zpow _ (by omega), mul_zero]
  · exact zpow_add_one₀ hu k

theorem r11153_holds : r11153.HoldsX r11153Heads .real := by
  refine ⟨r11153Heads_supported, fun E hE => ?_⟩
  rw [r11153, holdsShape_rec]
  have hax : ¬ ("a" = "x") := by decide
  have hbx : ¬ ("b" = "x") := by decide
  have hcx : ¬ ("c" = "x") := by decide
  have hdx : ¬ ("d" = "x") := by decide
  have hmx : ¬ ("m" = "x") := by decide
  have hnx : ¬ ("n" = "x") := by decide
  have hP := hE polyQ (by simp [r11153Heads]) _ rfl
  have hI := hE identity (by simp [r11153Heads]) _ rfl
  have hQ := hE polynomialQuotient (by simp [r11153Heads]) _ rfl
  have hR := hE polynomialRemainder (by simp [r11153Heads]) _ rfl
  simp only [Ext.Gives, polyQ, identity, polynomialQuotient, polynomialRemainder, polyQMeaning,
    identityMeaning, quotientMeaning, remainderMeaning] at hP hI hQ hR
  intro env hc t hF
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hc
  obtain ⟨⟨-, -, hpoly⟩, ⟨-, -, hzero⟩⟩ := hc
  simp only [Interp.withExt, evalFns, evalArgs, DefinedArgs, eval, Defined, Expr.args,
    Function.update_self, Function.update_apply, true_and, and_true, hax, hbx, ite_false]
    at hpoly hzero
  simp only [hP] at hpoly
  simp only [hI] at hzero
  -- `Px` is a polynomial `p`; the divisor is `q = a + b X`, not zero
  set Pf : PFun ℝ := ⟨fun w => E.fn "Px" [w], fun w => E.fnDefined "Px" [w]⟩ with hPf
  set Lf : PFun ℝ := ⟨fun w => env "a" + env "b" * w, fun _ => True⟩ with hLf
  obtain ⟨p, hp⟩ := hpoly
  set q : Polynomial ℝ := Polynomial.C (env "a") + Polynomial.C (env "b") * Polynomial.X
    with hq
  have hPp : toPoly (fun w => E.fn "Px" [w]) = p := toPoly_eq fun w => (hp w).2
  have hLq : toPoly (fun w => env "a" + env "b" * w) = q := toPoly_eq fun w => by simp [hq]
  have hLpoly : IsPoly Lf := ⟨q, fun w => by simp [hLf, hq]⟩
  -- the remainder is defined, so the divisor is not the zero polynomial
  have hq0 : q ≠ 0 := by
    have h0 := ((hR.2 _ _).1 (hzero 0).1.2).2.2
    rwa [hLq] at h0
  -- the remainder is zero
  have hrem : p % q = 0 := by
    apply Polynomial.funext
    intro w
    obtain ⟨-, -, hw⟩ := hzero w
    rw [hR.1] at hw
    simp only [evalBodies, eval, evalArgs, Function.update_self, Function.update_apply, hax, hbx, ite_false] at hw
    rw [hPp, hLq] at hw
    simpa using hw
  have hdiv : ∀ w, p.eval w = (env "a" + env "b" * w) * (p / q).eval w := by
    intro w
    have h := EuclideanDomain.div_add_mod p q
    rw [hrem, add_zero] at h
    conv_lhs => rw [← h]
    simp [hq]
  -- where the integrand is defined, so is the residual integrand, with the same value
  have key : ∀ w, Defined (Interp.real.withExt E) (Function.update env "x" w) body11153 →
      Defined (Interp.real.withExt E) (Function.update env "x" w) residual11153 ∧
      eval (Interp.real.withExt E) (Function.update env "x" w) residual11153 =
        eval (Interp.real.withExt E) (Function.update env "x" w) body11153 := by
    intro w hw
    simp only [Interp.withExt, Interp.real, Defined, DefinedArgs, eval, evalArgs, evalFns,
      evalBodies, DefinedSomewhere, Function.update_self, Function.update_apply,
      hax, hbx, hcx, hdx, hmx, hnx, ite_false, true_and, and_true] at hw ⊢
    obtain ⟨⟨hpx, k, hk, hk0⟩, j, hj, hj0⟩ := hw
    have hk1 : intValue? (env "m" + ((1 : ℤ) : ℝ)) = some (k + 1) :=
      (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hk]; push_cast; ring)
    rw [(hQ.2 _ _), hk1]
    refine ⟨⟨⟨⟨⟨⟨w, (hp w).1⟩, ⟨w, trivial⟩⟩, ⟨p, hp⟩, hLpoly, ?_⟩, k + 1, rfl,
      fun hk' => hk0 (by omega)⟩, j, hj, hj0⟩, ?_⟩
    · show toPoly Lf.val ≠ 0
      rw [hLq]
      exact hq0
    · rw [hQ.1]
      show Polynomial.eval w (toPoly Pf.val / toPoly Lf.val) * _ * _ = E.fn "Px" [w] * _ * _
      rw [hPp, hLq, hk, hj]
      dsimp only
      rw [show E.fn "Px" [w] = p.eval w from (hp w).2, hdiv w, zpow_succ_of _ _ hk0]
      ring
  have hFt := hF.self_of_nhds
  refine ⟨?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · intro i hi
    simp only [List.mem_singleton] at hi
    subst hi
    filter_upwards [hF] with w hw
    exact (key w hw).1
  · simp [Defined]
  · have h := hΦ ("I1", residual11153) (by simp)
    rw [(key t hFt).2] at h
    convert h using 1
    funext w
    simp [recEnv, eval]


/-! ## 4. Must fail: the polynomial schema without its remainder condition -/

/-- RUBI 1.1.1.5 #3 without `EqQ[remainder, 0]`: false for `Px = 1`,
`a = b = c = 1`, `d = m = n = 0`, since the quotient of `1` by `1 + x` is `0`:
the rule would make `0` an antiderivative of `1`. -/
def r11153Wrong : CRule :=
  recRule "r11153Wrong" body11153 (v "I1") [("I1", residual11153)]
    [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [px]) .nil]

theorem quotient_one_by_linear :
    toPoly (fun _ : ℝ => (1 : ℝ)) / toPoly (fun w : ℝ => (1 : ℝ) + w) = 0 := by
  rw [toPoly_eq (p := Polynomial.C 1) (fun _ => by simp),
    toPoly_eq (p := Polynomial.X + Polynomial.C 1) (fun _ => by simp [add_comm])]
  have hne : (Polynomial.X + Polynomial.C (1 : ℝ)) ≠ 0 := Polynomial.X_add_C_ne_zero 1
  rw [Polynomial.div_eq_zero_iff hne, Polynomial.degree_C one_ne_zero,
    Polynomial.degree_X_add_C]
  exact zero_lt_one

theorem r11153Wrong_refuted : ¬ r11153Wrong.HoldsX r11153Heads .real := by
  rintro ⟨hsup, h⟩
  obtain ⟨E0, hE0⟩ := admits_nonempty HeadSem.real r11153Heads hsup
  let E : Ext ℝ := { E0 with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSem.real r11153Heads := hE0
  have h0 := h E hE
  rw [r11153Wrong, holdsShape_rec] at h0
  have hP := hE polyQ (by simp [r11153Heads]) _ rfl
  have hQ := hE polynomialQuotient (by simp [r11153Heads]) _ rfl
  simp only [Ext.Gives, polyQ, polynomialQuotient, polyQMeaning, quotientMeaning] at hP hQ
  let env : String → ℝ := fun n =>
    if n = "a" then 1 else if n = "b" then 1 else if n = "c" then 1 else 0
  have hc : ∀ c ∈ [Cond.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [px]) .nil],
      c.Holds (Interp.real.withExt E) env := by
    simp only [List.mem_singleton, forall_eq, Cond.Holds, DefinedArgs, DefinedSomewhere,
      Expr.args, evalFns, evalArgs, true_and]
    refine ⟨⟨⟨0, ?_⟩, trivial⟩, ?_⟩
    · simp [Defined, DefinedArgs, Interp.withExt, E]
    · rw [show (Interp.real.withExt E).ext = E from rfl, hP]
      exact ⟨Polynomial.C 1, fun _ => by simp [Defined, DefinedArgs, eval, evalArgs,
        Interp.withExt, E]⟩
  have hF : ∀ᶠ w in 𝓝 (0 : ℝ),
      Defined (Interp.real.withExt E) (Function.update env "x" w) body11153 := by
    filter_upwards with w
    simp [Defined, DefinedArgs, eval, evalArgs, Interp.withExt, Interp.real, E, env]
  have hres : eval (Interp.real.withExt E) (Function.update env "x" 0) residual11153 = 0 := by
    have hq : eval (Interp.real.withExt E) (Function.update env "x" 0) quo = 0 := by
      simp only [eval, evalArgs, evalBodies]
      rw [show (Interp.real.withExt E).ext = E from rfl, hQ.1]
      simp only [E, Function.update_self,
        Function.update_apply, env]
      simp [quotient_one_by_linear]
    simp only [eval] at hq ⊢
    rw [hq, zero_mul, zero_mul]
  have hd := ((h0 env hc 0 hF).2 (fun _ _ => 0) (by
    intro i hi
    simp only [List.mem_singleton] at hi
    subst hi
    rw [hres]
    exact hasDerivAt_const 0 0)).2
  have hb : eval (Interp.real.withExt E) (Function.update env "x" 0) body11153 = 1 := by
    simp [eval, evalArgs, Interp.withExt, Interp.real, E, env]
  rw [hb] at hd
  have := hd.unique (by
    simpa [eval, recEnv] using hasDerivAt_const (0 : ℝ) (0 : ℝ))
  exact one_ne_zero this

/-! ## 5. Must fail: a head without a real meaning -/

/-- `Int[I] → I x`, with the imaginary unit as a head. -/
def withI : CRule :=
  recRule "withI" (.head ⟨"nums1", "i"⟩ .nil) (mul (.head ⟨"nums1", "i"⟩ .nil) x) []

theorem withI_unsupported_real : ¬ withI.HoldsX [imaginaryUnit] .real := by
  rintro ⟨⟨-, h⟩, -⟩
  simp [imaginaryUnit] at h

/-! ## 6. Must fail: a head listed twice -/

theorem duplicate_unsupported : ¬ Supported HeadSem.real [polyQ, polyQ] := by
  rintro ⟨h, -⟩
  simp at h

/-! ## 7. Capture-avoiding substitution and non-vacuity -/

/-- `Coeff`-like binder over `a`, with `a ↦ x` substituted: the bound variable
`x` must be renamed, or the image `x` would be captured. -/
def captured : Expr :=
  (Expr.bind ⟨"osr1", "test"⟩ "x" (.args [.var "a"]) .nil).subst [("a", .var "x")]

#guard match captured with
  | .bind _ y (.cons (.var z) .nil) .nil => y != "x" && z == "x"
  | _ => false

example : ∃ E : Ext ℝ, E.Admits HeadSem.real [polyQ] :=
  admits_nonempty HeadSem.real [polyQ] (by simp [Supported, polyQ])

end OSRTest.CoreV2
