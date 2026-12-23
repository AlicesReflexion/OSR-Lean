module

public import OSR.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

@[expose] public section

/-!
# Fractional powers: a versioned extension of the OSR v1 semantics

OSR v1 interprets `arith1#power(u, p)` only where the exponent `p` is an
integer (`OSR.eval`, `OSR.Defined`).  This module defines the extension
`fractional_powers/1`, a second interpretation of the **same** rule data in
which non-integer exponents have a meaning:

| Domain | Value of `u ^ p` | Defined where |
|---|---|---|
| ℝ | `Real.rpow u p` | `0 < u`, or `u ≠ 0` and `p ∈ ℤ` |
| ℂ | principal `Complex.cpow u p` | `u ∈ Complex.slitPlane`, or `u ≠ 0` and `p ∈ ℤ` |

and in addition, as in v1, wherever the exponent is a closed expression (no
variables) with an integer value `k`, and `k ≥ 0` or `u ≠ 0`.

So a statically integral power such as `a ^ 2` or `(b c) ^ (-1)` keeps its v1
meaning, including `0 ^ 2 = 0`.  A power whose exponent mentions a variable,
such as `(a + b x) ^ m`, is defined only at a positive real base (ℝ), a base
off the cut (ℂ), or a nonzero base where the exponent's value is an integer:
a negative real base is never given a non-integer power, and the reduction
formulas, which shift such exponents by integers, never meet a zero base.
At every defined power the value is the v1 integer power when the exponent is
an integer (`evalF_eq_eval`).  Every other symbol keeps its v1 meaning.

The statements of the extension (`CRule.HoldsF`) have exactly the shape of
the v1 statements (`CRule.Holds`) with `evalF`/`DefinedF` in place of
`eval`/`Defined`.  A theorem of `CRule.HoldsF r d` is a separate verification
record; it never changes the status of the v1 record of `r`.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

/-- Identifier and version of this extension in exported records. -/
def extensionId : String := "fractional_powers/1"

/-- The meaning of `arith1#power` in the extension: its value and where it is
defined, as functions of the base and the exponent. -/
structure PowerExt {α : Type} [Field α] (I : Interp α) where
  pow : α → α → α
  powDefined : α → α → Prop

/-- The real extension: `Real.rpow` at a positive base, or at a nonzero base
with an integer exponent. -/
noncomputable def PowerExt.real : PowerExt Interp.real where
  pow u p := u ^ p
  powDefined u p := 0 < u ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k)

/-- The complex extension: the principal `Complex.cpow` off the cut, or at a
nonzero base with an integer exponent. -/
noncomputable def PowerExt.complex : PowerExt Interp.complex where
  pow u p := u ^ p
  powDefined u p := u ∈ Complex.slitPlane ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k)

/-- An expression without variables. -/
@[simp] def _root_.OSR.Expr.closed : Expr → Bool
  | .var _ => false
  | .int _ => true
  | .const _ => true
  | .app1 _ a => a.closed
  | .app2 _ a b => a.closed && b.closed
  | .pow a e => a.closed && e.closed
  | .nil | .cons _ _ | .head _ _ | .fn _ _ | .bind _ _ _ _ => false

variable {α : Type} [Field α]

mutual
/-- The value of an expression in the extension: `eval` with powers read by
the extension.  The bodies of a binder head are read in the v1 semantics
(`evalBodies`, `evalFns`): the extension changes powers in values, not the
functions a head receives. -/
def evalF (I : Interp α) (P : PowerExt I) (env : String → α) : Expr → α
  | .var n => env n
  | .int z => (z : α)
  | .const .pi => I.pi
  | .app1 .neg a => -evalF I P env a
  | .app1 .sin a => I.sin (evalF I P env a)
  | .app1 .cos a => I.cos (evalF I P env a)
  | .app1 .tan a => I.tan (evalF I P env a)
  | .app1 .arctan a => I.arctan (evalF I P env a)
  | .app1 .exp a => I.exp (evalF I P env a)
  | .app1 .ln a => I.ln (evalF I P env a)
  | .app1 o a => I.fn o (evalF I P env a)
  | .app2 .add a b => evalF I P env a + evalF I P env b
  | .app2 .sub a b => evalF I P env a - evalF I P env b
  | .app2 .mul a b => evalF I P env a * evalF I P env b
  | .app2 .div a b => evalF I P env a / evalF I P env b
  | .app2 .root a b => I.root (evalF I P env a) (evalF I P env b)
  | .pow a e => P.pow (evalF I P env a) (evalF I P env e)
  | .nil | .cons _ _ => 0
  | .head s as => I.ext.head s (evalArgsF I P env as)
  | .fn f as => I.ext.fn f (evalArgsF I P env as)
  | .bind s x bs as => I.ext.bind s (evalBodies I env x bs) (evalArgsF I P env as)

/-- The values of an argument list in the extension. -/
def evalArgsF (I : Interp α) (P : PowerExt I) (env : String → α) : Expr → List α
  | .cons a as => evalF I P env a :: evalArgsF I P env as
  | _ => []
end

mutual
/-- Definedness in the extension: `Defined` with powers defined as the
extension says. -/
def DefinedF (I : Interp α) (P : PowerExt I) (env : String → α) : Expr → Prop
  | .var _ => True
  | .int _ => True
  | .const _ => True
  | .app1 .tan a => DefinedF I P env a ∧ I.tanDefined (evalF I P env a)
  | .app1 .arctan a => DefinedF I P env a ∧ I.arctanDefined (evalF I P env a)
  | .app1 .ln a => DefinedF I P env a ∧ I.lnDefined (evalF I P env a)
  | .app1 .exp a => DefinedF I P env a
  | .app1 .neg a => DefinedF I P env a
  | .app1 .sin a => DefinedF I P env a
  | .app1 .cos a => DefinedF I P env a
  | .app1 o a => DefinedF I P env a ∧ I.fnDefined o (evalF I P env a)
  | .app2 .div a b => DefinedF I P env a ∧ DefinedF I P env b ∧ evalF I P env b ≠ 0
  | .app2 .root a b => DefinedF I P env a ∧ DefinedF I P env b ∧
      I.rootDefined (evalF I P env a) (evalF I P env b)
  | .app2 .add a b => DefinedF I P env a ∧ DefinedF I P env b
  | .app2 .sub a b => DefinedF I P env a ∧ DefinedF I P env b
  | .app2 .mul a b => DefinedF I P env a ∧ DefinedF I P env b
  | .pow a e => DefinedF I P env a ∧ DefinedF I P env e ∧
      ((e.closed = true ∧ ∃ n, I.toInt? (evalF I P env e) = some n ∧ (n < 0 → evalF I P env a ≠ 0)) ∨
        P.powDefined (evalF I P env a) (evalF I P env e))
  | .nil | .cons _ _ => False
  | .head s as => DefinedArgsF I P env as ∧ I.ext.headDefined s (evalArgsF I P env as)
  | .fn f as => DefinedArgsF I P env as ∧ I.ext.fnDefined f (evalArgsF I P env as)
  | .bind s x bs as => DefinedArgsF I P env as ∧ DefinedSomewhere I env x bs ∧
      I.ext.bindDefined s (evalFns I env x bs) (evalArgsF I P env as)

/-- Every element of an argument list is defined in the extension. -/
def DefinedArgsF (I : Interp α) (P : PowerExt I) (env : String → α) : Expr → Prop
  | .nil => True
  | .cons a as => DefinedF I P env a ∧ DefinedArgsF I P env as
  | _ => False
end

/-- Meaning of a condition in the extension (as `Cond.Holds`). -/
def CondF (I : Interp α) (P : PowerExt I) (env : String → α) : Cond → Prop
  | .ne a b => DefinedF I P env a ∧ DefinedF I P env b ∧ evalF I P env a ≠ evalF I P env b
  | .gt a b => DefinedF I P env a ∧ DefinedF I P env b ∧ I.lt (evalF I P env b) (evalF I P env a)
  | .eq a b => DefinedF I P env a ∧ DefinedF I P env b ∧ evalF I P env a = evalF I P env b
  | .int a => DefinedF I P env a ∧ ∃ n, I.toInt? (evalF I P env a) = some n
  | .ge a b => DefinedF I P env a ∧ DefinedF I P env b ∧
      (I.lt (evalF I P env b) (evalF I P env a) ∨ evalF I P env a = evalF I P env b)
  | .or c d => CondF I P env c ∨ CondF I P env d
  | .nint a => DefinedF I P env a ∧ ¬ ∃ n, I.toInt? (evalF I P env a) = some n
  | .rat a => DefinedF I P env a ∧ ∃ q : ℚ, evalF I P env a = (q : α)
  | .nrat a => DefinedF I P env a ∧ ¬ ∃ q : ℚ, evalF I P env a = (q : α)
  | .defined a => DefinedF I P env a
  | .pred s x b a => DefinedArgsF I P env a ∧ DefinedSomewhere I env x b ∧
      I.ext.pred s (evalFns I env x b) (evalArgsF I P env a)

@[simp] theorem toInt?_ofNat (I : Interp α) (n : ℕ) [n.AtLeastTwo] :
    I.toInt? (no_index (OfNat.ofNat n : α)) = some (OfNat.ofNat n) :=
  (I.toInt?_eq _ _).2 (by norm_cast)

@[simp] theorem toInt?_neg_ofNat (I : Interp α) (n : ℕ) [n.AtLeastTwo] :
    I.toInt? (-(no_index (OfNat.ofNat n : α))) = some (-(OfNat.ofNat n)) :=
  (I.toInt?_eq _ _).2 (by push_cast; rfl)

@[simp] theorem toInt?_one (I : Interp α) : I.toInt? (1 : α) = some 1 := by
  simpa using I.toInt?_cast 1

@[simp] theorem toInt?_neg_one (I : Interp α) : I.toInt? (-1 : α) = some (-1) := by
  simpa using I.toInt?_cast (-1)

@[simp] theorem toInt?_zero (I : Interp α) : I.toInt? (0 : α) = some 0 := by
  simpa using I.toInt?_cast 0

/-- On a v1-defined expression the extension has the v1 value, provided the
extension's power agrees with the integer power at integer exponents. -/
theorem evalF_eq_eval_and (I : Interp α) (P : PowerExt I)
    (hP : ∀ (u : α) (k : ℤ), P.pow u k = u ^ k) (env : String → α) (e : Expr) :
    (Defined I env e → evalF I P env e = eval I env e) ∧
      (DefinedArgs I env e → evalArgsF I P env e = evalArgs I env e) := by
  induction e with
  | var n => exact ⟨by simp [evalF, eval], by simp [DefinedArgs]⟩
  | int n => exact ⟨by simp [evalF, eval], by simp [DefinedArgs]⟩
  | const c => exact ⟨by cases c; simp [evalF, eval], by simp [DefinedArgs]⟩
  | app1 op a ih =>
      refine ⟨?_, by simp [DefinedArgs]⟩
      obtain ⟨ih, -⟩ := ih
      cases op <;> simp only [Defined, evalF, eval] at * <;> aesop
  | app2 op a b iha ihb =>
      refine ⟨?_, by simp [DefinedArgs]⟩
      obtain ⟨iha, -⟩ := iha
      obtain ⟨ihb, -⟩ := ihb
      cases op <;> simp only [Defined, evalF, eval] at * <;> aesop
  | pow a e iha ihe =>
      refine ⟨?_, by simp [DefinedArgs]⟩
      intro h
      obtain ⟨ha, he, n, hn, -⟩ := h
      rw [evalF, iha.1 ha, ihe.1 he, (I.toInt?_eq _ _).1 hn, hP, eval_pow_of hn]
  | nil => exact ⟨by simp [Defined], by simp [evalArgsF, evalArgs]⟩
  | cons a r iha ihr =>
      refine ⟨by simp [Defined], fun h => ?_⟩
      simp only [DefinedArgs] at h
      simp only [evalArgsF, evalArgs, iha.1 h.1, ihr.2 h.2]
  | head s a iha =>
      refine ⟨fun h => ?_, by simp [DefinedArgs]⟩
      simp only [Defined] at h
      simp only [evalF, eval, iha.2 h.1]
  | fn f a iha =>
      refine ⟨fun h => ?_, by simp [DefinedArgs]⟩
      simp only [Defined] at h
      simp only [evalF, eval, iha.2 h.1]
  | bind s x b a ihb iha =>
      refine ⟨fun h => ?_, by simp [DefinedArgs]⟩
      simp only [Defined] at h
      simp only [evalF, eval, iha.2 h.1]

/-- On a v1-defined expression the extension has the v1 value, provided the
extension's power agrees with the integer power at integer exponents. -/
theorem evalF_eq_eval (I : Interp α) (P : PowerExt I)
    (hP : ∀ (u : α) (k : ℤ), P.pow u k = u ^ k) (env : String → α) (e : Expr) :
    Defined I env e → evalF I P env e = eval I env e :=
  (evalF_eq_eval_and I P hP env e).1

theorem PowerExt.real_pow_int (u : ℝ) (k : ℤ) : PowerExt.real.pow u k = u ^ k :=
  Real.rpow_intCast u k

theorem PowerExt.complex_pow_int (u : ℂ) (k : ℤ) : PowerExt.complex.pow u k = u ^ k :=
  Complex.cpow_intCast u k

/-! ## Statements

The v1 statements of `OSR.Calculus`, with the extension's evaluation. -/

section Statements

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `diff(λx. F) = λx. G` under conditions, in the extension. -/
def DerivHoldsUnderF (I : Interp 𝕜) (P : PowerExt I) (x : String) (cs : List Cond)
    (F G : Expr) : Prop :=
  ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∀ t : 𝕜,
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env x v) F) →
      DefinedF I P (Function.update env x t) G ∧
        HasDerivAt (fun v => evalF I P (Function.update env x v) F)
          (evalF I P (Function.update env x t) G) t

/-- `limit(a, both_sides, λx. F) = L` in the extension. -/
def LimitHoldsF (I : Interp 𝕜) (P : PowerExt I) (x : String) (a F L : Expr) : Prop :=
  ∀ env : String → 𝕜,
    (∀ᶠ v in 𝓝[≠] (evalF I P env a), DefinedF I P (Function.update env x v) F) →
    DefinedF I P env L ∧
      Tendsto (fun v => evalF I P (Function.update env x v) F) (𝓝[≠] (evalF I P env a))
        (𝓝 (evalF I P env L))

/-- `int(λx. F) = λx. G` under conditions, in the extension. -/
def AntiderivHoldsUnderF (I : Interp 𝕜) (P : PowerExt I) (x : String) (cs : List Cond)
    (F G : Expr) : Prop :=
  ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∀ t : 𝕜,
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env x v) F) →
      (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env x v) G) ∧
        HasDerivAt (fun v => evalF I P (Function.update env x v) G)
          (evalF I P (Function.update env x t) F) t

/-- `AntiderivSharedHolds` in the extension. -/
def AntiderivSharedHoldsF (I : Interp 𝕜) (P : PowerExt I) (x : String) (cs : List Cond)
    (F G : Expr) (ints : List (String × Expr)) : Prop :=
  ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∀ t : 𝕜,
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env x v) F) →
      ∀ Φ : String → 𝕜 → 𝕜,
        (∀ i ∈ ints, HasDerivAt (Φ i.1)
          (evalF I P (Calculus.recEnv env (ints.map (·.1)) Φ x t) i.2) t) →
          (∀ i ∈ ints, ∀ᶠ v in 𝓝 t,
            DefinedF I P (Calculus.recEnv env (ints.map (·.1)) Φ x v) i.2) ∧
          (∀ᶠ v in 𝓝 t, DefinedF I P (Calculus.recEnv env (ints.map (·.1)) Φ x v) G) ∧
            HasDerivAt (fun v => evalF I P (Calculus.recEnv env (ints.map (·.1)) Φ x v) G)
              (evalF I P (Function.update env x t) F) t

/-- `int(λx. F) = λx. G[h := int(λx. H_h)(x)]` under conditions, in the
extension (as `AntiderivRecHolds`). -/
def AntiderivRecHoldsF (I : Interp 𝕜) (P : PowerExt I) (x : String) (cs : List Cond)
    (F G : Expr) (ints : List (String × Expr)) : Prop :=
  ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∀ t : 𝕜,
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env x v) F) →
      (∀ i ∈ ints, ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env x v) i.2) ∧
      ∀ Φ : String → 𝕜 → 𝕜,
        (∀ i ∈ ints, HasDerivAt (Φ i.1) (evalF I P (Function.update env x t) i.2) t) →
          (∀ᶠ v in 𝓝 t, DefinedF I P (recEnv env (ints.map (·.1)) Φ x v) G) ∧
            HasDerivAt (fun v => evalF I P (recEnv env (ints.map (·.1)) Φ x v) G)
              (evalF I P (Function.update env x t) F) t

/-- The point at which the antiderivative of hole `h` is read (as `substAt`). -/
def substAtF (I : Interp 𝕜) (P : PowerExt I) (env : String → 𝕜) (subs : List (String × Expr))
    (x : String) (h : String) (v : 𝕜) : 𝕜 :=
  match subs.lookup h with
  | some g => evalF I P (Function.update env x v) g
  | none => v

/-- The assignment at `v` for a rule with substitutions (as `substEnv`). -/
def substEnvF (I : Interp 𝕜) (P : PowerExt I) (env : String → 𝕜) (holes : List String)
    (subs : List (String × Expr)) (Φ : String → 𝕜 → 𝕜) (x : String) (v : 𝕜) : String → 𝕜 :=
  Function.update (fun n => if n ∈ holes then Φ n (substAtF I P env subs x n v) else env n) x v

/-- `int(λx. F) = λx. G[h := int(λx. H_h)(g_h)]` under conditions, in the
extension (as `AntiderivSubstHolds`). -/
def AntiderivSubstHoldsF (I : Interp 𝕜) (P : PowerExt I) (x : String) (cs : List Cond)
    (F G : Expr) (ints subs : List (String × Expr)) : Prop :=
  ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∀ t : 𝕜,
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env x v) F) →
      (∀ i ∈ ints, (∀ᶠ v in 𝓝 t, ∀ g, subs.lookup i.1 = some g →
          DefinedF I P (Function.update env x v) g) ∧
        ∀ᶠ u in 𝓝 (substAtF I P env subs x i.1 t), DefinedF I P (Function.update env x u) i.2) ∧
      ∀ Φ : String → 𝕜 → 𝕜,
        (∀ i ∈ ints, HasDerivAt (Φ i.1)
          (evalF I P (Function.update env x (substAtF I P env subs x i.1 t)) i.2)
          (substAtF I P env subs x i.1 t)) →
          (∀ᶠ v in 𝓝 t, DefinedF I P (substEnvF I P env (ints.map (·.1)) subs Φ x v) G) ∧
            HasDerivAt (fun v => evalF I P (substEnvF I P env (ints.map (·.1)) subs Φ x v) G)
              (evalF I P (Function.update env x t) F) t

end Statements

/-- The statement of a calculus rule in a domain under the extension
`fractional_powers/1`. -/
def _root_.OSR.Calculus.CRule.HoldsF (r : CRule) : Domain → Prop
  | .real => match r.shape with
    | .deriv => DerivHoldsUnderF Interp.real PowerExt.real r.x r.conditions r.body r.result
    | .limit => LimitHoldsF Interp.real PowerExt.real r.x r.point r.body r.result
    | .antideriv =>
      AntiderivHoldsUnderF Interp.real PowerExt.real r.x r.conditions r.body r.result
    | .antiderivRec =>
      AntiderivRecHoldsF Interp.real PowerExt.real r.x r.conditions r.body r.result r.integrals
    | .antiderivSubst =>
      AntiderivSubstHoldsF Interp.real PowerExt.real r.x r.conditions r.body r.result
        r.integrals r.substs
    | .antiderivShared =>
      AntiderivSharedHoldsF Interp.real PowerExt.real r.x r.conditions r.body r.result
        r.integrals
  | .complex => match r.shape with
    | .deriv => DerivHoldsUnderF Interp.complex PowerExt.complex r.x r.conditions r.body r.result
    | .limit => LimitHoldsF Interp.complex PowerExt.complex r.x r.point r.body r.result
    | .antideriv =>
      AntiderivHoldsUnderF Interp.complex PowerExt.complex r.x r.conditions r.body r.result
    | .antiderivRec =>
      AntiderivRecHoldsF Interp.complex PowerExt.complex r.x r.conditions r.body r.result
        r.integrals
    | .antiderivSubst =>
      AntiderivSubstHoldsF Interp.complex PowerExt.complex r.x r.conditions r.body r.result
        r.integrals r.substs
    | .antiderivShared =>
      AntiderivSharedHoldsF Interp.complex PowerExt.complex r.x r.conditions r.body r.result
        r.integrals
  | .boolean => False

end OSR.FractionalPower
