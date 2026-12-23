module

public import OSR.Catalog
public import OSR.Decide
public import OSR.OMObject

@[expose] public section

/-!
# Calculus

Migration of `OpenSymbolicRules/Calculus` at commit
`eb9eb87aa7ffcd6dd7da055fa6b6d87f35f840da`: 29 of its 32 rules (the other 3
lack differentiability premises and use the invented `osr#Apply`).
v0.1 `FreeQ` becomes an independence
constraint (`CRule.independent`); the v0.1 power rule is refuted
(`derivPow_counterexample`).  This module holds the rule shapes, their statements and the
reference rewriter; the rules, their proofs and the catalogue are in `OSR.Calculus.Catalog`.

A calculus rule has one of three shapes, with `F`, `G`, `L` field expressions:

* `diff(λx. F) ⟶ λx. G` (`calculus1#diff`, `fns1#lambda`): wherever `F` is
  defined on a neighbourhood of `t`, the function `v ↦ F[x := v]` has
  derivative `G[x := t]` at `t` (`HasDerivAt`), and `G` is defined there;
* `limit(a, both_sides, λx. F) ⟶ L` (`limit1#limit`, `limit1#both_sides`):
  `F[x := v]` tends to `L` as `v` tends to `a` with `v ≠ a` (`Tendsto` along
  `𝓝[≠] a`), and `L` is defined;
* `int(λx. F) ⟶ λx. G` (`calculus1#int`, `fns1#lambda`): wherever `F` is
  defined on a neighbourhood of `t`, so is `G`, and `v ↦ G[x := v]` has
  derivative `F[x := t]` at `t`: `G` is an antiderivative of `F` on the
  interior of the domain of `F`.  The Calculus catalogue has no rule of this
  shape; the migrated RUBI rules are in `OSR.Integration`.

`x` is the only variable of `F` and `G`, so instantiating a rule only renames
the bound variable (`deriv_instance`, `limit_instance`, `antideriv_instance`).
-/

namespace OSR.Calculus

open OSR Filter Topology

/-- The shapes of a calculus rule. -/
inductive Shape where
  | deriv
  | limit
  | antideriv
  /-- An antiderivative whose result contains residual integrals. -/
  | antiderivRec
  /-- An antiderivative whose result contains residual integrals, some of them
  evaluated at an expression of the bound variable (v0.1 `Subst`). -/
  | antiderivSubst
  /-- An antiderivative whose residual integrals may use the holes of earlier
  ones (core v2: RUBI's `With`/`Module` locals bound to a residual integral and
  used again).  The integrals are listed in order; integrand `i` may mention
  the holes of integrals `0 … i-1`. -/
  | antiderivShared
  deriving DecidableEq, Repr, Inhabited, BEq

/-- A calculus rule. -/
structure CRule where
  id : String
  legacyId : Option String := none
  shape : Shape
  /-- The bound variable of the lambda. -/
  x : String
  /-- Body of the lambda in the pattern. -/
  body : Expr
  /-- Limit point (limits only). -/
  point : Expr := .int 0
  /-- Body of the resulting lambda (derivatives) or the limit value. -/
  result : Expr
  priority : Nat
  description : String
  provenance : Provenance
  /-- Metavariables whose match must not mention the bound variable (v0.1
  `FreeQ`, an `independent` matching constraint). -/
  independent : List String := []
  /-- Conditions on the metavariables (antiderivative rules only).  The
  reference rewriter does not apply a conditional rule. -/
  conditions : List Cond := []
  /-- Residual integrals (`antiderivRec` only): a hole variable of the result
  and the integrand `H`; the hole stands for `int(λx. H)(x)`. -/
  integrals : List (String × Expr) := []
  /-- Substitutions (`antiderivSubst` only): a hole `h` listed with `g` stands
  for `int(λx. H)(g)`, an antiderivative of `H` evaluated at `g` (v0.1
  `Subst[Int[H, x], x, g]`); a hole not listed stands for `int(λx. H)(x)`. -/
  substs : List (String × Expr) := []
  /-- Excluded points (antiderivative rules only): the rule claims nothing where one of these
  expressions in the bound variable is `0`.  Read by the core v2 statements only
  (`CRule.HoldsX`, `CRule.HoldsFX`), which also demand that the excluded points are isolated. -/
  excluded : List Expr := []
  /-- Branch cuts over ℝ (antiderivative rules only): the rule claims nothing near points where one
  of these expressions in the bound variable is not positive, or undefined.  Read by
  `CRule.HoldsFX` only, which also demands that enough is left (`CutCovers`). -/
  offCutReal : List Expr := []
  /-- Branch cuts over ℂ: the same for points where one of these expressions is `0`, a negative real
  number, or undefined (`CutThin`). -/
  offCutComplex : List Expr := []
  deriving Repr, Inhabited, BEq

@[no_expose] def diffSymbol : OMSymbol := ⟨"calculus1", "diff"⟩
@[no_expose] def lambdaSymbol : OMSymbol := ⟨"fns1", "lambda"⟩
@[no_expose] def limitSymbol : OMSymbol := ⟨"limit1", "limit"⟩
@[no_expose] def bothSidesSymbol : OMSymbol := ⟨"limit1", "both_sides"⟩
@[no_expose] def intSymbol : OMSymbol := ⟨"calculus1", "int"⟩

/-- `λx. e` as an OpenMath object. -/
@[no_expose] def lamOM (x : String) (e : Expr) : OMObj := .ombind lambdaSymbol [x] e.toOM

/-- The pattern as an OpenMath object. -/
@[no_expose] def CRule.patternOM (r : CRule) : OMObj :=
  match r.shape with
  | .deriv => .oma diffSymbol [lamOM r.x r.body]
  | .limit => .oma limitSymbol [r.point.toOM, .oms bothSidesSymbol, lamOM r.x r.body]
  | .antideriv | .antiderivRec | .antiderivSubst | .antiderivShared =>
    .oma intSymbol [lamOM r.x r.body]

/-- The objects filling the holes of an `antiderivShared` rule, in order:
hole `i` is `int(λx. H_i)(x)` with the earlier holes in `H_i` filled. -/
@[no_expose] def sharedHoleObjs (x : String) (ints : List (String × Expr)) :
    List (String × OMObj) :=
  ints.foldl (fun acc (h, H) =>
    acc ++ [(h, .omapp (.oma intSymbol [.ombind lambdaSymbol [x]
      (H.toOMWith fun n => acc.lookup n)]) [.omv x])]) []

/-- The replacement as an OpenMath object. -/
@[no_expose] def CRule.replacementOM (r : CRule) : OMObj :=
  match r.shape with
  | .deriv => lamOM r.x r.result
  | .limit => r.result.toOM
  | .antideriv => lamOM r.x r.result
  | .antiderivRec => .ombind lambdaSymbol [r.x] (r.result.toOMWith fun n =>
      (r.integrals.lookup n).map fun H => .omapp (.oma intSymbol [lamOM r.x H]) [.omv r.x])
  | .antiderivSubst => .ombind lambdaSymbol [r.x] (r.result.toOMWith fun n =>
      (r.integrals.lookup n).map fun H => .omapp (.oma intSymbol [lamOM r.x H])
        [((r.substs.lookup n).map Expr.toOM).getD (.omv r.x)])
  | .antiderivShared => .ombind lambdaSymbol [r.x]
      (r.result.toOMWith fun n => (sharedHoleObjs r.x r.integrals).lookup n)

def CRule.symbols (r : CRule) : List OMSymbol :=
  let shape := match r.shape with
    | .deriv => [diffSymbol, lambdaSymbol]
    | .limit => [limitSymbol, bothSidesSymbol, lambdaSymbol]
    | .antideriv | .antiderivRec | .antiderivSubst | .antiderivShared =>
      [intSymbol, lambdaSymbol]
  (shape ++ r.point.symbols.filter (fun _ => r.shape == .limit) ++ r.body.symbols ++
    r.result.symbols ++ (r.conditions.map Cond.symbols).flatten ++
    (r.integrals.map (·.2.symbols)).flatten ++ (r.substs.map (·.2.symbols)).flatten ++
    ((r.excluded ++ r.offCutReal ++ r.offCutComplex).map Expr.symbols).flatten).eraseDups

/-- Well-formedness: the body only mentions the bound variable and
independent metavariables, the result only variables of the body, and the
bound variable is not a metavariable of the point. -/
def CRule.wellFormed (r : CRule) : Bool :=
  r.body.varList.all (fun n => n = r.x ∨ n ∈ r.independent) &&
    r.result.varList.all (fun n => n = r.x ∨ n ∈ r.body.varList) &&
    !(r.point.varList.contains r.x) && !(r.independent.contains r.x)

/-- Conditions only constrain independent metavariables, so they never
mention the bound variable, and only antiderivative rules have conditions. -/
def CRule.conditionsOk (r : CRule) : Bool :=
  r.conditions.all (fun c => c.vars.all (· ∈ r.independent)) &&
    (r.shape == .deriv || r.shape == .antideriv || r.shape == .antiderivRec ||
      r.shape == .antiderivShared ||
      r.shape == .antiderivSubst || r.conditions.isEmpty)

/-- Excluded points belong to antiderivative rules, and each expression mentions the bound
variable, and otherwise independent metavariables only. -/
def CRule.excludedOk (r : CRule) : Bool :=
  r.excluded.isEmpty || (r.shape != .deriv && r.shape != .limit &&
    r.excluded.all fun e => e.varList.contains r.x &&
      e.varList.all (fun n => n = r.x ∨ n ∈ r.independent))

/-- Branch cuts belong to antiderivative rules, and each expression mentions the bound variable,
and otherwise independent metavariables only. -/
def CRule.offCutOk (r : CRule) : Bool :=
  (r.offCutReal ++ r.offCutComplex).isEmpty || (r.shape != .deriv && r.shape != .limit &&
    (r.offCutReal ++ r.offCutComplex).all fun e => e.varList.contains r.x &&
      e.varList.all (fun n => n = r.x ∨ n ∈ r.independent))

/-- The hole variables of the residual integrals. -/
def CRule.holes (r : CRule) : List String := r.integrals.map (·.1)

/-- Well-formedness of a recursive antiderivative rule: distinct holes that
are neither the bound variable nor variables of the body; the body as in
`wellFormed`; the result mentions the bound variable, body variables and
holes; each integrand mentions the bound variable and independent
metavariables only.  Other rules have no integrals. -/
def CRule.recOk (r : CRule) : Bool :=
  if r.shape == .antiderivShared then
    !r.holes.isEmpty && r.holes.eraseDups.length == r.holes.length &&
      r.holes.all (fun h => h != r.x && !r.body.varList.contains h) &&
      r.body.varList.all (fun n => n = r.x ∨ n ∈ r.independent) &&
      !(r.independent.contains r.x) &&
      r.result.varList.all (fun n => n = r.x ∨ n ∈ r.body.varList ∨ n ∈ r.holes) &&
      -- integrand `i` mentions the bound variable, independent metavariables
      -- and the holes of earlier integrals only
      ((List.range r.integrals.length).zip r.integrals).all (fun (i, (_, H)) =>
        H.varList.all (fun n => n = r.x ∨ n ∈ r.independent ∨ n ∈ r.holes.take i)) &&
      r.substs.isEmpty
  else if r.shape == .antiderivRec || r.shape == .antiderivSubst then
    !r.holes.isEmpty && r.holes.eraseDups.length == r.holes.length &&
      r.holes.all (fun h => h != r.x && !r.body.varList.contains h) &&
      r.body.varList.all (fun n => n = r.x ∨ n ∈ r.independent) &&
      !(r.independent.contains r.x) &&
      r.result.varList.all (fun n => n = r.x ∨ n ∈ r.body.varList ∨ n ∈ r.holes) &&
      r.integrals.all (fun (_, H) => H.varList.all (fun n => n = r.x ∨ n ∈ r.independent)) &&
      -- substitutions: listed holes, at most once each, each `g` in the bound
      -- variable and independent metavariables; only `antiderivSubst` has any
      r.substs.all (fun (h, g) => r.holes.contains h &&
        g.varList.all (fun n => n = r.x ∨ n ∈ r.independent)) &&
      (r.substs.map (·.1)).eraseDups.length == r.substs.length &&
      (r.shape == .antiderivSubst) == !r.substs.isEmpty
  else r.integrals.isEmpty && r.substs.isEmpty

/-! ## Statements -/

section Statements

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `diff(λx. F) = λx. G` in the interpretation `I`. -/
def DerivHolds (I : Interp 𝕜) (x : String) (F G : Expr) : Prop :=
  ∀ (env : String → 𝕜) (t : 𝕜),
    (∀ᶠ v in 𝓝 t, Defined I (Function.update env x v) F) →
      Defined I (Function.update env x t) G ∧
        HasDerivAt (fun v => eval I (Function.update env x v) F)
          (eval I (Function.update env x t) G) t

/-- `DerivHolds` under conditions on the metavariables (a strengthened
derivative rule): for every assignment satisfying them. -/
def DerivHoldsUnder (I : Interp 𝕜) (x : String) (cs : List Cond) (F G : Expr) : Prop :=
  ∀ env : String → 𝕜, (∀ c ∈ cs, c.Holds I env) → ∀ t : 𝕜,
    (∀ᶠ v in 𝓝 t, Defined I (Function.update env x v) F) →
      Defined I (Function.update env x t) G ∧
        HasDerivAt (fun v => eval I (Function.update env x v) F)
          (eval I (Function.update env x t) G) t

theorem derivHoldsUnder_nil {I : Interp 𝕜} {x : String} {F G : Expr} :
    DerivHoldsUnder I x [] F G ↔ DerivHolds I x F G :=
  ⟨fun h env t => h env (by simp) t, fun h env _ t => h env t⟩

/-- `limit(a, both_sides, λx. F) = L` in the interpretation `I`. -/
def LimitHolds (I : Interp 𝕜) (x : String) (a F L : Expr) : Prop :=
  ∀ env : String → 𝕜,
    (∀ᶠ v in 𝓝[≠] (eval I env a), Defined I (Function.update env x v) F) →
    Defined I env L ∧
      Tendsto (fun v => eval I (Function.update env x v) F) (𝓝[≠] (eval I env a))
        (𝓝 (eval I env L))

/-- `int(λx. F) = λx. G` in the interpretation `I`: wherever `F` is defined on
a neighbourhood of `t`, `G` is defined on a neighbourhood of `t` and has
derivative `F[x := t]` there.  Requiring `G` on a neighbourhood, not only at
`t`, keeps Lean's totalized values out of the derivative. -/
def AntiderivHolds (I : Interp 𝕜) (x : String) (F G : Expr) : Prop :=
  ∀ (env : String → 𝕜) (t : 𝕜),
    (∀ᶠ v in 𝓝 t, Defined I (Function.update env x v) F) →
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env x v) G) ∧
        HasDerivAt (fun v => eval I (Function.update env x v) G)
          (eval I (Function.update env x t) F) t

/-- `int(λx. F) = λx. G` under conditions on the metavariables. -/
def AntiderivHoldsUnder (I : Interp 𝕜) (x : String) (cs : List Cond) (F G : Expr) : Prop :=
  ∀ env : String → 𝕜, (∀ c ∈ cs, c.Holds I env) → ∀ t : 𝕜,
    (∀ᶠ v in 𝓝 t, Defined I (Function.update env x v) F) →
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env x v) G) ∧
        HasDerivAt (fun v => eval I (Function.update env x v) G)
          (eval I (Function.update env x t) F) t

theorem antiderivHoldsUnder_nil {I : Interp 𝕜} {x : String} {F G : Expr} :
    AntiderivHoldsUnder I x [] F G ↔ AntiderivHolds I x F G :=
  ⟨fun h env t => h env (by simp) t, fun h env _ t => h env t⟩

/-- The assignment at `v` for a recursive rule: the bound variable is `v`, each
hole is the value at `v` of the chosen antiderivative `Φ h`. -/
def recEnv (env : String → 𝕜) (holes : List String) (Φ : String → 𝕜 → 𝕜) (x : String)
    (v : 𝕜) : String → 𝕜 :=
  Function.update (fun n => if n ∈ holes then Φ n v else env n) x v

/-- The point at which the antiderivative of hole `h` is read: the
substitution `g` of `h` at `v`, or `v` itself. -/
def substAt (I : Interp 𝕜) (env : String → 𝕜) (subs : List (String × Expr)) (x : String)
    (h : String) (v : 𝕜) : 𝕜 :=
  match subs.lookup h with
  | some g => eval I (Function.update env x v) g
  | none => v

/-- The assignment at `v` for a rule with substitutions: the bound variable is
`v`, each hole `h` is the value of `Φ h` at `substAt … h v`. -/
def substEnv (I : Interp 𝕜) (env : String → 𝕜) (holes : List String)
    (subs : List (String × Expr)) (Φ : String → 𝕜 → 𝕜) (x : String) (v : 𝕜) : String → 𝕜 :=
  Function.update (fun n => if n ∈ holes then Φ n (substAt I env subs x n v) else env n) x v

/-- `int(λx. F) = λx. G[h := int(λx. H_h)(g_h)]` under conditions (v0.1
`Subst`): wherever `F` is defined near `t`, each substitution `g_h` is
defined near `t` and `H_h` is defined near `g_h(t)`, and for **every** choice
of functions `Φ h` with derivative `H_h` at `g_h(t)`, `G` with the holes read
as `Φ h ∘ g_h` is defined near `t` and has derivative `F` at `t`.  A hole
without substitution is read at the bound variable, as in
`AntiderivRecHolds`. -/
def AntiderivSubstHolds (I : Interp 𝕜) (x : String) (cs : List Cond) (F G : Expr)
    (ints subs : List (String × Expr)) : Prop :=
  ∀ env : String → 𝕜, (∀ c ∈ cs, c.Holds I env) → ∀ t : 𝕜,
    (∀ᶠ v in 𝓝 t, Defined I (Function.update env x v) F) →
      (∀ i ∈ ints, (∀ᶠ v in 𝓝 t, ∀ g, subs.lookup i.1 = some g →
          Defined I (Function.update env x v) g) ∧
        ∀ᶠ u in 𝓝 (substAt I env subs x i.1 t), Defined I (Function.update env x u) i.2) ∧
      ∀ Φ : String → 𝕜 → 𝕜,
        (∀ i ∈ ints, HasDerivAt (Φ i.1)
          (eval I (Function.update env x (substAt I env subs x i.1 t)) i.2)
          (substAt I env subs x i.1 t)) →
          (∀ᶠ v in 𝓝 t, Defined I (substEnv I env (ints.map (·.1)) subs Φ x v) G) ∧
            HasDerivAt (fun v => eval I (substEnv I env (ints.map (·.1)) subs Φ x v) G)
              (eval I (Function.update env x t) F) t

/-- A rule with substitutions is refuted by a point near which the integrand
is defined while a residual integrand is not defined at its substitution. -/
theorem not_antiderivSubstHolds_integrand {I : Interp 𝕜} {x : String} {cs : List Cond}
    {F G : Expr} {ints subs : List (String × Expr)} (env : String → 𝕜) (t : 𝕜)
    (hc : ∀ c ∈ cs, c.Holds I env) (hF : ∀ᶠ v in 𝓝 t, Defined I (Function.update env x v) F)
    (hH : ∃ i ∈ ints,
      ¬ Defined I (Function.update env x (substAt I env subs x i.1 t)) i.2) :
    ¬ AntiderivSubstHolds I x cs F G ints subs := by
  intro h
  obtain ⟨i, hi, hn⟩ := hH
  exact hn ((h env hc t hF).1 i hi).2.self_of_nhds

/-- A rule with substitutions is refuted by a point near which the integrand
is defined and a choice of antiderivatives for which the result is undefined
there. -/
theorem not_antiderivSubstHolds_result {I : Interp 𝕜} {x : String} {cs : List Cond}
    {F G : Expr} {ints subs : List (String × Expr)} (env : String → 𝕜) (t : 𝕜)
    (hc : ∀ c ∈ cs, c.Holds I env) (hF : ∀ᶠ v in 𝓝 t, Defined I (Function.update env x v) F)
    (Φ : String → 𝕜 → 𝕜)
    (hΦ : ∀ i ∈ ints, HasDerivAt (Φ i.1)
      (eval I (Function.update env x (substAt I env subs x i.1 t)) i.2)
      (substAt I env subs x i.1 t))
    (hG : ¬ Defined I (substEnv I env (ints.map (·.1)) subs Φ x t) G) :
    ¬ AntiderivSubstHolds I x cs F G ints subs :=
  fun h => hG ((h env hc t hF).2 Φ hΦ).1.self_of_nhds

/-- `int(λx. F) = λx. G[h := int(λx. H_h)(x)]` where an integrand `H_h` may
use earlier holes.  Wherever `F` is defined near `t`, for **every** choice of
functions `Φ h` whose derivative at `t` is `H_h` read with the holes as `Φ`:
every `H_h` is defined near `t` (a definedness obligation, here inside the
choice because `H_h` depends on it), and `G` with the holes read as `Φ` is
defined near `t` and has derivative `F` at `t`.  Such choices always exist
(a derivative is prescribed at one point only), so the statement is never
vacuous. -/
def AntiderivSharedHolds (I : Interp 𝕜) (x : String) (cs : List Cond) (F G : Expr)
    (ints : List (String × Expr)) : Prop :=
  ∀ env : String → 𝕜, (∀ c ∈ cs, c.Holds I env) → ∀ t : 𝕜,
    (∀ᶠ v in 𝓝 t, Defined I (Function.update env x v) F) →
      ∀ Φ : String → 𝕜 → 𝕜,
        (∀ i ∈ ints, HasDerivAt (Φ i.1) (eval I (recEnv env (ints.map (·.1)) Φ x t) i.2) t) →
          (∀ i ∈ ints, ∀ᶠ v in 𝓝 t, Defined I (recEnv env (ints.map (·.1)) Φ x v) i.2) ∧
          (∀ᶠ v in 𝓝 t, Defined I (recEnv env (ints.map (·.1)) Φ x v) G) ∧
            HasDerivAt (fun v => eval I (recEnv env (ints.map (·.1)) Φ x v) G)
              (eval I (Function.update env x t) F) t

/-- `int(λx. F) = λx. G[h := int(λx. H_h)(x)]` under conditions: wherever `F` is
defined near `t`, every residual integrand `H_h` is defined near `t`, and for
**every** choice of functions `Φ h` with derivative `H_h` at `t`, `G` with the
holes read as `Φ h` is defined near `t` and has derivative `F` at `t`.  So
whatever antiderivatives a consumer later finds for the residual integrals,
the result is an antiderivative of `F`. -/
def AntiderivRecHolds (I : Interp 𝕜) (x : String) (cs : List Cond) (F G : Expr)
    (ints : List (String × Expr)) : Prop :=
  ∀ env : String → 𝕜, (∀ c ∈ cs, c.Holds I env) → ∀ t : 𝕜,
    (∀ᶠ v in 𝓝 t, Defined I (Function.update env x v) F) →
      (∀ i ∈ ints, ∀ᶠ v in 𝓝 t, Defined I (Function.update env x v) i.2) ∧
      ∀ Φ : String → 𝕜 → 𝕜,
        (∀ i ∈ ints, HasDerivAt (Φ i.1) (eval I (Function.update env x t) i.2) t) →
          (∀ᶠ v in 𝓝 t, Defined I (recEnv env (ints.map (·.1)) Φ x v) G) ∧
            HasDerivAt (fun v => eval I (recEnv env (ints.map (·.1)) Φ x v) G)
              (eval I (Function.update env x t) F) t

/-- A recursive rule is refuted by a point near which the integrand is
defined while a residual integrand is not. -/
theorem not_antiderivRecHolds_integrand {I : Interp 𝕜} {x : String} {cs : List Cond}
    {F G : Expr} {ints : List (String × Expr)} (env : String → 𝕜) (t : 𝕜)
    (hc : ∀ c ∈ cs, c.Holds I env) (hF : ∀ᶠ v in 𝓝 t, Defined I (Function.update env x v) F)
    (hH : ∃ i ∈ ints, ¬ Defined I (Function.update env x t) i.2) :
    ¬ AntiderivRecHolds I x cs F G ints := by
  intro h
  obtain ⟨i, hi, hn⟩ := hH
  exact hn ((h env hc t hF).1 i hi).self_of_nhds

/-- A recursive rule is refuted by a point near which the integrand is
defined and a choice of antiderivatives at that point for which the result is
undefined there. -/
theorem not_antiderivRecHolds_result {I : Interp 𝕜} {x : String} {cs : List Cond}
    {F G : Expr} {ints : List (String × Expr)} (env : String → 𝕜) (t : 𝕜)
    (hc : ∀ c ∈ cs, c.Holds I env) (hF : ∀ᶠ v in 𝓝 t, Defined I (Function.update env x v) F)
    (Φ : String → 𝕜 → 𝕜)
    (hΦ : ∀ i ∈ ints, HasDerivAt (Φ i.1) (eval I (Function.update env x t) i.2) t)
    (hG : ¬ Defined I (recEnv env (ints.map (·.1)) Φ x t) G) :
    ¬ AntiderivRecHolds I x cs F G ints :=
  fun h => hG ((h env hc t hF).2 Φ hΦ).1.self_of_nhds

/-- A point near which the integrand is defined, at which the candidate
antiderivative is not, refutes an antiderivative statement. -/
theorem not_antiderivHolds {I : Interp 𝕜} {x : String} {F G : Expr} (env : String → 𝕜)
    (t : 𝕜) (hF : ∀ᶠ v in 𝓝 t, Defined I (Function.update env x v) F)
    (hG : ¬ Defined I (Function.update env x t) G) : ¬ AntiderivHolds I x F G :=
  fun h => hG (h env t hF).1.self_of_nhds

/-- The conditional form of `not_antiderivHolds`. -/
theorem not_antiderivHoldsUnder {I : Interp 𝕜} {x : String} {cs : List Cond} {F G : Expr}
    (env : String → 𝕜) (t : 𝕜) (hc : ∀ c ∈ cs, c.Holds I env)
    (hF : ∀ᶠ v in 𝓝 t, Defined I (Function.update env x v) F)
    (hG : ¬ Defined I (Function.update env x t) G) : ¬ AntiderivHoldsUnder I x cs F G :=
  fun h => hG (h env hc t hF).1.self_of_nhds

end Statements

/-- The certified statement of a calculus rule in a domain. -/
def CRule.Holds (r : CRule) : Domain → Prop
  | .real => match r.shape with
    | .deriv => DerivHoldsUnder Interp.real r.x r.conditions r.body r.result
    | .limit => LimitHolds Interp.real r.x r.point r.body r.result
    | .antideriv => AntiderivHoldsUnder Interp.real r.x r.conditions r.body r.result
    | .antiderivRec =>
      AntiderivRecHolds Interp.real r.x r.conditions r.body r.result r.integrals
    | .antiderivSubst =>
      AntiderivSubstHolds Interp.real r.x r.conditions r.body r.result r.integrals r.substs
    | .antiderivShared =>
      AntiderivSharedHolds Interp.real r.x r.conditions r.body r.result r.integrals
  | .complex => match r.shape with
    | .deriv => DerivHoldsUnder Interp.complex r.x r.conditions r.body r.result
    | .limit => LimitHolds Interp.complex r.x r.point r.body r.result
    | .antideriv => AntiderivHoldsUnder Interp.complex r.x r.conditions r.body r.result
    | .antiderivRec =>
      AntiderivRecHolds Interp.complex r.x r.conditions r.body r.result r.integrals
    | .antiderivSubst =>
      AntiderivSubstHolds Interp.complex r.x r.conditions r.body r.result r.integrals r.substs
    | .antiderivShared =>
      AntiderivSharedHolds Interp.complex r.x r.conditions r.body r.result r.integrals
  | .boolean => False

/-! ## Rules -/

abbrev Helpers.x : Expr := .var "x"

open OSR.Calculus.Helpers
abbrev Helpers.sin (e : Expr) : Expr := .app1 .sin e
abbrev Helpers.cos (e : Expr) : Expr := .app1 .cos e
abbrev Helpers.tan (e : Expr) : Expr := .app1 .tan e
abbrev Helpers.exp (e : Expr) : Expr := .app1 .exp e
abbrev Helpers.ln (e : Expr) : Expr := .app1 .ln e
abbrev Helpers.arctan (e : Expr) : Expr := .app1 .arctan e
abbrev Helpers.f1 (o : Op1) (e : Expr) : Expr := .app1 o e
abbrev Helpers.root2 (e : Expr) : Expr := .app2 .root e (.int 2)
abbrev Helpers.mone : Expr := .int (-1)
abbrev Helpers.add (a b : Expr) : Expr := .app2 .add a b
abbrev Helpers.sub (a b : Expr) : Expr := .app2 .sub a b
abbrev Helpers.mul (a b : Expr) : Expr := .app2 .mul a b
abbrev Helpers.div (a b : Expr) : Expr := .app2 .div a b
abbrev Helpers.sq (e : Expr) : Expr := .pow e (.int 2)
abbrev Helpers.one : Expr := .int 1

def Helpers.repo : String := "OpenSymbolicRules/Calculus"
def Helpers.rev : String := "eb9eb87aa7ffcd6dd7da055fa6b6d87f35f840da"

def Helpers.migrated (legacy : String) : Provenance :=
  { method := .derived,
    sources := [{ name := repo, locator := legacy, revision := some rev, license := some "MIT" }] }

/-! ## Catalogue -/

/-- A calculus rule with its proofs. -/
structure CEntry where
  rule : CRule
  ruleDecl : Lean.Name
  proofs : List (Domain × Lean.Name)
  unproved : List Domain := []
  /-- Theorems refuting `CRule.Holds rule d`, per domain. -/
  counterexamples : List (Domain × Lean.Name) := []
  findings : List String := []
  deriving Repr, Inhabited

/-! ## Reference rewriter -/

/-- Terms the calculus rules act on. -/
inductive CTerm where
  /-- `diff(λy. e)` -/
  | diff (y : String) (e : Expr)
  /-- `limit(a, both_sides, λy. e)` -/
  | limit (a : Expr) (y : String) (e : Expr)
  /-- `int(λy. e)` -/
  | integral (y : String) (e : Expr)
  /-- `λy. e` -/
  | lam (y : String) (e : Expr)
  /-- A value. -/
  | val (e : Expr)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The OpenMath object of a term. -/
@[no_expose] def CTerm.toOM : CTerm → OMObj
  | .diff y e => .oma diffSymbol [lamOM y e]
  | .limit a y e => .oma limitSymbol [a.toOM, .oms bothSidesSymbol, lamOM y e]
  | .integral y e => .oma intSymbol [lamOM y e]
  | .lam y e => lamOM y e
  | .val e => e.toOM

/-- The independence constraints hold for a match binding the bound
variable to `y`. -/
@[no_expose] def CRule.indepOk (r : CRule) (σ : Subst) (y : String) : Bool :=
  r.independent.all fun c => y ∉ (σ.apply c).varList

/-- The conditions of a rule, substituted by a match, are closed and decided
true by exact rational arithmetic (`Cond.decide?`).  Vacuous for a rule
without conditions. -/
@[no_expose] def CRule.conditionsDecided (r : CRule) (σ : Subst) : Bool :=
  r.conditions.all fun c => (c.subst σ).decide? == some true

/-- Apply a rule at the root: the input's bound variable replaces the rule's,
the limit point is matched, and the independence constraints are checked. -/
@[no_expose] def CRule.apply? (r : CRule) : CTerm → Option CTerm
  | .diff y e =>
    if r.shape = .deriv then
      match matchAux r.body e [(r.x, .var y)] with
      | some σ =>
        if r.indepOk σ y && r.conditionsDecided σ then some (.lam y (r.result.subst σ)) else none
      | none => none
    else none
  | .limit a y e =>
    if r.shape = .limit then
      match matchAux r.body e [(r.x, .var y)] with
      | some σ =>
        match matchAux r.point a σ with
        | some σ' => if r.indepOk σ' y then some (.val (r.result.subst σ')) else none
        | none => none
      | none => none
    else none
  | .integral y e =>
    if r.shape = .antideriv then
      match matchAux r.body e [(r.x, .var y)] with
      | some σ =>
        if r.indepOk σ y && r.conditionsDecided σ then some (.lam y (r.result.subst σ))
        else none
      | none => none
    else none
  | _ => none

/-- The first rule that applies, in priority order. -/
@[no_expose] def rewrite : List CRule → CTerm → Option (String × CTerm)
  | [], _ => none
  | r :: rs, t =>
    match r.apply? t with
    | some t' => some (r.id, t')
    | none => rewrite rs t

/-- A rule's result is a lambda or a value, to which no rule applies. -/
theorem apply?_result {r : CRule} {t t' : CTerm} (h : r.apply? t = some t') (q : CRule) :
    q.apply? t' = none := by
  cases t with
  | diff y e =>
    simp only [CRule.apply?] at h
    split at h
    · split at h
      · split at h
        · simp only [Option.some.injEq] at h; subst h; rfl
        · cases h
      · cases h
    · cases h
  | limit a y e =>
    simp only [CRule.apply?] at h
    split at h
    · split at h
      · split at h
        · split at h
          · simp only [Option.some.injEq] at h; subst h; rfl
          · cases h
        · cases h
      · cases h
    · cases h
  | integral y e =>
    simp only [CRule.apply?] at h
    split at h
    · split at h
      · split at h
        · simp only [Option.some.injEq] at h; subst h; rfl
        · cases h
      · cases h
    · cases h
  | lam _ _ => simp [CRule.apply?] at h
  | val _ => simp [CRule.apply?] at h

theorem rewrite_none {t : CTerm} (hn : ∀ q : CRule, q.apply? t = none) :
    ∀ rules, rewrite rules t = none
  | [] => rfl
  | q :: qs => by simp [rewrite, hn q, rewrite_none hn qs]

theorem rewrite_some : ∀ (rules : List CRule) (t : CTerm) (s : String × CTerm),
    rewrite rules t = some s → ∃ q : CRule, q.apply? t = some s.2
  | [], _, _, h => by simp [rewrite] at h
  | r :: rs, t, s, h => by
    simp only [rewrite] at h
    split at h
    · rename_i t' ht
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨r, ht⟩
    · exact rewrite_some rs t s h

/-- **Termination.**  Normalization takes at most one step: no rule applies
to the result of a rule. -/
theorem rewrite_result (rules : List CRule) (t : CTerm) (s : String × CTerm)
    (h : rewrite rules t = some s) : rewrite rules s.2 = none := by
  obtain ⟨q, hq⟩ := rewrite_some rules t s h
  exact rewrite_none (apply?_result hq) _

/-! ## Instantiation soundness -/

section Instance

variable {α : Type} [Field α]

/-- Under a substitution that renames `x` to `y`, an expression whose other
variables are matched by terms not mentioning `y` evaluates as the original,
with `x` given the value `v` and the other variables their images. -/
theorem eval_rename (I : Interp α) {x y : String} {σ : Subst}
    (hσ : σ.find? x = some (.var y)) {e : Expr}
    (he : ∀ n ∈ e.varList, n = x ∨ y ∉ (σ.apply n).varList) (ρ : String → α) (v : α) :
    eval I (Function.update ρ y v) (e.subst σ) = eval I (Function.update (σ.env I ρ) x v) e ∧
      (Defined I (Function.update ρ y v) (e.subst σ) ↔
        Defined I (Function.update (σ.env I ρ) x v) e ∧
          ∀ n ∈ e.varList, n ≠ x → Defined I ρ (σ.apply n)) := by
  have hx : σ.apply x = .var y := by simp [Subst.apply, hσ]
  have himg : ∀ n ∈ e.varList, n ≠ x →
      (∀ m ∈ (σ.apply n).varList, Function.update ρ y v m = ρ m) := by
    intro n hn hnx m hm
    have hy : y ∉ (σ.apply n).varList := (he n hn).resolve_left hnx
    have : m ≠ y := fun h => hy (h ▸ hm)
    simp [Function.update_of_ne this]
  have henv : ∀ n ∈ e.varList,
      σ.env I (Function.update ρ y v) n = Function.update (σ.env I ρ) x v n := by
    intro n hn
    by_cases hnx : n = x
    · subst hnx; simp [Subst.env, hx, eval]
    · rw [Function.update_of_ne hnx]
      exact eval_congr I _ (himg n hn hnx)
  refine ⟨by rw [eval_subst]; exact eval_congr I e henv, ?_⟩
  rw [defined_subst, defined_congr I e henv]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun n hn hnx => (defined_congr I _ (himg n hn hnx)).1 (h2 n hn)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun n hn => ?_⟩
    by_cases hnx : n = x
    · subst hnx; rw [hx]; trivial
    · exact (defined_congr I _ (himg n hn hnx)).2 (h2 n hn hnx)

end Instance

theorem matched_find {x y : String} {p e : Expr} {σ : Subst}
    (h : matchAux p e [(x, .var y)] = some σ) : σ.find? x = some (.var y) :=
  (matchAux_spec p e _ σ h).1 x _ (by simp [Subst.find?])

theorem indep_vars {r : CRule} (hw : r.wellFormed = true) {σ : Subst} {y : String}
    (hi : r.indepOk σ y = true) :
    (∀ n ∈ r.body.varList, n = r.x ∨ y ∉ (σ.apply n).varList) ∧
      (∀ n ∈ r.result.varList, n = r.x ∨ y ∉ (σ.apply n).varList) := by
  simp only [CRule.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
  simp only [CRule.indepOk, List.all_eq_true, decide_eq_true_eq] at hi
  have hb : ∀ n ∈ r.body.varList, n = r.x ∨ y ∉ (σ.apply n).varList := by
    intro n hn
    rcases hw.1.1.1 n hn with h | h
    · exact Or.inl h
    · exact Or.inr (hi n h)
  refine ⟨hb, fun n hn => ?_⟩
  rcases hw.1.1.2 n hn with h | h
  · exact Or.inl h
  · exact hb n h

/-- **Instantiation soundness for derivatives.**  If a derivative rule holds,
its instance on `diff(λy. e)` holds with the input's bound variable. -/
theorem deriv_instance {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) (r : CRule)
    (hw : r.wellFormed = true) (hr : DerivHolds I r.x r.body r.result) {y : String} {e : Expr}
    {σ : Subst} (hm : matchAux r.body e [(r.x, .var y)] = some σ)
    (hi : r.indepOk σ y = true) :
    DerivHolds I y e (r.result.subst σ) := by
  obtain ⟨hb, hres⟩ := indep_vars hw hi
  have hσ := matched_find hm
  have he : r.body.subst σ = e := (matchAux_spec r.body e _ σ hm).2 σ (Subst.Extends.refl σ)
  have hrv : ∀ n ∈ r.result.varList, n ≠ r.x → n ∈ r.body.varList := by
    simp only [CRule.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
    intro n hn hnx; exact (hw.1.1.2 n hn).resolve_left hnx
  intro env t hF
  have hF' : ∀ᶠ v in 𝓝 t, Defined I (Function.update (σ.env I env) r.x v) r.body := by
    filter_upwards [hF] with v hv
    rw [← he] at hv
    exact ((eval_rename I hσ hb env v).2.1 hv).1
  have himg : ∀ n ∈ r.body.varList, n ≠ r.x → Defined I env (σ.apply n) := by
    have ht := hF.self_of_nhds
    rw [← he] at ht
    exact ((eval_rename I hσ hb env t).2.1 ht).2
  obtain ⟨hG, hD⟩ := hr (σ.env I env) t hF'
  refine ⟨(eval_rename I hσ hres env t).2.2 ⟨hG, fun n hn hnx => himg n (hrv n hn hnx) hnx⟩, ?_⟩
  rw [(eval_rename I hσ hres env t).1]
  have hfun : (fun v => eval I (Function.update env y v) e) =
      fun v => eval I (Function.update (σ.env I env) r.x v) r.body := by
    funext v
    rw [← he]
    exact (eval_rename I hσ hb env v).1
  rw [hfun]
  exact hD

/-- `deriv_instance` for a rule with conditions, given that they hold for
every assignment of the instance. -/
theorem deriv_instance_under {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) (r : CRule)
    (hw : r.wellFormed = true) (hr : DerivHoldsUnder I r.x r.conditions r.body r.result) {y : String} {e : Expr}
    {σ : Subst} (hm : matchAux r.body e [(r.x, .var y)] = some σ)
    (hi : r.indepOk σ y = true)
    (hdec : ∀ env : String → 𝕜, ∀ c ∈ r.conditions, c.Holds I (σ.env I env)) :
    DerivHolds I y e (r.result.subst σ) := by
  obtain ⟨hb, hres⟩ := indep_vars hw hi
  have hσ := matched_find hm
  have he : r.body.subst σ = e := (matchAux_spec r.body e _ σ hm).2 σ (Subst.Extends.refl σ)
  have hrv : ∀ n ∈ r.result.varList, n ≠ r.x → n ∈ r.body.varList := by
    simp only [CRule.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
    intro n hn hnx; exact (hw.1.1.2 n hn).resolve_left hnx
  intro env t hF
  have hF' : ∀ᶠ v in 𝓝 t, Defined I (Function.update (σ.env I env) r.x v) r.body := by
    filter_upwards [hF] with v hv
    rw [← he] at hv
    exact ((eval_rename I hσ hb env v).2.1 hv).1
  have himg : ∀ n ∈ r.body.varList, n ≠ r.x → Defined I env (σ.apply n) := by
    have ht := hF.self_of_nhds
    rw [← he] at ht
    exact ((eval_rename I hσ hb env t).2.1 ht).2
  obtain ⟨hG, hD⟩ := hr (σ.env I env) (hdec env) t hF'
  refine ⟨(eval_rename I hσ hres env t).2.2 ⟨hG, fun n hn hnx => himg n (hrv n hn hnx) hnx⟩, ?_⟩
  rw [(eval_rename I hσ hres env t).1]
  have hfun : (fun v => eval I (Function.update env y v) e) =
      fun v => eval I (Function.update (σ.env I env) r.x v) r.body := by
    funext v
    rw [← he]
    exact (eval_rename I hσ hb env v).1
  rw [hfun]
  exact hD

/-- **Instantiation soundness for limits.** -/
theorem limit_instance {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) (r : CRule)
    (hw : r.wellFormed = true) (hr : LimitHolds I r.x r.point r.body r.result) {y : String}
    {a e : Expr} {σ σ' : Subst} (hm : matchAux r.body e [(r.x, .var y)] = some σ)
    (hp : matchAux r.point a σ = some σ') (hi : r.indepOk σ' y = true) :
    LimitHolds I y a e (r.result.subst σ') := by
  obtain ⟨hb, hres⟩ := indep_vars hw hi
  have hext := (matchAux_spec r.point a σ σ' hp)
  have hσ : σ'.find? r.x = some (.var y) := hext.1 _ _ (matched_find hm)
  have he : r.body.subst σ' = e :=
    (matchAux_spec r.body e _ σ hm).2 σ' hext.1
  have ha : r.point.subst σ' = a := hext.2 σ' (Subst.Extends.refl σ')
  intro env hF
  have hpt : eval I env a = eval I (σ'.env I env) r.point := by rw [← ha, eval_subst]
  rw [hpt] at hF
  have hF' : ∀ᶠ v in 𝓝[≠] (eval I (σ'.env I env) r.point),
      Defined I (Function.update (σ'.env I env) r.x v) r.body := by
    filter_upwards [hF] with v hv
    rw [← he] at hv
    exact ((eval_rename I hσ hb env v).2.1 hv).1
  have himg : ∀ n ∈ r.body.varList, n ≠ r.x → Defined I env (σ'.apply n) := by
    obtain ⟨v, hv⟩ := hF.exists
    rw [← he] at hv
    exact ((eval_rename I hσ hb env v).2.1 hv).2
  obtain ⟨hL, hT⟩ := hr (σ'.env I env) hF'
  refine ⟨?_, ?_⟩
  · rw [defined_subst]
    refine ⟨hL, fun n hn => ?_⟩
    by_cases hnx : n = r.x
    · subst hnx; simp [Subst.apply, hσ, Defined]
    · simp only [CRule.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
      exact himg n ((hw.1.1.2 n hn).resolve_left hnx) hnx
  · rw [hpt, eval_subst]
    have hfun : (fun v => eval I (Function.update env y v) e) =
        fun v => eval I (Function.update (σ'.env I env) r.x v) r.body := by
      funext v
      rw [← he]
      exact (eval_rename I hσ hb env v).1
    rw [hfun]
    exact hT

/-- **Instantiation soundness for antiderivatives.** -/
theorem antideriv_instance {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) (r : CRule)
    (hw : r.wellFormed = true) (hr : AntiderivHolds I r.x r.body r.result) {y : String}
    {e : Expr} {σ : Subst} (hm : matchAux r.body e [(r.x, .var y)] = some σ)
    (hi : r.indepOk σ y = true) :
    AntiderivHolds I y e (r.result.subst σ) := by
  obtain ⟨hb, hres⟩ := indep_vars hw hi
  have hσ := matched_find hm
  have he : r.body.subst σ = e := (matchAux_spec r.body e _ σ hm).2 σ (Subst.Extends.refl σ)
  have hrv : ∀ n ∈ r.result.varList, n ≠ r.x → n ∈ r.body.varList := by
    simp only [CRule.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
    intro n hn hnx; exact (hw.1.1.2 n hn).resolve_left hnx
  intro env t hF
  have hF' : ∀ᶠ v in 𝓝 t, Defined I (Function.update (σ.env I env) r.x v) r.body := by
    filter_upwards [hF] with v hv
    rw [← he] at hv
    exact ((eval_rename I hσ hb env v).2.1 hv).1
  have himg : ∀ n ∈ r.body.varList, n ≠ r.x → Defined I env (σ.apply n) := by
    have ht := hF.self_of_nhds
    rw [← he] at ht
    exact ((eval_rename I hσ hb env t).2.1 ht).2
  obtain ⟨hG, hD⟩ := hr (σ.env I env) t hF'
  refine ⟨?_, ?_⟩
  · filter_upwards [hG] with v hv
    exact (eval_rename I hσ hres env v).2.2 ⟨hv, fun n hn hnx => himg n (hrv n hn hnx) hnx⟩
  · have hval : eval I (Function.update env y t) e =
        eval I (Function.update (σ.env I env) r.x t) r.body := by
      rw [← he]
      exact (eval_rename I hσ hb env t).1
    have hfun : (fun v => eval I (Function.update env y v) (r.result.subst σ)) =
        fun v => eval I (Function.update (σ.env I env) r.x v) r.result := by
      funext v
      exact (eval_rename I hσ hres env v).1
    rw [hval, hfun]
    exact hD

/-- **Instantiation soundness for conditional antiderivatives.**  The
conditions hold under the assignment induced by the match. -/
theorem antideriv_instance_under {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) (r : CRule)
    (hw : r.wellFormed = true) (hr : AntiderivHoldsUnder I r.x r.conditions r.body r.result)
    {y : String}
    {e : Expr} {σ : Subst} (hm : matchAux r.body e [(r.x, .var y)] = some σ)
    (hi : r.indepOk σ y = true)
    (hdec : ∀ env : String → 𝕜, ∀ c ∈ r.conditions, c.Holds I (σ.env I env)) :
    AntiderivHolds I y e (r.result.subst σ) := by
  obtain ⟨hb, hres⟩ := indep_vars hw hi
  have hσ := matched_find hm
  have he : r.body.subst σ = e := (matchAux_spec r.body e _ σ hm).2 σ (Subst.Extends.refl σ)
  have hrv : ∀ n ∈ r.result.varList, n ≠ r.x → n ∈ r.body.varList := by
    simp only [CRule.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
    intro n hn hnx; exact (hw.1.1.2 n hn).resolve_left hnx
  intro env t hF
  have hF' : ∀ᶠ v in 𝓝 t, Defined I (Function.update (σ.env I env) r.x v) r.body := by
    filter_upwards [hF] with v hv
    rw [← he] at hv
    exact ((eval_rename I hσ hb env v).2.1 hv).1
  have himg : ∀ n ∈ r.body.varList, n ≠ r.x → Defined I env (σ.apply n) := by
    have ht := hF.self_of_nhds
    rw [← he] at ht
    exact ((eval_rename I hσ hb env t).2.1 ht).2
  obtain ⟨hG, hD⟩ := hr (σ.env I env) (hdec env) t hF'
  refine ⟨?_, ?_⟩
  · filter_upwards [hG] with v hv
    exact (eval_rename I hσ hres env v).2.2 ⟨hv, fun n hn hnx => himg n (hrv n hn hnx) hnx⟩
  · have hval : eval I (Function.update env y t) e =
        eval I (Function.update (σ.env I env) r.x t) r.body := by
      rw [← he]
      exact (eval_rename I hσ hb env t).1
    have hfun : (fun v => eval I (Function.update env y v) (r.result.subst σ)) =
        fun v => eval I (Function.update (σ.env I env) r.x v) r.result := by
      funext v
      exact (eval_rename I hσ hres env v).1
    rw [hval, hfun]
    exact hD

/-- What a rewrite step means: the derivative, limit or antiderivative
statement for the input and the result. -/
@[no_expose] def Correct {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) : CTerm → CTerm → Prop
  | .diff y e, .lam y' g => y = y' ∧ DerivHolds I y e g
  | .limit a y e, .val L => LimitHolds I y a e L
  | .integral y e, .lam y' g => y = y' ∧ AntiderivHolds I y e g
  | _, _ => False

/-- The statement of a rule in an interpretation. -/
def CRule.HoldsIn {𝕜 : Type} [NontriviallyNormedField 𝕜] (r : CRule) (I : Interp 𝕜) : Prop :=
  match r.shape with
  | .deriv => DerivHoldsUnder I r.x r.conditions r.body r.result
  | .limit => LimitHolds I r.x r.point r.body r.result
  | .antideriv => AntiderivHoldsUnder I r.x r.conditions r.body r.result
  | .antiderivRec => AntiderivRecHolds I r.x r.conditions r.body r.result r.integrals
  | .antiderivSubst =>
    AntiderivSubstHolds I r.x r.conditions r.body r.result r.integrals r.substs
  | .antiderivShared => AntiderivSharedHolds I r.x r.conditions r.body r.result r.integrals

/-- **Engine soundness.**  A step with a well-formed rule that holds in `I`
is correct in `I`.  A conditional antiderivative rule is applied only when its
substituted conditions are decided true (`CRule.conditionsDecided`), which
implies them in an interpretation of characteristic zero ordering rational
values as ℚ does (`Cond.decide?_sound`). -/
theorem apply?_sound {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] (I : Interp 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) {r : CRule}
    (hw : r.wellFormed = true) (hr : r.HoldsIn I) {t t' : CTerm} (h : r.apply? t = some t') :
    Correct I t t' := by
  cases t with
  | diff y e =>
    simp only [CRule.apply?] at h
    split at h
    · rename_i hs
      split at h
      · rename_i σ hm
        split at h
        · rename_i hi
          simp only [Option.some.injEq] at h
          subst h
          simp only [CRule.HoldsIn, hs] at hr
          simp only [Bool.and_eq_true] at hi
          refine ⟨rfl, deriv_instance_under I r hw hr hm hi.1 fun env c hc => ?_⟩
          have hd := hi.2
          simp only [CRule.conditionsDecided, List.all_eq_true, beq_iff_eq] at hd
          exact Cond.holds_subst I env σ c (Cond.decide?_sound I hlt env _ (hd c hc))
        · cases h
      · cases h
    · cases h
  | limit a y e =>
    simp only [CRule.apply?] at h
    split at h
    · rename_i hs
      split at h
      · rename_i σ hm
        split at h
        · rename_i σ' hp
          split at h
          · rename_i hi
            simp only [Option.some.injEq] at h
            subst h
            simp only [CRule.HoldsIn, hs] at hr
            exact limit_instance I r hw hr hm hp hi
          · cases h
        · cases h
      · cases h
    · cases h
  | integral y e =>
    simp only [CRule.apply?] at h
    split at h
    · rename_i hs
      split at h
      · rename_i σ hm
        split at h
        · rename_i hi
          simp only [Option.some.injEq] at h
          subst h
          simp only [CRule.HoldsIn, hs] at hr
          simp only [Bool.and_eq_true] at hi
          refine ⟨rfl, antideriv_instance_under I r hw hr hm hi.1 fun env c hc => ?_⟩
          have hd := hi.2
          simp only [CRule.conditionsDecided, List.all_eq_true, beq_iff_eq] at hd
          exact Cond.holds_subst I env σ c (Cond.decide?_sound I hlt env _ (hd c hc))
        · cases h
      · cases h
    · cases h
  | lam _ _ => simp [CRule.apply?] at h
  | val _ => simp [CRule.apply?] at h

theorem holds_real {r : CRule} (h : r.Holds .real) : r.HoldsIn Interp.real := by
  unfold CRule.HoldsIn; unfold CRule.Holds at h; exact h

theorem holds_complex {r : CRule} (h : r.Holds .complex) : r.HoldsIn Interp.complex := by
  unfold CRule.HoldsIn; unfold CRule.Holds at h; exact h

end OSR.Calculus
