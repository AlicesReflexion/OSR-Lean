module

public import OSR.Interp

@[expose] public section

/-!
# Core v2 prototype: open heads, function metavariables, binder heads

A scratch copy of the v1 expression language (`OSR.Expr`, `OSR.eval`,
`OSR.Defined`, `OSR.Cond`) with the three constructors and two conditions
core v2 adds (docs/core-v2.md).  It is built on the current core without
changing it: in core v2 itself the new constructors go into `OSR.Expr`, and
`Ext` becomes a field of `OSR.Interp` with a default, so every existing
rule and proof keeps its meaning.

* `Expr.head s args`: a head whose meaning lives in its own module
  (`HeadSem`), not in the core.
* `Expr.fn f args`: a function metavariable (Rubi `F_[…]`, or a wildcard
  `u_` that may depend on `x`, written `fn "u" [x]`).
* `Expr.bind s x bodies args`: a head that takes functions of a bound
  variable (`PolynomialQuotient[P, Q, x]`, `Coeff[P, x, k]`, `Sum`).
* `Cond.pred s x bodies args`: a predicate head (`PolyQ[P, x]`, the
  meaning of a syntactic predicate), and `Cond.nrat a` (`Not[RationalQ]`).

The statement of a rule quantifies over every extension `E` of the
interpretation that gives the listed heads their registered meaning
(`Ext.Admits`); every other symbol, in particular every function
metavariable, is arbitrary.
-/

namespace OSR.CoreV2

open OSR

/-- A partial function: its value and where it is defined. -/
structure PFun (α : Type) where
  val : α → α
  dom : α → Prop

/-- Core v2 expressions: the v1 fragment and three open constructors. -/
inductive Expr where
  | var (name : String)
  | int (value : Int)
  | const (c : Const)
  | app1 (op : Op1) (arg : Expr)
  | app2 (op : Op2) (lhs rhs : Expr)
  | pow (base exponent : Expr)
  /-- A head with a modular meaning (`HeadSem`), applied to values. -/
  | head (s : OMSymbol) (args : List Expr)
  /-- A function metavariable applied to values. -/
  | fn (f : String) (args : List Expr)
  /-- A head applied to functions of the bound variable `x` and to values. -/
  | bind (s : OMSymbol) (x : String) (bodies : List Expr) (args : List Expr)
  deriving Repr, Inhabited

-- Decidable equality.  `deriving DecidableEq` does not handle the nested
-- `List Expr`, so it is written out, by mutual structural recursion.
mutual
def Expr.decEq (a b : Expr) : Decidable (a = b) :=
  if hc : a.ctorIdx = b.ctorIdx then
    match a, b, hc with
    | .var m, .var n, _ => if h : m = n then isTrue (h ▸ rfl) else isFalse (by simp [h])
    | .int m, .int n, _ => if h : m = n then isTrue (h ▸ rfl) else isFalse (by simp [h])
    | .const c, .const d, _ => isTrue (by cases c; cases d; rfl)
    | .app1 o a, .app1 p b, _ =>
      if h : o = p then
        match Expr.decEq a b with
        | isTrue hab => isTrue (by subst h; subst hab; rfl)
        | isFalse hab => isFalse (by simp [hab])
      else isFalse (by simp [h])
    | .app2 o a b, .app2 p c d, _ =>
      if h : o = p then
        match Expr.decEq a c, Expr.decEq b d with
        | isTrue h1, isTrue h2 => isTrue (by subst h; subst h1; subst h2; rfl)
        | isFalse h1, _ => isFalse (by simp [h1])
        | _, isFalse h2 => isFalse (by simp [h2])
      else isFalse (by simp [h])
    | .pow a b, .pow c d, _ =>
      match Expr.decEq a c, Expr.decEq b d with
      | isTrue h1, isTrue h2 => isTrue (by subst h1; subst h2; rfl)
      | isFalse h1, _ => isFalse (by simp [h1])
      | _, isFalse h2 => isFalse (by simp [h2])
    | .head s as, .head t bs, _ =>
      if h : s = t then
        match Expr.decEqList as bs with
        | isTrue h1 => isTrue (by subst h; subst h1; rfl)
        | isFalse h1 => isFalse (by simp [h1])
      else isFalse (by simp [h])
    | .fn f as, .fn g bs, _ =>
      if h : f = g then
        match Expr.decEqList as bs with
        | isTrue h1 => isTrue (by subst h; subst h1; rfl)
        | isFalse h1 => isFalse (by simp [h1])
      else isFalse (by simp [h])
    | .bind s x as cs, .bind t y bs ds, _ =>
      if h : s = t ∧ x = y then
        match Expr.decEqList as bs, Expr.decEqList cs ds with
        | isTrue h1, isTrue h2 => isTrue (by obtain ⟨rfl, rfl⟩ := h; subst h1; subst h2; rfl)
        | isFalse h1, _ => isFalse (by simp [h1])
        | _, isFalse h2 => isFalse (by simp [h2])
      else isFalse (by intro e; cases e; exact h ⟨rfl, rfl⟩)
  else isFalse (fun e => hc (e ▸ rfl))
def Expr.decEqList : (as bs : List Expr) → Decidable (as = bs)
  | [], [] => isTrue rfl
  | a :: as, b :: bs =>
    match Expr.decEq a b, Expr.decEqList as bs with
    | isTrue h1, isTrue h2 => isTrue (by subst h1; subst h2; rfl)
    | isFalse h1, _ => isFalse (by simp [h1])
    | _, isFalse h2 => isFalse (by simp [h2])
  | [], _ :: _ => isFalse (by simp)
  | _ :: _, [] => isFalse (by simp)
end

instance : DecidableEq Expr := Expr.decEq

/-- The open part of an interpretation.  In core v2 this is a field of
`OSR.Interp` whose default interprets nothing (`Ext.none`). -/
structure Ext (α : Type) where
  head : OMSymbol → List α → α
  headDefined : OMSymbol → List α → Prop
  bind : OMSymbol → List (PFun α) → List α → α
  bindDefined : OMSymbol → List (PFun α) → List α → Prop
  pred : OMSymbol → List (PFun α) → List α → Prop
  fn : String → List α → α
  fnDefined : String → List α → Prop

/-- Nothing interpreted: every open construct is undefined. -/
def Ext.none {α : Type} [Zero α] : Ext α where
  head _ _ := 0
  headDefined _ _ := False
  bind _ _ _ := 0
  bindDefined _ _ _ := False
  pred _ _ _ := False
  fn _ _ := 0
  fnDefined _ _ := False

variable {α : Type} [Field α]

/-- An interpretation with its open part. -/
structure Interp2 (α : Type) [Field α] extends Interp α where
  ext : Ext α

mutual

/-- The value of an expression. -/
def eval (I : Interp2 α) (env : String → α) : Expr → α
  | .var n => env n
  | .int z => (z : α)
  | .const .pi => I.pi
  | .app1 .neg a => -eval I env a
  | .app1 .sin a => I.sin (eval I env a)
  | .app1 .cos a => I.cos (eval I env a)
  | .app1 .tan a => I.tan (eval I env a)
  | .app1 .arctan a => I.arctan (eval I env a)
  | .app1 .exp a => I.exp (eval I env a)
  | .app1 .ln a => I.ln (eval I env a)
  | .app1 o a => I.fn o (eval I env a)
  | .app2 .add a b => eval I env a + eval I env b
  | .app2 .sub a b => eval I env a - eval I env b
  | .app2 .mul a b => eval I env a * eval I env b
  | .app2 .div a b => eval I env a / eval I env b
  | .app2 .root a b => I.root (eval I env a) (eval I env b)
  | .pow a e =>
    match I.toInt? (eval I env e) with
    | some n => eval I env a ^ n
    | none => 0
  | .head s args => I.ext.head s (evalList I env args)
  | .fn f args => I.ext.fn f (evalList I env args)
  | .bind s x bodies args => I.ext.bind s (evalFns I env x bodies) (evalList I env args)

/-- The values of a list of expressions. -/
def evalList (I : Interp2 α) (env : String → α) : List Expr → List α
  | [] => []
  | a :: as => eval I env a :: evalList I env as

/-- The functions of `x` a list of bodies denotes, with their domains. -/
def evalFns (I : Interp2 α) (env : String → α) (x : String) : List Expr → List (PFun α)
  | [] => []
  | b :: bs => ⟨fun v => eval I (Function.update env x v) b,
      fun v => Defined I (Function.update env x v) b⟩ :: evalFns I env x bs

/-- Where an expression is defined. -/
def Defined (I : Interp2 α) (env : String → α) : Expr → Prop
  | .var _ => True
  | .int _ => True
  | .const _ => True
  | .app1 .tan a => Defined I env a ∧ I.tanDefined (eval I env a)
  | .app1 .arctan a => Defined I env a ∧ I.arctanDefined (eval I env a)
  | .app1 .ln a => Defined I env a ∧ I.lnDefined (eval I env a)
  | .app1 .exp a => Defined I env a
  | .app1 .neg a => Defined I env a
  | .app1 .sin a => Defined I env a
  | .app1 .cos a => Defined I env a
  | .app1 o a => Defined I env a ∧ I.fnDefined o (eval I env a)
  | .app2 .div a b => Defined I env a ∧ Defined I env b ∧ eval I env b ≠ 0
  | .app2 .root a b => Defined I env a ∧ Defined I env b ∧
      I.rootDefined (eval I env a) (eval I env b)
  | .app2 .add a b => Defined I env a ∧ Defined I env b
  | .app2 .sub a b => Defined I env a ∧ Defined I env b
  | .app2 .mul a b => Defined I env a ∧ Defined I env b
  | .pow a e => Defined I env a ∧ Defined I env e ∧
      ∃ n, I.toInt? (eval I env e) = some n ∧ (n < 0 → eval I env a ≠ 0)
  | .head s args => DefinedList I env args ∧ I.ext.headDefined s (evalList I env args)
  | .fn f args => DefinedList I env args ∧ I.ext.fnDefined f (evalList I env args)
  | .bind s x bodies args => DefinedList I env args ∧
      I.ext.bindDefined s (evalFns I env x bodies) (evalList I env args)

/-- Every expression of a list is defined. -/
def DefinedList (I : Interp2 α) (env : String → α) : List Expr → Prop
  | [] => True
  | a :: as => Defined I env a ∧ DefinedList I env as

end

/-- Conditions: the v1 conditions, an irrationality condition, and predicate
heads. -/
inductive Cond where
  | ne (a b : Expr)
  | gt (a b : Expr)
  | eq (a b : Expr)
  | int (a : Expr)
  | ge (a b : Expr)
  | or (c d : Cond)
  | nint (a : Expr)
  | rat (a : Expr)
  /-- The expression is defined and not rational (`Not[RationalQ[a]]`). -/
  | nrat (a : Expr)
  /-- A predicate head on functions of `x` and on values (`PolyQ[P, x]`). -/
  | pred (s : OMSymbol) (x : String) (bodies : List Expr) (args : List Expr)
  deriving Repr, Inhabited, DecidableEq

/-- Meaning of a condition. -/
def Cond.Holds (I : Interp2 α) (env : String → α) : Cond → Prop
  | .ne a b => Defined I env a ∧ Defined I env b ∧ eval I env a ≠ eval I env b
  | .gt a b => Defined I env a ∧ Defined I env b ∧ I.lt (eval I env b) (eval I env a)
  | .eq a b => Defined I env a ∧ Defined I env b ∧ eval I env a = eval I env b
  | .int a => Defined I env a ∧ ∃ n, I.toInt? (eval I env a) = some n
  | .ge a b => Defined I env a ∧ Defined I env b ∧
      (I.lt (eval I env b) (eval I env a) ∨ eval I env a = eval I env b)
  | .or c d => c.Holds I env ∨ d.Holds I env
  | .nint a => Defined I env a ∧ ¬ ∃ n, I.toInt? (eval I env a) = some n
  | .rat a => Defined I env a ∧ ∃ q : ℚ, eval I env a = (q : α)
  | .nrat a => Defined I env a ∧ ¬ ∃ q : ℚ, eval I env a = (q : α)
  | .pred s x bodies args => DefinedList I env args ∧
      I.ext.pred s (evalFns I env x bodies) (evalList I env args)

/-! ## Modular head semantics -/

/-- The meaning of one head in one domain. -/
inductive Meaning (α : Type) where
  /-- A function of values (`Expr.head`): value and domain. -/
  | point (val : List α → α) (dom : List α → Prop)
  /-- A function of functions and values (`Expr.bind`). -/
  | binder (val : List (PFun α) → List α → α) (dom : List (PFun α) → List α → Prop)
  /-- A predicate (`Cond.pred`). -/
  | predicate (holds : List (PFun α) → List α → Prop)

/-- A head's meaning, in its own module.  `none` in a domain means the head
has no interpretation there: a rule using it is unsupported in that domain. -/
structure HeadSem where
  sym : OMSymbol
  real : Option (Meaning ℝ) := none
  complex : Option (Meaning ℂ) := none

/-- `E` gives the symbol `s` the meaning `m`. -/
def Ext.Gives (E : Ext α) (s : OMSymbol) : Meaning α → Prop
  | .point v d => ∀ xs, E.head s xs = v xs ∧ (E.headDefined s xs ↔ d xs)
  | .binder v d => ∀ fs xs, E.bind s fs xs = v fs xs ∧ (E.bindDefined s fs xs ↔ d fs xs)
  | .predicate p => ∀ fs xs, E.pred s fs xs ↔ p fs xs

/-- Every listed head has a meaning in the domain (`sel` picks it), and
no symbol is listed twice. -/
def Supported (sel : HeadSem → Option (Meaning α)) (hs : List HeadSem) : Prop :=
  (hs.map (·.sym)).Nodup ∧ ∀ h ∈ hs, (sel h).isSome

/-- `E` gives every listed head its registered meaning. -/
def Ext.Admits (E : Ext α) (sel : HeadSem → Option (Meaning α)) (hs : List HeadSem) : Prop :=
  ∀ h ∈ hs, ∀ m, sel h = some m → E.Gives h.sym m

/-- The meaning listed for a symbol (the first one). -/
def lookupMeaning (ms : List (OMSymbol × Meaning α)) (s : OMSymbol) : Option (Meaning α) :=
  (ms.find? fun p => decide (p.1 = s)).map (·.2)

/-- The extension built from a list of meanings (the first one listed for a
symbol wins); everything else uninterpreted. -/
noncomputable def Ext.ofList [Zero α] (ms : List (OMSymbol × Meaning α)) : Ext α where
  head s xs := match lookupMeaning ms s with
    | some (.point v _) => v xs
    | _ => 0
  headDefined s xs := match lookupMeaning ms s with
    | some (.point _ d) => d xs
    | _ => False
  bind s fs xs := match lookupMeaning ms s with
    | some (.binder v _) => v fs xs
    | _ => 0
  bindDefined s fs xs := match lookupMeaning ms s with
    | some (.binder _ d) => d fs xs
    | _ => False
  pred s fs xs := match lookupMeaning ms s with
    | some (.predicate p) => p fs xs
    | _ => False
  fn _ _ := 0
  fnDefined _ _ := False

/-- **Non-vacuity.**  For supported heads, some extension admits them, so a
statement `∀ E, E.Admits … → P E` is never vacuously true. -/
theorem admits_nonempty (sel : HeadSem → Option (Meaning α)) (hs : List HeadSem)
    (hsup : Supported sel hs) :
    ∃ E : Ext α, E.Admits sel hs := by
  classical
  refine ⟨Ext.ofList (hs.filterMap fun h => (sel h).map fun m => (h.sym, m)), ?_⟩
  intro h hh m hm
  -- the lookup of `h.sym` finds `h`'s own meaning, because symbols are distinct
  have hlook : lookupMeaning (hs.filterMap fun h => (sel h).map fun m => (h.sym, m)) h.sym = some m := by
    obtain ⟨hnd, -⟩ := hsup
    induction hs with
    | nil => simp at hh
    | cons g gs ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      rcases List.mem_cons.1 hh with rfl | hg
      · simp [hm, lookupMeaning]
      · have hne : g.sym ≠ h.sym := fun e => hnd.1 ⟨h, hg, e.symm⟩
        cases hsg : sel g with
        | none => simpa [List.filterMap_cons, hsg] using ih hg hnd.2
        | some mg =>
          have := ih hg hnd.2
          simpa [lookupMeaning, List.filterMap_cons, hsg, List.find?_cons, hne] using this
  cases m <;> intro <;> simp [Ext.ofList, hlook]

/-! ## Statements -/

open Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The assignment at `v` for a rule with residual integrals (as v1 `recEnv`). -/
def recEnv (env : String → 𝕜) (holes : List String) (Φ : String → 𝕜 → 𝕜) (x : String)
    (v : 𝕜) : String → 𝕜 :=
  Function.update (fun n => if n ∈ holes then Φ n v else env n) x v

/-- v1 `AntiderivRecHolds`, over core v2 expressions. -/
def AntiderivRecHolds (I : Interp2 𝕜) (x : String) (cs : List Cond) (F G : Expr)
    (ints : List (String × Expr)) : Prop :=
  ∀ env : String → 𝕜, (∀ c ∈ cs, c.Holds I env) → ∀ t : 𝕜,
    (∀ᶠ v in 𝓝 t, Defined I (Function.update env x v) F) →
      (∀ i ∈ ints, ∀ᶠ v in 𝓝 t, Defined I (Function.update env x v) i.2) ∧
      ∀ Φ : String → 𝕜 → 𝕜,
        (∀ i ∈ ints, HasDerivAt (Φ i.1) (eval I (Function.update env x t) i.2) t) →
          (∀ᶠ v in 𝓝 t, Defined I (recEnv env (ints.map (·.1)) Φ x v) G) ∧
            HasDerivAt (fun v => eval I (recEnv env (ints.map (·.1)) Φ x v) G)
              (eval I (Function.update env x t) F) t

/-- A core v2 rule with residual integrals (the prototype needs only this shape). -/
structure RuleV2 where
  x : String
  body : Expr
  result : Expr
  conditions : List Cond := []
  integrals : List (String × Expr) := []

/-- The real interpretation with an open part. -/
noncomputable def Interp2.real (E : Ext ℝ) : Interp2 ℝ := { Interp.real with ext := E }

/-- The complex interpretation with an open part. -/
noncomputable def Interp2.complex (E : Ext ℂ) : Interp2 ℂ := { Interp.complex with ext := E }

/-- **The core v2 statement** over ℝ: the heads `hs` are supported, and for
every extension giving them their registered meaning (every function
metavariable and unlisted symbol arbitrary), the rule holds. -/
def RuleV2.HoldsReal (hs : List HeadSem) (r : RuleV2) : Prop :=
  Supported HeadSem.real hs ∧
    ∀ E : Ext ℝ, E.Admits HeadSem.real hs →
      AntiderivRecHolds (Interp2.real E) r.x r.conditions r.body r.result r.integrals

end OSR.CoreV2
