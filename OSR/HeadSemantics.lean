module

public import OSR.FractionalPower.Semantics

@[expose] public section

/-!
# Head semantics (core v2)

The core gives no meaning to the open constructors of core v2: a head
(`Expr.head`, `Expr.bind`, `Cond.pred`) and a function metavariable
(`Expr.fn`) are read through the open part `Interp.ext`.  A head's meaning is
given by its own module under `OSR/Heads/` as a `HeadSem`; a rule that uses
heads is stated with `CRule.HoldsX hs r d` (or `CRule.HoldsFX` in the
extension `fractional_powers/1`):

* the heads `hs` are **supported** in the domain: each has a meaning there,
  and no symbol is listed twice (`Supported`);
* for **every** open part `E` that gives the listed heads their meaning
  (`Ext.Admits`), the v1 statement holds in the interpretation with `E`.
  Function metavariables and every unlisted symbol are arbitrary in `E`, so
  a rule about `F_[x]` holds for every function `F`.

Some `E` always admits supported heads (`admits_nonempty`), so the universal
statement is never vacuously true.  The exporter refuses `Holds`/`HoldsF`
proofs (and their negations) for a rule that uses a core v2 constructor: such
a rule must be stated with `HoldsX`/`HoldsFX`, whose head list it checks
against the rule's head symbols.
-/

namespace OSR

variable {α : Type}

/-- The meaning of one head in one domain. -/
inductive Meaning (α : Type) where
  /-- A function of values (`Expr.head`): value and domain. -/
  | point (val : List α → α) (dom : List α → Prop)
  /-- A function of functions and values (`Expr.bind`): the value sees the
  functions, the domain also where they are defined. -/
  | binder (val : List (α → α) → List α → α) (dom : List (PFun α) → List α → Prop)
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
  | .binder v d => (∀ fs xs, E.bind s fs xs = v fs xs) ∧
      ∀ ps xs, (E.bindDefined s ps xs ↔ d ps xs)
  | .predicate p => ∀ fs xs, E.pred s fs xs ↔ p fs xs

/-- Every listed head has a meaning in the domain (`sel` picks it), and no
symbol is listed twice. -/
def Supported (sel : HeadSem → Option (Meaning α)) (hs : List HeadSem) : Prop :=
  (hs.map (·.sym)).Nodup ∧ ∀ h ∈ hs, (sel h).isSome

/-- `E` gives every listed head its registered meaning. -/
def Ext.Admits (E : Ext α) (sel : HeadSem → Option (Meaning α)) (hs : List HeadSem) : Prop :=
  ∀ h ∈ hs, ∀ m, sel h = some m → E.Gives h.sym m

/-- The meaning listed for a symbol (the first one). -/
def lookupMeaning (ms : List (OMSymbol × Meaning α)) (s : OMSymbol) : Option (Meaning α) :=
  (ms.find? fun p => decide (p.1 = s)).map (·.2)

/-- The open part built from a list of meanings (the first one listed for a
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

/-- **Non-vacuity.**  For supported heads some open part admits them, so a
statement `∀ E, E.Admits … → P E` is never vacuously true. -/
theorem admits_nonempty [Zero α] (sel : HeadSem → Option (Meaning α)) (hs : List HeadSem)
    (hsup : Supported sel hs) :
    ∃ E : Ext α, E.Admits sel hs := by
  classical
  refine ⟨Ext.ofList (hs.filterMap fun h => (sel h).map fun m => (h.sym, m)), ?_⟩
  intro h hh m hm
  have hlook : lookupMeaning (hs.filterMap fun h => (sel h).map fun m => (h.sym, m)) h.sym
      = some m := by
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
  cases m <;> simp [Ext.Gives, Ext.ofList, hlook]

/-- An interpretation with the open part `E`. -/
def Interp.withExt [Field α] (I : Interp α) (E : Ext α) : Interp α := { I with ext := E }

namespace Calculus

open FractionalPower

/-- The statement of a rule in an interpretation (every shape). -/
def CRule.HoldsShape {𝕜 : Type} [NontriviallyNormedField 𝕜] (r : CRule) (I : Interp 𝕜) :
    Prop :=
  match r.shape with
  | .deriv => DerivHoldsUnder I r.x r.conditions r.body r.result
  | .limit => LimitHolds I r.x r.point r.body r.result
  | .antideriv => AntiderivHoldsUnder I r.x r.conditions r.body r.result
  | .antiderivRec => AntiderivRecHolds I r.x r.conditions r.body r.result r.integrals
  | .antiderivSubst =>
    AntiderivSubstHolds I r.x r.conditions r.body r.result r.integrals r.substs
  | .antiderivShared => AntiderivSharedHolds I r.x r.conditions r.body r.result r.integrals

/-- **The core v2 statement.**  The heads `hs` are supported in the domain,
and for every open part giving them their meaning (function metavariables and
every other symbol arbitrary), the rule holds. -/
def CRule.HoldsX (hs : List HeadSem) (r : CRule) : Domain → Prop
  | .real => Supported HeadSem.real hs ∧
      ∀ E : Ext ℝ, E.Admits HeadSem.real hs → r.HoldsShape (Interp.real.withExt E)
  | .complex => Supported HeadSem.complex hs ∧
      ∀ E : Ext ℂ, E.Admits HeadSem.complex hs → r.HoldsShape (Interp.complex.withExt E)
  | .boolean => False

/-- The statement of a rule in the extension `fractional_powers/1`, in an
interpretation and power extension. -/
def CRule.HoldsShapeF {𝕜 : Type} [NontriviallyNormedField 𝕜] (r : CRule) (I : Interp 𝕜)
    (P : PowerExt I) : Prop :=
  match r.shape with
  | .deriv => DerivHoldsUnderF I P r.x r.conditions r.body r.result
  | .limit => LimitHoldsF I P r.x r.point r.body r.result
  | .antideriv => AntiderivHoldsUnderF I P r.x r.conditions r.body r.result
  | .antiderivRec => AntiderivRecHoldsF I P r.x r.conditions r.body r.result r.integrals
  | .antiderivSubst =>
    AntiderivSubstHoldsF I P r.x r.conditions r.body r.result r.integrals r.substs
  | .antiderivShared => AntiderivSharedHoldsF I P r.x r.conditions r.body r.result r.integrals

/-- The real power extension, over an interpretation with an open part. -/
noncomputable def _root_.OSR.FractionalPower.PowerExt.realWith (E : Ext ℝ) : PowerExt (Interp.real.withExt E) where
  pow u p := u ^ p
  powDefined u p := 0 < u ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k)

/-- The complex power extension, over an interpretation with an open part. -/
noncomputable def _root_.OSR.FractionalPower.PowerExt.complexWith (E : Ext ℂ) : PowerExt (Interp.complex.withExt E) where
  pow u p := u ^ p
  powDefined u p := u ∈ Complex.slitPlane ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k)

/-- **The core v2 statement in `fractional_powers/1`.** -/
def CRule.HoldsFX (hs : List HeadSem) (r : CRule) : Domain → Prop
  | .real => Supported HeadSem.real hs ∧
      ∀ E : Ext ℝ, E.Admits HeadSem.real hs →
        r.HoldsShapeF (Interp.real.withExt E) (PowerExt.realWith E)
  | .complex => Supported HeadSem.complex hs ∧
      ∀ E : Ext ℂ, E.Admits HeadSem.complex hs →
        r.HoldsShapeF (Interp.complex.withExt E) (PowerExt.complexWith E)
  | .boolean => False

/-- The expressions of a rule: body, point, result, conditions' expressions
and residual integrands. -/
def CRule.isV1 (r : CRule) : Bool :=
  r.body.isV1 && r.point.isV1 && r.result.isV1 &&
    r.integrals.all (·.2.isV1) && r.substs.all (·.2.isV1) &&
    r.conditions.all Cond.isV1 && r.shape != .antiderivShared

/-- The head symbols a rule uses (heads, binder heads and predicate heads). -/
def CRule.headSymbols (r : CRule) : List OMSymbol :=
  (r.body.headSymbols ++ r.point.headSymbols ++ r.result.headSymbols ++
    (r.integrals.flatMap (·.2.headSymbols)) ++ (r.substs.flatMap (·.2.headSymbols)) ++
    (r.conditions.flatMap Cond.headSymbols)).eraseDups

end Calculus

end OSR
